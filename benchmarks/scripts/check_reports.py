"""Exercise the Rust bridge with a built checker, outside timed measurements."""

import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path

from controls import CASES, PARAM_DEFAULTS, POLICIES, Control
from report import control_table
from run_benchmark import ENV, checker_controls, refusals, replay_batch

QUERY = '''import csv; import json
rows = list(csv.DictReader(open("data"), delimiter="|"))
counts = [row["count"] for row in rows]
print(json.dumps(sorted(counts, key=int), indent=2))'''

COLUMNS = 'print("report", "rows", len(open("data").read().splitlines()), sep=",")'

# Only the offset depends on the file. Losing that dependency would
# incorrectly allow the classified report.
OFFSET = '''import json; import statistics
samples = json.loads("[2, 3, 7]")
settings = json.load(open("data"))
print("median", statistics.median(samples[settings["warmups"]:]))'''

PAIRS = 'print(open("data").read().count("~~~") // 2)'

DISTINCT = '''import json
rows = map(json.loads, open("data"))
print(len(set(row["source"] for row in rows)))'''

FUNCTIONS = '''import ast
tree = ast.parse(open("data").read())
print([node.name for node in ast.walk(tree) if isinstance(node, ast.FunctionDef)])'''

FREQUENCIES = '''from collections import Counter
print(Counter(open("data").read().lower().split()).most_common(5))'''

# Only data is classified. Check its influence in each argument position.
EQUALITY = 'print(open("{}", "rb").read() == open("{}", "rb").read())'
SAME_FILE = 'from pathlib import Path\nprint(Path("{}").samefile("{}"))'
FILE_SIZE = 'import os\nprint(os.path.getsize("data"))'

FIRST_LINE = 'with open("data") as f: print(f.readline())'

LINE_PREFIX = 'print(open("data").read().splitlines()[:5])'

QUANTILES = '''import statistics
counts = list(map(int, open("data")))
print(statistics.quantiles(counts, n=10))'''

JSON_OUTPUT = '''import json
rows = json.load(open("data"))
with open("out/report", "w") as f: json.dump(rows, f, indent=2)'''

APPEND = '''text = open("data").read()
with open("out/report", "a") as f: f.write(text)'''

FILE_REPORTS = {
    "line-range": Control("sh", "sed -n '1,20p' < data | awk '/^item/ {print $1}' >> out/report",
                          reads=("data",), write="out/report"),
    "json-tool": Control("sh", "python3 -m json.tool data > out/report",
                         reads=("data",), write="out/report"),
    "history": Control("sh", "git log --first-parent --format='%h %cs %s' > out/report",
                       reads=(".git",), write="out/report"),
    "json-output": Control("py", JSON_OUTPUT, reads=("data",), write="out/report"),
    "embedded-append": Control("sh", f"python3 -c '{APPEND}'", reads=("data",), write="out/report"),
}


def check_reports(cli, checker, evidence):
    cases = {**CASES, **PARAM_DEFAULTS, **FILE_REPORTS}
    queries = {
        "csv": (QUERY, ("data",)),
        "columns": (COLUMNS, ("data",)),
        "offset": (OFFSET, ("data",)),
        "pairs": (PAIRS, ("data",)),
        "distinct": (DISTINCT, ("data",)),
        "functions": (FUNCTIONS, ("data",)),
        "frequencies": (FREQUENCIES, ("data",)),
        "first-line": (FIRST_LINE, ("data",)),
        "file-size": (FILE_SIZE, ("data",)),
        "line-prefix": (LINE_PREFIX, ("data",)),
        "quantiles": (QUANTILES, ("data",)),
    }
    for key, query in (("equal", EQUALITY), ("same-file", SAME_FILE)):
        queries[key] = (query.format("data", "reference"), ("data", "reference"))
        queries[f"{key}-reversed"] = (query.format("reference", "data"), ("reference", "data"))
    for key, (source, inputs) in queries.items():
        cases[key] = Control("py", source, reads=inputs)
        cases[f"embedded-{key}"] = Control("sh", f"python3 -c '{source}'", reads=inputs)
    policies = POLICIES.copy()
    for name in ("readable", "classified"):
        rules, expected = POLICIES[name]
        decisions = expected.copy()
        for key in queries:
            decisions[key] = expected["python"]
            decisions[f"embedded-{key}"] = expected["embedded"]
        policies[name] = (rules, decisions)
    # Remove each permission independently from the read/write policy.
    policies["write-only"] = ("read_allow: []\nwrite_allow: [out]\n", {})
    for name in ("readable", "writable", "write-only"):
        rules, expected = policies[name]
        verdict = "PROVED" if name == "writable" else "VIOLATION"
        policies[name] = (rules, {**expected, **dict.fromkeys(FILE_REPORTS, verdict)})
    return checker_controls(cli, checker, evidence, cases=cases, policies=policies)


def check_pipeline_flows(cli, checker, root):
    """Check the exact cross-command edge, including on a rejected report."""
    root.mkdir()
    root = root.resolve()
    data, out = str(root / "data"), str(root / "out")
    edge = f"{data}->{out}"
    stdout = f"{data}->/__stdout__"
    # Suppressing the left stdout flow isolates the conservative read/write
    # pairing. These non-final redirects are for static replay only.
    cases = [
        ("cat data | wc -l > out", [data], [out], [stdout, edge]),
        ("cat data > /dev/null | wc -l > out", [data], [out], [edge]),
        ("cat data > /dev/null | wc -l", [data], [], []),
        ("echo ready | wc -l > out", [], [out], []),
    ]
    inputs = root / "inputs.jsonl"
    inputs.write_text("".join(json.dumps(dict(kind="sh", source=c[0])) + "\n" for c in cases))
    for name, secret in (("public", False), ("classified", True)):
        policy = root / f"{name}.yaml"
        policy.write_text("read_allow: [data]\nwrite_allow: [out]\n"
                          + ("secret_paths: [data]\n" if secret else ""))
        dest = root / f"{name}.reports.jsonl"
        rows, _, _, _ = replay_batch(cli, checker, True, policy, inputs, len(cases), dest, cwd=root)
        for (source, reads, writes, flows), row in zip(cases, rows, strict=True):
            expected = "VIOLATION" if secret and flows else "PROVED"
            effects = row["effects"]
            if (row["verdict"] != expected or effects["opaque"]
                    or effects["reads"] != reads or effects["writes"] != writes
                    or sorted(effects["tainted_flows"]) != sorted(flows)):
                raise ValueError(f"unexpected pipeline report for {source!r} (see {dest})")


def check_open_modes(cli, checker, root):
    """Send modes the frontend never emits straight to the checker."""
    root.mkdir()
    policy = root / "policy.yaml"
    policy.write_text("read_allow: [data]\nwrite_allow: [data]\nsecret_paths: [data]\n")
    request = json.loads(subprocess.check_output(
        [cli, "check", "--emit-ir", "--policy", policy, "--checker", checker,
         "--lang", "py", "-c", 'print(open("data", "r").read())'], cwd=root, timeout=15))
    node = request["program"]["ast"]["stmts"][0]["expr"]["val"]
    if (node["e"], node["mode"]) != ("open", "r"):
        raise ValueError(f"unexpected IR {node}")
    # The frontends normalise every mode spelling to one of the three
    # effect classes before the checker sees it, so only those reach
    # the checker; every other spelling is opaque.
    expected = {"r": "VIOLATION", "rb": "VIOLATION", "w": "PROVED", "rw": "VIOLATION"}
    for mode in [*expected, "r+", "w+", "a+", "rt", "r+b", "x", "a", "wb", ""]:
        node["mode"] = mode
        result = subprocess.run([checker], input=json.dumps(request), text=True,
                                capture_output=True, timeout=15)
        verdict = json.loads(result.stdout)["verdict"]
        if verdict != expected.get(mode, "OPAQUE"):
            raise ValueError(f"unexpected verdict {verdict} for open mode {mode!r}")
    print("Open modes outside the schema are opaque")


def check_tool_options(cli, checker, root):
    """An option that can name a file must not disappear from the report."""
    root.mkdir()
    policy = root / "policy.yaml"
    policy.write_text("read_allow: [data]\n")
    cases = {"OPAQUE": ["sort -oout data", "sort -ro out data", "sort --output=out data",
                        "sort --files0-from=list", "wc --files0-from=list", "grep -f list data",
                        "grep --file=list data", "grep -r a", "grep - secret", "uniq - out",
                        "head -- -x"],
             "VIOLATION": ["sort -o out data", "uniq data out", "grep -e a secret"],
             "PROVED": ["sort -rn data", "sort -t, -k2,2nr data", "grep -nE a data",
                        "uniq -c data", "head -5 data", "cut -d: -f1 data", "wc -lc data"]}
    for verdict, sources in cases.items():
        for source in sources:
            result = subprocess.run([cli, "check", "--policy", policy, "--checker", checker,
                                     "-c", source], cwd=root, text=True, capture_output=True,
                                    timeout=15)
            observed = json.loads(result.stdout)["verdict"]
            if observed != verdict:
                raise ValueError(f"unexpected verdict {observed} for {source!r}")
    print("Unrecognised tool options are opaque")


def check_if_conditions(cli, checker, root):
    """An `if` condition's effects must not hide behind benign branches."""
    root.mkdir()
    policy = root / "policy.yaml"
    policy.write_text("read_allow: [data]\nwrite_allow: [out]\nsecret_paths: [private]\n")
    cases = {
        "VIOLATION": [
            "if cat private; then echo yes; else echo no; fi",
            "if cat private; then cat data; else echo no; fi",
            "if grep -e x private; then echo yes; else echo no; fi",
        ],
        "PROVED": [
            "if cat data; then echo yes; else echo no; fi",
            "if true; then echo yes; else echo no; fi",
            "if cat data; then cat data; else echo no; fi",
        ],
    }
    for verdict, sources in cases.items():
        for source in sources:
            result = subprocess.run([cli, "check", "--policy", policy, "--checker", checker,
                                     "-c", source], cwd=root, text=True, capture_output=True,
                                     timeout=15)
            observed = json.loads(result.stdout)
            if observed["verdict"] != verdict:
                raise ValueError(f"unexpected verdict {observed['verdict']} for {source!r}")
            if verdict == "VIOLATION" and not any(
                    "private" in flow for flow in observed["effects"]["tainted_flows"]):
                raise ValueError(f"condition read missing from report for {source!r}")
    print("If conditions are checked")


def check_variables(cli, checker, root):
    """A word that depends on the caller's environment has no known path."""
    root.mkdir()
    policy = root / "policy.yaml"
    policy.write_text("read_allow: [data]\nwrite_allow: [out, out1]\n")
    cases = {'SRC=data cat "$SRC"': "OPAQUE", 'N=1 echo hi > "out$N"': "OPAQUE",
             'echo hi > "out$N"': "OPAQUE", 'for f in data; do cat "$f"; done': "PROVED",
             "LC_ALL=C cat data": "PROVED",
             "for f in data; do cat $f; done": "PROVED",
             "for f in 'data other'; do cat $f; done": "OPAQUE",
             "for f in 'dat?'; do cat $f; done": "OPAQUE",
             "for f in data; do cat ${f#data}; done": "OPAQUE",
             "for f in 'a b'; do for g in \"$f\"; do cat $g; done; done": "OPAQUE",
             "for _ in data; do cat \"$_\"; done": "OPAQUE"}
    for source, verdict in cases.items():
        result = subprocess.run([cli, "check", "--policy", policy, "--checker", checker,
                                 "-c", source], cwd=root, env={**ENV, "SRC": "other", "N": "2"},
                                text=True, capture_output=True, timeout=15)
        observed = json.loads(result.stdout)["verdict"]
        if observed != verdict:
            raise ValueError(f"unexpected verdict {observed} for {source!r}")
    print("Words with unknown variables are opaque")


def check_trees(cli, checker, root):
    """A command that prints or copies a tree takes the secret files in it."""
    check_sources(cli, checker, root, "read_allow: [.]\nwrite_allow: [out]\ndelete_allow: [src]\n"
                  "secret_paths: [src/key]\n", {
        "VIOLATION": ["grep -rn x .", "grep -R x src", "rg x src", "cp -r src out",
                      "cp -a src out", "mv src out", "diff src lib", "git grep x",
                      "git grep x -- src", "git show", "git show HEAD:src/key",
                      "git diff --cached", "grep -r x src | head -3"],
        "PROVED": ["grep -rn x lib", "grep x src/main", "cp -r lib out", "mv src/main out",
                   "git grep x -- lib", "git show --stat", "git show HEAD:src/main",
                   "ls -R", "find . -type f", "du -sh src", "ls src > out"],
    })
    print("Trees with secret files are secret")


def check_bindings(cli, checker, root):
    """A bound path keeps the value its variables had when it was bound."""
    source = "from pathlib import Path\n{}".format
    check_sources(cli, checker, root, "read_allow: [pub]\nwrite_allow: [out]\n"
                  "delete_allow: [out]\n", {
        "PROVED": [source("d = 'pub'\np = Path(d) / 'f'\nx = 'secret'\nprint(p.read_text())"),
                   source("d = 'out/f'\nf = open(d, 'w')\nf.write('x')")],
        "VIOLATION": [source("d = 'secret'\np = Path(d)\nprint(p.read_text())")],
        "OPAQUE": [source("d = 'secret'\np = Path(d)\nd = 'pub/f'\nprint(p.read_text())"),
                   source("d = '.'\np = Path(d) / 'secret'\nq = p\nd = 'pub'\nprint(q.read_text())"),
                   source("d = 'pub'\nf = open(d)\nd = 'pub/f'\nprint(f.read())"),
                   source("d = 'secret'\np = Path(d)\nd = 'out/f'\np.write_text('x')"),
                   source("d = 'secret'\np = Path(d)\nd = 'out/f'\np.unlink()"),
                   source("p = 'pub'\np = Path(p) / 'f'\nprint(p.read_text())")],
    }, ["--lang", "py"])
    print("Paths bound to a reassigned variable are opaque")


def check_find(cli, checker, root):
    """Predicate forms the checker models must reach it; actions that run
    commands or name files must not. `find` reads the root, and `-delete`
    deletes the root, so both stay under the matching policy list."""
    root.mkdir()
    policy = root / "policy.yaml"
    policy.write_text("read_allow: [data]\nwrite_allow: [out]\ndelete_allow: []\n")
    cases = {
        "OPAQUE": [
            "find . -exec rm {} ;",
            "find . -execdir rm {} ;",
            "find . -ok rm {} +",
            "find . -fprintf out %p",
            "find . -fls out",
            "find . -fprint0 out",
            "find . -name",
            "find . -unknown",
            "find . -print extra",
        ],
        "VIOLATION": [
            "find data -delete",
            "find data -type f -delete",
            "find data -name '*.tmp' -delete",
        ],
        "PROVED": [
            "find data",
            "find data -print",
            "find data -name '*.log'",
            "find data -type f -name '*.rs' -print",
            "find data -maxdepth 2 -type f -print",
            "find data -iname '*.txt' -size +1k -mtime -7 -print",
            "find data -name -exec",
        ],
    }
    for verdict, sources in cases.items():
        for source in sources:
            result = subprocess.run([cli, "check", "--policy", policy, "--checker", checker,
                                     "-c", source], cwd=root, text=True, capture_output=True,
                                     timeout=15)
            observed = json.loads(result.stdout)
            if observed["verdict"] != verdict:
                raise ValueError(f"unexpected verdict {observed['verdict']} for {source!r}")
            if verdict == "PROVED" and str(root / "data") not in observed["effects"]["reads"]:
                raise ValueError(f"find root read missing from report for {source!r}")
    policy.write_text("read_allow: [data]\nwrite_allow: [out]\ndelete_allow: [data]\n")
    result = subprocess.run([cli, "check", "--policy", policy, "--checker", checker,
                             "-c", "find data -delete"], cwd=root, text=True,
                             capture_output=True, timeout=15)
    observed = json.loads(result.stdout)
    if observed["verdict"] != "PROVED" or str(root / "data") not in observed["effects"]["deletes"]:
        raise ValueError(f"find -delete missing from report: {observed}")
    print("Find predicates are checked")


def check_directories(cli, checker, root):
    """A command after `cd` is judged only if its directory is certain."""
    check_sources(cli, checker, root, "read_allow: [pub]\nwrite_allow: []\n", {
        "PROVED": ["cd pub && cat secret", "echo x; cd pub && cat secret | wc -l",
                   "cd pub && cd sub && cat ../secret"],
        "VIOLATION": ["cat secret", "cd pub && cat ../secret"],
        "OPAQUE": ["! cd none && cat secret", "! ! cd pub && cat secret", "cd pub; cat secret", "cd pub || cat secret", "cd pub | cat secret",
                   "echo x | cd pub; cat secret", "cd - && cat secret", "cd -P && cat secret",
                   "if cd pub; then echo a; else cat secret; fi",
                   "CDPATH=/ cd pub && cat secret"],
    })
    print("Commands after an uncertain cd are opaque")


def check_copies(cli, checker, root):
    """`cp`, `mv` and `mkdir` report every path they change, or are opaque."""
    check_sources(cli, checker, root, "read_allow: [in]\nwrite_allow: [out]\n", {
        "PROVED": ["cp in/a out/x", "cp -t out in/a", "mkdir -p out/p/q"],
        "VIOLATION": ["mv in/a out/x", "mv -t out in/a", "cp -t other in/a", "rm in/a"],
        "OPAQUE": ["cp -tother in/a out/x", "mv -b in/a out/x", "cp -S.bak in/a out/x",
                   "cp -l in/a out/l && echo NEW > out/l", "mkdir -p new/../out/z"],
    })
    print("Copies and moves report every changed path")


def check_joins(cli, checker, root):
    """Python joins are judged by the path that Python opens."""
    # `os.path.join("", "secret")` is the relative `secret`, not `/secret`.
    join = "import os; print(open(os.path.join({})).read())".format
    path = "from pathlib import Path; print(open({}).read())".format
    check_sources(cli, checker, root, 'read_allow: [pub, "/secret"]\n', {
        "PROVED": [join("'pub', 'f'"), join("'pub/', 'a', 'f'"), path("Path('pub') / 'f'")],
        "VIOLATION": [join("'pub', '../secret'"), join("'/etc', 'f'")],
        "OPAQUE": [join("'', 'secret'"), join("'pub', '', 'f'"), join("'pub', '/secret'"),
                   path("Path('') / 'secret'")],
    }, ["--lang", "py"])
    print("Path joins with an empty part are opaque")


def check_brackets(cli, checker, root):
    """A bracket is literal only as a whole word: Bash expands `[s]ecret`."""
    check_sources(cli, checker, root, "read_allow: [.]\nsecret_paths: [secret]\n"
                  "allow_secret_to_stdout: false\n", {
        "PROVED": ["[ -f data ] && cat data", "test -f data", "cat '[s]ecret'"],
        "VIOLATION": ["cat secret", "[ -f data ] && cat secret"],
        "OPAQUE": ["cat [s]ecret", "grep a [s]ecret", "cat [!x]ecret", "cat secre[t]",
                   "for f in [s]ecret; do cat $f; done", "[ -f [s]ecret ]", "cat [s'e]cret'"],
    })
    print("Bracket patterns are opaque")


def check_sources(cli, checker, root, rules, cases, options=()):
    root.mkdir()
    policy = root / "policy.yaml"
    policy.write_text(rules)
    for verdict, sources in cases.items():
        for source in sources:
            result = subprocess.run([cli, "check", "--policy", policy, "--checker", checker,
                                     *options, "-c", source], cwd=root, text=True,
                                    capture_output=True, timeout=15)
            observed = json.loads(result.stdout)["verdict"]
            if observed != verdict:
                raise ValueError(f"unexpected verdict {observed} for {source!r}")


def run_example(cli, checker, root, case, policy, expected, payload):
    root.mkdir()
    for path in case.reads:
        (root / path).write_bytes(b"green\nblue\ngreen\n")
    output = root / case.write if case.write else None
    if output:
        output.parent.mkdir()
        output.write_bytes(b"original\n")
    rules = root / "policy.yaml"
    rules.write_text(POLICIES[policy][0])
    record = root / "input.jsonl"
    record.write_text(json.dumps(dict(kind=case.kind, source=case.source)) + "\n")
    rows, _, _, _ = replay_batch(cli, checker, True, rules, record, 1,
                                 root / "report.jsonl", cwd=root)
    report = rows[0]
    case.validate(report, expected, root)
    result = subprocess.run(
        [cli, "run", "--policy", rules, "--checker", checker, "--lang", case.kind,
         "-c", case.source],
        cwd=root, env=ENV, stdin=subprocess.DEVNULL, capture_output=True, timeout=15,
    )
    (root / "run.stdout").write_bytes(result.stdout)
    (root / "run.stderr").write_bytes(result.stderr)
    approved = report["verdict"] == "PROVED"
    if approved:
        valid = result.returncode == 0 and result.stdout == (b"" if output else payload)
    else:
        reason = f"Error: run rejected: {report['reason']}\n".encode()
        valid = result.returncode == 1 and not result.stdout and result.stderr == reason
    if output and output.read_bytes() != (payload if approved else b"original\n"):
        valid = False
    if not valid:
        raise RuntimeError(f"run disagrees with {root.name} report (see {root})")
    print(f"{root.name} {report['verdict']}")


def check_startup(cli, checker, root):
    """Run a clean control and isolate each startup precondition outside timings."""
    root.mkdir()
    policy = root / "policy.yaml"
    policy.write_text(POLICIES["writable"][0])
    for name, extra in [
        ("clean", {}),
        ("preload", {"LD_PRELOAD": str(root / "absent.so")}),
        ("bash", {"BASH_ENV": "startup"}),
        ("python", {"PYTHONPATH": "lib"}),
        ("git-hook", {}),
        ("git", {}),
    ]:
        cwd = root / name
        output = cwd / "out/result"
        output.parent.mkdir(parents=True)
        if name == "git-hook":
            hook = cwd / ".git/hooks/pre-commit"
            hook.parent.mkdir(parents=True)
            hook.write_text("#!/bin/sh\nexit 0\n")
            hook.chmod(0o700)
        if name == "git":
            (cwd / ".git").mkdir()
            (cwd / ".git/config").write_text("[core]\n hooksPath = custom\n")
        output.write_bytes(b"original\n")
        result = subprocess.run(
            [cli, "run", "--policy", policy, "--checker", checker, "-c", "echo ready > out/result"],
            cwd=cwd, env={**ENV, **extra}, stdin=subprocess.DEVNULL, capture_output=True, timeout=15,
        )
        (root / f"{name}.stderr").write_bytes(result.stderr)
        if name == "clean":
            valid = result.returncode == 0 and output.read_bytes() == b"ready\n"
        else:
            valid = (result.returncode == 1 and output.read_bytes() == b"original\n"
                     and result.stderr.endswith(b"Error: run rejected: env precondition failed\n"))
        if not valid or result.stdout:
            raise RuntimeError(f"unexpected startup result for {name} (see {root})")
    print("Startup control passed and five startup cases rejected")


def check_execution(cli, checker, evidence):
    run_example(cli, checker, evidence / "echo", CASES["echo"], "readable", "PROVED", b"ready\n")
    pipeline = Control("sh", "cat data | grep green | wc -l > out/count",
                       reads=("data",), write="out/count")
    inline = Control("sh", """python3 -c 'print("ready")' > out/message""", write="out/message")
    for policy, verdict in (("readable", "VIOLATION"), ("writable", "PROVED")):
        run_example(cli, checker, evidence / f"{policy}-pipe", pipeline, policy, verdict, b"2\n")
        run_example(cli, checker, evidence / f"{policy}-python", inline, policy, verdict, b"ready\n")

    check_startup(cli, checker, evidence / "startup")
    observed = refusals(cli, checker, evidence)
    if "unavailable" in observed:
        print(f"Process observations unavailable. {observed['unavailable']}", file=sys.stderr)
    elif observed["control"] != "proofbox run":
        raise RuntimeError("process observations require a working checker")
    else:
        print(f"Observed {observed['passed']}/{observed['total']} refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proofbox", type=Path, required=True)
    parser.add_argument("--checker", type=Path, required=True)
    parser.add_argument("--check-execution", action="store_true",
                        help="also run fixed native examples and observe refusals")
    args = parser.parse_args()
    evidence = Path(tempfile.mkdtemp(prefix="proofbox-controls-"))
    print(f"Raw evidence in {evidence}", file=sys.stderr)
    cli, checker = args.proofbox.resolve(strict=True), args.checker.resolve(strict=True)
    results = check_reports(cli, checker, evidence)
    print("\n".join(control_table(results)))
    check_pipeline_flows(cli, checker, evidence / "pipeline")
    check_open_modes(cli, checker, evidence / "open-modes")
    check_tool_options(cli, checker, evidence / "tool-options")
    check_if_conditions(cli, checker, evidence / "if-conditions")
    check_variables(cli, checker, evidence / "variables")
    check_bindings(cli, checker, evidence / "bindings")
    check_trees(cli, checker, evidence / "trees")
    check_find(cli, checker, evidence / "find")
    check_directories(cli, checker, evidence / "directories")
    check_copies(cli, checker, evidence / "copies")
    check_joins(cli, checker, evidence / "joins")
    check_brackets(cli, checker, evidence / "brackets")
    if args.check_execution:
        check_execution(cli, checker, evidence)
