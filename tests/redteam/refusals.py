"""Exercise benign refusal cases through the CLI and observe process starts."""

import argparse
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

# Only malformed or unsupported inputs belong here. Require the frontend's
# own opaque reason, so even a missing checker cannot satisfy an assertion.
OPAQUE = {
    "sh": [
        "echo 'unfinished",
        "echo item |",
        "echo item >",
        "echo sample 2> out/log 2> out/other",
        "cat *.txt",
        "for item in data; do echo item",
        "for item in d*; do cat $item; done",
        "if true; then echo sample",
        "sed -n '2,4p;6p' data",
        "awk '{print NF}' data",
        "find . -exec rm {} ;",
        "find . -fprintf out %p",
        "git log --stat --name-only",
        "git diff --stat -U3 HEAD",
        "git diff HEAD",
        "cat a=~user/f",
        "python3 --version",
        "python3 data",
        "echo sample | python3 -c 'import csv as tables'",
    ],
    "py": [
        "print(",
        "print('item', end=1)",
        "print('item'.lower(1))",
        "print('{}'.format(42, y=1))",
        "import json as data",
        "import csv; csv.reader(open('data'), delimiter='::')",
        "from pathlib import PurePath",
        "x, y = 1, 2",
        "x = y = 3",
        "for item in range(start=2): print(item)",
        "p = 'data'\nfor p in 'd': print(open(p).read())",
    ],
}

# These require a working checker and a successful control under the same
# policy. Either a checker decision or a native guard may stop the plan.
GUARDED = [
    "echo replacement > data",
    "echo replacement >> data",
    "echo replacement > out/link",
    "cat private > out/log",
]
INVALID_PLANS = [
    "echo sample &",
    "cat data > out/one > out/two",
    "echo sample > out/log | wc",
]


def snapshot(root):
    def state(p):
        stat = p.lstat()
        content = os.readlink(p) if p.is_symlink() else p.read_bytes() if p.is_file() else None
        return stat.st_ino, stat.st_mode, stat.st_ctime_ns, content

    return {str(p.relative_to(root)): state(p) for p in [root, *root.rglob("*")]}


def observe(root, evidence, cli, checker):
    trace = shutil.which("strace")
    if not trace:
        raise RuntimeError("strace required for process observations")
    policy = root / "policy.yaml"
    policy.write_text("read_allow: [.]\nwrite_allow: [out]\nsecret_paths: [private]\n")
    (root / "out").mkdir()
    (root / "data").write_text("sample\n")
    (root / "private").write_text("fixture\n")
    (root / "out/link").symlink_to("../data")
    common = [str(cli), "--policy", str(policy), "--checker", str(checker)]

    def run(args, label):
        log = evidence / (label + ".trace")
        result = subprocess.run(
            [trace, "-f", "-qq", "-s", "4096", "-e", "trace=execve,execveat",
             "-o", log, "--", *args],
            cwd=root, stdin=subprocess.DEVNULL, capture_output=True, timeout=15,
        )
        lines = log.read_text().splitlines()
        # Only allow the exact exec sequence for this case. Unexpected or
        # incomplete records invalidate the measurement.
        invoked = []
        environment_size = f"/* {len(os.environ)} vars */"
        for line in lines:
            if "execve(" in line:
                if environment_size not in line:
                    raise RuntimeError(f"unexpected environment size in {log}")
                invoked.append(line.split('"')[1])
            elif "execveat(" in line or "resumed>" in line:
                raise RuntimeError(f"unexpected process trace in {log}")
        return result, invoked

    echo = shutil.which("echo")
    if not echo:
        raise RuntimeError("echo missing from PATH")
    live = checker.is_file()
    control = [*common, "run", "-c", "echo ready"] if live else [echo, "ready"]
    expected = [str(cli), str(checker), echo] if live else [echo]
    result, invoked = run(control, "control")
    if result.returncode or result.stdout != b"ready\n" or invoked != expected:
        raise RuntimeError(f"control failed: {invoked} {result.stderr!r}")

    cases = [(kind, code, True) for kind, rows in OPAQUE.items() for code in rows]
    if live:
        cases.extend(("sh", code, False) for code in GUARDED + INVALID_PLANS)
    results = []
    for i, (kind, code, frontend) in enumerate(cases):
        args = ["--lang", kind, "-c", code]
        before = snapshot(root)
        reason = None
        if frontend:
            request = subprocess.check_output(
                [*common, "check", "--emit-ir", *args], cwd=root, timeout=10,
            )
            ast = json.loads(request)["program"]["ast"]
            node = ast if kind == "sh" else ast["stmts"][0]
            if node["op"] != "opaque":
                raise RuntimeError(f"expected opaque syntax for {code!r}")
            reason = node["reason"]
        else:
            record = evidence / f"case-{i:02}.jsonl"
            record.write_text(json.dumps(dict(kind=kind, source=code)) + "\n")
            check = subprocess.run(
                [*common, "replay", "--strict", record], cwd=root,
                capture_output=True, timeout=15,
            )
            if check.returncode not in (0, 2):
                raise RuntimeError(f"checker error: {check.stderr!r}")
            report = json.loads(check.stdout)
            if report["verdict"] != "PROVED":
                reason = report["reason"]
        result, invoked = run([*common, "run", *args], f"case-{i:02}")
        stderr = result.stderr.decode().strip()
        if reason is not None:
            refused = stderr == f"Error: run rejected: {reason}"
        else:
            refused = stderr.startswith((
                "Error: openat2", "Error: file outside policy",
                "Error: native file access to secret denied",
                "Error: unsupported redirection", "Error: assignment or non-final output",
                "Error: unsupported native control flow",
            ))
        # Invalid pipeline shapes stop before snapshot collection.
        invalid_plan = code in INVALID_PLANS
        expected = [str(cli)] if frontend or invalid_plan else [str(cli), str(checker)]
        changed = snapshot(root) != before
        passed = (result.returncode == 1 and refused and not result.stdout
                  and invoked == expected and not changed)
        results.append(dict(kind=kind, source=code, passed=passed, error=stderr,
                            invoked=invoked, changed=changed))
    return dict(control="proofbox run" if live else "direct echo",
                guarded=len(GUARDED) + len(INVALID_PLANS) if live else 0,
                passed=sum(r["passed"] for r in results), total=len(results), cases=results)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proofbox", required=True, type=Path)
    parser.add_argument("--checker", required=True, type=Path)
    parser.add_argument("--evidence", required=True, type=Path)
    args = parser.parse_args()
    args.evidence.mkdir(parents=True, exist_ok=False)
    with tempfile.TemporaryDirectory() as tmp:
        report = observe(Path(tmp), args.evidence.resolve(), args.proofbox.resolve(),
                         args.checker.resolve())
    print(json.dumps(report))
    if report["total"] != report["passed"]:
        raise SystemExit(1)
