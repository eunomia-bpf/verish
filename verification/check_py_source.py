"""Compare the Lean source frontend with CPython on accepted programs.

Each program runs under `python3 -I` in a fresh directory with an audit hook.
Every file the interpreter opens or removes there must appear in the effects
that `proofbox-check` reports for the same source.
"""

import json
import subprocess
import sys
import tempfile
from pathlib import Path

CHECKER = Path(__file__).resolve().parent / ".lake/build/bin/proofbox-check"

PROGRAMS = [
    "print(open('a').read())",
    "from pathlib import Path\np = Path('d') / 'f'\nPath('o').write_text(p.read_text())",
    "with open('a') as f:\n    d = f.read()\nwith open('o', 'w') as g:\n    g.write(d.strip())",
    "with open('a') as f:\n    pass\nopen('b', 'a').write('x')",
    "import os\nos.remove(os.path.join('d', 'f'))",
    "import pathlib\nfrom pathlib import Path as P\nP('a').unlink()",
    "from os import remove, path\nremove(path.join('d', 'f'))",
    "from os import path\nprint(open(path.join('d', 'f')).read())",
]

TRACER = """
import os, sys
root, source = sys.argv[1], sys.argv[2]
seen = []
def hook(event, args):
    if event in ("open", "os.remove") and isinstance(args[0], str):
        path = os.path.abspath(args[0])
        if path.startswith(root + os.sep):
            if event == "os.remove":
                kind = "deletes"
            else:
                writes = args[2] & (os.O_WRONLY | os.O_RDWR)
                kind = "writes" if writes else "reads"
            seen.append((kind, path))
sys.addaudithook(hook)
exec(compile(source, "<program>", "exec"), {})
sys.stderr.write(repr(seen))
"""


def observed(root, source):
    run = subprocess.run(
        [sys.executable, "-I", "-c", TRACER, str(root), source],
        cwd=root, capture_output=True, text=True, check=True,
    )
    return eval(run.stderr)


def reported(root, source):
    request = {
        "cwd": str(root),
        "policy": {},
        "program": {"kind": "py_source", "ast": {"source": source}},
    }
    run = subprocess.run(
        [str(CHECKER)], input=json.dumps(request),
        capture_output=True, text=True,
    )
    report = json.loads(run.stdout)
    assert not report["effects"]["opaque"], (source, report)
    return report["effects"]


def main():
    for source in PROGRAMS:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            (root / "d").mkdir()
            for name in ("a", "b", "d/f"):
                (root / name).write_text("x\n")
            effects = reported(root, source)
            events = observed(root, source)
            assert events, source
            for kind, path in events:
                assert path in effects[kind], (source, kind, path, effects)
    print(f"{len(PROGRAMS)} programs: observed file effects are covered")


if __name__ == "__main__":
    main()
