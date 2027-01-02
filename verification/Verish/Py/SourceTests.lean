import Verish.Py.Source
import Verish.Core.PolicyCheck

/-! Build-time checks of the source frontend on accepted and rejected programs. -/
namespace Verish.Py.Source

open Verish

private def render : OsEvent → String
  | .read p => "read " ++ "/".intercalate p
  | .write p => "write " ++ "/".intercalate p
  | .delete p => "delete " ++ "/".intercalate p
  | .flow a b => "flow " ++ "/".intercalate a ++ " " ++ "/".intercalate b
  | .net h => "net " ++ h
  | .netFlow a h => "netflow " ++ "/".intercalate a ++ " " ++ h
  | .exec x => "exec " ++ x

private def events (src : String) : Option (List String) :=
  (runSource ["w"] src).map (·.map render)

private def accepts (src : String) (τ : List String) : Bool := events src == some τ
private def rejects (src : String) : Bool := (translate src).isNone

#guard accepts "print(open('a.txt').read())"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
-- `file` and `mode` in keyword form take the same slots as the
-- positional spellings, and the effect-free options decide
-- nothing, so each form lowers to the same open event.
#guard accepts "print(open(file='a.txt').read())"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "print(open('a.txt', mode='r').read())"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "print(open('a.txt', encoding='utf-8').read())"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "print(open('a.txt', errors='strict', newline='', buffering=-1, closefd=True).read())"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "print(open(file='a.txt', mode='rb', buffering=0, encoding='utf-8', errors='strict', newline='', closefd=False).read())"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "f = open('a.txt', encoding='utf-8')\nprint(f.read())"
  ["read w/a.txt", "read w/a.txt", "flow w/a.txt __stdout__"]
#guard rejects "print(open('a.txt', unknown=1).read())"
#guard rejects "print(open('a.txt', encoding=1).read())"
#guard rejects "print(open('a.txt', encoding=open('enc').read()).read())"
#guard rejects "print(open('a.txt', buffering=open('enc').read()).read())"
#guard rejects "print(open('a.txt', 'r', mode='r').read())"
#guard rejects "print(open('a.txt', 'r', 0).read())"
#guard rejects "print(open('a.txt', mode=m).read())"
#guard rejects "print(open('a.txt', closefd='yes').read())"
#guard rejects "print(open('a.txt', **kw).read())"
-- Bare `print()` writes only a newline: no value flows to stdout.
#guard accepts "print()" []
#guard accepts "print(open('a').read(), open('b').read())" ["read w/a", "read w/b", "flow w/a __stdout__", "flow w/b __stdout__"]
#guard accepts "print(open('a').read(), sep='-', end='!', flush=True)" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print('a', end='')" []
#guard rejects "print(end=1)"
#guard rejects "print('a', sep=label)"
#guard rejects "print('a', flush=1)"
#guard rejects "print('a', file=stream)"
#guard rejects "print('a', sep='-', sep='!')"
#guard accepts "from pathlib import Path\np = Path('d') / 'f'\ns = p.read_text()\nPath('o').write_text(s)"
  ["read w/d/f", "write w/o", "flow w/d/f w/o"]
#guard accepts "with open('in') as f:\n    d = f.read()\nwith open('out', 'w') as g:\n    g.write(d.strip())"
  ["read w/in", "read w/in", "write w/out", "write w/out", "flow w/in w/out"]
#guard accepts "import os\nos.remove(os.path.join('a', 'b'))" ["delete w/a/b"]
#guard accepts "import os, sys\nsys.stdout.write(os.environ['TOKEN'])"
  ["flow __env__/TOKEN __stdout__"]
-- `sys.stdin` reads the process input, which names no file: a
-- `stdinRead` with the `__stdin__` taint, so the value flows to
-- stdout or into a file write. A sized read, a bare stream, a read
-- on another stream and a read through a bound name stay refused.
#guard accepts "import sys\nprint(sys.stdin.read())" ["flow __stdin__ __stdout__"]
#guard accepts "import sys\nprint(sys.stdin.readline())" ["flow __stdin__ __stdout__"]
#guard accepts "import sys\nprint(len(sys.stdin.readlines()))" ["flow __stdin__ __stdout__"]
#guard accepts "from pathlib import Path\nimport sys\nd = sys.stdin.read()\nPath('o').write_text(d)"
  ["write w/o", "flow __stdin__ w/o"]
#guard rejects "import sys\nprint(sys.stdin.read(10))"
#guard rejects "import sys\nprint(sys.stdin)"
#guard rejects "import sys\nprint(sys.stdout.read())"
#guard rejects "import sys\ns = sys.stdin\nprint(s.read())"

-- A `from` import binds the modeled function, class or submodule
-- to the same lowering as the qualified form, under the imported
-- name or an alias. A rebound name, a module used as a value, a
-- wrong arity, or a name the module does not model stays refused.
#guard accepts "from os import getenv\nprint(getenv('TOKEN'))" ["flow __env__/TOKEN __stdout__"]
#guard accepts "from os import getenv as ge\nprint(ge('TOKEN'))" ["flow __env__/TOKEN __stdout__"]
#guard accepts "from os import path\nprint(path.join('a', 'b'))" []
#guard accepts "from os import path\nprint(path.basename(open('a').read()))"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "from os import path\nprint(path.getsize('a'))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "from os import remove\nremove('a')" ["delete w/a"]
#guard accepts "from pathlib import Path as P\nprint(P('a').read_text())" ["read w/a", "flow w/a __stdout__"]
#guard accepts "from pathlib import Path\nprint(Path('a').read_text())" ["read w/a", "flow w/a __stdout__"]
#guard accepts "from json import loads\nprint(loads(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "from re import findall\nprint(findall('a', open('a').read()))"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "from json import dumps\nprint(dumps(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "from ast import walk\nprint(walk('x'))" []
#guard rejects "from json import dump\ndump({}, open('a', 'w'))"
#guard rejects "from statistics import quantiles\nprint(quantiles([1, 2], n=2))"
#guard rejects "from statistics import quantiles\nprint(quantiles(open('a').read(), n=2))"
#guard rejects "from os import getenv; getenv = 1; print(getenv('X'))"
#guard rejects "from os import path\nprint(path)"
#guard rejects "from os import path\nprint(path.join())"
#guard rejects "from os import path\nprint(path.basename('a', 'b'))"
#guard rejects "from json import loads\nprint(loads())"
#guard rejects "from os import getcwd\nprint(getcwd())"
#guard rejects "from os import environ\nprint(environ['X'])"
#guard rejects "from collections import Counter\nprint(Counter([1]))"

-- Statements after a `with` block are still checked.
-- `input` prints its prompt.
#guard accepts "x = open('a').read()\ny = input(x)" ["read w/a", "flow w/a __stdout__"]
#guard accepts "x = open('a').read()\ny = input('name:')" ["read w/a"]
-- `+=` changes a list in place, so each name of the list gets the new value.
#guard accepts "x = open('a').read()\nl = [1]\nm = l\nm += [x]\nprint(l)"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "x = open('a').read()\nl = [1]\np = [l]\nl += [x]\nprint(p)"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "x = open('a').read()\nl = [[1]]\nfor y in l:\n    pass\ny += [x]\nprint(l)"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "x = open('a').read()\nl = [1]\nk = zip(l)\nl += [x]\nprint(k)"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "x = open('a').read()\nl = [1]\nd = {'a': l}\nm = d.get('a')\nm += [x]\nprint(l)"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "x = open('a').read()\nl = 'a b'.split()\nm = l\nm += [x]\nprint(l)"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "x = open('a').read()\nl = [[1]]\nm = l.copy()[0]\nm += [x]\nprint(l)"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "x = open('a').read()\ns = {1}\nd = s.union({2})\ne = d\ne |= {x}\nprint(d)"
  ["read w/a", "flow w/a __stdout__"]
-- It makes a new string or number.
#guard accepts "x = open('a').read()\nl = 'a'\nm = l\nm += x\nprint(l)" ["read w/a"]
#guard accepts "x = open('a').read()\nl = [1]\nn = len(l)\nl += [x]\nprint(n)" ["read w/a"]
-- A loop variable holds a part of the iterable, or its old value.
#guard accepts "x = open('a').read()\nfor y in x:\n    print(y)" ["read w/a", "flow w/a __stdout__"]
#guard accepts "x = open('a').read()\nfor y, z in [x]:\n    print(z)" ["read w/a", "flow w/a __stdout__"]
#guard accepts "x = open('a').read()\nfor y in x:\n    pass\nfor y in '':\n    pass\nprint(y)"
  ["read w/a", "flow w/a __stdout__"]
#guard rejects "x = open('a').read()\nif x:\n    for y in x:\n        pass\nprint(y)"
#guard rejects "x = open('a').read()\nfor z in 'ab':\n    if z:\n        print(y)\n    for y in x:\n        pass"
#guard accepts "x = open('a').read()\nfor y in x:\n    for z in y:\n        print(z)" ["read w/a", "flow w/a __stdout__"]
-- `os.replace` renames a file: the two literal paths as metadata
-- reads, at statement level and in value position, as in the Rust
-- frontend. A non-literal path stays refused.
#guard accepts "import os\nos.replace('a', 'b')" ["read w/a", "read w/b"]
#guard accepts "import os\nprint(os.replace('a', 'b'))" ["read w/a", "read w/b", "flow w/a __stdout__", "flow w/b __stdout__"]
#guard accepts "from os import replace\nreplace('a', 'b')" ["read w/a", "read w/b"]
#guard rejects "import os\nos.replace(open('a').read(), 'b')"
-- These read a handle without a method call, so a bare handle rejects.
#guard rejects "with open('a') as f:\n    print(sorted(f))"
#guard rejects "f = open('a')\nprint(sorted(f, key=lambda c: c))"
#guard accepts "with open('a') as f:\n    pass\nopen('/etc/shadow')" ["read w/a", "read etc/shadow"]
#guard rejects "with open('a') as f:\n    pass\neval('1')"

-- Code execution, reflection and unknown modules.
#guard rejects "eval('1')"
#guard rejects "exec(open('a').read())"
#guard rejects "__import__('os')"
#guard rejects "import subprocess"
#guard rejects "import ctypes"
#guard rejects "().__class__"
-- Rebinding a name with a built-in meaning.
#guard rejects "open = 1"
#guard rejects "from pathlib import Path as print"
-- Paths that are not constants.
#guard rejects "p = open('a').read()\nopen(p)"
#guard rejects "import os\nopen(os.environ['F'])"
#guard rejects "open('d/../x')"
#guard accepts "import os\nprint(open(os.path.join('a', 'b')))" ["read w/a/b", "flow w/a/b __stdout__"]
#guard accepts "import os\nprint(os.path.exists('data'))" ["read w/data", "flow w/data __stdout__"]
#guard accepts "import os\nprint(os.path.isdir('d'))" ["read w/d", "flow w/d __stdout__"]
#guard accepts "from pathlib import Path\nprint(Path('data').is_file())" ["read w/data", "flow w/data __stdout__"]
#guard accepts "from pathlib import Path\np = Path('d') / 'f'\nprint(p.exists())" ["read w/d/f", "flow w/d/f __stdout__"]
-- Directory enumeration reads the directory it enumerates, as `ls`
-- does; a glob pattern must stay inside it.
#guard accepts "import os\nprint(os.listdir('docs'))" ["read w/docs", "flow w/docs __stdout__"]
#guard accepts "import os\nprint(os.scandir('src'))" ["read w/src", "flow w/src __stdout__"]
#guard accepts "import os\nprint(os.listdir())" ["read w", "flow w __stdout__"]
#guard accepts "from pathlib import Path\nprint(Path('src').iterdir())" ["read w/src", "flow w/src __stdout__"]
#guard accepts "from pathlib import Path\nprint(Path('src').glob('*.rs'))" ["read w/src", "flow w/src __stdout__"]
#guard accepts "from pathlib import Path\nprint(Path('tests').rglob('*.rs'))" ["read w/tests", "flow w/tests __stdout__"]
#guard accepts "from pathlib import Path\np = Path('a') / 'b'\nprint(p.iterdir())" ["read w/a/b", "flow w/a/b __stdout__"]
-- Single-argument container and numeric conversions carry no
-- effect of their own: the operand's read reaches the checker
-- through the one generic `callPure` rule. A second argument or a
-- keyword stays refused, as does rebinding a gated name.
#guard accepts "print(list(open('a.txt').read().splitlines()))"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "print(tuple(open('a.txt').read().splitlines()))"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "print(set(open('a.txt').read().splitlines()))"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "print(frozenset(open('a.txt').read().splitlines()))"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "print(bytes(open('a.txt', 'rb').read()))"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "print(bytearray(open('a.txt', 'rb').read()))"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "print(dict(open('a.txt').read().splitlines()))"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "print(complex(open('a.txt').read()))"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "if list(rows):\n    pass" []
#guard rejects "if list(open('a.txt').read()):\n    pass"
#guard rejects "print(bytes(open('a'), 1, 2))"
#guard rejects "print(dict(**rows))"
#guard rejects "print(dict(open('a'), 1, 2))"
#guard rejects "print(complex(1, 2, 3))"
#guard rejects "print(set(rows, key=other))"
#guard rejects "list = rows"

-- `sorted(..., reverse=<bool literal>)` only reorders the result,
-- so the iterable and the flag decide through the generic
-- `callPure` rule. A non-literal flag, a `key=` together with
-- `reverse`, a `set(...)` iterable or `reverse` on `min`/`max`
-- stays refused.
#guard accepts "print(sorted(open('a.txt').read().splitlines(), reverse=True))"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "print(sorted(open('a.txt').read().splitlines(), reverse=False))"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
-- A non-literal `reverse` value decides through the same rule, so
-- a read in it reaches the checker; `reverse` on `min`/`max`, a
-- `set(...)` iterable and a `key=` together with `reverse` stay
-- refused.
#guard accepts "print(sorted(rows, reverse=flag))" []
#guard accepts "print(sorted(rows, reverse=open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(sorted(rows, reverse=1))" []
-- `base` on `int` and `encoding`/`errors` on the decoding
-- conversions decide through the generic `callPure` rule
-- alongside the positional argument, so a read in any of them
-- reaches the checker; an `errors` without an `encoding`, a
-- keyword on another conversion, or a keyword without the
-- positional argument stays refused.
#guard accepts "print(int(open('a.txt').read(), base=open('b.txt').read()))"
  ["read w/a.txt", "read w/b.txt", "flow w/a.txt __stdout__", "flow w/b.txt __stdout__"]
#guard accepts "print(str(open('a.txt').read(), encoding=open('b.txt').read()))"
  ["read w/a.txt", "read w/b.txt", "flow w/a.txt __stdout__", "flow w/b.txt __stdout__"]
#guard accepts "print(str(open('a.txt').read(), errors='strict', encoding='utf-8'))"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "print(bytes(open('a.txt').read(), encoding='utf-8', errors='strict'))"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "print(bytearray(encoding='utf-8'))" []
#guard rejects "print(int(base=10))"
#guard rejects "print(str(encoding='utf-8'))"
#guard rejects "print(str(rows, errors='strict'))"
#guard rejects "print(bytes(rows, errors='strict'))"
#guard rejects "print(float(rows, encoding='utf-8'))"
#guard rejects "print(int(rows, base=10, errors='strict'))"
#guard rejects "print(sorted(rows, reverse=True, key=len))"
#guard rejects "print(min(rows, reverse=True))"
#guard rejects "print(sorted(set(rows), reverse=True))"
-- `dict(name=value, ...)` builds a mapping from the values, so
-- each value decides through the generic `callPure` rule. A
-- positional argument, a `**` unpacking, a duplicate name or
-- the reserved `fromkeys` keyword stays refused.
#guard accepts "print(dict(a=open('a.txt').read(), b=1))"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "print(dict(name='x', count=2))" []
#guard rejects "print(dict(a=1, a=2))"
#guard rejects "print(dict(a=1, **rows))"
#guard rejects "print(dict(open('a.txt').read(), a=1))"
#guard rejects "print(dict(fromkeys=[]))"
-- `split` and `splitlines` take value arguments only: the receiver
-- and every argument decide through the generic `callPure` rule, as
-- for the other string methods, so a read in any input reaches the
-- checker. A wrong arity, a keyword or an attribute receiver stays
-- refused.
#guard accepts "print(open('a.txt').read().split())" ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "print(open('a.txt').read().split(sep, 1))" ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "print(open('a.txt').read().splitlines(True))" ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "print(open('a.txt').read().splitlines(open('b.txt').read()))"
  ["read w/a.txt", "read w/b.txt", "flow w/a.txt __stdout__", "flow w/b.txt __stdout__"]
#guard accepts "if 'a b'.split():\n    pass" []
#guard rejects "if open('a.txt').read().split():\n    pass"
#guard rejects "print(open('a.txt').read().split(',', 1, 2))"
#guard rejects "print(open('a.txt').read().splitlines(True, False))"
#guard rejects "print(open('a.txt').read().split(sep=','))"
#guard rejects "print(open('a.txt').read().splitlines(keepends=True))"
#guard rejects "print(os.path.split('x'))"
-- Pure `os.path` value functions touch no file: every argument
-- decides through the generic `callPure` rule, exactly as a
-- value-only builtin does. A wrong arity, a keyword, a non-`os`
-- receiver or a read in a guard stays refused.
#guard accepts "import os\nprint(os.path.basename(open('a.txt').read()))"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "import os\nprint(os.path.dirname(open('a.txt').read()))"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "import os\nprint(os.path.normpath(open('a.txt').read()))"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "import os\nprint(os.path.splitext(open('a.txt').read()))"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "import os\nprint(os.path.basename('a/b.txt'))" []
#guard accepts "import os\nprint(os.path.relpath(open('a').read(), open('b').read()))"
  ["read w/a", "read w/b", "flow w/a __stdout__", "flow w/b __stdout__"]
#guard accepts "import os\nprint(os.path.relpath(open('a.txt').read()))"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "import os\nprint(os.path.commonpath(open('a').read().splitlines()))"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "import os\nif os.path.basename('a/b'):\n    pass" []
#guard rejects "import os\nif os.path.basename(open('a.txt').read()):\n    pass"
#guard rejects "import os\nprint(os.path.basename())"
#guard rejects "import os\nprint(os.path.basename('a', 'b'))"
#guard rejects "import os\nprint(os.path.relpath())"
#guard rejects "import os\nprint(os.path.commonpath())"
#guard rejects "import os\nprint(os.path.basename(path='a'))"
#guard rejects "import os\nprint(os.path.dirname('a', start='b'))"
#guard rejects "import os\nprint(os.path.commonpath('a', start='b'))"
#guard rejects "import os\nprint(other.path.basename('a'))"
#guard rejects "import os\nprint(os.other.basename('a'))"
#guard rejects "import os\nprint(os.path.split('a'))"
-- Value-only class constructors on a bare type name carry no effect
-- of their own: every argument decides through the generic
-- `callPure` rule, exactly as a value-only builtin does. A wrong
-- class, a wrong arity, a keyword or a rebound class stays refused.
#guard accepts "print(bytes.fromhex(open('a.txt').read()))" ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "print(str.maketrans(open('a.txt').read(), 'b', 'c'))"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "print(dict.fromkeys(open('a.txt').read().splitlines(), open('b.txt').read()))"
  ["read w/a.txt", "read w/b.txt", "flow w/a.txt __stdout__", "flow w/b.txt __stdout__"]
#guard accepts "if bytes.fromhex('ff'):\n    pass" []
#guard rejects "if bytes.fromhex(open('a.txt').read()):\n    pass"
#guard rejects "print(bytes.fromhex())"
#guard rejects "print(bytes.fromhex('ff', '00'))"
#guard rejects "print(bytes.fromhex(hex='ff'))"
#guard rejects "print(str.maketrans())"
#guard rejects "print(str.maketrans('a', 'b', 'c', 'd'))"
#guard rejects "print(dict.fromkeys())"
#guard rejects "print(dict.fromkeys(keys, 0, 1))"
#guard rejects "print(list.fromkeys(keys))"
#guard rejects "print(str.fromhex('ff'))"
#guard rejects "print(bytes.maketrans('a', 'b'))"
#guard rejects "bytes = 'ff'\nprint(bytes.fromhex('ff'))"
#guard accepts "print(sorted(open('a.txt').read().splitlines(), key=lambda s: len(s)))"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "print(sorted(open('a.txt').read().splitlines(), key=lambda s: s.upper()))"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "print(open('a.txt').read().lower().expandtabs(4))"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard rejects "print(open('a.txt').read().lower(1))"
#guard rejects "print(open('a.txt').read().expandtabs(1, 2))"
#guard rejects "print(open('a.txt').read().expandtabs(tabsize=4))"
#guard accepts "print(max(open('a.txt').read().splitlines(), key=lambda s: s))"
  ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard rejects "print(sorted(rows, key=lambda r: other))"
#guard rejects "print(sorted(rows, key=lambda int: int))"
#guard rejects "print(sorted(rows, key=lambda r=other: len(r)))"
#guard rejects "print(sorted(rows, key=lambda r: (x := r)))"
#guard accepts "print(sorted(rows, key=lambda r: open('x').read()))" ["read w/x", "flow w/x __stdout__"]
-- A format spec is an evaluated expression, so the value and the spec
-- both decide through the generic `callPure` rule, and a read in a
-- nested interpolation of the spec reaches the checker.
#guard accepts "print(f\"{open('a').read():>10}\")" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(f\"{name:>{open('b').read()}}\")" ["read w/b", "flow w/b __stdout__"]
#guard rejects "if f\"{name:>{open('b').read()}}\":\n    pass"
#guard accepts "from pathlib import Path\nprint(sorted(Path('tests').rglob('*.rs'), key=lambda p: p))" ["read w/tests", "flow w/tests __stdout__"]
#guard rejects "import os\nprint(os.listdir(path))"
#guard rejects "import os\nprint(os.listdir(''))"
#guard rejects "import os\nprint(os.listdir('d/../x'))"
#guard rejects "from pathlib import Path\nprint(Path('src').glob('..'))"
#guard rejects "from pathlib import Path\nprint(Path('src').glob('../x'))"
#guard rejects "from pathlib import Path\nprint(Path('src').glob('/abs'))"
#guard rejects "from pathlib import Path\nprint(Path('src').glob(''))"
#guard rejects "from pathlib import Path\nprint(Path('src').resolve())"
#guard rejects "from pathlib import Path\nprint(Path('src').stat())"
#guard rejects "import os\nprint(os.stat('data'))"
#guard rejects "import os\nprint(os.path.exists(path))"
#guard rejects "import os\nprint(os.path.exists('d/../x'))"
#guard rejects "from pathlib import Path\nprint(Path(path).is_file())"
-- A bound file handle lowers through the same gate as a `with` handle:
-- opening emits the read, and `f.read()` re-reads through the binding.
#guard accepts "f = open('a.txt')\nprint(f.read())"
  ["read w/a.txt", "read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "f = open('a.txt')\nd = f.readline()\nprint(d)"
  ["read w/a.txt", "read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "g = open('out.txt', 'w')\ng.write('done')" ["write w/out.txt", "write w/out.txt"]
-- Binary and append spellings normalise to the same write class as `w`,
-- and `x` creates like `w`; `rt` reads like `r`. A `+` mode normalises
-- to the one read-write class `rw`, in either spelling order and with
-- either text or binary suffix: the opening emits both events, and a
-- `rw` handle both reads and writes.
#guard accepts "g = open('out.txt', 'wb')\ng.write('done')" ["write w/out.txt", "write w/out.txt"]
#guard accepts "g = open('out.txt', 'ab')\ng.write('done')" ["write w/out.txt", "write w/out.txt"]
#guard accepts "g = open('out.txt', 'xb')\ng.write('done')" ["write w/out.txt", "write w/out.txt"]
#guard accepts "print(open('a.txt', 'rt').read())" ["read w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "print(open('a.txt', 'r+').read())"
  ["read w/a.txt", "write w/a.txt", "flow w/a.txt __stdout__"]
#guard accepts "g = open('out.txt', 'r+')\ng.write('done')"
  ["read w/out.txt", "write w/out.txt", "write w/out.txt"]
#guard accepts "g = open('out.txt', 'w+')\ng.write('done')"
  ["read w/out.txt", "write w/out.txt", "write w/out.txt"]
#guard accepts "with open('data', 'a+b') as f:\n    f.write('x')\n    d = f.readline()\n    print(d)"
  ["read w/data", "write w/data", "write w/data", "read w/data", "flow w/data __stdout__"]
#guard rejects "g = open('out.txt', 'rw')\ng.write('done')"
#guard rejects "g = open('out.txt', 'r++')\ng.write('done')"
-- A read handle never becomes a write, and a rebound handle loses its path.
#guard rejects "f = open('a.txt')\nf.write('x')"
#guard rejects "f = open('a.txt')\nf = 1\nprint(f.read())"
#guard rejects "import os\nos.path.join('a', '/etc/passwd')\nopen(os.path.join('a', '/etc/passwd'))"
#guard rejects "import os\nprint(open(os.path.join('a', 'b')))\nprint(open(os.path.join('a', '/etc/passwd')))"
-- A `try` decides the body, every handler body, the `else` and the
-- `finally` against the entry scope, in that order, as one loop.
#guard accepts "try:\n    print(open('a').read())\nexcept ValueError:\n    print(open('b').read())\nelse:\n    print(open('c').read())\nfinally:\n    print(open('d').read())"
  ["read w/a", "flow w/a __stdout__", "read w/b", "flow w/b __stdout__",
   "read w/c", "flow w/c __stdout__", "read w/d", "flow w/d __stdout__"]
#guard accepts "try:\n    pass\nfinally:\n    print(open('a').read())"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "try:\n    print(open('a').read())\nexcept (ValueError, TypeError):\n    print(open('b').read())\nexcept:\n    print(open('c').read())"
  ["read w/a", "flow w/a __stdout__", "read w/b", "flow w/b __stdout__",
   "read w/c", "flow w/c __stdout__"]
-- An assignment in a part lowers, but the checker drops bindings
-- across parts, so the run is rejected: the assignment must not leak.
#guard (runSource ["w"] "try:\n    p = 'x'\nexcept ValueError:\n    pass") == none
#guard rejects "try:\n    pass\nexcept Exception as e:\n    pass"
#guard rejects "try:\n    pass\nexcept open('a'):\n    pass"
#guard rejects "try:\n    pass\nexcept* ValueError:\n    pass"
#guard rejects "try:\n    break\nexcept ValueError:\n    pass"
-- `if` decides both branches, loops decide one iteration.
#guard accepts "if True:\n    print(open('a').read())\nelse:\n    print(open('b').read())"
  ["read w/a", "flow w/a __stdout__", "read w/b", "flow w/b __stdout__"]
#guard accepts "for x in 'ab':\n    print(open('a').read())"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "while True:\n    print(open('a').read())"
  ["read w/a", "flow w/a __stdout__"]
-- `pass`, `break` and `continue` lower to nothing: the loop decides one
-- iteration over-approximately, so steering it changes no effect. A
-- `break` outside a loop is a syntax error in CPython and stays rejected.
#guard accepts "while True:\n    print(open('a').read())\n    break"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "for x in 'ab':\n    continue\n    print(open('a').read())"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "pass\nprint(open('a').read())" ["read w/a", "flow w/a __stdout__"]
#guard rejects "break"
#guard rejects "if True:\n    continue"
#guard accepts "for x in 'ab':\n    if True:\n        break" []
-- A loop `else` runs after the loop, so a `break`/`continue` directly
-- in it is stray, as in the Rust frontend; a nested loop inside an
-- `else` still steers itself, and an effectful `else` is decided.
#guard rejects "while True:\n    pass\nelse:\n    break"
#guard rejects "while True:\n    pass\nelse:\n    continue"
#guard rejects "for x in 'ab':\n    pass\nelse:\n    break"
#guard rejects "for x in 'ab':\n    pass\nelse:\n    continue"
#guard accepts "while True:\n    pass\nelse:\n    print(open('a').read())"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "for x in 'ab':\n    pass\nelse:\n    while True:\n        break\n    print(open('a').read())"
  ["read w/a", "flow w/a __stdout__"]
#guard rejects "for x in 'ab':\n    open(x)"
#guard rejects "if open('a').read():\n    pass"
#guard rejects "for x in open('a').read():\n    pass"
-- A tuple or list target unpacks into plain names decided against
-- the outer scope, exactly as a single name is.
#guard accepts "for k, v in pairs:\n    print(open('a').read())"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "for [k, v] in pairs:\n    print(open('a').read())"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "for (k, (v, w)) in pairs:\n    print(open('a').read())"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "for k, v in pairs:\n    pass\nelse:\n    print(open('a').read())"
  ["read w/a", "flow w/a __stdout__"]
#guard rejects "for k, *rest in pairs:\n    pass"
#guard rejects "for k, k in pairs:\n    pass"
#guard rejects "for k, obj.attr in pairs:\n    pass"
#guard rejects "for k, v in open('a').read():\n    pass"
#guard rejects "for k, v in (pair := pairs):\n    pass"
#guard rejects "for k, v in pairs:\n    open(k)"
#guard rejects "if len(open('a').read()):\n    pass"
#guard rejects "if 'a'.strip(open('b').read()):\n    pass"
-- Value-argument string methods decide every input through the one
-- generic `callPure` rule, as zero-argument `strip` already did.
#guard accepts "print(open('a').read().replace('x', 'y'))"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(open('a').read().startswith('x'))"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(open('a').read().ljust(4, '-'))"
  ["read w/a", "flow w/a __stdout__"]
-- `count` decides the receiver and every bound through the one generic
-- `callPure` rule, like `find`: a read in either reaches the checker, and
-- a read in a guard stays refused. A count outside the arity, a keyword,
-- or an attribute receiver stays refused.
#guard accepts "print(open('a').read().count('x'))"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(open('a').read().count('x', 1, 5))"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(open('a').read().count(open('b').read()))"
  ["read w/a", "read w/b", "flow w/a __stdout__", "flow w/b __stdout__"]
#guard accepts "print(body.count(''))" []
#guard accepts "if body.count('x'):\n    print(1)" []
#guard rejects "print(body.count())"
#guard rejects "print(body.count('x', 1, 2, 3))"
#guard rejects "print(body.count(sub='x'))"
#guard rejects "if body.count(open('b').read()):\n    print(1)"
#guard rejects "import os\nprint(os.path.count('x'))"
-- Set algebra and `copy` decide the receiver and every operand
-- through the one generic `callPure` rule, as `count` already did.
-- A class constructor on a type name, a missing operand, a keyword
-- or an attribute receiver stays refused.
#guard accepts "print(set(open('a').read().splitlines()).union({1}))"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(set().intersection(open('a').read().splitlines()))"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(set(open('a').read().splitlines()).issubset(open('b').read().splitlines()))"
  ["read w/a", "read w/b", "flow w/a __stdout__", "flow w/b __stdout__"]
#guard accepts "print(open('a', 'rb').read().hex())"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(open('a').read().copy())"
  ["read w/a", "flow w/a __stdout__"]
#guard rejects "print(set().union())"
#guard rejects "print(set().union({1}, other={2}))"
#guard rejects "import os\nprint(os.path.union('a'))"
#guard rejects "if set().union(open('a').read().splitlines()):\n    pass"
#guard accepts "print(open('a').read().isdigit())"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "if 'a'.isdigit():\n    pass" []
#guard rejects "if open('a').read().isdigit():\n    pass"
#guard rejects "print(open('a').read().replace('x'))"
#guard rejects "print(open('a').read().startswith('x', 0))"
#guard rejects "print(open('a').read().replace(a='x', b='y'))"
#guard rejects "if (open if 1 else open)('a'):\n    pass"
-- A condition or a loop must not change a name that is already bound.
#guard rejects "p = 'a'\nif (p := 'b'):\n    print(open(p).read())"
-- An assignment expression decides its value through the generic
-- rule, but never binds its target, and stays refused where a
-- rebinding would be dropped.
#guard accepts "print((x := open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print((x := 'b'))" []
#guard rejects "x = (y := 'b')\nprint(y)"
#guard rejects "if (x := 'b'):\n    print(open('a').read())"
#guard rejects "while (x := 1):\n    print('x')"
#guard rejects "for i in (x := 'ab'):\n    print(i)"
#guard rejects "p = 'a'\nfor p in 'b':\n    print(open(p).read())"
#guard rejects "p = 'a'\nfor p in 'b':\n    print('x')\nprint(open(p).read())"
#guard rejects "p = 'a'\nfor i in 'xy':\n    print(open(p).read())\n    for p in 'b':\n        print('x')"
#guard rejects "p = 'a'\nfor i, p in 'b':\n    print(open(p).read())"
-- A branch that assigns lowers, but the checker drops bindings across
-- branches, so the run is rejected: the assignment must not leak.
#guard (runSource ["w"] "p = 'a'\nif 1:\n    p = '/etc/shadow'\nopen(p)") == none
#guard (runSource ["w"] "for x in 'ab':\n    p = 'secret'") == none
-- `match` decides every case body like an `if`: the subject and
-- every pattern value must be effect-free, and a guard or a
-- capture is refused. A `break` inside a case steers the enclosing
-- loop, and an effectful pattern is refused.
#guard accepts "match kind:\n    case \"a\":\n        print(open(\"a\").read())\n    case \"b\":\n        print(open(\"b\").read())\n    case _:\n        print(open(\"c\").read())"
  ["read w/a", "flow w/a __stdout__", "read w/b", "flow w/b __stdout__", "read w/c", "flow w/c __stdout__"]
#guard accepts "match value:\n    case [1, _]:\n        print(open('a').read())\n    case Point(x=1, y=2):\n        print(open('b').read())"
  ["read w/a", "flow w/a __stdout__", "read w/b", "flow w/b __stdout__"]
#guard accepts "match 1:\n    case 1:\n        print(open('a').read())" ["read w/a", "flow w/a __stdout__"]
#guard accepts "while True:\n    match kind:\n        case 'a':\n            break" []
#guard rejects "match open('a').read():\n    case 'x':\n        print('y')"
#guard rejects "match kind:\n    case open('a').read():\n        print('y')"
#guard rejects "match kind:\n    case 'a' if True:\n        print('y')"
#guard rejects "match kind:\n    case name:\n        print('y')"
#guard rejects "match kind:\n    case [x, _]:\n        print('y')"
#guard rejects "match kind:\n    case {'k': v}:\n        print('y')"
#guard rejects "match kind:\n    case Point(x=1, y=name):\n        print('y')"
#guard rejects "match kind:\n    case 'a':\n        break"
#guard (runSource ["w"] "match kind:\n    case 'a':\n        p = 'secret'") == none
-- Annotated, augmented and deleted name assignments, and `assert`,
-- follow the Rust frontend: an annotation must be a type expression,
-- an augmented assignment reads the old value through the generic
-- `callPure` rule and invalidates the binding, `del` drops the binding,
-- and an `assert` decides its test and prints its message.
#guard accepts "x: int = 1\nprint(open('a').read())" ["read w/a", "flow w/a __stdout__"]
#guard accepts "x: int\nprint(open('a').read())" ["read w/a", "flow w/a __stdout__"]
#guard rejects "x: open('a') = 1"
#guard accepts "p = 'a'\np += 'b'\nprint(open('c').read())" ["read w/c", "flow w/c __stdout__"]
#guard rejects "p = 'a'\np += 'b'\nprint(open(p).read())"
#guard accepts "p += open('a').read()" ["read w/a"]
#guard accepts "p = 'a'\ndel p\nprint(open('c').read())" ["read w/c", "flow w/c __stdout__"]
#guard rejects "p = 'a'\ndel p\nprint(open(p).read())"
#guard accepts "del p\np = open('a')\nprint(p.read())"
  ["read w/a", "read w/a", "flow w/a __stdout__"]
-- `del name[key]` on a plain data container lowers as an assignment
-- of the generic `callPure` rule over the old value and the key, so
-- the key's label reaches every later use of the container, and
-- every other name of the object. A file handle, a `Path`, a
-- module, a nested receiver or a slice key stays refused, and a
-- `del` inside a branch or a loop stays refused as an assignment
-- would be.
#guard accepts "d = {}\ndel d[open('a').read()]\nprint(d)"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "x = open('a').read()\nl = [0, 1, 2]\nm = l\ndel l[int(x)]\nprint(m)"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "x = open('a').read()\nl = [0, 1, 2]\ndel l[int(x)]\nprint(l)"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "d = {}\ndel d['k']\nprint(d)" []
#guard rejects "f = open('a')\ndel f['k']"
#guard rejects "from pathlib import Path\np = Path('d')\ndel p['k']"
#guard rejects "import os\ndel os['k']"
#guard rejects "d = {}\ndel d['a']['b']"
#guard rejects "d = {}\ndel d[1:2]"
#guard rejects "if True:\n    d = {}\n    del d['k']"
#guard rejects "d = {}\nfor i in [1]:\n    del d['k']"
#guard rejects "d = {}\nif True:\n    del d['k']"
#guard rejects "d = {}\nif True:\n    del d"
#guard accepts "assert open('a').read()\nprint(open('b').read())"
  ["read w/a", "read w/b", "flow w/b __stdout__"]
#guard accepts "assert True, open('a').read()" ["read w/a", "flow w/a __stdout__"]
#guard accepts "assert open('a')" ["read w/a"]
-- An assignment expression decides its value through the generic
-- `callPure` rule and binds nothing: a read nested in the value
-- reaches the checker, and any other use of the name is rejected.
-- `pureTest` rejects it in conditions and iterables.
#guard accepts "(x := open('a').read())\nprint(open('b').read())"
  ["read w/a", "read w/b", "flow w/b __stdout__"]
#guard ["p = open('a')\n(p := 'b')\nprint(p.read())", "p = 'a'\n(p := 'b')\nprint(open(p).read())",
  "(x := open('a').read())\nprint(x)", "(x := open('a').read())\nprint(f'{x}')",
  "for i in [1]:\n    print(x)\n    (x := open('a').read())", "(x := 1)\n(x := 2)"].all rejects
#guard rejects "if (x := True):\n    print(open('a').read())"
#guard rejects "while (x := True):\n    print(open('a').read())"
#guard rejects "for i in (x := 'ab'):\n    print(open('a').read())"
#guard rejects "if len((x := 'ab')):\n    print(open('a').read())"
#guard accepts "x: int = 1\ny: int = x" []
-- A `raise` decides its exception and cause, in that order, through
-- the generic `callPure` rule: a bare-name call is a constructor, so
-- only its arguments are decided. A bare `raise` decides nothing.
#guard accepts "raise ValueError(open('a').read())" ["read w/a"]
#guard accepts "raise ValueError('bad') from open('a').read()" ["read w/a"]
#guard accepts "raise open('a').read()" ["read w/a"]
#guard accepts "raise open('a')" ["read w/a"]
#guard accepts "raise ValueError()" []
#guard accepts "raise" []
#guard accepts "raise ValueError(open('a').read())\nprint(open('b').read())"
  ["read w/a", "read w/b", "flow w/b __stdout__"]
#guard rejects "raise errors.ValueError(open('a').read())"
#guard rejects "raise ValueError(msg=open('a').read())"
#guard rejects "raise from open('a').read()"
#guard accepts "raise ValueError(open('a').read(), open('b').read())"
  ["read w/a", "read w/b"]
#guard rejects "def f():\n    pass"
-- A module-level `global` declaration binds nothing and carries no
-- effect, so the surrounding read is decided exactly as without it;
-- a `nonlocal` has no enclosing function scope and stays rejected.
#guard accepts "global x, y\nprint(open('a').read())"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "x = open('a')\nglobal x\nprint(x.read())"
  ["read w/a", "read w/a", "flow w/a __stdout__"]
#guard rejects "nonlocal x"
#guard rejects "nonlocal x\nprint(open('a').read())"
-- A `with` block is not required to be last; its handle closes after it.
-- A binary operation other than `+` or `/` decides both operands
-- through the generic `callPure` rule, so a read in either reaches
-- the checker; a read in a guard still stays rejected.
#guard accepts "print(open('a').read() * 2)" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(2 ** open('a').read())" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(open('a').read() - open('b').read())"
  ["read w/a", "read w/b", "flow w/a __stdout__", "flow w/b __stdout__"]
#guard rejects "if open('a').read() * 2:\n    print(1)"
-- A choice, conditional or unary expression decides every operand
-- through the generic `callPure` rule, so a read in any operand
-- reaches the checker; a read in a guard still stays rejected.
#guard accepts "print(open('a').read() or open('b').read())"
  ["read w/a", "read w/b", "flow w/a __stdout__", "flow w/b __stdout__"]
#guard accepts "print(open('a').read() if True else open('b').read())"
  ["read w/a", "read w/b", "flow w/a __stdout__", "flow w/b __stdout__"]
#guard accepts "print(not open('a').read())" ["read w/a", "flow w/a __stdout__"]
#guard rejects "if open('a').read() or True:\n    print(1)"
#guard rejects "for x in open('a').read() if True else []:\n    print(x)"
-- String assembly decides the receiver and every argument through
-- the generic `callPure` rule, as for an f-string: a read in the
-- separator, the template or an argument reaches the checker, and
-- a read in a guard still stays rejected. `join` and `format_map`
-- take exactly one argument; a keyword or a wrong arity is refused.
#guard accepts "print(','.join(open('a').read().splitlines()))"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "print('{0}'.format(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print('{k}'.format_map(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(format(open('a').read(), '>8'))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "x = ','\nif x.join(['a']):\n    pass" []
#guard rejects "if open('a').read().format('x'):\n    pass"
#guard rejects "print(','.join())"
#guard rejects "print('{k}'.format_map())"
#guard rejects "print('x'.format())"
#guard rejects "print(format(open('a').read()))"
#guard rejects "print(format(open('a').read(), '>8', 'x'))"
#guard rejects "print('x'.format(open('a').read(), y=1))"
#guard rejects "format = 1"
-- `range` bounds are values only: each decides through the one
-- generic `callPure` rule, and the `pureTest` gate at the `for`
-- site rejects a read in a bound. A keyword, zero or excess
-- bounds, a read in a guard or iterable, and a rebinding stay
-- refused.
#guard accepts "print(range(3))" []
#guard accepts "print(range(0, 10, 2))" []
#guard accepts "print(range(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(range(0, open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "for i in range(3):\n    print(open('a').read())" ["read w/a", "flow w/a __stdout__"]
#guard accepts "for i in range(0, 10, 2):\n    print(open('a').read())" ["read w/a", "flow w/a __stdout__"]
#guard rejects "print(range())"
#guard rejects "print(range(1, 2, 3, 4))"
#guard rejects "print(range(start=1))"
#guard rejects "print(range(3, step=1))"
#guard rejects "if range(open('a').read()):\n    print(1)"
#guard rejects "for i in range(open('a').read()):\n    print(i)"
#guard rejects "range = 1"
#guard accepts "with open('a') as f:\n    d = f.read()\nprint(d)"
  ["read w/a", "read w/a", "flow w/a __stdout__"]
#guard rejects "with open('a') as f:\n    d = f.read()\nprint(f)"
-- A `map` or `filter` with a fixed callback decides only its data
-- source through the generic `callPure` rule, as in the Rust
-- frontend: the source is a plain name, a direct text `open`, or a
-- nested `map`, `filter` or `list` call. An arbitrary callback, a
-- write-mode or binary `open`, a keyword, or any other source is
-- refused, and rebinding either name is refused.
#guard accepts "print(sum(map(len, filter(json.loads, open('a')))))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(list(filter(len, open('a', 'r'))))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "x = filter(int, rows)\nprint(x)" []
#guard rejects "print(filter(convert, rows))"
#guard rejects "print(filter(json.load, open('a')))"
#guard rejects "print(filter(len, open('a', 'w')))"
#guard rejects "print(filter(int, open('a', 'rb')))"
#guard rejects "print(filter(int, open('a').read()))"
#guard rejects "print(filter(int, rows, strict=True))"
#guard rejects "map = 1"
#guard rejects "filter = 1"
#guard rejects "print(map(int, open('a', 'w')))"
-- Single-argument value-only builtins decide only their operand
-- through the generic `callPure` rule, as `len` and `str` do; a
-- second argument (a base, digit count or default) or a keyword
-- stays rejected, and rebinding a name in the gate is refused.
#guard accepts "print(abs(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(float(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(bool(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(int(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(repr(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(round(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(chr(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(ord(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(hex(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(oct(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(bin(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
-- A subscript only selects a value: the container and the key
-- decide through the generic `callPure` rule, so a read in either
-- reaches the checker. A slice decides the container and each
-- present bound through the same rule; an absent bound contributes
-- nothing, and a slice on `os.environ` stays refused. `os.environ`
-- with a constant key reads one environment entry, exactly as
-- `os.getenv` does; a key the frontend cannot determine stays
-- refused.
#guard accepts "import os\nprint(os.environ['TOKEN'])" ["flow __env__/TOKEN __stdout__"]
#guard accepts "import os\nprint(os.environ['TO' + 'KEN'])" ["flow __env__/TOKEN __stdout__"]
#guard rejects "import os\nprint(os.environ[k])"
#guard rejects "import os\nprint(os.environ[open('a').read()])"
#guard rejects "import os\nprint(os.environ[1])"
#guard accepts "print(rows[open('a').read()])" ["read w/a", "flow w/a __stdout__"]
-- Mapping projections decide the receiver and every argument through
-- the one generic `callPure` rule.
#guard accepts "print(rows.values())" []
#guard accepts "print(rows.items())" []
#guard accepts "print(rows.get('name'))" []
#guard accepts "print(rows.get('name', open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(rows.get(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "if rows.values():\n    print(1)" []
#guard accepts "if rows.get('name'):\n    print(1)" []
#guard rejects "print(rows.keys('name'))"
#guard rejects "print(rows.values('name'))"
#guard rejects "print(rows.items('name'))"
#guard rejects "print(rows.get())"
#guard rejects "print(rows.get('a', 'b', 'c'))"
#guard rejects "print(rows.get('a', default=1))"
#guard rejects "print(rows.setdefault('a', 1))"
#guard rejects "print(rows.pop('a'))"
#guard rejects "print(rows.update('a'))"
#guard accepts "print(open('a').read().values())" ["read w/a", "flow w/a __stdout__"]
#guard rejects "print(open('a', 'w').read().values())"
#guard rejects "if rows.get(open('a').read()):\n    pass"
#guard rejects "for x in rows.get(open('a').read()):\n    print(x)"
#guard accepts "print(open('a').read()['k'])" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(rows['targets'])" []
#guard accepts "if rows['targets']:\n    print(open('a').read())" ["read w/a", "flow w/a __stdout__"]
#guard rejects "if rows[open('a').read()]:\n    pass"
#guard accepts "print(rows[1:3])" []
#guard accepts "print(rows[:])" []
#guard accepts "print(open('a').read()[1:open('b').read():open('c').read()])"
  ["read w/a", "read w/b", "read w/c", "flow w/a __stdout__", "flow w/b __stdout__", "flow w/c __stdout__"]
#guard accepts "print(open('a').read().splitlines()[:5])"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(open('a').read().splitlines()[:open('b').read()])"
  ["read w/a", "read w/b", "flow w/a __stdout__", "flow w/b __stdout__"]
#guard rejects "if rows[1:open('a').read()]:\n    pass"
#guard rejects "import os\nprint(os.environ[:2])"
#guard accepts "print(type(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(hash(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(callable(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(id(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard rejects "print(hash(open('a').read(), 2))"
#guard rejects "print(callable(open('a').read(), 1))"
#guard rejects "print(id(open('a').read(), value=1))"
#guard rejects "hash = 1"
#guard rejects "callable = 1"
#guard rejects "id = 1"
#guard accepts "print(int(open('a').read(), base=2))" ["read w/a", "flow w/a __stdout__"]
#guard rejects "print(bool(open('a').read(), True, 1))"
#guard rejects "print(type(open('a').read(), int))"
-- Multi-argument, value-only builtins decide every argument
-- through the one generic `callPure` rule, exactly as the
-- single-argument forms do: a read in any argument reaches the
-- checker. A count outside the arity, a keyword, a read in a
-- guard or iterable, and a rebinding stay refused.
#guard accepts "print(pow(open('a').read(), 2))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(pow(open('a').read(), 2, open('b').read()))" ["read w/a", "read w/b", "flow w/a __stdout__", "flow w/b __stdout__"]
#guard accepts "print(divmod(open('a').read(), open('b').read()))" ["read w/a", "read w/b", "flow w/a __stdout__", "flow w/b __stdout__"]
#guard accepts "print(round(open('a').read(), 2))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(int(open('a').read(), 2))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(float(open('a').read(), 2))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(str(open('a').read(), 'utf-8'))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(min(open('a').read(), open('b').read()))" ["read w/a", "read w/b", "flow w/a __stdout__", "flow w/b __stdout__"]
#guard accepts "print(max(open('a').read(), open('b').read(), open('c').read()))" ["read w/a", "read w/b", "read w/c", "flow w/a __stdout__", "flow w/b __stdout__", "flow w/c __stdout__"]
#guard accepts "print(zip(open('a').read(), open('b').read()))" ["read w/a", "read w/b", "flow w/a __stdout__", "flow w/b __stdout__"]
#guard accepts "print(enumerate(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(enumerate(open('a').read(), open('b').read()))" ["read w/a", "read w/b", "flow w/a __stdout__", "flow w/b __stdout__"]
#guard accepts "print(reversed(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(tuple(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(tuple())" []
#guard accepts "print(int())" []
#guard accepts "print(float())" []
#guard accepts "print(str())" []
#guard accepts "print(zip())" []
#guard accepts "print(list())" []
#guard accepts "print(set())" []
#guard accepts "print(frozenset())" []
#guard accepts "if int():\n    print(1)" []
#guard accepts "if zip():\n    print(1)" []
#guard accepts "if set():\n    print(1)" []
#guard rejects "print(sum())"
#guard rejects "print(next())"
#guard rejects "print(round())"
#guard rejects "print(int(1, 2, 3))"
#guard rejects "print(float(1, 2, 3))"
#guard rejects "print(str(1, 2, 3))"
#guard rejects "print(zip(1, x=2))"
#guard rejects "print(list(1, 2))"
#guard rejects "print(set(1, 2))"
#guard rejects "print(frozenset(1, 2))"
#guard rejects "int = 1"
#guard rejects "float = 1"
#guard rejects "str = 1"
#guard rejects "zip = 1"
#guard rejects "list = 1"
#guard rejects "set = 1"
#guard rejects "frozenset = 1"
#guard rejects "print(pow(open('a').read()))"
#guard rejects "print(pow(open('a').read(), 2, 3, 4))"
#guard rejects "print(divmod(open('a').read()))"
#guard rejects "print(divmod(open('a').read(), 2, 7))"
#guard rejects "print(round(open('a').read(), 2, 3))"
#guard accepts "print(pow(open('a').read(), 2, mod=3))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(pow(open('a').read(), 2, mod=open('b').read()))" ["read w/a", "read w/b", "flow w/a __stdout__", "flow w/b __stdout__"]
#guard rejects "print(pow(open('a').read(), mod=3))"
#guard rejects "print(pow(open('a').read(), 2, 3, mod=4))"
#guard accepts "print(min(open('a').read(), default=0))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(max(open('a').read(), default=open('b').read()))" ["read w/a", "read w/b", "flow w/a __stdout__", "flow w/b __stdout__"]
#guard rejects "print(min(open('a').read(), open('b').read(), default=0))"
#guard rejects "print(min(default=0))"
#guard rejects "print(min(rows, default=0, key=len))"
#guard rejects "print(next(iter(rows), default=0))"
#guard accepts "print(3.5)" []
#guard accepts "print(-2.5)" []
#guard accepts "print(1.5j)" []
#guard accepts "x = 2.5\nprint(x)" []
#guard accepts "print(round(2.675, 2))" []
#guard accepts "print(round(open('a').read(), ndigits=2))" ["read w/a", "flow w/a __stdout__"]
-- Keyword-only value arguments decide through the one generic
-- `callPure` rule alongside the positional arguments, so a read
-- in either reaches the checker. Only the listed keyword of each
-- builtin is accepted.
#guard accepts "print(sorted(rows, reverse=open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(sum(rows, start=open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(enumerate(rows, start=open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(zip(rows, strict=open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(zip(strict=True))" []
#guard accepts "print(round(open('a').read(), ndigits=2))" ["read w/a", "flow w/a __stdout__"]
#guard rejects "print(sum(start=0))"
#guard rejects "print(round(ndigits=2))"
#guard rejects "print(sorted(rows, start=0))"
#guard rejects "print(round(rows, base=10))"
#guard rejects "print(sorted(rows, key=len, reverse=True))"
#guard rejects "if sorted(open('a').read(), reverse=True):\n    print(1)"
#guard accepts "if zip(rows, strict=True):\n    print(1)" []
#guard accepts "for i in zip(rows, strict=True):\n    print(i)" []
#guard rejects "print(enumerate())"
#guard rejects "print(enumerate(open('a').read(), 1, 2))"
#guard rejects "print(reversed(open('a').read(), 1))"
#guard rejects "print(tuple(open('a').read(), 1))"
#guard rejects "print(min(open('a').read(), key=other))"
#guard rejects "if pow(open('a').read(), 2):\n    print(1)"
#guard rejects "if zip(open('a').read(), open('b').read()):\n    print(1)"
#guard rejects "for x in enumerate(open('a').read()):\n    print(x)"
#guard rejects "for x in reversed(open('a').read()):\n    print(x)"
#guard rejects "pow = 1"
#guard rejects "divmod = 1"
#guard rejects "zip = 1"
#guard rejects "enumerate = 1"
#guard rejects "reversed = 1"
#guard rejects "tuple = 1"
-- `isinstance`, `sum` with a start, `next` with a default and the
-- single-argument `any`/`all`/`iter` over plain inputs decide every
-- argument through the one generic `callPure` rule, exactly as the
-- multi-argument forms do: a read in any argument reaches the
-- checker. A non-type class argument, a count outside the arity, a
-- keyword, a read in a guard or iterable, and a rebinding stay
-- refused.
#guard accepts "print(isinstance(open('a').read(), str))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(isinstance(open('a').read(), (int, str)))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(isinstance(open('a').read(), int | str))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(issubclass(open('a').read(), str))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(issubclass(open('a').read(), (int, str)))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(hasattr(open('a').read(), 'read'))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(hasattr(open('a').read(), open('b').read()))" ["read w/a", "read w/b", "flow w/a __stdout__", "flow w/b __stdout__"]
#guard accepts "print(getattr(open('a').read(), 'read'))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(getattr(open('a').read(), 'read', open('c').read()))" ["read w/a", "read w/c", "flow w/a __stdout__", "flow w/c __stdout__"]
-- `f.__globals__` has the value of each global variable.
#guard rejects "def f(): return 1\nprint(getattr(f, '__globals__'))"
#guard rejects "def f(): return 1\nn = '__globals__'\nprint(getattr(f, n))"
#guard rejects "print(getattr(open('a').read(), open('b').read()))"
#guard accepts "if getattr(x, 'read'):\n    print(1)" []
#guard accepts "if issubclass(int, str):\n    print(1)" []
#guard accepts "if hasattr(x, 'read'):\n    print(1)" []
#guard accepts "print(sum(open('a').read(), open('b').read()))" ["read w/a", "read w/b", "flow w/a __stdout__", "flow w/b __stdout__"]
#guard accepts "print(next(open('a').read(), open('b').read()))" ["read w/a", "read w/b", "flow w/a __stdout__", "flow w/b __stdout__"]
#guard accepts "print(next(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(any(open('a').read().splitlines()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(all(open('a').read().splitlines()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(iter(open('a').read().splitlines()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "if isinstance(1, str):\n    print(1)" []
#guard accepts "if next(x, 0):\n    print(1)" []
#guard rejects "print(isinstance(open('a').read(), open('b').read()))"
#guard rejects "print(isinstance(open('a').read(), str, len()))"
#guard rejects "print(isinstance(open('a').read()))"
#guard rejects "print(issubclass(open('a').read(), open('b').read()))"
#guard rejects "print(issubclass(open('a').read(), str, len()))"
#guard rejects "print(issubclass(open('a').read()))"
#guard rejects "print(hasattr(open('a').read()))"
#guard rejects "print(hasattr(open('a').read(), 'x', 'y'))"
#guard rejects "print(hasattr(open('a').read(), name='x'))"
#guard rejects "hasattr = 1"
#guard rejects "print(getattr(open('a').read()))"
#guard rejects "print(getattr(open('a').read(), 'x', 'y', 'z'))"
#guard rejects "print(getattr(open('a').read(), name='x'))"
#guard rejects "print(getattr(open('a').read(), 'x', default='y'))"
#guard rejects "getattr = 1"
#guard rejects "print(setattr(open('a').read(), 'x', 'y'))"
#guard rejects "issubclass = 1"
#guard rejects "if issubclass(open('a').read(), str):\n    print(1)"
#guard rejects "if hasattr(open('a').read(), 'read'):\n    print(1)"
#guard rejects "print(sum(open('a').read(), 0, 1))"
#guard rejects "print(next(open('a').read(), 0, 1))"
#guard rejects "print(any(open('a').read(), open('b').read()))"
#guard rejects "print(all())"
#guard rejects "print(iter())"
#guard rejects "print(any(open('a').read(), start=0))"
#guard rejects "if isinstance(open('a').read(), str):\n    print(1)"
#guard rejects "if sum(open('a').read(), 0):\n    print(1)"
#guard rejects "for x in iter(open('a').read()):\n    print(x)"
#guard rejects "for x in next(open('a').read()):\n    print(x)"
-- `slice`, `memoryview`, `dir` and `vars` decide every argument
-- through the one generic `callPure` rule, exactly as the
-- multi-argument forms do: a read in any argument reaches the
-- checker. A count outside the arity, a keyword, a read in a
-- guard or iterable, and a rebinding stay refused.
#guard accepts "print(slice(open('a').read(), 2))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(slice(1, open('a').read(), open('b').read()))" ["read w/a", "read w/b", "flow w/a __stdout__", "flow w/b __stdout__"]
#guard accepts "print(slice(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(memoryview(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(dir())" []
#guard accepts "print(dir(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
-- This prints the value of each variable, but names none.
#guard rejects "x = open('a').read()\nprint(vars())"
#guard rejects "print(vars()['x'])"
#guard accepts "print(vars(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "if slice(1, 2):\n    print(1)" []
#guard accepts "if dir():\n    print(1)" []
#guard rejects "print(slice())"
#guard rejects "print(slice(open('a').read(), 2, 3, 4))"
#guard rejects "print(slice(open('a').read(), stop=2))"
#guard rejects "print(memoryview())"
#guard rejects "print(memoryview(open('a').read(), 1))"
#guard rejects "print(memoryview(open('a').read(), format='x'))"
#guard rejects "print(dir(open('a').read(), 1))"
#guard rejects "print(dir(obj=open('a').read()))"
#guard rejects "print(vars(open('a').read(), 1))"
#guard rejects "print(vars(obj=open('a').read()))"
#guard rejects "if slice(open('a').read(), 2):\n    print(1)"
#guard rejects "if dir(open('a').read()):\n    print(1)"
#guard rejects "for x in dir(open('a').read()):\n    print(x)"
#guard rejects "for x in vars(open('a').read()):\n    print(x)"
-- `bool()` and the zero- and two-argument forms of `complex`,
-- `bytes`, `bytearray` and `dict` decide every argument through
-- the one generic `callPure` rule, exactly as the single-argument
-- forms do: a read in any argument reaches the checker. A count
-- outside the arity, a keyword, a read in a guard or iterable,
-- and a rebinding stay refused.
#guard accepts "print(bool())" []
#guard accepts "print(complex(open('a').read(), open('b').read()))" ["read w/a", "read w/b", "flow w/a __stdout__", "flow w/b __stdout__"]
#guard accepts "print(bytes(open('a').read(), open('b').read()))" ["read w/a", "read w/b", "flow w/a __stdout__", "flow w/b __stdout__"]
#guard accepts "print(bytearray(open('a').read(), open('b').read()))" ["read w/a", "read w/b", "flow w/a __stdout__", "flow w/b __stdout__"]
#guard accepts "print(dict(open('a').read(), open('b').read()))" ["read w/a", "read w/b", "flow w/a __stdout__", "flow w/b __stdout__"]
#guard accepts "print(complex())" []
#guard accepts "print(bytes())" []
#guard accepts "print(bytearray())" []
#guard accepts "print(dict())" []
#guard accepts "if bool():\n    print(1)" []
#guard accepts "if dict():\n    print(1)" []
#guard rejects "print(bool(open('a').read(), True, 1))"
#guard rejects "print(complex(1, 2, 3))"
#guard accepts "print(bytes(open('a').read(), encoding='utf-8'))" ["read w/a", "flow w/a __stdout__"]
#guard rejects "print(bytearray(open('a').read(), 1, 2))"
#guard rejects "print(dict(open('a').read(), fromkeys=[]))"
#guard rejects "if bool(open('a').read()):\n    print(1)"
#guard rejects "if dict(open('a').read()):\n    print(1)"
#guard rejects "for x in bytes(open('a').read()):\n    print(x)"
#guard rejects "for x in complex(open('a').read()):\n    print(x)"
#guard rejects "bool = 1"
#guard rejects "complex = 1"
#guard rejects "bytes = 1"
#guard rejects "bytearray = 1"
#guard rejects "dict = 1"
#guard rejects "slice = 1"
#guard rejects "memoryview = 1"
#guard rejects "dir = 1"
#guard rejects "vars = 1"
-- `input` reads one line from stdin, which names no file, so it
-- reports no event of its own; a prompt decides through the one
-- generic `callPure` rule, so a read inside it reaches the checker.
-- A count outside the arity, a keyword, a read in a guard or
-- iterable, and a rebinding stay refused.
#guard accepts "print(input())" []
#guard accepts "print(input('name:'))" []
#guard accepts "print(input(open('a').read()))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "if input():\n    print(1)" []
#guard rejects "print(input('a', 'b'))"
#guard rejects "print(input(prompt=open('a').read()))"
#guard rejects "if input(open('a').read()):\n    print(1)"
#guard rejects "for x in input(open('a').read()):\n    print(x)"
#guard rejects "input = 1"
#guard rejects "isinstance = 1"
#guard rejects "sum = 1"
#guard rejects "any = 1"
#guard rejects "all = 1"
#guard rejects "iter = 1"
#guard rejects "next = 1"
#guard rejects "abs = 1"
#guard rejects "float = 1"
#guard rejects "bool = 1"
#guard rejects "int = 1"
#guard rejects "repr = 1"
#guard rejects "round = 1"
#guard rejects "chr = 1"
#guard rejects "ord = 1"
#guard rejects "hex = 1"
#guard rejects "oct = 1"
#guard rejects "bin = 1"
#guard rejects "type = 1"
#guard rejects "if round(open('a').read()):\n    print(1)"
#guard rejects "for x in chr(open('a').read()):\n    print(x)"
-- Collection literals and starred unpacking decide every element
-- through the generic `callPure` rule in the Lean frontend, as the
-- Rust frontend does: a read in an element, key or starred value
-- reaches the checker, and a read in a guard or iterable still
-- stays rejected. A `**` unpacking decides its value alone.
#guard accepts "print([open('a').read(), 'x'])" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print((open('a').read(), 1))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print({open('a').read()})" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print({'k': open('a').read()})" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print({open('a').read(): 1})" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print({**extra, 'k': open('a').read()})" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print([*open('a').read()])" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print((*rows, 1))" []
#guard accepts "print([*rows, open('a').read()])" ["read w/a", "flow w/a __stdout__"]
#guard rejects "if [open('a').read()]:\n    print(1)"
#guard rejects "if (*open('a').read(),):\n    print(1)"
#guard rejects "for x in [*open('a').read()]:\n    print(x)"
-- Comprehensions decide every generator iterable, filter and output
-- part through the generic `callPure` rule in the Lean frontend, as
-- the Rust frontend does: a read in any part reaches the checker,
-- a nested generator sees the earlier targets, and a read in a
-- guard or iterable still stays rejected.
#guard accepts "print([x for x in open('a') if open('b')])" ["read w/a", "read w/b", "flow w/a __stdout__", "flow w/b __stdout__"]
#guard accepts "print([b for a in open('a') for b in a])" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print({k: v for k, v in open('a')})" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print({x for x in open('a')})" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(x for x in open('a'))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(sum(x for x in open('a')))" ["read w/a", "flow w/a __stdout__"]
#guard rejects "if [x for x in open('a').read()]:\n    print(1)"
#guard rejects "for y in [x for x in open('a').read()]:\n    print(y)"
#guard rejects "print([x async for x in rows])"
-- Search, reverse-split, codec and translation methods decide every
-- input through the generic `callPure` rule in the Lean frontend, as
-- the Rust frontend does: a read in the receiver or an argument
-- reaches the checker, and a read in a guard or iterable stays
-- rejected. Wrong arities, keywords and attribute receivers stay
-- refused.
#guard accepts "print(open('a').read().find('x'))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(open('a').read().find('x', 0, 1))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(open('a').read().index('x'))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(open('a').read().rfind('x'))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(open('a').read().rindex('x'))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(open('a').read().rsplit())" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(open('a').read().rsplit(',', 1))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(open('a').read().encode())" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(open('a').read().encode('utf-8', 'strict'))" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(open('a').read().decode())" ["read w/a", "flow w/a __stdout__"]
#guard accepts "print(open('a').read().translate({}))" ["read w/a", "flow w/a __stdout__"]
#guard rejects "if open('a').read().find('x') >= 0:\n    print(1)"
#guard rejects "for x in open('a').read().rsplit():\n    print(x)"
#guard rejects "print(open('a').read().find())"
#guard rejects "print(open('a').read().find('x', 0, 1, 2))"
#guard rejects "print(open('a').read().rsplit(',', 1, 2))"
#guard rejects "print(open('a').read().encode('utf-8', 'strict', 1))"
#guard rejects "print(open('a').read().translate())"
#guard rejects "print(open('a').read().translate({}, {}))"
#guard rejects "print(open('a').read().find('x', start=0))"
#guard rejects "import os\nprint(os.path.find('x'))"
-- Bare in-place mutators on a plain name decide the receiver and
-- every argument through the generic `callPure` rule in the Lean
-- frontend, as the Rust frontend does: a read in an argument reaches
-- the checker. A mutator in value position, a keyword form, a wrong
-- arity or an attribute-chain receiver stays refused.
#guard accepts "rows = []\nrows.append(open('a').read())\nprint(rows)"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "rows = []\nrows.extend(open('a').read())\nprint(rows)"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "d = {}\nd.setdefault('k', open('a').read())\nprint(d)"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "d = {}\nd.update(open('a').read())\nprint(d)"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "rows = []\nrows.insert(0, open('a').read())\nprint(rows)"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "rows = []\nrows.pop(0)\nprint(rows)" []
#guard rejects "rows = []\nprint(rows.append(1))"
#guard rejects "rows = []\nrows.append(1, 2)"
#guard rejects "rows = []\nrows.clear(1)"
#guard rejects "d = {}\nd.update(k=1)"
#guard rejects "import os\nos.path.append('x')"
#guard rejects "rows.append(1)"
-- A module is not a container: this deletes a file.
#guard accepts "import os\nos.remove('a')" ["delete w/a"]
-- The update reaches each name of the object, and `p` has `l`.
#guard accepts "x = open('a').read()\nl = [1]\nm = l\nm.insert(0, x)\nprint(l)"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "x = open('a').read()\nl = [1]\np = []\np.append(l)\nl.append(x)\nprint(p)"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "x = open('a').read()\nl = [1]\nd = {}\nd.setdefault('k', l)\nl += [x]\nprint(d)"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "x = open('a').read()\nl = [1]\np = []\np.append(l)\nl.append(x)\nprint('b')"
  ["read w/a"]
-- An item assignment puts the key and the value into the container,
-- so a later update of either reaches every other name of it, as
-- with a mutator.
#guard accepts "x = open('a').read()\nd = {}\nm = d\nm['a'] = x\nprint(d)"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "x = open('a').read()\nd = {}\nm = d\nm[x] = 1\nprint(d)"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "x = open('a').read()\nl = [1]\nd = {}\nd['a'] = l\nl.append(x)\nprint(d)"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "x = open('a').read()\nl = [1]\nd = {}\nd['a'] = l\nl += [x]\nprint(d)"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "x = open('a').read()\nl = [1]\nd = {}\nd['a'] = l\nl[0] = x\nprint(d)"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "x = open('a').read()\nl = [1]\nd = {}\nd['a'] = l\nm = d['a']\nm.append(x)\nprint(l)"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "x = open('a').read()\nd = {}\nm = d\nm['a'] += x\nprint(d)"
  ["read w/a", "flow w/a __stdout__"]
#guard accepts "x = open('a').read()\nd = {}\nd['a'] = x\nprint(d)"
  ["read w/a", "flow w/a __stdout__"]
#guard rejects "f = open('a')\nf['k'] = 1"
#guard rejects "d = {}\nd[1:2] = 1"
#guard rejects "d = {}\nif True:\n    d['k'] = 1"

-- Closed files, syntax errors and non-ASCII source.
#guard rejects "with open('a') as f:\n    pass\nf.read()"
#guard rejects "x = ("
#guard rejects "ｅval('1')"
#guard rejects "x = 1\x00open('a')"

end Verish.Py.Source
