# JSON interface, version 1

The Rust bridge sends a single UTF-8 object to `proofbox-check` on stdin,
closes the pipe, then reads a single JSON report on stdout. Diagnostics
belong on stderr. A successful protocol exchange uses exit status zero.
The example below is a request for `echo ready`.

```json
{
  "version": 1,
  "cwd": "/work",
  "policy": {
    "read_allow": ["/work"], "write_allow": ["/work/out"],
    "delete_allow": [], "net_allow": [],
    "secret_paths": ["/work/.env"], "secret_env": ["SERVICE_TOKEN"],
    "allow_secret_to_stdout": false, "allow_secret_to_net": false
  },
  "program": {
    "kind": "sh",
    "ast": {
      "op": "simple", "cmd": {"lit": "echo"}, "args": [{"lit": "ready"}],
      "redirects": [], "env_assigns": []
    }
  }
}
```

`cwd` is absolute. The program kind selects `sh`, `py`, or the reserved
`c_tool` form. The CLI emits the first two. The tables describe the wire
vocabulary. Some forms are reserved for extensions.

## Native startup

For `run` the request also carries `env_snapshot`, decoded by
[`parseSnapshot`](../verification/Verish/Audit/CLI.lean). It contains
ordered `path.entries`, distinct `tools` with absolute paths and SHA-256
digests, `loader`, `interp`, repository-local `git` settings, watched
`symlinks`, `home_ok`, `unique_tools` and the `no_toctou` host assumption.
The [environment precondition](../verification/Verish/OS/EnvModel.lean)
returns an opaque decision on failure. `loader.output` lists which of
`LD_DEBUG`, `LD_DEBUG_OUTPUT`, `LD_PROFILE` and `LD_PROFILE_OUTPUT` are set,
by name only. Any entry fails the precondition. The request contains selected
startup inputs and can be sensitive.

An empty component of `PATH` denotes the working directory, including
when `PATH` is the empty string. The snapshot records its absolute path
and applies the same directory checks as for other entries. Children
inherit the original string. An unset `PATH` stops native execution.

The collector keeps the launch spelling locally so that scripts see the
same relative path and separators in `$0`. For example, `PATH=bin` selects
`bin/cat` while the checker sees the absolute path under `cwd`. Outside
POSIX mode, a leading `~` component uses `HOME`. Named-user expansion and
account lookup when `HOME` is missing are outside this lookup procedure.

`git.git_dir` identifies the common repository directory. `git.hooks`
contains executable client hook paths in the order used by
[`activeGitHooks`](../verification/Verish/OS/Eval.lean). A relative
`core.hooksPath` is inspected from the repository root.

`check`, `check --emit-ir` and `replay` describe static analysis and omit
the snapshot. Their reports cannot authorize a subsequent launch. Each
`run` requires a fresh decision.

## Shell

A word has one key, `lit` for literal text, `var` for a name, `concat` for
a list of words or `opaque_word` for a reason. A `default` word carries a
`name`, `use_default`, `colon` and `replacement` word; an `assign`
word a `name`, `colon` and `replacement` word; an `error` word a
`name`, `colon` and `message` word; a `trim` word a
`name`, `prefix`, `longest` and literal `pattern`; a `subst` word a
`name`, `all` and literal `pattern` with a general `replacement` word;
a `length` word a `name`; a `sub` word a `name`, integer `offset` and optional integer
`length`; a `case` word a `name`, `upper` and `all`; an `indirect`
word a `name` whose value names the target variable. A `split` word
has the word that has an expansion without quotes, and its value must be one
word for Bash. The checker
decides each expansion from the environment it binds. An `assign`
expansion's assignment is unmodeled, so only its value is decided;
an `error` expansion's message is never evaluated, and an unusable
name stays undecided. A redirect has a `kind`
of `in`, `out`, `append`, `err_out`, `err_append`, `err_merge`,
`herestring`, `heredoc`, `fd_in`, `fd_out`, `fd_append`, `fd_herestring`,
`fd_dup` or `fd_dup_out` and a
`target` word. `2>` and `2>>` name a stderr file; `2>&1` is `err_merge`
with target `1`. A command takes at most one stderr redirection.

| Node tag in `op` | Other fields |
| --- | --- |
| `simple` | `cmd` word, `args` words, `redirects` list, `env_assigns` list of `[name,word]` pairs, optional `embedded_py` Python tree |
| `pipe`, `seq`, `and`, `or` | `left` and `right` shell trees |
| `neg` | `child` shell tree, the negated pipeline |
| `subshell` | `child` shell tree, whose `cd` does not affect later commands |
| `for_in` | `var` name, `items` words, `body` shell tree |
| `if_else` | `cond`, `then_branch`, `else_branch` shell trees |
| `opaque` | `reason` text |

For `python3 -m json.tool FILE`, the shell node retains the three literal
arguments and any redirects. Its `embedded_py` tree contains an import of
`json.tool` with empty `names`, followed by an expression statement for
`stdout(call_pure([open(FILE, "r")]))`. The path is a `lit_str` copied
from the third argument. The checker must account for the file read and
carry its taint through formatting to the shell's output destination,
or return OPAQUE.

## Python

A tree is an object with a `stmts` array. Each statement has an `op` tag.

| Statement | Other fields |
| --- | --- |
| `assign` | `var` name and `expr` expression |
| `expr` | `expr` expression |
| `if` | `then_body` and `else_body` statement arrays |
| `loop` | `body` statement array |
| `import` | `module` text and `names` list of strings |
| `opaque` | `line` number and `reason` text |

Expressions are objects tagged by `e`. Child values are expressions unless
another type is given.

| Expression | Other fields |
| --- | --- |
| `lit_str`, `lit_other`, `var` | String `v`, no fields, or string `name`, respectively |
| `join_path`, `binop` | `parts` array, or `left` and `right` |
| `open` | `path`, string `mode` from `r`, `rb`, `w`, normalised by both frontends from the text, binary, append and exclusive spellings (`rt`, `rb`, `a`, `ab`, `w`, `wb`, `x`, `xb`). The checker treats any other mode as opaque |
| `path_read`, `path_delete` | `path` |
| `path_write` | `path`, `val` |
| `env_read` | `key` |
| `stdin_read` | no fields; a zero-argument `sys.stdin.read()`, `.readline()` or `.readlines()` |
| `net_call` | `host`, numeric `port`, `payload` |
| `subproc` | `argv` array, boolean `shell`, nullable shell tree `embedded_sh` |
| `stdout`, `call_pure` | `val`, or `args` array |
| `opaque` | numeric `line` and string `reason` |

### File metadata

The [metadata queries](architecture.md#python-file-comparisons-and-summaries)
use the same read permission and taint as file contents.
`os.path.getsize("data")` emits `path_read(lit_str("data"))`. The
existence and type predicates `os.path.exists`, `os.path.isfile`,
`os.path.isdir`, `os.path.lexists` and `os.path.islink`, and
`Path("data").exists()`, `.is_file()`, `.is_dir()` and `.is_symlink()`,
emit the same `path_read` of a literal or constant path.
`Path("data").samefile("reference")` emits a `call_pure` whose arguments
are `path_read(lit_str("data"))` and `path_read(lit_str("reference"))`
in that order. Both reads contribute to the result even if the paths
are identical.

### File contexts

A [file context](architecture.md#python-file-contexts) contributes a
`seq` of expression statements: each context expression, then each body
statement, in order. Opening for reading emits `open(path, "r")`, and
a `read` or `readline` on the bound handle emits `path_read(path)`.
Printing the first line therefore emits `stdout(path_read(path))`.

Both append and overwrite emit `path_write(path, val)`. The policy checks
the same write permission for both. This effect does not encode how to
modify the file. A text write retains the lowered payload directly.
For `json.dump(rows, report, indent=2)`, the value is
`call_pure([var("rows"), lit_other])`. Without `indent`, the only argument
is the variable. The checker must preserve the flow from the assigned
value to the output path or return OPAQUE.

### Pure transformations and dependencies

`call_pure` represents a transformation with no additional effects of its
own. Its arguments can have effects. The checker must retain the effects
of **every** argument and propagate their combined taint to the result,
or return OPAQUE. Operation names and numeric values are absent, so a
transformed value has no known concrete value.

For example, `open("data").read().splitlines()[0]` produces

```json
{
  "e": "call_pure",
  "args": [
    {
      "e": "call_pure",
      "args": [{"e": "open", "path": {"e": "lit_str", "v": "data"}, "mode": "r"}]
    },
    {"e": "lit_other"}
  ]
}
```

The table lists arguments in evaluation order for the
[supported forms](architecture.md#python-reports).

| Transformation | Arguments to `call_pure` |
| --- | --- |
| Labelled `print` | Label, remaining positional values, then the optional literal separator |
| Split, index, `keys()` | Receiver, then the separator or index if present |
| `splitlines()[:N]` | Nested split expression, then `lit_other` for the line limit |
| `statistics.quantiles(data, n=N)` | Data expression, then `lit_other` for the number of intervals |
| Direct print of `sys.version` or `sys.version_info` | Empty list for public interpreter metadata, inside `stdout` |
| `json.load`, `tomllib.load` | The direct `open` expression, retaining the read mode |
| `json.loads`, `tomllib.loads`, `json.dumps` | Input expression, then `lit_other` for an explicit JSON indent |
| `re.findall` | Literal pattern, text expression, then `lit_other` for an explicit multiline flag |
| `ast.parse` | Text expression, including any file read |
| [Function names](architecture.md#python-function-names) | One `var` for the tree passed to `ast.walk` |
| [Binary equality or line set difference](architecture.md#python-file-comparisons-and-summaries) | Left and right reads, each wrapped in its own `call_pure` for a set |
| Prefix set | One `var` for the input sequence |
| [Prefix counts](architecture.md#python-frequency-reports) | One `var` or read-only text `open` for the generator input |
| Word counts | Nested unary calls for `lower`, `split` and `Counter`, starting with the text `open` |
| `most_common` | Counter expression, then `lit_other` for the positive integer limit |
| Text dictionary | Alternating `lit_str` keys and `path_read` values, with a nested `call_pure` for each `strip()` |
| Substring count | Text expression, then the nonempty literal substring |
| Floor division of a count | The nested count expression, then `lit_other` for the positive integer divisor |
| `csv.reader`, `csv.DictReader` | Text `open`, then a `lit_str` for an explicit delimiter |
| Sample suffix in a statistic | Named sequence, then the starting offset expression |
| Map, list, sort, reductions, JSON projections | One iterable expression per transformation |

For byte equality, `call_pure([open("a", "rb"), open("b", "rb")])`
retains both reads. A checker must propagate the combined taint even
when a secret occurs only in the second operand.

For `print("rows", n, sep=",")`, the frontend emits
`stdout(call_pure([lit_str("rows"), var("n"), lit_str(",")]))`.
The checker must carry any taint on `n` to stdout, including when the
shell redirects the report. Single-value `print(n)` still emits
`stdout(var("n"))`.

For `statistics.median(samples[settings["warmups"]:])`, the outer
`call_pure` takes one argument, the suffix. The suffix itself is
`call_pure([var("samples"), call_pure([var("settings"), lit_str("warmups")])])`.
Both bindings can influence the result. A classified offset alone can
therefore make the output sensitive.

For example, `re.findall("id", open("data").read(), re.M)` retains
the file in the second argument.

```json
{
  "e": "call_pure",
  "args": [
    {"e": "lit_str", "v": "id"},
    {"e": "open", "path": {"e": "lit_str", "v": "data"}, "mode": "r"},
    {"e": "lit_other"}
  ]
}
```

A generator predicate, comprehension body or field selector can be
omitted only after checking that it depends solely on its local item
and constants and adds no effects. For example,
`sum(1 for line in open("data") if "ok" in line)` and
`[json.loads(line) for line in open("data")]` both retain the file
as the sole argument. The local item never becomes a free `var`.

Nested operations such as `list(csv.reader(open("data")))`,
`sorted(set(open("data")))` and `sum(map(int, open("data")))` retain
both levels of `call_pure`.
Even a lazy map includes the effects of constructing the iterable.
If a later statement consumes a `var`, the checker must carry the
dependencies through the assignment. This includes the taint of the
whole table when a reduction selects a single field.

Both `set(r["source"] for r in rows)` and
`sum("x" in r["source"] for r in rows)` lower to
`call_pure([var("rows")])`. Even the number of distinct values depends
on the contents of the input. Reading just the first line with
`open("data").readline()` retains the same `open` node and read mode
as reading the whole text file.

## Report

The verdict is `PROVED`, `VIOLATION` or `OPAQUE`. All fields below are
required. The example illustrates an opaque response.

```json
{
  "version": 1, "verdict": "OPAQUE", "reason": "unsupported command",
  "effects": {
    "reads": [], "writes": [], "deletes": [], "net": [],
    "execs": [], "tainted_flows": [], "opaque": true
  }
}
```

The six arrays contain strings. A proved verdict paired with an opaque
effect, an unknown version, malformed output or a failed checker process
causes rejection. The CLI also represents local refusals as opaque reports.
