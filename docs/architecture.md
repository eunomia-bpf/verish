# From source to processes

1. The caller selects a language, source, working directory, policy, and
   trusted checker installation. The CLI reads the source once.
2. The frontend parses words and shell operators or lowers a RustPython
   syntax tree. Unsupported input becomes an opaque program. Inline
   `python3 -c` goes through the same Python frontend.
3. For `run`, the frontend binds literal arguments and file operands to a
   native pipeline. Unsupported plans stop before checker startup. The
   executor resolves each distinct tool on the caller's `PATH` and records
   its absolute path and SHA-256 digest in the environment snapshot.
4. The bridge writes [one request](ir-schema.md) to the checker. Locally
   opaque programs stop without spawning the checker. The checker evaluates
   the supplied startup conditions and program effects. The bridge requires
   a successful exit and a complete version 1 response.
5. After approval, `run` repeats the snapshot and stops on any difference
   before opening output. It launches only the recorded paths. The checker
   and native processes inherit the caller's environment. Standard streams
   carry file data and pipeline traffic.

## Analysis syntax

The shell grammar orders pipelines above left-associative `&&` and `||`,
then sequences separated by semicolons or newlines. A backslash-newline
pair is removed before tokenization (inside words, double quotes and
between tokens; literal inside single quotes, as in Bash), and a `#` at
the start of a word discards the rest of the line as a comment, while a
mid-word, quoted or escaped `#` stays literal. A newline right after
`|`, `&&` or `||` continues the pipeline. A trailing `&` backgrounds the list parsed so far, desugared to the existing
`subshell` node: the child runs in its own process, so its trace
is kept in full and a `cd` in it ends with it. `wait`, `jobs`
and `disown` are inert job-table builtins, like `unset`, but `jobs -x`
and `wait -p` are refused. `fg` and `bg` take a job id only and
`suspend` takes at most one signal; both report no effects.
`command -v` / `command -V` / `builtin -v` only report how a name
resolves, so they desugar to the inert `true` command (a leading
`-p` changes only the search path). `umask` takes no argument or one octal word, and `ulimit` takes
`-H`/`-S`/`-h` flags, at most one known resource letter and a
numeric, `unlimited`, `hard` or `soft` value: both touch
only shell state and report no effects. The report-only
shell-state queries `caller` (no argument or one decimal frame
level), `help` (no argument or one name), `shopt` (no argument,
`-p`, `-o`, or `-o`/`-q` with one name), `enable` (no argument,
`-p` or `-a`), `trap` (`-p` with no argument or one signal, or
`-l`), `bind`
(no argument, `-l`/`-p`/`-q`/`-V` or `-v name`), `fc` (`-l`
with zero, one or two decimal line numbers), `logout` (no
argument or one decimal status), `alias` (no argument, `-p` or
one name without `=`) and `history` (no argument, one decimal
count or `-p` with words) likewise only report shell state and
open no file; the mutating forms stay opaque. `times` with no
argument only prints the current shell's and its children's
process times and opens no file either. `unalias` (`-a`
alone, or one or more names without `=`) only drops alias
entries, which the checker does not track, and reports no
effects; `-v`, `--`, `name=value` and dynamic words stay
opaque.
`kill -l` and `kill -L` only print the fixed signal
name/number table: they send no signal and open no file.
Every signalling form stays opaque. `dirs` with no argument
lists the directory stack, and `-v`
(numbered) and `-l` (long form), in any cluster such as `-vl`,
only change how it is printed: it opens no file and changes
no directory. `dirs -c`, `dirs -p`, `dirs -n`, a bare or
`+`-prefixed index and `popd` stay opaque. `pushd DIR` with one
nonempty literal directory threads like `cd DIR` (the pushed stack
entry is never read back); bare `pushd` and `+N`/`-N` stack-index
forms stay opaque. A leading whole-word
`!` negates the following pipeline; it changes only the exit status, so
the checker evaluates the operand unchanged and `run` has no native plan
for it. A negated `cd` is refused. The grammar represents single
and double quotes, simple escapes, named variables, concatenation, literal
assignment prefixes, `<`, `>`, `>>`, `for name in …; do …; done`,
`select name in …; do …; done` (desugared to the same `for_in`
node over the listed words plus a trailing empty binding for a
reply that names no word, with the menu and prompt naming no file;
a list taken from stdin stays opaque),
`if …; then …; else …; fi`, including `if` without `else` (lowered to an
inert `true` else branch) and `elif` chains (nested `ifElse` nodes),
`while …; do …; done` and `until …; do …; done` (the latter lowers to a
negated condition), C-style `for ((init; cond; incr)); do …; done`
(lower to a `whileDo` with an inert `true` condition, empty clauses
allowed), `(( expr ))` arithmetic commands (lower to the inert `true`
command, keeping any redirects; quotes, expansions and command
substitution inside stay opaque), `exit` and `return` (lower to the
inert `true` command, keeping any redirects, with an optional single
decimal status; a second word, a non-decimal or dynamic status stays
opaque, and commands around the form are still evaluated, so no
effect Bash would skip is dropped), `break` and `continue` inside a
loop body (lower to the inert `true` command, keeping any redirects,
with an optional positive decimal level; outside a loop, or with a
zero, negative, non-decimal or dynamic level, stay opaque), the `let` builtin (each argument is
a literal arithmetic expression validated the same way, lowering to
the inert `true` command with its redirects kept; dynamic words stay
opaque), and constant `$(( … ))` arithmetic expansions (folded to the
decimal literal Bash computes, over the full C-like operator
precedence, `**`, based literals including octal, `0x` and
`base#digits` (bases 2..=64), with wrapping overflow; variables,
assignments, `++`/`--`, zero divisors and negative exponents stay
opaque),
process substitution `<( … )` and `>( … )` (desugared to a sequence:
producers first, then the command with a placeholder argument, then
consumers; the checker keeps the placeholder in its argument position,
where the operand scans see it as a stream that names no file, so the
words around it keep their roles — a pattern stays a pattern, an
output stays an output, an option value stays a value — and joins the
traces, so producer reads flow to the command's writes and the
command's reads flow to consumer writes. Only a single simple command may appear
inside; nested substitutions, pipelines, compounds, function
definitions and `cd` stay opaque), command substitution `$( … )` and
backticks (decided only as an assignment value, including a prefix
assignment before a command: the inner program parses through the same
pipeline and desugars to a subshell sequence in which the enclosing
command carries a sentinel value, so the checker's ordinary literal
rules decide the inner program and the sentinel names no file; nested
substitutions recurse, and function definitions inside a body stay
opaque. In every other position — command word, argument, redirect
target, loop item — the substituted text could name a file or a
command, so it stays opaque), and
`case` (desugared to nested `ifElse` nodes whose conditions are
`test` string comparisons of the subject against each literal or
glob pattern, joined by `-o`; `;;&` and `;&` fall-through arms are
modeled by the same nesting, and no arm is dropped), brace groups
`{ …; }` (desugared to the inner sequence) and subshells `( … )`
(a node that restores the directory after its commands). A
trailing redirection list on any compound command (`if`, `for`,
`while`, `until`, `case`, `{ …; }`, `( … )`) desugars to the
compound followed by an inert `true` carrying the list, so the
checker's existing redirect rules record the input read or the
output write once, and the sequence join flows every read inside
the compound to the redirect's write. A redirect after a function
definition rides in its body, so it applies at each call. These
are checker-only: `cdOk` still refuses a `cd`-only compound
and the native planner takes no `Seq`. A missing target, a
duplicate stderr redirection or a stray token after the list stays
opaque. Function definitions
(`name() { …; }`, `name() ( … )` or another compound command as the
body, and `function name { …; }`, with or without a space before `()`)
are inert: the definition lowers to `true`, and each call expands to its
body with `$1`..`$9` substituted in place, so the expanded tree uses
only the existing nodes and no new IR node is needed. A whole-word
`$@` (or `${@}`) splices every call argument into the word list in
place, so a zero-argument call drops the word entirely. `$*` (or
`${*}`) does the same without quotes, and `"$*"` joins the arguments
into one word with a space between them; an assignment value never
splits, so a whole-word `$@` there joins like `"$*"`. `$@` inside
a concatenation, as a command word or redirect target, or outside a
function body stays opaque. A call before
its definition, recursion, a duplicate definition, a missing
argument, `$0`, an unbound positional parameter, a glob argument,
and a call carrying a redirect or assignment prefix stay opaque. So do
a definition that Bash may skip or makes in a subshell, a program that
also uses `command`, `builtin` or `exec`, the names `test` and `true`, and an
argument that uses a loop variable which the body binds again.
Variables remain symbolic. The IR marks a word that has an expansion
without quotes, and the checker refuses it if the value is empty or has a
blank, `*`, `?`, `[` or a backslash, because Bash would split the value or
match it with file names. Nested loops with the same variable stay opaque. So
does a program that changes a variable that Bash or its tools read, such as
`PATH`, `LD_PRELOAD`, `PYTHONPATH`, `RIPGREP_CONFIG_PATH`, `NODE_OPTIONS`, `NODE_PATH`, `GOCACHE`, `DOCKER_HOST`, `PS1`, `DISPLAY`, `NSS_CONFIG_DIR` or `http_proxy`, and arithmetic with a
variable that the program sets to anything but an unsigned integer. A `${!name}` indirect expansion
is one generic word form: the checker follows the binding of `name`
to the variable it names, so both bindings must be known; an unbound
index or target, a digit name, and the `${!prefix*}` / `${!prefix@}`
name-listing forms stay opaque. A `${name/pat/repl}` pattern
substitution is one generic word form too: a literal pattern
replaces the first occurrence, `${name//pat/repl}` every
non-overlapping occurrence, and the replacement is any word the
checker decides from the environment it binds; a glob pattern, an
expansion in the pattern, an empty pattern or a `/` anchor stays
opaque. A `${name/pat}` form with no replacement deletes the
matches, as the empty replacement word.

Redirections may precede the command word (`> out/log cat data`) and
interleave with assignment prefixes (`FOO=bar > out/log cat data`);
they join the trailing list in source order, so the checker records
the same read or write either way. A statement of only redirections
and assignments lowers to the inert `true` carrying them. A
redirected `cd`, and a statement that assigns `IFS` or a `for`
variable of the program, stay opaque.

Stderr redirections `2>FILE`, `2>>FILE` and `2>&1` are parsed into the
same redirect list as stdout ones, one per command. The checker models
each as a write of the named file (or a flow to stdout for `2>&1`);
the native pipeline opens a `2>`/`2>>` file per stage and keeps `2>&1`
checker-only, since joining a pipe into the stage's stdout would
change what the next stage reads.

Descriptor-numbered redirections share one rule for every
descriptor: `N<FILE`, `N>FILE` and `N>>FILE` open the named file
(`fd_in`, `fd_out`, `fd_append`), `N<<<WORD` feeds inline data
(`fd_herestring`), and `N>&M`, `N<&M`, `N>&-` and `N<&-` dup or
close a descriptor (`fd_dup`, or `fd_dup_out` for `N>&1` and
`1>&M`), which names no file. The checker records the file open for
the file forms and no file event for the dup forms; `fd_dup_out`
flows reads to stdout exactly as `2>&1` does, so `1>&2` after
`>/dev/null` still counts as output, while a file write on another
descriptor never suppresses the command's stdout flows.
`1<`, `1>` and `1>>` keep the plain kinds of the default forms,
`0<` keeps `in`, and `&>FILE` / `&>>FILE` keep the plain output
kinds. A descriptor over 9, a dup into a name, or a dup after
`>>` stays opaque. Native execution keeps every fd form
checker-only, like `2>&1`.

A literal assignment prefix such as `FOO=bar cmd` is recorded in
`env_assigns`; the checker evaluates the prefix words and then runs
the command with the same events.

A leading unquoted `~` expands to `$HOME`. In a word that looks like an
assignment, so does one directly after `name=` or after a `:` in the
value. So `~/data` lowers to the same concatenation as
`${HOME}/data` and a lone `~` to the variable itself. The checker
decides `HOME` from the environment it binds, so it stays opaque
until a `HOME` binding is supplied. A named user's home (`~user`),
a `~` glued to another name or expansion, one after quotes or after
`=` or `:` in another word, and a glob under `~`
stay opaque, and `cd ~` stays opaque because `cd` takes a literal
argument.

An unquoted brace expansion fans one word out into one literal word
per alternative, before any other word expansion: comma lists
(`{a,b}`, `{a,}`, `{,}`), nested groups (`{a{b,c}d}`, `{a,b}{c,d}`)
and integer ranges (`{1..3}`, `{3..1}`, `{1..5..2}`, `{01..3}`,
`{-03..-01}`), with prefixes and suffixes kept on each alternative.
A group with no top-level comma and no range stays literal text, as does
an unterminated group, a quoted group and a malformed range (`{1..}`,
`{1..5..x}`). Each result follows the rules for an ordinary word. A
character range (`{a..c}`), a zero step, a step away from the bound, an
expansion, quote, escape or glob inside or next to a group, a word of the
form `name={a,b}`, or a fan-out past 64 words stays opaque. The IR, checker
and native executor do not change.

The `test` builtin and its `[` alias accept file primaries (`-e`, `-f`,
`-d`, `-s`, `-r`, `-w`, `-x`, `-L`, `-h`, `-O`, `-G`, `-N`, `-b`, `-c`, `-p`,
`-S`, `-nt`, `-ot`, `-ef`), which report reads of their literal operands, and
string, integer and `-t` primaries, which report no file reads. Logical
operators and parentheses pass through; dangling primaries, unknown primaries,
non-numeric `-t` operands and `[` without a closing `]` stay opaque. Neither
form has a native execution plan. Unquoted `[`, `]` and `!` are accepted only as
whole words, because the shell expands a pattern such as `[s]ecret`.
A `[[ ... ]]` condition desugars to the same `test` node, with `&&` and `||`
becoming `-a` and `-o` and a leading `!` passing through; the same primaries,
operands and refusals apply, and a parenthesised sub-expression, a redirect,
a glob or a missing `]]` stays opaque. The `=~` regex-match primary desugars
to a two-operand `test` primary like `=`: both operands are decided from the
bound environment, the pattern is never matched by the checker, and neither
operand names a file, so a match reports no read or write. A leading or
dangling `=~` stays opaque. It has no native execution plan either.

The command list is in `src/frontend/specs.rs`. For example, `sed` accepts
a single supported print, delete, or substitution script. `find` accepts
one root followed by value predicates (`-name`, `-type`, `-maxdepth`, …,
including `-regextype`, `-fstype`, `-newermt` and `-flag`),
the inert actions `-print`, `-print0`, `-ls`, `-prune`, `-empty`,
`-depth` and `-quit`, and `-delete`; actions
that run commands (`-exec`, `-ok`, …) or name files (`-fprintf`, `-fls`,
…) stay opaque, matching the checker's predicate scan. Git and awk
accept the queries described below.
`cd` takes one literal directory. The checker accepts commands after it only
when they are joined with `&&`, since a failed `cd` leaves the directory
unchanged. `cd` in a pipeline, loop or `if` is opaque. An inherited `CDPATH`
is assumed unset, and paths are resolved without following symlinks.
The `unset` builtin accepts literal variable names (with `-v`, the
default, allowed anywhere) and reports no effects: dropping a shell
binding names no file. Function (`-f`) and nameref (`-n`) unsets,
bad names, dynamic words and the names of `for` variables and functions
in the program stay opaque, and `unset` has no native execution plan.

The `read` builtin accepts the valueless flags `-r` and `-s` and literal
variable names, and reports no effects of its own: it consumes stdin
and binds variables, which the checker does not track. A `<` redirect
records the input read through the redirect rules, and a herestring
names no file. A `<<DELIM` or `<<-DELIM` heredoc feeds its body
lines on stdin, so its `heredoc` redirect names no file either;
an unquoted body containing `$`, a backtick or a backslash is
refused, since bash would expand it, and `<<-` strips leading tabs.
`python3 -` with exactly one heredoc parses the body as embedded
Python, as with `python3 -c`; heredocs stay checker-only. Value-taking
flags (`-a`, `-d`, `-e`, `-n`, `-N`, `-p`, `-t`, `-u`), unknown flags,
bad names, dynamic words, `IFS` and the names of `for` variables in
the program stay opaque, and `read` has no native execution plan.

The `mapfile`/`readarray` builtins accept the valueless flags `-r`
and `-t` and one literal array name, and report no effects of their
own: they consume stdin and bind an array, which the checker does
not track. A `<` redirect records the input read through the
redirect rules, and a herestring names no file. Value-taking flags
(`-d`, `-n`, `-O`, `-s`, `-u`), callbacks (`-C`, `-c`), bad names,
extra names and dynamic words stay opaque, and `mapfile` has no
native execution plan.

The `getopts` builtin accepts `getopts OPTSTRING NAME` and
`getopts -n PROG OPTSTRING NAME`, and reports no effects of its
own: it binds only `NAME`, `OPTARG` and `OPTIND`, which the
checker does not track, and opens no file. The optstring is a
nonempty literal of option letters and digits with `:`/`?`
markers and at least one option. A bad optstring, a flag-like or
dynamic name, a `-n` without a program name, extra operands, and
a binding of a `for` variable, a function name, a special
variable or a name the program uses in arithmetic stay opaque,
and `getopts` has no native execution plan.

`coproc` desugars to a subshell around the wrapped pipeline, like a
`&` backgrounding: the command runs in a subshell connected by a pair
of pipes, so its effects are the pipeline's. A name before a compound
command only names the pipe array, which no checker rule reads, so it
is dropped; before a simple command the first word is the command
itself, so `coproc cat data` runs `cat`. A bare `coproc`, a name
before a simple command, and a dynamic name stay opaque. The
coproc's pipes are not modeled: reading or writing through the
name's array is a dynamic descriptor, so such programs stay opaque
through the existing rules.

`exec` with a command desugars to the wrapped pipeline, like `time`:
the wrapped command runs in place of the shell, so keeping its effects
and no trailing command is an over-approximation. The flags `-a`
(which names a different `argv[0]`), `-c` and `-l` are accepted and
dropped, since the checker models no `argv[0]` or environment effect.
A bare `exec`, a flag without a command, an unknown flag and a flag
after the command word stay opaque, as does a program with both `exec`
and a function definition. `exec` has no native execution plan of its
own.

These forms still require checker support.
Dynamic commands, command substitutions, unsupported options on these
four utilities and unrecognized commands are opaque.

The `:` null builtin evaluates its literal words and exits 0, and `set`
toggles only the shell options `e`, `u`, `f`, `x` (clusters under `-`
or `+`) and `-o`/`+o pipefail`. Both report no effects and have no
native execution plan. `set` forms that read or assign state — a bare
`set`, `-a`, `--`, positional parameters, or another `-o` name — stay
opaque.

`export`, `declare`, `local`, `readonly` and `typeset` bind shell
variables only, which the checker does not track, so they report no
effects and have no native execution plan. One generic gate accepts
valueless attribute flags (`-a`, `-i`, `-n`, `-r`, `-x`, `-g`, in
`-`/`+` clusters, before the operands) and at least one literal
operand that is a plain identifier or a literal `name=value` word.
The listing forms (`-p`/`-P`/`-f`/`-F`, possibly in a cluster with
valueless attributes such as `-ip`, alone or with literal
identifier operands) only print in-memory declarations or function
definitions, so they report no effects either; an operand with `=`
would bind and stays opaque. Value-taking flags (`-u`, `-L`,
`-R`), array subscripts, dynamic words and bare invocations stay
opaque, as do binding names the shell or a tool reads, loop
variables and function names, and `local` outside a function body.

`curl` fetches only literal http(s) URLs with value-free short flags
(`-s`, `-S`, `-k`, `-i`, `-I`, `-j`, `-v`, `-q`, `-4`, `-6`, `#`, `-N`),
optionally after `--`, mirroring the checker's `fetchOptionsOk`. The
checker reports one net event per URL host. Options that name a file
or a body (`-o`, `-d`, `-K`, …), long options, relative URLs and a
bare `curl` stay opaque. `curl` has no native execution plan.

The frontend passes the arguments of `cat`, `wc`, `grep`, `head`, `tail`,
`cut`, `sort`, `uniq` and `ls` to the checker without inspecting them. The
checker accepts a fixed set of short options for each, in `toolOptionsOk`.
Long options, and options that name another file such as `grep -f`, are
opaque, except `grep --include` and `grep --exclude`, whose attached
(`--include=PAT`) and separate (`--include PAT`) filename patterns name
no file and are consumed in any position. A missing, empty or
option-like pattern, and every other long `grep` option, stay opaque.
The value of `grep -e` is a pattern, so it is accepted even when it
looks like a flag, and after `--` the first word is the pattern unless
`-e` already supplied one; a dash-leading file operand after `--`
stays opaque. Whether `-e` supplies the pattern is decided over the
whole argument list before the operand scan, so a file operand
placed before a later `-e` is still a read.
`sort -o out data` is accepted with a separate output path only.

`tee` and `touch` also take only literal arguments in the frontend and
are gated by `toolOptionsOk` in the checker. `tee` writes each file
operand (appending under `-a`); a pipeline join supplies the flow from
an upstream read. `touch` writes each named file under the valueless
options `-a`, `-c`, `-f`, `-h`, `-L`, `-m`, `-n`. Options that name a
reference file (`-r`) or take a value (`-t`, `-d`), and long options,
stay opaque. Neither tool has a native execution plan.

`chmod` and `chown` also take only literal arguments in the frontend
and are gated by `toolOptionsOk` in the checker. Each writes only the
metadata of its file operands: `chmod` takes one octal or symbolic
mode and `chown` one owner specification (`user`, `user:group`,
`:group` or `user:`), under the valueless flags `-c`/`-v` or
`-c`/`-f`/`-v`. Recursion (`-R`) reaches files the operand list does
not name and `--reference` names a file whose metadata is read, so
both, malformed modes or owner specifications, and long options
stay opaque. Neither tool has a native execution plan.

The stdin filters `base64`, `od`, `xxd` and `nl` take only literal
arguments in the frontend and are gated by `toolOptionsOk` in the
checker. Each reads exactly its file operands; value-taking options
(`-w`, `-j`, `-N`, `-s`, `-l`, `-v`, …) are consumed, and a bare `-`
is stdin, which names no file. Long options and unknown short options
stay opaque. None has a native execution plan.

Path and name inspection tools take only literal arguments in the
frontend and are gated by `toolOptionsOk` in the checker. `basename`
and `dirname` are pure string operations and report no reads;
`realpath` and `readlink` read each operand (the `-m`/`-s` forms that
need no access are over-approximated by the same read); `stat` reads
each file operand, with a `-c` format consumed; `file` reads each
file operand. Options that name another file (`file -f`/`-m`,
`realpath --relative-to`) and long options stay opaque. None has a
native execution plan.

For `python3 -m json.tool out/shell.json > out/request.txt`, the frontend
records a read of `out/shell.json` and leaves the write to `out/request.txt`
on the shell command. It builds the [embedded Python tree](ir-schema.md#shell)
without importing a module or opening either file.

This form describes the standard library formatter only. It accepts one
literal relative input path without a leading dash, control characters,
empty components, `.` or `..`. Stdin, a second positional output file,
options and other module names are opaque. The executor never invokes
Python with `-m`.

### Git and awk reports

Both parsers require literal arguments and preserve their order in the
shell IR. The frontend never consults repository history or reads the
awk input files to parse a query. Neither utility has a native execution
path, even when a checker approves the request.

- [Git](../src/frontend/specs/git.rs) accepts selected status, file list,
  revision and history queries. For example, `git log -1 --format=%cs -- docs`
  requests the last commit date for a path. Log formats support space-separated
  fields drawn from `%h`, `%H`, `%cs` and `%s`. A log query can start with
  one of `--reverse`, `--first-parent`, `--merges` or `--no-merges`, then
  an optional count and format. Use `--follow --` with one literal path
  to track a file across renames.

  Diffs accept a two- or three-dot range, or two revision names of which
  the second is `HEAD` or an ancestor of it, with optional path filters
  after `--`. With a path filter, the second name can be any revision.
  Diffs that read the working tree, such as `git diff` and `git diff HEAD`,
  are refused because the report does not list the files they read.
  `git grep` accepts report-only flags (`-l`/`-c`/`-n`/`-F`/`-i`/`-w`/`-h`/`-q`,
  combined or long) before a literal pattern, including regex metacharacters;
  the checker reads only the paths after `--` (or the whole working directory
  when there are none), and `--cached` keeps the search in the index.
  `--no-index` stays refused.
  Summary modes include `--name-status`, `--check` and `--dirstat=files,0`. The
  staged form accepts `git diff --cached` with any summary mode and optional
  path filters. The parser checks syntax only. It does not resolve
  revisions, inspect Git configuration or authorize a host Git process.
  Revisions may carry `~N` and `^` ancestry suffixes (`HEAD~1`, `HEAD^2`);
  a leading `~` stays refused, as the shell expands it. A bare `git log`
  revision must be `HEAD`, an ancestry form of it, or a hex hash, so a
  plain word is never mistaken for a branch name. It also accepts
  `git --version`, `git show --name-only` / `--name-status` with a
  revision, and the metadata queries below. Branch, remote and tag
  listings are read-only reports over `.git`: `git branch` and `git tag`
  accept listing flags only (`-a`/`-r`/`-v`/`-q`, `--list`/`-l` with an
  optional ref-name pattern, `--contains`/`--points-at` with a revision,
  `--sort` with an admitted key, `--format=`, and `--column` for `git tag`);
  a bare name creates a ref and `-d`/`-D`/`-a`/`-f`/`-m` forms write, so
  they stay opaque. `git remote` lists remotes, and `git remote show -n` /
  `git remote get-url` report one named remote. Without `-n`, `show`
  connects to the remote, so it stays opaque, as do `add`, `remove`,
  `rename`, `set-url`, `prune` and `update`.

  ```sh
  git rev-list --count HEAD
  git rev-list --count main..HEAD
  git rev-parse --short HEAD
  git rev-parse --abbrev-ref HEAD
  git rev-parse --git-dir
  git rev-parse --show-prefix
  git ls-tree -r -l HEAD
  git ls-tree -r --name-only HEAD -- src
  git ls-files -s
  git ls-files -- 'docs/*.md' | wc -l
  ```

  The count and tree forms take one revision name, optionally followed by
  `--` and plain relative paths. Counts also accept a two-dot range with
  both endpoints present. The index form accepts an optional `-s` or
  `--stage`, then optional path filters with or without `--`. A separator
  requires at least one filter. Only the index form accepts a literal
  `*.ext` as the final path component, with an ASCII alphanumeric extension.
  Quote or escape the star to keep it literal.

  In the last example the Git arguments are `ls-files`, `--` and `docs/*.md`.
  The frontend never expands the filter against the filesystem. The checker
  must account for repository reads such as the index, refs and objects and
  for data passed through the pipe, or return OPAQUE.

- [awk](../src/frontend/specs/awk.rs) accepts a record or numbered field
  print, a count, a field sum or a maximum line length. An aggregate needs
  a matching final print, as in `awk 'NF {n++} END {print n}' data`.
  Counts, sums and prints may select nonempty records with `NF` or skip
  initial records with a numeric `NR > 1` style condition. One leading
  `-F` separator may precede the program, attached (`-F,`) or separate
  (`-F ,`), with exactly one non-whitespace character; the separator
  text is never interpreted. A print may name the last field as `$NF`.
  Otherwise the program is the first argument. Options after the
  program, assignment operands and extra actions are opaque.

  Two field sums can share a record action. Each `+=` takes one numbered
  field. The final print must name the two distinct sums in update order.
  Sum names are `new`, `old`, `n`, `count`, `sum`, `total` and `max`.
  A field comparison can select records for a single field print. The
  right side of `==` must be a nonempty double-quoted string of ASCII
  letters, digits or underscores.

  ```sh
  awk '{new += $1; old += $2} END {print new,old}' out/churn.tsv
  awk '$1 == "A" {print $2}' out/paths.tsv > out/added
  ```

  The first report reads `out/churn.tsv`. The second reads `out/paths.tsv`
  and redirects output to `out/added` even when no records match. The
  checker must account for those effects or return OPAQUE.

  A print action with an explicit condition can also output one or two
  record measurements. Choose from the field count (`NF`), record number
  across all files (`NR`), record number within a file (`FNR`) and record
  length (`length`).
  A `length > N` condition on a print takes a decimal integer. For example,
  the first command below counts fields on lines with at least one field.
  The second gives the location and length of each line over 80 characters.

  ```sh
  awk 'NF {print NF}' src/bridge.rs >> out/fields
  awk 'length > 80 {print FNR, length}' README.md >> out/wrap
  ```

  Both reports depend on the input file even though neither prints the
  original text. The checker must account for that dependency and the
  append to the output file or return OPAQUE. An unconditional measurement
  like `awk '{print NF}' data` remains opaque.

### Line reports with sed and awk

Both commands support a small [pattern grammar](../src/frontend/specs/lines.rs).
A pattern can match plain text, a closing brace or a section name in
escaped square brackets. Plain text allows ASCII letters, digits, spaces
and the characters `_ - : =`. A pattern can start with literal `#` markers
to select Markdown headings. Optional `^` and `$` anchor the match.
`/^$/` selects an empty line.

```sh
sed -n '1,20p' src/main.rs
sed -n '/^#/p' README.md
sed -n '/^\[dependencies\]/,/^$/p' Cargo.toml > out/deps
grep 'run:' .github/workflows/ci.yml | sed 's/^ *- run: //'
awk '/pub struct Report/,/^}/' src/bridge.rs
awk '/^version = / {print $3}' Cargo.lock
```

For `sed`, one or two positive line numbers or one or two patterns can
precede `p`. A single substitution can match a literal prefix after
optional leading spaces. Only an empty flag field or `g` is supported.
Repeated `-n` / `-e` pairs before the file operands apply several such
scripts, each checked the same way; a bare positional script mixed with
`-e` stays opaque. A bare `-i` edits each literal file operand in
place: the checker reads and writes every operand, and `sed -i 'p' -`
stays opaque since stdin has no file to edit. A backup suffix (`-i.bak`,
and also `-in`, which writes a backup with the suffix `n`),
`--in-place`, an `-i` after the files, or a missing file stays opaque.
For `awk`, two patterns separated by a comma use the default print
action. One pattern can guard a record or field print. Extra commands,
general regular expressions and dynamic operands remain opaque.

The IR keeps every argument in order. For the first example, the
arguments are `[{"lit":"-n"},{"lit":"1,20p"},{"lit":"src/main.rs"}]`.
The checker must account for reads of all file operands, pipeline data
and separate redirects. Neither utility runs through `proofbox run`.

### Python reports

Standalone Python and literal `python3 -c` scripts share a parser. It
recognizes simple assignments, expressions, file operations, environment
reads and printing. Use one unaliased import per statement from `ast`, `csv`,
`json`, `os`, `re`, `statistics`, `sys` or `tomllib`, or use
`from pathlib import Path` or `from collections import Counter`.
Assignments, loop variables and selector parameters cannot shadow these
names or the builtins used by the grammar.

A top-level `def` with only positional parameters and a single `return`
with a value is inlined at each later call site, substituting the
argument expressions for the parameters, so the emitted tree uses only
the existing nodes. A call before its definition, recursion, a
duplicate definition, wrong arity, keyword calls, defaults, varargs,
decorators and multi-statement bodies stay opaque. So do a later binding
of the function name, an argument with a call that the body does not use,
and an argument that is not a constant under a comprehension target.

The frontend records input dependencies with [`call_pure`](ir-schema.md#python).
It does not open the files, import modules, compile patterns or infer
runtime types. The checker must account for the imports and nested
effects or return OPAQUE. General attribute access, reflection, dynamic
code and unknown calls make the whole script opaque. `if`, `for`, `while` and `match` lower to the checker's
over-approximation: both branches of an `if` and one iteration of a loop (its `else` folded in) are decided,
with no binding leaking out of a branch, so a branch that assigns is
opaque. A `for` target binds nothing, so a use of it inside the body
stays unresolved against the entry bindings; a tuple or list target
unpacks into plain names under the same rule, while a starred or
non-name element, a repeated name or a name already assigned stays
opaque. A `try` lowers the same way: the body, every handler body, the
`else` and the `finally` are decided against the entry bindings, in
that order, so a part that assigns is opaque. A handler name binds
nothing, a handler type carrying an effect is opaque, and `except*`
is opaque. `pass`, `break` and `continue` lower to an inert expression:
they carry no effect, and a `break` or `continue` inside a loop body
only steers the one iteration the checker decides. A `break` or
`continue` outside a loop body, including in a loop `else`, is opaque.
A condition or iterable carrying an effect is opaque, as the
checker would drop it. Each source is limited to 64 KiB. The parsers also bound tokens
and nesting.

Single-argument, value-only builtins (`len`, `str`, `int`, `repr`, `sorted`,
`abs`, `float`, `bool`, `round`, `chr`, `ord`, `hex`, `oct`, `bin`, `type`,
`hash`, `callable`, `id`, `list`, `tuple`, `set`, `frozenset`, `bytes`,
`bytearray`, `dict`, `complex`)
lower through the one generic `call_pure` rule over their operand in both
frontends: they carry no effect of their own, so only the operand's effects
reach the checker. Multi-argument, value-only builtins join the same rule
over every argument, under one argument-count range per name: `pow`,
`isinstance`, `issubclass` and `getattr` take two or three,
`divmod` and `hasattr` take two, `round`, `int`, `float`, `str`, `sum` and `next` take one
or two, `min`, `max` and `zip` take at least one, `enumerate` takes
one or two, `reversed`, `any`, `all`, `iter` and `ascii` take one, and
`tuple` takes at most one. A count outside a name's range, a second
argument for a name outside those ranges, and keyword forms stay
opaque, and rebinding a gated name is refused. Keyword-only value
arguments per builtin join the same rule:
`reverse` on `sorted`, `start` on `sum` and `enumerate`,
`strict` on `zip`, `ndigits` on `round`, `base` on `int`, and
`encoding` alone or with `errors` on `str`, `bytes` and
`bytearray` decide through the generic `call_pure` rule
alongside the positional arguments, so a read in any of them
reaches the checker; `reverse` on `min`/`max`, any other
keyword, an `errors` without an `encoding`, and a `set(...)`
iterable under `sorted` stay opaque. `bytes` and `bytearray`
take no positional argument in the keyword form, encoding a
constant source. The `isinstance` and
`issubclass` class arguments must stay type shapes and lower as
constants, so a read cannot hide behind a class argument. The attribute
name of `getattr` must be a literal that does not start with `_`, because
`f.__globals__` has the value of each global variable; the
`sum`/`all`/`any`/`set` generator forms keep their line-reduction gate.
`range` bounds take one to three values and decide through the same
rule, so a read in any bound reaches the checker; a zero or excess
bound count, a keyword form, and rebinding the name stay opaque.
The narrower `list`/`set` reduction forms (CSV readers, distinct line
sets, generator reductions) keep their own lowering where they model a
different shape.

Collection literals decide through the one generic `call_pure` rule in
both frontends: a list, tuple or set lowers over every element, and a
dictionary over every evaluated key and value in order, a `**`
unpacking contributing only its value. A starred element decides only
the unpacked value. The literal and the unpacking carry no effect of
their own, so a read in any element, key, value or starred value
reaches the checker, and a read in a guard or iterable through one
stays opaque. A dictionary whose every field is a literal string key
with a `Path(...).read_text()` value (optionally `.strip()`-ed) keeps
the report-dict gate instead, so its reads keep the exact text-read
shape; any other dictionary shape uses the generic rule.

An annotated assignment with a value lowers like an ordinary assignment;
Python runs the annotation too, so it may contain only names, constants,
attributes, subscripts, lists, tuples and `|`. A bare annotation
binds nothing and is opaque. An augmented assignment lowers through
the one generic `call_pure` rule over the old value and the
right-hand side, for every operator, and invalidates the name's
binding. A bare in-place mutator statement on an assigned name —
`append`, `extend`, `insert`, `add`, `discard`, `remove`, `pop`,
`clear`, `sort`, `reverse`, `update` or `setdefault` — lowers as
an assignment of the same rule over the old value and every
argument, so the shared-object pass propagates the update to every
name holding the object. An argument becomes a part of the container,
so a later update of either one reaches the other. A mutator in value position, with a
keyword, with a count outside its range, on an attribute chain, or
inside control flow stays opaque. An `assert` decides the test and, when present, the message
through the same rule. Python prints the message if the test fails, so
the message also flows to standard output. `del name` drops the name's binding so a later
use cannot resolve to a stale handle or path, and touches no file.
`del name[key]` on a plain data container lowers as an assignment of
the same rule over the old value and the key, so the shared-object
pass propagates the key's label to every name of the object.
Assignments, augmented assignments and `del` inside control flow,
and `del` through a file handle, a `Path`, a module, a nested
receiver or a slice key, stay opaque. A `raise` decides its exception
and cause, in that order, through the same generic rule, and both flow
to standard output, because Python prints an exception that nothing
catches. A call of a built-in exception, such as `ValueError(…)`, is a
constructor, so only its arguments are decided. Calls of other names,
such as `exec(…)`, attribute calls and keyword arguments stay opaque.
A bare `raise` decides nothing.

An f-string without a format spec lowers to a `call_pure` over its
parts, matching the Lean frontend, so a read inside an interpolation
reaches the checker. A conversion flag (`!s`, `!r` or `!a`) keeps only
the interpolated value. A format spec, which can select a representation
the semantics does not model, makes the whole script opaque. So does an
f-string with more than 1024 bytes from its first `{` to its last `}`.

String assembly lowers the same way: `sep.join(items)` and
`tmpl.format_map(mapping)` take exactly one argument, and
`tmpl.format(...)` takes at least one, so the separator, template and
every argument decide through the one generic `call_pure` rule in both
frontends, and `format(value, spec)` decides both of its inputs the
same way. A keyword or a wrong arity stays opaque, and an `os.path`
receiver keeps the path-join lowering instead of the assembly rule.

For interpreter metadata, a single-argument `print` can report either
version field. Both describe the interpreter itself. Neither requires
access to a workspace file or stream.

```python
import sys
print(sys.version)
print(sys.version_info)
```

Other `sys` attributes remain opaque. The frontend does not consult an
installed interpreter to produce these reports.

A zero-argument `sys.stdin.read()`, `.readline()` or `.readlines()` lowers
to a `stdin_read`, which names no file and so reports no event, but carries
the `__stdin__` taint, so a value read from the process input flows to
stdout or into a file write like a read of a file. A sized read, a bare
`sys.stdin`, a read on another stream and a read through a bound name stay
opaque.

A print can carry any number of supported columns, including none,
and each column decides through the same generic rule as every
other value, so a read in any column reaches the checker. The only
optional keywords are `sep` and `end`, each a literal string that
is appended to the columns, and `flush`, a literal boolean that
decides nothing. For example, these reports count lines and print
two fields from a table.

```python
import json

print("lines", len(open("data").read().splitlines()))
row = json.load(open("timings.json"))
print("launch", row["native"], row["strace"], sep=",", end="!\n", flush=True)
```

The frontend keeps every column in a single [stdout expression](ir-schema.md#pure-transformations-and-dependencies).
A computed separator, terminator or flush flag, a `file` keyword,
an unknown keyword or a duplicate keyword makes the print opaque.
Even a report containing only literal columns has no native lowering.

### Python function names

This report lists synchronous function definitions, including nested ones.

```python
import ast
tree = ast.parse(open("benchmarks/scripts/report.py").read())
print([node.name for node in ast.walk(tree) if isinstance(node, ast.FunctionDef)])
```

`ast.parse` takes one text input. The traversal takes one named tree.
The list comprehension must have one synchronous clause and exactly the
type test shown above. The projection and test must refer to the same
local item. Other filters, independent attribute lookups and standalone
`ast.walk` or `isinstance` calls remain opaque. The frontend records the
input dependency without reading the source file or executing Python.

### Python TOML and text search reports

The frontend can describe reads in manifest queries and text searches.

```python
import tomllib
import re

print(sorted(tomllib.load(open("Cargo.toml", "rb"))["dependencies"]))
data = tomllib.loads(open("Cargo.toml").read())
print(data["package"])
print(re.findall(r"^## (.+)", open("README.md").read(), re.M))
print(open("README.md").read().count("~~~") // 2)
```

- `tomllib.load` requires a direct `open` in binary read mode.
  A plain `sorted` takes one positional argument. See
  [data reductions](#python-data-reductions) for the supported sort keys.
- `tomllib.loads` and `re.findall` accept text from a string literal, a
  name, `os.getenv(...)`, `Path(...).read_text()` or `open(...).read()`
  with default or `"r"` mode.
- The `re.findall` pattern must be a string literal. The only optional argument
  is a positional `re.M` or `re.MULTILINE`. Flags outside this position,
  aliases and rebinding `re`, `tomllib` or `sorted` are opaque.
- `text.count(sub[, start[, end]])` decides the receiver and every bound
  through the one generic `call_pure` rule, like the other value-argument
  string methods, so a read in any of them reaches the checker. The
  example counts pairs of markers without checking whether they
  delimit Markdown blocks. The count can be divided into groups with
  `//` and a positive integer literal. Computed divisors and floor
  division of other expressions are opaque.

### Python text and JSON reports

```python
from pathlib import Path
import json

print(Path("README.md").read_text().splitlines()[0])
print(open("out/help").read().splitlines()[:5])
body = open("notes.txt").read()
print(len(body.split()))
print(json.load(open("data.json"))["items"][0]["name"])
meta = json.load(open("meta.json"))
print(meta.keys())
print([t["name"] for t in meta["targets"]])
pages = [json.loads(line) for line in open("pages.jsonl")]
print(json.dumps(pages, indent=2))
```

The two list comprehensions illustrate the entire supported body syntax.
Select a literal string field from the local item or decode that item
with `json.loads`. Use one synchronous loop over a name, a read-only file
or a supported pure expression. Filters, additional clauses and references
to other variables in the body are opaque. The loop variable cannot
shadow `json`. The parser checks syntax without inferring runtime types.

`keys()`, `values()` and `items()` take no arguments, and `get()` takes
one or two. The receiver must be a name or a supported pure expression,
and the receiver and every argument decide through the one generic
`call_pure` rule, so a read in any input reaches the checker. For
`json.dumps`, the only optional keyword is `indent` with a nonnegative
integer literal.

Directory enumeration reads the directory it enumerates, the same gate
as `ls` and as `Path(...).is_file()`. `os.listdir` and `os.scandir`
take no argument (the current directory) or one literal path; a bound
or direct `Path` takes `.iterdir()`, or `.glob(pattern)` / `.rglob(pattern)`
with a nonempty literal pattern that is not absolute and has no `..`
segment. `Path(...).resolve()` and `.stat()` stay opaque: symlink
resolution and metadata detail are not modeled.

`splitlines()` and `split()` take only value arguments: a separator,
a split count or a keepends flag decides through the generic
`call_pure` rule, as for the other string methods. The value-only
class constructors `bytes.fromhex`, `str.maketrans` and
`dict.fromkeys` on a bare type name decide the same way. Pure
`os.path` value functions (`basename`, `dirname`, `normpath` and
`splitext` with one argument, `relpath` and `commonpath` with at
least one) touch no file and decide every argument through the same
rule, unlike the metadata gates that read the path they name. A subscript
other than a slice only selects a value, so the container and the key
are decided through the generic
`call_pure` rule and a read in either reaches the checker. A text
report can select the first few lines with `splitlines()[:N]`, where
`N` is a positive integer literal. This slice requires an omitted
start and no stride, and any other slice stays opaque. The read
still covers the whole input. `json.load` requires a direct `open`
with default mode, `"r"` or `"rb"`.

For JSON Lines input, a report can inspect the first record or summarize
a field across the file.

```python
import json

print(json.loads(open("pages.jsonl").readline())["source"])
pages = list(map(json.loads, open("pages.jsonl")))
print(len(set(p["source"] for p in pages)))
print(sum("\n" in p["source"] for p in pages))
```

`readline()` takes no arguments and requires a direct text `open` in
default or `"r"` mode. Both field reductions require a named iterable,
one synchronous generator clause and a literal string key on its local
row. The membership test also requires a literal string on the left.
Filters, computed keys and rebinding `set` make the program opaque.

### Python data reductions

The frontend can track a file read through a sequence of operations
on its lines, including a later use of an assigned value.

```python
import json
import statistics

pages = map(json.loads, open("pages.jsonl"))
print(sum(map(len, pages)))
data = list(map(int, open("counts")))
print(statistics.median(data))
print(statistics.stdev(data))
print(statistics.quantiles(data, n=10))
print(max(open("names"), key=len))
print(sorted(set(open("names"))))
print(sorted(open("counts"), key=int))
```

The input can be a name, a direct text `open` in default or `"r"` mode,
or a nested `map`, `filter` or `list`. A map or filter takes one
iterable and a fixed function chosen from `int`, `len` and
`json.loads`. The keyed forms of
`min`, `max` and `sorted` accept `key=int` or `key=len`, or a
`key=lambda` with one parameter and no default. A lambda key is
decided through the generic `call_pure` rule over the input and the
body, so a read in either reaches the checker; a body that loads a
name other than the parameter, rebinds with `:=`, or uses a nested
lambda stays opaque. For a named input, `min` and `max` also accept a
[numeric field selector](#csv-and-tsv-reports).
For `statistics.quantiles`, supply one input and the keyword `n` with
a positive integer literal. Arbitrary callbacks and extra arguments are
opaque.

To report distinct lines in order, `sorted(set(lines))` takes a name
or a direct text `open` as the input to `set`. Neither call takes keywords
in this form. Both transformations retain the dependency on the input.

To omit warmup measurements, `statistics.median` and `statistics.stdev`
can take a suffix of a named sequence.

```python
import json
import statistics

results = json.load(open("timings.json"))
samples = results["latency"]["samples_ns"]["native"]
print(statistics.median(samples[results["latency"]["warmups"]:]))
```

The start must be a nonnegative integer literal or a name with zero or
more literal field lookups. An omitted start, an upper bound, a stride or
a call in the offset makes the report opaque. The checker must track
[both inputs](ir-schema.md#pure-transformations-and-dependencies) even
when the offset comes from a different file.

### Python file comparisons and summaries

A size or identity query can disclose information even when it never
reads file contents. The frontend records a [read](ir-schema.md#file-metadata)
for each path, without looking up the files on the host.

```python
import os
from pathlib import Path

print(os.path.getsize("Cargo.lock"))
print(Path("out/summary.md").samefile("out/summary.txt"))
```

Each path must be a nonempty string literal without a NUL character.
The calls take only the positional arguments shown. Computed paths,
file descriptors, directory walks and `Path.resolve()` remain opaque.
Neither query has a native execution plan.

A comparison can reveal information about either file. The frontend
keeps both operands in order, even when the output is a boolean or
a count.

```python
print(open("actual", "rb").read() == open("expected", "rb").read())
print(len(set(open("locked")) - set(open("packages"))))
```

Equality requires two complete binary reads. A size argument or a
chained comparison makes the report opaque. For a set difference, each
`set` takes a name or a direct text file opened for reading.

```python
import json
from pathlib import Path

files = json.load(open("files.json"))
print(sorted({x.split("/")[0] for x in files}))
report = {"head": Path("head").read_text().strip(), "body": Path("body").read_text()}
Path("out/report.json").write_text(json.dumps(report, indent=2))
```

The prefix set takes one named iterable and selects field zero of the
local item's split on a nonempty literal separator. Filters and additional
clauses are opaque. A report dictionary needs literal string keys and
`Path(...).read_text()` values, optionally followed by `.strip()` with no
arguments. All fields contribute their reads, including earlier values
of repeated keys. These forms support analysis only.

### Python file contexts

A `with` block decides each context expression through the same rules
as a bare statement, binds each target for the body, and decides the
body against those bindings, in order. An `open(...)` target becomes a
file binding, so `read`, `readline` and `write` calls on it decide
against the opened path and mode; any other context expression leaves
its target unbound for file purposes. The openings and the body are
emitted as a `seq`, so every effect they carry reaches the checker.

```python
with open("data") as f:
    print(f.readline())
```

For output, the block can write a value, read nested in a payload, or
serialize a named value with `json.dump`. These are separate examples.

```python
with open("out/report.log", "a") as log:
    log.write("statistics complete\n")
```

```python
import csv
import json
rows = list(csv.DictReader(open("data")))
with open("out/report", "w") as report:
    json.dump(rows, report, indent=2)
```

Reading uses the default mode or `"r"`; writing uses `"w"` or `"a"`.
Mode spellings normalise to the effect class: `rb` and `rt` read, and
`wb`, `ab`, `x` and `xb` write, so a handle opened in any of those
spellings takes the same read or write methods. A `+` mode stays opaque.
The only optional formatting argument is an integer literal for
`indent`. Several openings share one body, and a later opening may use
an earlier handle. A handle is closed after the block, so a later use
of it stays opaque. There is no native execution plan for these
[file effects](ir-schema.md#file-contexts).

### Python frequency reports

```python
from collections import Counter
files = open("paths").read().splitlines()
print(Counter(path.split("/")[0] for path in files))
print(Counter(open("summary").read().lower().split()).most_common(5))
```

The first report counts prefixes using the same projection as the prefix
set. The generator can iterate over a name or a direct text file opened
for reading. The second counts words after reading a complete text file,
lowercasing it and splitting on whitespace. All three methods take no
arguments. Either form can use `most_common` directly on the result with
one positive integer literal. Empty counters, updates and computed limits
remain opaque. These reports have no native execution plan.

### Python line counts and predicates

The frontend recognizes a single synchronous generator in these reports.

```python
lines = open("README.md").read().splitlines()
print(sum(bool(line.strip()) for line in lines))
print(sum(1 for line in open("README.md") if "proofbox" in line))
print(all(line.strip() for line in lines))
print(any("Linux" in line for line in lines))
```

The source can be a name, a direct text `open` in default or `"r"` mode,
or a supported `splitlines()` call. The predicate must be `item.strip()`
or a literal string tested with `in item`, using the generator's own
item. The parser accepts either predicate in `all`, `any` or
`sum(bool(...))`. A count of ones can have one such filter or none.

Nested generators, other body calls, references to other variables in
the predicate and extra arguments are opaque. Assignments and generator
targets cannot rebind `sum`, `bool`, `all` or `any`. These restrictions
let the checker track a single input dependency for the whole reduction.
There is no native lowering for these reports.

### CSV and TSV reports

Consider these reports over named rows.

```python
import csv
import statistics

rows = csv.DictReader(open("out/metrics.tsv"), delimiter="\t")
print(sum(int(row["bytes"]) for row in rows))
times = list(csv.DictReader(open("out/launch.csv")))
print(min(times, key=lambda r: float(r["native"])))
print(statistics.median(float(r["native"]) for r in times))
changes = csv.reader(open("out/churn.tsv"), delimiter="\t")
print(max(changes, key=lambda r: int(r[0])))
```

The frontend records the file read, the tab delimiter and the assignment.
The sum depends on `rows`. The same rule applies to `statistics.median`,
`statistics.stdev` and the key selectors for `min` and `max`. Each applies
`int`, `float` or `len` to one field of its own row, using a literal
string key or a nonnegative integer column number. A filter, another
iterator, a default parameter or a reference to another variable makes
the program opaque.

`csv.reader` and `csv.DictReader` take a direct `open` in default mode or
`"r"` with an optional single-character literal `delimiter` on the reader.
The result can also be collected with `list` directly around the reader.
Analysis does not check table layout, field names or numeric conversions.
All of these Python reports are analysis only.

## Native operations

| Input | Supported execution |
| --- | --- |
| `echo text …`, `true`, `false` | Literal arguments for echo, no leading option. No arguments for true or false. |
| `cat [file]`, `grep pattern [file]` | One optional relative input file, no options. |
| `wc` | Zero or one of `-l`, `-c`, `-w`. |
| `print("text")` | One literal string, standalone or embedded. Python runs fixed code with the value in argv. |
| Pipeline | One input on the first stage and one optional output on the last. |

A pipeline starts with empty stdin by default. `run` returns the last
stage's exit code. Analysis covers more operations than native lowering,
including control flow, variables, and environment assignments. There is
no general shell invocation. The executor never evaluates the source text
as a Python program.
