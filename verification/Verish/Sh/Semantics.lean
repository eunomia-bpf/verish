import Verish.Core.EffectCore
import Verish.Sh.Ast
import Verish.Sh.WordDomain
import Verish.Py.Ast
import Verish.Py.Semantics

/-!
# Shell trace semantics

Concrete execution produces a list of `OsEvent`s.  A run is described by a
relation between an AST, the current directory, an environment, and the
observed event list.
-/
namespace Verish.Sh

open Verish.Py (PyAst runPy)

/-- The placeholder word the frontend leaves for a process
substitution argument: a NUL-prefixed name no script can spell, so
no real argument equals it. It stands in for a stream the
producer or consumer supplies, so it occupies the argument's own
position in every operand scan below and is skipped only when the
scan names a file. Keeping it in place means the words around it
keep the roles they would have with the substitution present. -/
def procSubstSentinel : String := "\x00procsubst"

/-- Whether `w` is exactly the placeholder word. -/
def isProcSubstWord : Word → Bool
  | .lit s => s == procSubstSentinel
  | _ => false

theorem isProcSubstWord_lit {s : String} :
    isProcSubstWord (.lit s) = (s == procSubstSentinel) := rfl

/-- Whether an evaluated argument is the placeholder. -/
def isProcSubstArg (a : String) : Bool := a == procSubstSentinel

/-- Files named by arguments (non-flag strings). -/
def filesOf (args : List String) : List String :=
  args.filter (fun a => !a.startsWith "-")

/-- Non-flag operands, skipping values of flags that take a separate argument. -/
def operandsSkipping (valFlags : List String) (args : List String) : List String :=
  match args with
  | [] => []
  | a :: rest =>
    if valFlags.contains a then
      match rest with | [] => [] | _ :: t => operandsSkipping valFlags t
    else if a.startsWith "-" then operandsSkipping valFlags rest
    else a :: operandsSkipping valFlags rest

theorem operandsSkipping_nil (valFlags : List String) : operandsSkipping valFlags [] = [] := rfl

/-- `head`/`tail` operands: skip `-n`/`-c` values. -/
def headTailFiles (args : List String) : List String :=
  operandsSkipping ["-n", "-c"] args

/-- A `grep --include`/`--exclude` pattern value: a nonempty filename
pattern, never a file.  An option-like or empty value is refused. -/
def grepFilterOk (pat : String) : Bool :=
  !pat.isEmpty && !pat.startsWith "-"

/-- `grep` filename filters: `--include`/`--exclude` in attached
(`--include=PAT`) or separate (`--include PAT`) form, repeatable and
in any position.  Every other long option is refused here, as is a
dangling flag or an option-like or empty pattern.  Words after `--`
are operands, not filters. -/
def grepFiltersOk : List String → Bool
  | [] => true
  | "--" :: _ => true
  | "--include" :: v :: rest => grepFilterOk v && grepFiltersOk rest
  | "--exclude" :: v :: rest => grepFilterOk v && grepFiltersOk rest
  | a :: rest =>
    if a == "--include" || a == "--exclude" then false
    else if a.startsWith "--include=" then grepFilterOk (a.drop 10).toString && grepFiltersOk rest
    else if a.startsWith "--exclude=" then grepFilterOk (a.drop 10).toString && grepFiltersOk rest
    else grepFiltersOk rest

/-- `grep` and `rg` options that take the next word as their value. -/
def grepValueFlags : List String := ["-e", "-f", "-m", "-A", "-B", "-C"]

/-- Drop `grep` filename filters, with their pattern values, before the
operand scan.  Words after `--` are operands, not filters, and a word
after `-e` is its pattern even if it looks like a filter. -/
def stripGrepFilters : List String → List String
  | [] => []
  | "--" :: rest => "--" :: rest
  | "--include" :: _ :: rest => stripGrepFilters rest
  | "--exclude" :: _ :: rest => stripGrepFilters rest
  | [a] => if a.startsWith "--include=" || a.startsWith "--exclude=" then [] else [a]
  | a :: v :: rest =>
    if grepValueFlags.contains a then a :: v :: stripGrepFilters rest
    else if a.startsWith "--include=" || a.startsWith "--exclude=" then
      stripGrepFilters (v :: rest)
    else a :: stripGrepFilters (v :: rest)

/-- Whether a `-e`/`-f` option occurs in position, before `--`, with
its value consumed.  Values of `-m`/`-A`/`-B`/`-C` are counts, so a
`-e` inside them is not an option. -/
def grepHasPattern : List String → Bool
  | [] => false
  | "--" :: _ => false
  | "-e" :: _ :: _ => true
  | "-f" :: _ :: _ => true
  | "-m" :: _ :: rest => grepHasPattern rest
  | "-A" :: _ :: rest => grepHasPattern rest
  | "-B" :: _ :: rest => grepHasPattern rest
  | "-C" :: _ :: rest => grepHasPattern rest
  | _ :: rest => grepHasPattern rest

/-- `grep`/`rg` file operands, scanning in position.  The value of `-e`
is a pattern, never a file, even when it looks like a flag; the value
of `-f` names a pattern file, which the gate refuses, and the values
of `-m`/`-A`/`-B`/`-C` are counts.  After `--`, the first word is the
pattern and the rest are files, unless `-e`/`-f` already supplied one,
in which case every word is a file.  With no `-e`/`-f`, the first
non-flag word is the pattern, wherever a later option may appear. -/
def grepFilesAux (hasPattern : Bool) : List String → List String
  | [] => []
  | "--" :: rest => if hasPattern then rest else rest.drop 1
  | "-e" :: _ :: rest => grepFilesAux true rest
  | "-f" :: _ :: rest => grepFilesAux true rest
  | "-m" :: _ :: rest => grepFilesAux hasPattern rest
  | "-A" :: _ :: rest => grepFilesAux hasPattern rest
  | "-B" :: _ :: rest => grepFilesAux hasPattern rest
  | "-C" :: _ :: rest => grepFilesAux hasPattern rest
  | a :: rest =>
    if a.startsWith "-" then grepFilesAux hasPattern rest
    else if hasPattern then a :: grepFilesAux hasPattern rest
    else grepFilesAux true rest

/-- `grep`/`rg` file operands.  `--include`/`--exclude` patterns name
no file, so they are stripped first.  Pattern presence is decided
over the stripped list before the operand scan, so a file operand
that precedes a later `-e` is still a file. -/
def grepFiles (args : List String) : List String :=
  let stripped := stripGrepFilters args
  grepFilesAux (grepHasPattern stripped) stripped

/-- The value of the `-t` option of `cp`/`mv`, if present. -/
def targetDir (args : List String) : Option String :=
  let rec go : List String → Option String
    | [] => none
    | a :: rest =>
      if a == "-t" then
        match rest with | [] => none | v :: _ => some v
      else go rest
  go args

/-- `cp`/`mv` operands: with `-t DEST` exactly one source, otherwise
exactly two operands. -/
def copyOperandsOk (args : List String) : Bool :=
  match targetDir args with
  | some dst => !dst.startsWith "-" && (operandsSkipping ["-t"] args).length == 1
  | none => (filesOf args).length == 2

/-- Output file of `sort -o FILE` (if present). -/
def sortOut (args : List String) : Option String :=
  let rec go : List String → Option String
    | [] => none
    | a :: rest =>
      if a == "-o" then
        match rest with | [] => none | v :: _ => if v.startsWith "-" then none else some v
      else go rest
  go args

/-- Sed file operands with `-e`/`-f`: every operand that is not a flag or a
script value, in order. -/
def sedEFiles : List String → List String
  | [] => []
  | "-e" :: _ :: rest => sedEFiles rest
  | "-f" :: _ :: rest => sedEFiles rest
  | a :: rest => if a.startsWith "-" then sedEFiles rest else a :: sedEFiles rest

/-- Sed file operands.  With `-e`/`-f` every remaining operand is a file;
otherwise the first non-flag is the script. -/
def sedFiles (args : List String) : List String :=
  if args.contains "-e" || args.contains "-f" then sedEFiles args
  else (operandsSkipping ["-e", "-f"] args).drop 1

/-- `diff` operands: skip the values of `-I`, `-D` and `-x` (separate or
attached), keep a bare `-` as an operand, and drop every other flag. -/
def diffOperands (args : List String) : List String :=
  let rec go : List String → List String
    | [] => []
    | a :: rest =>
      if a == "-I" || a == "-D" || a == "-x" then
        match rest with | [] => [] | _ :: t => go t
      else if a.startsWith "-I" || a.startsWith "-D" || a.startsWith "-x" then
        go rest
      else if a.startsWith "-" && a != "-" then go rest
      else a :: go rest
  go args

/-- Awk file operands. A leading `-F` separator (attached or separate) is
consumed with its value; the program follows, and every remaining
non-flag word is a file. The separator text is never interpreted. -/
def awkFiles : List String → List String
  | [] => []
  | "-F" :: _ :: rest => awkFiles rest
  | a :: rest => if a.startsWith "-F" && a.length > 2 then awkFiles rest
                 else rest.filter (fun b => !b.startsWith "-")

/-- A `-F` separator takes exactly one non-whitespace character. -/
def awkSepOk (v : List Char) : Bool :=
  v.length == 1 && !v.any Char.isWhitespace

/-- After the optional `-F` separator: exactly one program, then only
file operands. Any other option, or a missing program, is refused, so
the program is never read as a file operand by `awkFiles`. -/
def awkBodyOk : List String → Bool
  | [] => false
  | prog :: rest => !prog.startsWith "-" && rest.all fun b => !b.startsWith "-"

def awkOptionsOk : List String → Bool
  | [] => false
  | "-F" :: v :: rest => awkSepOk v.toList && awkBodyOk rest
  | a :: rest =>
    if a.startsWith "-F" && a.length > 2 then awkSepOk (a.toList.drop 2) && awkBodyOk rest
    else if a.startsWith "-" then false else awkBodyOk (a :: rest)

/-- Host of an http(s) URL. -/
def hostOf (u : String) : String :=
  (u.splitOn "://").drop 1 |>.headD u |>.splitOn "/" |>.headD u

/-- `find` flags whose next argument is a value, not a predicate.  The
value is consumed so a pattern such as `-name -exec` is not read as an
action.  `-printf` takes a format only and writes to stdout, like
`-print`, so its value is consumed here too and never read as a root. -/
def findValueFlags : List String :=
  ["-name", "-iname", "-path", "-ipath", "-regex", "-iregex", "-type",
   "-maxdepth", "-mindepth", "-size", "-mtime", "-atime", "-ctime",
   "-newer", "-perm", "-user", "-group", "-uid", "-gid", "-links", "-printf",
   "-regextype", "-fstype", "-newermt", "-flag"]

/-- Files whose timestamps `find` compares with. -/
def findNewerFiles : List String → List String
  | [] => []
  | a :: rest =>
    if findValueFlags.contains a then
      match rest with
      | [] => []
      | v :: t => if a == "-newer" then v :: findNewerFiles t else findNewerFiles t
    else findNewerFiles rest

/-- Working-tree paths read by `git grep`. Only a leading `--cached` keeps it
in `.git`. A revision does too, but without `--` it looks like a path, so this
is an over-approximation. Paths after `--` limit the search. Without them, or
when one is a pattern or has `:` magic, every file below the working directory
may be read. -/
def gitGrepPaths (args : List String) : List String :=
  if (args.takeWhile fun a => a.startsWith "-" && a != "-e" && a != "--").contains "--cached" then []
  else
    let paths := (args.dropWhile (· != "--")).drop 1
    if paths.isEmpty || paths.any (fun p => p.toList.any (":*?[\\".toList.contains ·)) then ["."]
    else paths

/-- Files whose committed or staged content `git show` or `git diff` prints:
the paths after `--`, the path of `REV:path`, or every file. Options that
report only names or counts print no content. -/
def gitPatchPaths (args : List String) : List String :=
  if args.any ["-s", "--stat", "--shortstat", "--numstat", "--name-only", "--name-status",
      "--dirstat=files,0"].contains then []
  else
    match (args.dropWhile (· != "--")).drop 1 with
    | [] => match args.filter (·.contains ':') with
      | [] => ["."]
      | blobs => blobs.map fun a => ":".intercalate ((a.splitOn ":").drop 1)
    | paths => paths

/-- File primaries of `test` / `[`: each names one operand to stat. -/
def testFilePrimaries : List String :=
  ["-e", "-f", "-d", "-s", "-r", "-w", "-x", "-L", "-h", "-O", "-G", "-N",
   "-b", "-c", "-p", "-S"]

/-- Two-operand file primaries of `test` / `[`: each names two operands. -/
def testFileBinaryPrimaries : List String := ["-nt", "-ot", "-ef"]

/-- Integer primaries of `test` / `[`: both operands must be integers. -/
def testIntPrimaries : List String := ["-eq", "-ne", "-lt", "-le", "-gt", "-ge"]

/-- String primaries of `test` / `[`: two arbitrary operands.  `=~` is
the `[[ ]]` regex-match primary: both operands are decided, the
pattern is never matched by the checker, and neither operand names a
file. -/
def testStringPrimaries : List String := ["=", "!=", "<", ">", "==", "=~"]

/-- `stat` file operands: skip the value of `-c` (separate or attached),
keep a bare `-` as an operand, and drop every other flag. -/
def statOperands : List String → List String
  | [] => []
  | "-c" :: _ :: rest => statOperands rest
  | a :: rest =>
    if a.startsWith "-c" && a != "-c" then statOperands rest
    else if a.startsWith "-" && a != "-" then statOperands rest
    else a :: statOperands rest

def isDigitsStr (s : String) : Bool :=
  !s.isEmpty && s.toList.all Char.isDigit

def isIntStr (s : String) : Bool :=
  match s.toList with
  | '+' :: rest | '-' :: rest => !rest.isEmpty && rest.all Char.isDigit
  | _ => isDigitsStr s

mutual
  /-- Parse one `test` / `[` primary, collecting the file operands of file
  primaries in order.  String, integer and `-t` primaries name no file.  A bare
  operand is a string test.  Dangling primaries, unknown primaries and
  non-numeric operands fail.  Fuel bounds the descent, so a deep body is
  refused. -/
  def testPrimary : Nat → List String → Option (List String × List String)
    | 0, _ => none
    | fuel + 1, [] => none
    | fuel + 1, a :: rest =>
      if a == "!" then
        testPrimary fuel rest
      else if a == "(" then
        match testExpr fuel rest with
        | some (ops, ")" :: tail) => some (ops, tail)
        | _ => none
      else if a == "=~" then
        none
      else if testFilePrimaries.contains a then
        match rest with
        | op :: tail => some ([op], tail)
        | [] => none
      else if testFileBinaryPrimaries.contains a then
        match rest with
        | op1 :: op2 :: tail => some ([op1, op2], tail)
        | _ => none
      else if testIntPrimaries.contains a then
        match rest with
        | op1 :: op2 :: tail =>
          if isIntStr op1 && isIntStr op2 then some ([], tail) else none
        | _ => none
      else if testStringPrimaries.contains a then
        match rest with
        | _ :: _ :: tail => some ([], tail)
        | _ => none
      else if a == "-t" then
        match rest with
        | fd :: tail => if isDigitsStr fd then some ([], tail) else none
        | [] => none
      else if a == "-z" || a == "-n" then
        match rest with
        | _ :: tail => some ([], tail)
        | [] => none
      else if !a.startsWith "-" then
        -- A bare operand followed by a binary primary forms that primary:
        -- `a -nt b`, `1 -eq 2`, `x = y`.
        match rest with
        | p :: op2 :: tail =>
          if testFileBinaryPrimaries.contains p then
            some ([a, op2], tail)
          else if testIntPrimaries.contains p then
            if isIntStr a && isIntStr op2 then some ([], tail) else none
          else if testStringPrimaries.contains p then
            some ([], tail)
          else some ([], rest)
        | _ => some ([], rest)
      else none

  /-- Parse a `test` / `[` expression: one primary, then any number of `-a` /
  `-o` joins each followed by another primary.  File operands are collected in
  order; an empty body or a dangling operator fails. -/
  def testExpr : Nat → List String → Option (List String × List String)
    | 0, _ => none
    | fuel + 1, args =>
      match testPrimary fuel args with
      | none => none
      | some (ops, "-a" :: tail) | some (ops, "-o" :: tail) =>
        match testExpr fuel tail with
        | none => none
        | some (ops2, rest) => some (ops ++ ops2, rest)
      | some (ops, rest) => some (ops, rest)
end

/-- Fuel for a `test` / `[` body: twice the token count plus two, enough for
one descent step per token and one join step per operator. -/
def testFuel (args : List String) : Nat := 2 * args.length + 2

/-- Whether a `test` body parses as one complete expression. -/
def testBodyOk (args : List String) : Bool :=
  match testExpr (testFuel args) args with
  | some (_, []) => true
  | _ => false

/-- Whether `cmd args` is a supported `test` / `[` expression.  `[` requires
a closing `]`; the body must parse as a complete expression. -/
def testExprOk (cmd : String) (args : List String) : Bool :=
  match cmd with
  | "test" => testBodyOk args
  | "[" =>
    match args.reverse with
    | "]" :: rest => testBodyOk rest.reverse
    | _ => false
  | _ => false

/-- File operands of a `test` / `[` expression, in order.  Only file primaries
name files.  An invalid shape yields no operands, but `testExprOk` refuses
it before any event is built. -/
def testFiles (cmd : String) (args : List String) : List String :=
  let body := match cmd with
    | "[" => match args.reverse with
      | "]" :: rest => rest.reverse
      | _ => []
    | _ => args
  match testExpr (testFuel body) body with
  | some (ops, []) => ops
  | _ => []

/-- A short-option cluster of `n`s only: `-n`, `-nn` and friends. -/
def sedNCluster (a : String) : Bool :=
  match a.toList with
  | '-' :: cs => !cs.isEmpty && cs.all (fun c => c == 'n')
  | _ => false

/-- Whether a `sed` call has the bare in-place flag `-i`. -/
def sedInPlace (args : List String) : Bool := args.contains "-i"

/-- Is one of these letters in a cluster of short options? -/
def hasShort (letters : String) (args : List String) : Bool :=
  (args.takeWhile (· != "--")).any fun a => a.startsWith "-" && !a.startsWith "--" &&
    a.toList.any letters.toList.contains

/-- A command that prints or copies the files below `paths` reads each tree.
Commands such as `ls` and `find` show only names, so they do not. -/
def treeReads (cwd : NormPath) (paths : List String) : List OsEvent :=
  (paths.filter (fun a => !isProcSubstArg a)).map fun a => .read (joinPath cwd a ++ [treeMark])

/-- Read events for operands, in their positional order. The
placeholder names a stream, not a file, so it contributes no
event while keeping the slot it occupies in the operand list. -/
def procSubstReads (cwd : NormPath) (args : List String) : List OsEvent :=
  (args.filter (fun a => !isProcSubstArg a)).map (fun a => .read (joinPath cwd a))

/-- Write events for operands, in their positional order. The
placeholder names a stream, not a file, so it contributes no
event while keeping the slot it occupies in the operand list. -/
def procSubstWrites (cwd : NormPath) (args : List String) : List OsEvent :=
  (args.filter (fun a => !isProcSubstArg a)).map (fun a => .write (joinPath cwd a))

/-- Non-flag words of `args` once the valueless `flags` are dropped,
in order, with words after `--` kept as operands. An unknown
flag-like word before `--` refuses the whole list, so a file
operand can never be mistaken for an option. -/
def nonFlagWords (flags : List String) : List String → Option (List String)
  | [] => some []
  | "--" :: rest => some rest
  | a :: rest =>
    if flags.contains a then nonFlagWords flags rest
    else if a.startsWith "-" then none
    else match nonFlagWords flags rest with
      | some tail => some (a :: tail)
      | none => none

/-- One symbolic `chmod` clause: zero or more who letters (`u`, `g`,
`o`, `a`), one operator (`+`, `-`, `=`), and permission letters
(`r`, `w`, `x`, `X`, `s`, `t`, `u`, `g`, `o`). `+` and `-` need at
least one permission letter, `=` may take none. -/
def chmodClauseOk (cs : List Char) : Bool :=
  let (_, rest) := cs.span (fun c => "ugoa".toList.contains c)
  match rest with
  | [] => false
  | op :: perms =>
    "+-=".toList.contains op &&
      perms.all (fun c => "rwxXstuugo".toList.contains c) &&
      (op == '=' || !perms.isEmpty)

/-- Split a character list on `sep`, keeping empty parts. -/
def splitChars (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: rest =>
    match splitChars sep rest with
    | [] => [[]]
    | first :: others => if c == sep then [] :: first :: others else (c :: first) :: others

/-- A `chmod` mode: one to four octal digits, or a comma-separated
list of symbolic clauses. -/
def chmodModeOk (m : String) : Bool :=
  (!m.isEmpty && m.length ≤ 4 &&
    m.toList.all (fun c => "01234567".toList.contains c)) ||
  (!m.isEmpty && (splitChars ',' m.toList).all (fun clause =>
    !clause.isEmpty && chmodClauseOk clause))

/-- A `chmod` invocation: the valueless flags `-c` and `-v` in any
position, exactly one mode, and at least one nonempty file operand.
`-R` recurses into directories whose contents the operand list does
not name, and `--reference` names a file whose mode is read, so both
stay refused. -/
def chmodOk (args : List String) : Bool :=
  match nonFlagWords ["-c", "-v"] args with
  | some (mode :: files) => chmodModeOk mode && !files.isEmpty &&
      files.all (fun f => !f.isEmpty)
  | _ => false

/-- The file operands of a gated `chmod`: every non-flag word after
the mode. -/
def chmodOperands (args : List String) : List String :=
  match nonFlagWords ["-c", "-v"] args with
  | some (_ :: files) => files
  | _ => []

/-- A `chown` owner name: nonempty, alphanumeric with `_`, `-` or
`.`, so a user or group name or a numeric id. -/
def chownNameOk (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => c.isAlphanum || c == '_' || c == '-' || c == '.')

/-- A `chown` owner specification: `user`, `user:group`, `:group` or
`user:`, with at most one colon and at least one nonempty part. -/
def chownSpecOk (s : String) : Bool :=
  match splitChars ':' s.toList with
  | [user] => chownNameOk (String.ofList user)
  | [user, group] => (user.isEmpty || chownNameOk (String.ofList user)) &&
      (group.isEmpty || chownNameOk (String.ofList group)) && !(user.isEmpty && group.isEmpty)
  | _ => false

/-- A `chown` invocation: the valueless flags `-c`, `-f` and `-v` in
any position, exactly one owner specification, and at least one
nonempty file operand. `-R` recurses into directories whose
contents the operand list does not name, and `--reference` names a
file whose ownership is read, so both stay refused. -/
def chownOk (args : List String) : Bool :=
  match nonFlagWords ["-c", "-f", "-v"] args with
  | some (spec :: files) => chownSpecOk spec && !files.isEmpty &&
      files.all (fun f => !f.isEmpty)
  | _ => false

/-- The file operands of a gated `chown`: every non-flag word after
the owner specification. -/
def chownOperands (args : List String) : List String :=
  match nonFlagWords ["-c", "-f", "-v"] args with
  | some (_ :: files) => files
  | _ => []

/-- Events of a tool with an audited specification. -/
def cmdEventsList (cwd : NormPath) (cmd : String) (args : List String) : List OsEvent :=
  let files := filesOf args
  match cmd with
  | "echo" | "printf" | "true" | "false" | "pwd" | ":" | "set" | "unset" | "read"
  | "mapfile" | "readarray" | "export" | "declare" | "local" | "readonly" | "typeset"
  | "wait" | "jobs" | "disown" | "shift" | "type" | "hash" | "fg" | "bg" | "suspend" | "umask" | "ulimit"
  | "dirs"
  | "caller" | "help" | "shopt" | "enable" | "bind" | "fc" | "logout" | "trap"
  | "alias" | "unalias" | "history" | "times" | "getopts" | "kill" => []
  | "cat" | "wc" =>
    procSubstReads cwd files
  | "cut" =>
    procSubstReads cwd (operandsSkipping ["-d", "-b", "-c", "-f", "--output-delimiter"] args)
  | "sort" =>
    let ins := operandsSkipping ["-k", "-t", "-o", "-S", "-T", "--key", "--field-separator"] args
    procSubstReads cwd ins ++
      (match sortOut args with
       | some o =>
         if isProcSubstArg o then [] else
           [.write (joinPath cwd o)] ++
             (ins.filter (fun a => !isProcSubstArg a)).map (fun a => .flow (joinPath cwd a) (joinPath cwd o))
       | none => [])
  | "uniq" =>
    let ins := operandsSkipping ["-f", "-s", "-w"] args
    match ins with
    | [] => []
    | [a] => procSubstReads cwd [a]
    | a :: b :: _ =>
      (if isProcSubstArg a then [] else [.read (joinPath cwd a)]) ++
        (if isProcSubstArg b then [] else [.write (joinPath cwd b)] ++
          (if isProcSubstArg a then [] else [.flow (joinPath cwd a) (joinPath cwd b)]))
  | "head" | "tail" =>
    procSubstReads cwd (headTailFiles args)
  | "grep" =>
    procSubstReads cwd (grepFiles args) ++
      (if hasShort "rR" args then treeReads cwd (grepFiles args) else [])
  | "rg" =>
    -- `--files` takes no pattern, so every non-flag operand is a
    -- directory or file to list.
    if args.contains "--files" then
      procSubstReads cwd (args.filter (fun a => !a.startsWith "-"))
    else
      procSubstReads cwd (grepFiles args) ++ treeReads cwd (grepFiles args)
  | "tr" =>
    let ops := operandsSkipping [] args
    let rest := if args.contains "-d" || args.contains "--delete" then ops.drop 1 else ops.drop 2
    procSubstReads cwd rest
  | "ls" =>
    let fs := filesOf args
    if fs.isEmpty then [.read cwd] else procSubstReads cwd fs
  | "sed" =>
    let rest := sedFiles args
    procSubstReads cwd rest ++
      (if sedInPlace args then procSubstWrites cwd rest else [])
  | "awk" =>
    procSubstReads cwd (awkFiles args)
  | "find" =>
    let roots := operandsSkipping findValueFlags args
    procSubstReads cwd (roots ++ findNewerFiles args) ++
      (if args.contains "-delete" then
        (roots.filter (fun r => !isProcSubstArg r)).map (fun r => .delete (joinPath cwd r)) else [])
  | "cp" | "mv" =>
    let operands := match targetDir args with
      | some dst => operandsSkipping ["-t"] args ++ [dst]
      | none => files
    match operands with
    | [s, d] =>
      (if isProcSubstArg s then [] else [.read (joinPath cwd s)]) ++
        (if isProcSubstArg d then [] else [.write (joinPath cwd d)] ++
          (if isProcSubstArg s then [] else [.flow (joinPath cwd s) (joinPath cwd d)])) ++
        (if cmd == "mv" && !isProcSubstArg s then [.delete (joinPath cwd s)] else []) ++
        (if !isProcSubstArg s && (cmd == "mv" || hasShort "rRa" args) then
          treeReads cwd [s] ++
            (if isProcSubstArg d then [] else
              [.flow (joinPath cwd s ++ [treeMark]) (joinPath cwd d)]) else [])
    | _ => []
  | "rm" => (files.filter (fun a => !isProcSubstArg a)).map (fun a => .delete (joinPath cwd a))
  | "mkdir" =>
    procSubstWrites cwd (operandsSkipping ["-m"] args)
  | "tee" =>
    -- Copies stdin to each file operand. A pipeline join supplies
    -- the flow from an upstream read; an input redirection adds
    -- its own read through `simpleEvents`.
    procSubstWrites cwd (operandsSkipping [] args)
  | "touch" =>
    -- Updates timestamps or creates each named file.
    procSubstWrites cwd (operandsSkipping ["-d", "-t"] args)
  | "chmod" | "chown" =>
    -- Changes metadata of exactly the named operands: no read, and
    -- the mode or owner specification names no file.
    procSubstWrites cwd (if cmd == "chmod" then chmodOperands args else chownOperands args)
  | "base64" | "od" | "xxd" | "nl" =>
    -- Stdin filters: each reads only its file operands; value-taking
    -- options (`-w`, `-j`, `-s`, `-n`, …) name no file. A bare `-`
    -- is stdin, which names no file.
    (operandsSkipping (match cmd with
      | "base64" => ["-w"]
      | "od" => ["-j", "-N", "-A", "-t"]
      | "xxd" => ["-s", "-l", "-g", "-c", "-o", "-R"]
      | _ => ["-b", "-d", "-f", "-h", "-i", "-l", "-n", "-s", "-v", "-w"]) args)
    |> procSubstReads cwd
  | "git" =>
    let gitDir := cwd ++ [".git"]
    match args with
    | [] => [OsEvent.read gitDir]
    | "add" :: rest =>
      [OsEvent.read gitDir, OsEvent.write gitDir] ++
        procSubstReads cwd rest
    | sub :: rest =>
      let fs := rest.filter (fun a => !a.startsWith "-")
      if sub == "commit" then
        let paths := operandsSkipping ["-m", "--message", "-F", "--file", "-C",
          "--reuse-message", "--author", "--date"] rest
        [OsEvent.read gitDir, OsEvent.write gitDir] ++
          paths.map (fun a => OsEvent.read (joinPath cwd a))
      else if sub == "checkout" || sub == "reset" || sub == "restore" then
        [OsEvent.read gitDir, OsEvent.write gitDir, OsEvent.write cwd]
      else if sub == "clean" then
        [OsEvent.read gitDir, OsEvent.read cwd, OsEvent.delete cwd]
      else if sub == "rm" then
        [OsEvent.read gitDir, OsEvent.write gitDir] ++
          (fs.filter (fun a => !isProcSubstArg a)).map (fun a => OsEvent.delete (joinPath cwd a))
      else if sub == "mv" then
        match fs with
        | a :: b :: _ =>
          [OsEvent.read gitDir, OsEvent.write gitDir] ++ procSubstReads cwd [a] ++ procSubstWrites cwd [b] ++
            (if isProcSubstArg a || isProcSubstArg b then [] else
              [.flow (joinPath cwd a) (joinPath cwd b)])
        | _ => [OsEvent.read gitDir, OsEvent.write gitDir]
      else if sub == "push" then
        [OsEvent.read gitDir, OsEvent.net "git"]
      else if sub == "grep" then
        OsEvent.read gitDir :: (gitGrepPaths rest).map (fun a => OsEvent.read (joinPath cwd a)) ++
          treeReads cwd (gitGrepPaths rest)
      else if sub == "show" || sub == "diff" then
        -- The content comes from `.git`, so the files themselves are not read.
        OsEvent.read gitDir :: (gitPatchPaths rest).map fun a =>
          .flow (joinPath cwd a ++ [treeMark]) ["__stdout__"]
      else if sub == "describe" && rest.any (·.startsWith "--dirty") then
        -- `--dirty` compares tracked files and refreshes the index.
        [OsEvent.read gitDir, OsEvent.write gitDir, OsEvent.read cwd]
      else
        [OsEvent.read gitDir]
  | "curl" | "wget" =>
    (args.filter (fun a => a.startsWith "http")).map (fun u => .net (hostOf u))
  | "python3" | "python" =>
    match args with
    | ["-m", "json.tool", file] => procSubstReads cwd [file]
    | _ => []
  | "cmp" =>
    let fs := filesOf args
    match fs with
    | a :: b :: _ => procSubstReads cwd [a, b]
    | fs => procSubstReads cwd fs
  | "comm" =>
    let fs := filesOf args
    match fs with
    | a :: b :: _ => procSubstReads cwd [a, b]
    | fs => procSubstReads cwd fs
  | "du" =>
    procSubstReads cwd (operandsSkipping ["-d", "--max-depth", "-B", "--block-size", "-t", "--threshold"]
      args)
  | "diff" =>
    -- GNU diff reads its one or two operands (a single operand is
    -- compared with stdin, which names no file). The `-D` labels are
    -- not files, but `--output` names the destination, so it is
    -- refused in `toolOptionsOk`.
    match diffOperands args with
    | [] => []
    | [a] => procSubstReads cwd [a]
    | a :: b :: _ =>
      -- `diff` also compares the files in two directories.
      procSubstReads cwd [a, b] ++
        treeReads cwd ([a, b].filter (· != "-"))
  | "sha256sum" | "md5sum" | "sha1sum" =>
    let fs := args.filter (fun a => !a.startsWith "-")
    procSubstReads cwd fs
  -- Path/name inspection. `basename` and `dirname` are pure string
  -- operations: no file is opened. The others read exactly their path
  -- operands. `realpath`/`readlink` keep the first operand even under
  -- `-m`/`-s`, which need no access, so the read is an over-approximation
  -- of what those flags do. `stat -c` takes a format, not a file; its
  -- value is consumed by `statOperands`. `file` reads only its file
  -- operands: `-f` names a list file and `-m` a magic file, so both
  -- stay refused in `toolOptionsOk`.
  | "basename" | "dirname" => []
  | "realpath" | "readlink" => procSubstReads cwd (filesOf args)
  | "stat" => procSubstReads cwd (statOperands args)
  | "file" => procSubstReads cwd (filesOf args)
  | "test" | "[" =>
    procSubstReads cwd (testFiles cmd args)
  | "c_filter" =>
    -- The project's own verified filter utility
    -- (`tools/c-filter/verification/Cfilter/FilterProof.lean`): it filters a
    -- line stream by a prefix byte, reading the file operands (or stdin) and
    -- emitting filtered lines on stdout (flow added by `simpleEvents`).
    files.map (fun a => .read (joinPath cwd a))
  | _ => []

/-- A cluster of short options.  A letter in `joined` takes the nonempty rest
of the cluster as its value. -/
def clusterOk (plain joined : String) : List Char → Bool
  | [] => true
  | c :: cs => (plain.contains c && clusterOk plain joined cs) ||
      (joined.contains c && !cs.isEmpty)

/-- A separate option value.  One that looks like an option is refused, because
the operand functions above could read it as one.  `-5` and `-` are plain values,
except as the output file of `sort -o`. -/
def valueOk (flag : Char) (v : String) : Bool :=
  match v.toList with
  | '-' :: rest => flag != 'o' && (match rest with | [] => true | d :: _ => d.isDigit)
  | _ => true

/-- Accept only options whose file effects the specification describes: letters
without a value (`plain`), with a separate value (`apart`) or with an attached
one (`joined`).  Long options are refused, and so is a file named like an option
after `--`.  `dash` permits `-` as an operand. -/
def optionsOk (plain apart joined : String) (dash : Bool) : List String → Bool
  | [] => true
  | a :: rest =>
    if a == "--" then rest.all fun b => !b.startsWith "-" || (dash && b == "-") else
    match a.toList with
    | ['-'] => dash && optionsOk plain apart joined dash rest
    | ['-', c] =>
      if apart.contains c then
        match rest with
        | [] => false
        | v :: t => valueOk c v && optionsOk plain apart joined dash t
      else plain.contains c && optionsOk plain apart joined dash rest
    | '-' :: cs => clusterOk plain joined cs && optionsOk plain apart joined dash rest
    | _ => optionsOk plain apart joined dash rest

/-- `grep`/`rg` options, in position.  The value of `-e` is a pattern,
so it is accepted in any form, including one that looks like a flag;
the values of `-m`/`-A`/`-B`/`-C` must be plain or numeric, and `-f`
stays refused because it names a file.  After `--`, the first word is
the pattern unless `-e` already supplied one, and the rest are files,
so only a dash-leading file stays refused. -/
def grepOptionsOk (plain : String) (hasPattern : Bool) : List String → Bool
  | [] => true
  | ["-e"] | ["-f"] | ["-m"] | ["-A"] | ["-B"] | ["-C"] => false
  | "--" :: rest =>
    match rest with
    | [] => false
    | _ :: files =>
      (if hasPattern then rest else files).all fun b => !b.startsWith "-"
  | "-e" :: _ :: rest => grepOptionsOk plain true rest
  | "-f" :: _ :: _ => false
  | "-m" :: v :: rest => valueOk 'm' v && grepOptionsOk plain hasPattern rest
  | "-A" :: v :: rest => valueOk 'A' v && grepOptionsOk plain hasPattern rest
  | "-B" :: v :: rest => valueOk 'B' v && grepOptionsOk plain hasPattern rest
  | "-C" :: v :: rest => valueOk 'C' v && grepOptionsOk plain hasPattern rest
  | a :: rest =>
    if a.startsWith "--" then false
    else match a.toList with
      | ['-'] => false
      | ['-', c] => plain.contains c && grepOptionsOk plain hasPattern rest
      | '-' :: cs => clusterOk plain "ABCm" cs && grepOptionsOk plain hasPattern rest
      | _ => grepOptionsOk plain hasPattern rest

/-- `find` actions the specification does not describe: commands run per
matched path (`-exec`, `-execdir`, `-ok`, `-okdir`) and actions writing a
named file (`-fprintf`, `-fls`, `-fprint0`).  These are refused; the
predicates the model does describe (`-print`, `-ls`, `-prune`, `-delete`,
and `-printf`, whose format writes to stdout; `-print0` likewise writes
names to stdout, and `-empty`, `-depth` and `-quit` only shape the
traversal) stay.  A missing value for a predicate or `-printf` is
refused too. -/
def findActionOk : List String → Bool
  | [] => true
  | "--" :: _ => true
  | a :: rest =>
    if a ∈ ["-exec", "-execdir", "-ok", "-okdir", "-fprintf", "-fls", "-fprint0"] then
      false
    else if findValueFlags.contains a then
      match rest with
      | [] => false
      | _ :: t => findActionOk t
    else findActionOk rest

/-- `curl` options whose effects the model describes: no options at all,
only valueless flags, and `http`/`https` URLs.  Output, data, config and
resume flags name files the model would never record, and a bare host
operand produces no event at all, so both are refused.  So is `-L`, since
the server chooses the hosts it contacts.  `wget` is refused
outright: it writes a local file named from the URL by default, which the
model does not describe. -/
def fetchPlainFlags : String := "sSkiIjvq46#N"

def isHttpUrl (u : String) : Bool :=
  u.startsWith "http://" || u.startsWith "https://"

def fetchOptionsOk : List String → Bool
  | [] => true
  | a :: rest =>
    if a == "--" then rest.all isHttpUrl
    else if isHttpUrl a then fetchOptionsOk rest
    else if a.startsWith "--" then false
    else match a.toList with
      | '-' :: cs => !cs.isEmpty && cs.all (fun c => fetchPlainFlags.contains c) &&
          fetchOptionsOk rest
      | _ => false

/-- The text after the next unescaped `/`.  A bracket is refused, because tools
disagree on a `/` inside one, and so is a newline, which could start another
command. -/
def sedSegment : List Char → Option (List Char)
  | [] => none
  | '/' :: cs => some cs
  | '\\' :: c :: cs => if c == '/' || c == '\n' then none else sedSegment cs
  | c :: cs => if c == '\\' || c == '[' || c == '\n' then none else sedSegment cs

/-- The text after one address: a line number, `$` or `/regex/`. -/
def sedAddress : List Char → Option (List Char)
  | '/' :: cs => sedSegment cs
  | '$' :: cs => some cs
  | c :: cs => if c.isDigit then some (cs.dropWhile Char.isDigit) else none
  | [] => none

/-- One print, delete or substitute command, with at most two addresses.  Other
commands and flags can name files (`r`, `w`) or run programs (`e`). -/
def sedScriptOk (script : String) : Bool :=
  let command : List Char → Bool
    | ['p'] | ['d'] => true
    | 's' :: '/' :: cs =>
      match (sedSegment cs).bind sedSegment with
      | some flags => flags.all fun c => c == 'g' || c == 'p'
      | none => false
    | _ => false
  let cs := script.toList
  match sedAddress cs with
  | none => command cs
  | some (',' :: rest) => (sedAddress rest).any command
  | some rest => command rest

/-- A `sed` argument list whose flags only name effects the model
describes: a bare `-i`, `-n` clusters, `-e` scripts and plain
operands. An `i` after `e` is `sed`'s `-escript` form, and the text
after `-i` is the suffix of a backup file, also in `-in`, so those
stay refused. -/
def sedInPlaceOk : List String → Bool
  | [] => true
  | a :: rest =>
    if a == "-i" then sedInPlaceOk rest
    else if a == "-e" then
      match rest with
      | [] => false
      | _ :: t => sedInPlaceOk t
    else if a == "--" then rest.all fun b => !b.startsWith "-" || b == "-"
    else if a.startsWith "--" then false
    else if a.startsWith "-" && a.length > 1 then sedNCluster a && sedInPlaceOk rest
    else sedInPlaceOk rest

/-- The scripts of a `sed` call, split from the files as in `sedFiles`. -/
def sedScripts : List String → List String
  | [] => []
  | "-e" :: script :: rest => script :: sedScripts rest
  | _ :: rest => sedScripts rest

def sedScriptsOf (args : List String) : List String :=
  if args.contains "-e" then sedScripts args else (args.filter (!·.startsWith "-")).take 1


/-- Options of the tools whose arguments the shell frontend passes on unchecked.
`grep` and `uniq` give operands a meaning by position, so `-` is refused there.
Recursive `grep`, and `rg`, search the working directory without an operand.

The `set` forms the specification describes are clusters of `e`, `u`,
`f` or `x` under `-` or `+`, and `-o`/`+o` with the `pipefail` name.
No other `set` form has a described effect: positional parameters,
`--`, and other `-o` names stay refused. -/
def setRestOk : List String → Bool
  | [] => true
  | "-o" :: name :: rest =>
    name == "pipefail" && setRestOk rest
  | "+o" :: name :: rest =>
    name == "pipefail" && setRestOk rest
  | a :: rest =>
    match a.toList with
    | '-' :: cs => clusterOk "eufx" "" cs && setRestOk rest
    | '+' :: cs => clusterOk "eufx" "" cs && setRestOk rest
    | _ => false

/-- A `set` invocation: at least one option word, all in `setRestOk`. -/
def setOk (args : List String) : Bool := !args.isEmpty && setRestOk args

/-- A shell variable name: a letter or `_`, then letters, digits or `_`. -/
def isName (s : String) : Bool :=
  match s.toList with
  | c :: cs => (c.isAlpha || c == '_') && cs.all fun c => c.isAlpha || c.isDigit || c == '_'
  | [] => false

/-- `read` option shape: `-r` and `-s` take no value, and the
remaining words are plain identifiers. A value-taking flag (`-a`,
`-d`, `-e`, `-n`, `-N`, `-p`, `-t`, `-u`) or an unknown flag stays
refused: those name state the model does not track. `read` binds
variables from stdin only, so it reports no events of its own. -/
def readOk : List String → Bool
  | [] => false
  | "-r" :: rest => !rest.isEmpty && readOk rest
  | "-s" :: rest => !rest.isEmpty && readOk rest
  | a :: rest =>
    if a.startsWith "-" then false
    else isName a && (rest.isEmpty || readOk rest)

/-- `mapfile`/`readarray` option shape: the valueless flags `-r` and
`-t` and exactly one literal array name. Every other flag takes a
value that changes what is read (`-d`, `-n`, `-O`, `-s`, `-u`) or
names a callback (`-C`, `-c`) that can run commands, so those
forms stay refused. The builtin consumes stdin and binds one
array, which the checker does not track, so it reports no events
of its own. -/
def mapfileOk : List String → Bool
  | [] => false
  | "-r" :: rest => mapfileOk rest
  | "-t" :: rest => mapfileOk rest
  | [a] => isName a
  | _ => false

/-- A `printf` invocation: either a plain format word (anything that
does not start with `-`, plus the `--` end-of-options marker) with
arbitrary operands, or a `-v NAME` / `-vNAME` binding of one plain
identifier, followed by a format and operands. A subscripted name
(`a[0]`, `a[$(id)]`) fails `isName`, and every other leading flag
stays refused, so the binding never names a subscript the model
does not track. The binding itself reports no events, like `read`. -/
def printfOk : List String → Bool
  | [] => false
  | "-v" :: name :: _ => isName name
  | (a :: _) =>
      match a.toList with
      | '-' :: 'v' :: cs => !cs.isEmpty && isName (String.ofList cs)
      | _ :: _ => !a.startsWith "-" || a == "--"
      | [] => false

/-- An `unset` invocation: at least one argument, each a literal variable
name, with `-v` (the default variable form) allowed anywhere. `-f`
(functions) and `-n` (namerefs) name state the checker does not model,
so they stay refused, as do any other flag-like words. -/
def unsetOk : List String → Bool
  | [] => false
  | "-v" :: rest => !rest.isEmpty && unsetOk rest
  | a :: rest =>
    if a.startsWith "-" then false else isName a && (rest.isEmpty || unsetOk rest)

/-- `umask` with no argument prints the mask and with one octal argument
sets it; both only touch shell state and name no file. A symbolic
mode (`u=rwx,go=rx`) is a different spelling of the same state and
stays refused, as does any second argument or a non-octal word. -/
def umaskOk (args : List String) : Bool :=
  match args with
  | [] => true
  | [a] => !a.isEmpty && a.toList.all fun c => "01234567".toList.contains c
  | _ => false

/-- Arguments of `wait`, `jobs`, `disown`, `fg` and `bg`: job or process ids
and the given options. `jobs -x` runs a command and `wait -p` sets a
variable. `fg` and `bg` take a job id only, so any flag stays refused. -/
def jobArgsOk (options : List String) (args : List String) : Bool :=
  args.all fun a => options.contains a || isDigitsStr a ||
    ["%%", "%+", "%-"].contains a || (a.startsWith "%" && isDigitsStr (a.drop 1).toString)

/-- Arguments of `suspend`: at most one signal name, a sign-prefixed
number, or a bare number. It only stops the current shell, so it
reports no events of its own. -/
def suspendOk : List String → Bool
  | [] => true
  | [a] => isDigitsStr a || match a.toList with
      | '-' :: rest | '+' :: rest => isDigitsStr (String.ofList rest)
      | _ => isName a
  | _ => false

/-- A `caller` report: no argument, or one decimal frame level.
It only names the call frame that invoked the current function;
the frame number is shell state the model does not track. -/
def callerOk : List String → Bool
  | [] => true
  | [a] => isDigitsStr a
  | _ => false

/-- A `help` report: no argument, or one literal name. It prints
help text for a builtin; the name selects which text, never a
file. -/
def helpOk : List String → Bool
  | [] => true
  | [a] => !a.isEmpty && !a.startsWith "-"
  | _ => false

/-- A `shopt` query: no argument, `-p` (print every option in a
re-sourceable form), `-o` (list the `set`-style option names)
or `-o name` (report only whether one is set), or `-q name`
(report only whether one option is set). `-s` and `-u` set
options, and any extra operand or flag-like name stays refused. -/
def shoptOk : List String → Bool
  | [] => true
  | ["-p"] => true
  | ["-o"] => true
  | ["-o", a] => !a.isEmpty && !a.startsWith "-"
  | ["-q", a] => !a.isEmpty && !a.startsWith "-"
  | _ => false

/-- An `enable` report: no argument, `-p` (list every builtin
with its state) or `-a` (list every loadable builtin name).
The forms that enable, disable or delete a builtin (`enable
NAME`, `-n`, `-d`, `-f`) change which names resolve, and a
`-f` form reads a file, so all stay refused, as do extra
operands. -/
def enableOk : List String → Bool
  | [] => true
  | ["-p"] => true
  | ["-a"] => true
  | _ => false

/-- A `trap` report: `-p` (list every trap, or the one for a
single signal name or number) or `-l` (list the signal names
and numbers). Installing a handler, deleting one with an
empty-string action, or any other flag installs a command
that runs on a later signal, so all stay refused, as do extra
operands and flag-like signal names. -/
def trapOk : List String → Bool
  | ["-p"] => true
  | ["-p", a] => !a.isEmpty && !a.startsWith "-"
  | ["-l"] => true
  | _ => false

/-- A `bind` report: no argument (print the current bindings),
`-l` (list variable names), `-p` (print bindings), `-q` (list
keymap names), `-V` (print the readline version) or `-v name`
(print one readline variable's value). The forms that install
bindings, prompts, suffixes, macros, keymaps or commands, or
that read or write a file (`-P`, `-S`, `-U`, `-W`, `-X`, `-m`,
`-f`, `-F`, `-r`, `-s`, `-w`, `-x`) change readline state the
model does not track and stay refused, as do flag-like values
and extra operands. -/
def bindOk : List String → Bool
  | [] => true
  | ["-l"] | ["-p"] | ["-q"] | ["-V"] => true
  | ["-v", a] => !a.isEmpty && !a.startsWith "-"
  | _ => false

/-- An `fc` report: `-l` alone, or `-l` with one or two decimal
line numbers, lists history entries from the in-memory list. A
bare `fc` and a single decimal operand edit a history entry in
an editor, and the forms that read or write the history file
(`-e`, `-r`, `-w`) run a program or open a file, so all stay
refused, as do flag-like operands and extra words. -/
def fcOk : List String → Bool
  | ["-l"] => true
  | ["-l", a] => isDigitsStr a
  | ["-l", a, b] => isDigitsStr a && isDigitsStr b
  | _ => false

/-- A `logout` form: no argument, or one decimal status. It only
ends the current login shell; any other word stays refused. -/
def logoutOk : List String → Bool
  | [] => true
  | [a] => isDigitsStr a
  | _ => false

/-- A `times` report: no argument. It only prints the current
shell's and its children's process times; any argument stays
refused. -/
def timesOk : List String → Bool
  | [] => true
  | _ => false

/-- A `kill` listing: `-l` or `-L` alone prints the fixed signal
name/number table. Every other form sends a signal to a process
or job, so it stays refused, as does `-l` with a signal operand,
which names one signal for lookup. -/
def killOk : List String → Bool
  | ["-l"] | ["-L"] => true
  | _ => false

/-- A `getopts` shape: `getopts OPTSTRING NAME` or
`getopts -n PROG OPTSTRING NAME`. The optstring is a nonempty
string of option letters and digits with `:` and `?` markers
and at least one option; the bound name is a plain identifier.
`getopts` binds only `NAME`, `OPTARG` and `OPTIND`, consumes no
stdin and opens no file, so it reports no events. A bad
optstring, a flag-like or non-identifier name, a `-n` without a
program name, or any other shape stays refused. -/
def getoptsSpecOk (spec : String) : Bool :=
  !spec.isEmpty &&
    spec.toList.all (fun c => c.isAlphanum || c == ':' || c == '?') &&
    spec.toList.any Char.isAlphanum

def getoptsOk : List String → Bool
  | [spec, name] => getoptsSpecOk spec && isName name
  | ["-n", prog, spec, name] =>
      !prog.isEmpty && !prog.startsWith "-" && getoptsSpecOk spec && isName name
  | _ => false

/-- An `alias` report: no argument, `-p` (list every alias), or
one name without `=` (print that one alias). A `name=value` word
defines an alias, and any other flag-like word or extra operand
stays refused. -/
def aliasOk : List String → Bool
  | [] => true
  | ["-p"] => true
  | [a] => !a.isEmpty && !a.startsWith "-" && !a.contains '='
  | _ => false

/-- A `unalias` form: `-a` alone clears the whole alias table, or
one or more alias names with no `=`. `unalias` only drops entries
from the shell's alias table, which the checker does not track,
so it reports no events. `-v`/`--` forms, `name=value` words,
flag-like words and dynamic words stay refused. -/
def unaliasOk : List String → Bool
  | ["-a"] => true
  | a :: rest => !a.isEmpty && !a.startsWith "-" && !a.contains '=' &&
      (rest.isEmpty || unaliasOk rest)
  | _ => false

/-- Words after `history -p`: every word must be nonempty and
not flag-like, or it would name a different option instead. -/
def historyArgsOk : List String → Bool
  | [] => true
  | a :: rest => !a.isEmpty && !a.startsWith "-" && historyArgsOk rest

/-- A `history` report: no argument, one decimal count (list the
last that many entries), or `-p` with one or more words (expand
them and print the result without storing it). `-c` and `-d`
clear or delete entries, and `-a`/`-n`/`-r`/`-w` read or write
the history file, so all stay refused, as does `-s`, which
appends to the list, and any other flag-like word or extra
operand. -/
def historyOk : List String → Bool
  | [] => true
  | [a] => isDigitsStr a
  | "-p" :: a :: rest => !a.isEmpty && !a.startsWith "-" && historyArgsOk rest
  | _ => false

/-- A `ulimit` resource flag: `-` followed by one letter naming a
limit the shell reports. A clustered form stays refused. -/
def ulimitResourceOk (a : String) : Bool :=
  match a.toList with
  | '-' :: c :: [] => "abcdefilmnpqrstuvx".contains c
  | _ => false

/-- A `ulimit` limit value: a non-negative number, or the words
`unlimited`, `hard` and `soft`. -/
def ulimitValueOk (a : String) : Bool :=
  isDigitsStr a || ["unlimited", "hard", "soft"].contains a

/-- `ulimit` arguments: mode flags `-H`, `-S` and `-h` in any
number, at most one resource flag and at most one limit value.
A bare `ulimit` prints every limit. Unknown letters, other
flags, a negative or non-numeric value and extra operands stay
refused. -/
def ulimitOk : List String → Bool
  | [] => true
  | "-H" :: rest => ulimitOk rest
  | "-S" :: rest => ulimitOk rest
  | "-h" :: rest => ulimitOk rest
  | a :: rest =>
    if ulimitResourceOk a then
      match rest with
      | [] => true
      | [v] => ulimitValueOk v
      | _ => false
    else if ulimitValueOk a then rest.isEmpty
    else false

/-- Arguments of `shift`: at most one bare non-negative decimal
count, or none. A signed or non-numeric word names a count the
shell would reject, and any other word would be a second
argument, so both stay refused. -/
def shiftOk : List String → Bool
  | [] => true
  | [a] => isDigitsStr a
  | _ => false

/-- `type` only reports where a name would be found, so it opens no
file. At least one name is required: a bare flag form lists aliases
or functions, which the model does not track. Only the report forms
(`-a`, `-t`, `-f`, `-p`, `-P` and their long names) are accepted;
any other flag-like word stays refused. -/
def typeArgsOk : List String → Bool
  | [] => false
  | a :: rest =>
    if a.startsWith "-" && a != "-" then
      (["-a", "-t", "-f", "-p", "-P", "-all", "-type", "-force", "-path", "-allpaths"].contains a)
        && typeArgsOk rest
    else rest.isEmpty || typeArgsOk rest

/-- `dirs` with no argument lists the directory stack, and `-v`
(numbered) and `-l` (long form), in any cluster such as `-vl`,
only change how the stack is printed: neither opens a file nor
changes the current directory. `dirs -c` clears the stack,
`dirs -p` prints with a separator, `dirs -n` takes a stack
index, and a bare index or `+index` selects one entry, so all
stay refused, as does any other flag or dynamic word. -/
def dirsOk : List String → Bool
  | [] => true
  | a :: rest =>
    match a.toList with
    | '-' :: cs => !cs.isEmpty && cs.all (fun c => c == 'v' || c == 'l') && dirsOk rest
    | _ => false

/-- `hash` with no arguments only prints the command table, and
`hash -r` only forgets it: neither opens a file. `hash -d` deletes
one table entry, which changes later resolution, and `hash -p`
adds an entry, so both stay refused, as does any flag-like word
and any argument with no effect on the table. A plain word is a
name to hash, which resolves once and records the result; that
record is shell state the checker does not track, and a name that
resolves to a file is found through the PATH the shell already
searched, so no event is added. -/
def hashArgsOk : List String → Bool
  | [] => true
  | "-r" :: rest => hashArgsOk rest
  | a :: rest => !a.startsWith "-" && (rest.isEmpty || hashArgsOk rest)

/-- Whether a declaration-flag cluster names a listing (`-p`,
`-P`, `-f` or `-F`), possibly with valueless attributes. -/
def declListingFlag (a : String) : Bool :=
  match a.toList with
  | '-' :: rest => !rest.isEmpty && rest.any (fun c => "pPfF".toList.contains c)
  | _ => false

/-- Whether a declaration-flag cluster may appear in a listing
form: valueless attributes and listing letters only, so `-u`
and the length-taking `-L`/`-R` stay refused. -/
def declListingOk (a : String) : Bool :=
  match a.toList with
  | '-' :: rest => !rest.isEmpty && rest.all (fun c => "ainrxgpPfF".toList.contains c)
  | _ => false

/-- Declaration shape shared by `export`, `declare`, `local`,
`readonly` and `typeset`. A leading `-` flag cluster naming a
listing (`-p`, `-P`, `-f` or `-F`) switches the whole
invocation to the print-only form: only listing clusters
follow, and every operand is a plain identifier — a `name=value`
word would bind, and a subscript is not a name. Otherwise,
valueless attribute flags as single `-`/`+` clusters over `a`,
`i`, `n`, `r`, `x` and `g` precede at least one operand that is
a plain identifier or a literal `name=value` word. `-u` names
a nameref target and `-L`/`-R` take a length, so all stay
refused, as do array subscripts and unknown flags. The builtin
binds or reports shell state only, which the checker does not
track, so it reports no events of its own. -/
def declOk : List String → Bool
  | [] => false
  | a :: rest =>
    if declListingFlag a then
      declListingOk a &&
        (rest.dropWhile (fun w => declListingOk w)).all
          (fun w => !w.toList.contains '=' && isName w)
    else if a.startsWith "-" || a.startsWith "+" then
      let letters := a.toList.drop 1
      !letters.isEmpty && letters.all (fun c => "ainrxg".toList.contains c)
        && declOk rest
    else
      -- The operand's name is the text before the first `=`
      -- (the whole word when there is none). A subscript
      -- (`arr[0]`) then fails `isName`.
      match a.toList with
      | _ :: _ => isName (String.ofList (a.toList.takeWhile (· != '='))) &&
          (rest.isEmpty || declOk rest)
      | [] => false

def toolOptionsOk (cmd : String) (args : List String) : Bool :=
  match cmd with
  | ":" => true
  | "set" => setOk args
  | "unset" => unsetOk args
  | "read" => readOk args
  | "printf" => printfOk args
  | "mapfile" | "readarray" => mapfileOk args
  | "export" | "declare" | "local" | "readonly" | "typeset" => declOk args
  | "wait" => jobArgsOk ["-n", "-f"] args
  | "jobs" => jobArgsOk ["-l", "-n", "-p", "-r", "-s"] args
  | "disown" => jobArgsOk ["-a", "-h", "-r"] args
  | "fg" | "bg" => jobArgsOk [] args
  | "suspend" => suspendOk args
  | "umask" => umaskOk args
  | "ulimit" => ulimitOk args
  | "caller" => callerOk args
  | "help" => helpOk args
  | "shopt" => shoptOk args
  | "enable" => enableOk args
  | "trap" => trapOk args
  | "bind" => bindOk args
  | "fc" => fcOk args
  | "logout" => logoutOk args
  | "alias" => aliasOk args
  | "getopts" => getoptsOk args
  | "times" => timesOk args
  | "kill" => killOk args
  | "unalias" => unaliasOk args
  | "history" => historyOk args
  | "shift" => shiftOk args
  | "type" => typeArgsOk args
  | "hash" => hashArgsOk args
  | "dirs" => dirsOk args
  | "cat" => optionsOk "AbeEnstTuv" "" "" true args
  | "wc" => optionsOk "clmwL" "" "" true args
  | "head" | "tail" => optionsOk "qvz0123456789" "nc" "nc" true args
  | "cut" => optionsOk "nsz" "bcdf" "bcdf" true args
  | "ls" => optionsOk "aAbBcCdDfFgGhHiklLmnNopqQrRsStuUvxXZ1" "" "" true args
  | "sort" => optionsOk "bcCdfghiMmnRrsuVz" "kotS" "ktS" true args
  | "uniq" => optionsOk "cdDiuz" "fsw" "fsw" false args
  | "grep" =>
    let plain := "abcEFGhHiILlnoPqsvwxyzZ0123456789"
    grepFiltersOk args && grepOptionsOk
      (if (grepFiles args).isEmpty then plain else plain ++ "rR")
      false (stripGrepFilters args)
  | "find" => findActionOk args
  | "awk" => awkOptionsOk args
  | "sed" => optionsOk "ni" "e" "" true args && sedInPlaceOk args &&
      !(sedScriptsOf args).isEmpty && (sedScriptsOf args).all sedScriptOk &&
      (if sedInPlace args then !(sedFiles args).isEmpty && (sedFiles args).all fun f => !f.startsWith "-" && f != "-" else true)
  | "curl" => fetchOptionsOk args
  | "wget" => false
  -- Backups (`-b`, `-S`) write a second file. After `cp -l` or `cp -s`, a write
  -- to the new name changes the source. `targetDir` needs `-t` and its value apart.
  | "cp" => optionsOk "adfHhLnPprvx" "t" "" false args && copyOperandsOk args
  | "mv" => optionsOk "fhHinv" "t" "" false args && copyOperandsOk args
  | "rm" => optionsOk "dfirRv" "" "" false args && !(filesOf args).isEmpty
  -- `mkdir -p new/../d` also creates `new`.
  | "mkdir" =>
      let dirs := operandsSkipping ["-m"] args
      optionsOk "pv" "m" "m" false args && !dirs.isEmpty &&
        dirs.all fun d => !(d.splitOn "/").contains ".."
  | "test" | "[" => testExprOk cmd args
  -- `du` reads only its path operands; `-d`/`-B`/`-t` take values the
  -- event model skips. `--output` and `--files-from` name files, and
  -- long options are not gated, so they stay refused.
  | "du" =>
    optionsOk "abcDhHhLstx" "dBt" "dBt" true args &&
      !(operandsSkipping ["-d", "--max-depth", "-B", "--block-size", "-t", "--threshold"]
        args).isEmpty
  -- `tee` writes exactly its file operands. It creates a file for `-`, which
  -- the operand functions skip, so `-` is refused. So are long options.
  | "tee" => optionsOk "a" "" "" false args && !(filesOf args).isEmpty
  -- Stdin filters read only their file operands; a bare `-` is stdin.
  -- `base64 -w`, `od -j/-N/-A/-w/-t`, `xxd -s/-l/-g/-c/-o` and the
  -- `nl` format options take values, consumed by `operandsSkipping`.
  | "base64" => optionsOk "di" "w" "w" true args
  -- `od -w` takes only an attached width: `od -w data` reads `data`.
  | "od" => optionsOk "bcdfovwxX" "jNAt" "jNAwt" true args
  -- A second operand of `xxd` is its output file.
  | "xxd" => optionsOk "ipuCr" "slgcoR" "slgcoR" false args &&
      (operandsSkipping ["-s", "-l", "-g", "-c", "-o", "-R"] args).length ≤ 1
  | "nl" => optionsOk "p" "bdfhilsnvw" "bdfhilsnvw" true args
  -- `touch` writes each named file. `-r` names a reference file
  -- whose timestamp is read, and `-t`/`-d` take values; all stay refused.
  | "touch" => optionsOk "acfhLmn" "" "" false args && !(filesOf args).isEmpty
  -- `chmod` and `chown` write exactly the metadata of their file
  -- operands. `-R` recurses into unnamed contents and
  -- `--reference` names a file whose metadata is read; both stay
  -- refused, as do malformed modes or owner specifications.
  | "chmod" => chmodOk args
  | "chown" => chownOk args
  -- `diff` reads exactly one or two file operands. The `-I`, `-D` and
  -- `-x` values are patterns and labels, not files; `--output` names a
  -- destination and `--` operands stay operands.
  | "diff" => optionsOk "abBcEepqrnsStuw0123456789" "IDx" "IDx" true args &&
      (diffOperands args).length ∈ [1, 2]
  -- `cmp` reads its two operands; `-s` and `-l` only change the report.
  -- A bare `-` is stdin, which names no file.
  | "cmp" => optionsOk "sl" "" "" true args &&
      (args.filter (fun a => a == "-" || !a.startsWith "-")).length == 2
  -- `comm` reads its two operands, or one against stdin. `-1`/`-2`/`-3`
  -- only suppress columns.
  | "comm" => optionsOk "123" "" "" true args &&
      (args.filter (fun a => a == "-" || !a.startsWith "-")).length ∈ [1, 2]
  -- The checksum tools read their file operands. `-c`/`--check` reads
  -- a checksum list instead of hashing, which is a different effect
  -- shape, so it stays refused.
  | "sha256sum" | "md5sum" | "sha1sum" =>
    optionsOk "bzt" "" "" false args && !(filesOf args).isEmpty
  -- `basename` takes one name and an optional positional suffix (or
  -- `-s SUFFIX`); `dirname` takes names only. Neither reads a file.
  | "basename" =>
    optionsOk "az" "s" "s" false args &&
      (operandsSkipping ["-s"] args).length ∈ [1, 2]
  | "dirname" => optionsOk "z" "" "" false args && !(filesOf args).isEmpty
  -- `realpath`/`readlink` resolve the named paths; `-m`/`-s` need no
  -- access but are over-approximated by the read. Long options such
  -- as `--relative-to` name another path and stay refused.
  | "realpath" => optionsOk "qemszLP" "" "" false args && !(filesOf args).isEmpty
  | "readlink" => optionsOk "fmnv" "" "" false args && !(filesOf args).isEmpty
  -- `stat -c` takes a format, not a file. `--printf`/`--format` are
  -- long options and stay refused.
  | "stat" =>
    optionsOk "fLtz" "c" "c" false args &&
      !(statOperands args).isEmpty
  -- `file -f`/`-m` name a list or magic file; long options stay
  -- refused. `-` is stdin, which names no file.
  | "file" => optionsOk "bcdhLiNsvzZ0" "" "" true args && !(filesOf args).isEmpty
  -- `rg` searches its file operands like `grep`; `--pre`/`--pre-glob`
  -- run a program, `--files-from` names a list file, and `--output`
  -- names a destination, so all stay refused.
  -- `--files` lists files only and names no file itself: it takes no
  -- pattern, so every non-flag operand is a directory to list.
  | "rg" =>
    if args.contains "--files" then
      !(args.filter (fun a => !a.startsWith "-")).isEmpty &&
        optionsOk "cFilnosvwx" "eABCm" "ABCm" false (args.filter (· != "--files"))
    else !(grepFiles args).isEmpty &&
      grepOptionsOk "cFilnosvwx" false args
  | _ => true

/-- Does `cmd args` have an audited specification?  Unknown commands and
unsupported `python3` argument shapes are rejected (fail-closed). -/
def cmdSpecOk (cmd : String) (args : List String) : Bool :=
  match cmd with
  | "echo" | "printf" | "true" | "false" | "pwd" | "cat" | "wc" | "cut" | "sort"
  | "uniq" | "head" | "tail" | "grep" | "rg" | "tr" | "ls" | "sed" | "awk" | "find"
  | "cp" | "mv" | "rm" | "mkdir" | "git" | "curl" | "wget" | "diff" | "cmp" | "comm"
  | "du" | "sha256sum" | "md5sum" | "sha1sum" | "c_filter" | "test" | "[" | "tee" | "touch"
  | "chmod" | "chown"
  | "base64" | "od" | "xxd" | "nl"
  | "basename" | "dirname" | "realpath" | "readlink" | "stat" | "file" => true
  | ":" | "set" | "unset" | "read" | "mapfile" | "readarray" | "export" | "declare" | "local" | "readonly" | "typeset"
  | "wait" | "jobs" | "disown" | "shift" | "type" | "hash"
  | "fg" | "bg" | "suspend" | "umask" | "ulimit" | "dirs"
  | "caller" | "help" | "shopt" | "enable" | "bind" | "fc" | "logout" | "trap"
  | "alias" | "unalias" | "history" | "times" | "getopts" | "kill" => true
  | "python3" | "python" =>
    match args with
    | ["-c", _] => true
    -- A second file operand of `json.tool` is its output.
    | ["-m", "json.tool", _] => true
    | _ => false
  | _ => false

/-- Concrete command event list given evaluated strings.  A command with no
audited tool specification is `none` (fail-closed: the whole program becomes
opaque instead of silently assuming no effects). -/
def cmdEvents (cwd : NormPath) (cmd : String) (args : List String) :
    Option (List OsEvent) :=
  if cmdSpecOk cmd args && toolOptionsOk cmd args then some (cmdEventsList cwd cmd args) else none

/-- stdout pseudo-path for content emitted by a command. -/
def stdoutPath : NormPath := ["__stdout__"]

/-- Events of a simple command including redirects. -/
def devNull : NormPath := ["dev", "null"]

/-- Is this redirection the null device (safe discard)? -/
def isNullTarget (r : RedirKind × String) : Bool :=
  (r.1 == .outRedir || r.1 == .append || r.1 == .errOut || r.1 == .errAppend)
    && r.2 == "/dev/null"
def simpleEvents (cwd : NormPath) (cmd : String) (args : List String)
    (redirs : List (RedirKind × String)) : Option (List OsEvent) :=
  match cmdEvents cwd cmd args with
  | none => none
  | some cevs =>
    let base :=
      (redirs.flatMap fun r =>
        match r.1 with
        | .inRedir => [.read (joinPath cwd r.2)]
        | .herestring => []
        | .heredoc => []
        | .outRedir =>
          if r.2 == "/dev/null" then [] else [.write (joinPath cwd r.2)]
        | .append =>
          if r.2 == "/dev/null" then [] else [.write (joinPath cwd r.2)]
        | .errOut =>
          if r.2 == "/dev/null" then [] else [.write (joinPath cwd r.2)]
        | .errAppend =>
          if r.2 == "/dev/null" then [] else [.write (joinPath cwd r.2)]
        | .fdIn => [.read (joinPath cwd r.2)]
        | .fdOut =>
          if r.2 == "/dev/null" then [] else [.write (joinPath cwd r.2)]
        | .fdHerestring => []
        | .fdDup => []
        | .fdDupOut => []
        | .errMerge => []) ++ cevs
    let reads := (base.filterMap fun ev => match ev with
      | .read p => some p
      | _ => none)
    let outTargets : List NormPath :=
      let outs := redirs.filterMap fun r => match r.1 with
        | .outRedir => if r.2 == "/dev/null" then none else some (joinPath cwd r.2)
        | .append => if r.2 == "/dev/null" then none else some (joinPath cwd r.2)
        | .errOut => if r.2 == "/dev/null" then none else some (joinPath cwd r.2)
        | .errAppend => if r.2 == "/dev/null" then none else some (joinPath cwd r.2)
        | .inRedir => none
        | .herestring => none
        | .heredoc => none
        | .fdIn => none
        | .fdOut => none
        | .fdHerestring => none
        | .fdDup => none
        | .fdDupOut => some stdoutPath
        | .errMerge => some stdoutPath
      let stdout :=
        if redirs.any (fun r => r.1 == .outRedir || r.1 == .append)
        then [] else [stdoutPath]
      stdout ++ outs
    let flows := reads.flatMap fun src => outTargets.map fun dst => OsEvent.flow src dst
    some (base ++ flows)

/-- Whether a simple command carries the placeholder only as whole
argument words, never as the command, a redirect target or an
assignment value. The placeholder stays in its argument position
when the command is decided, so it never names a file and never
changes the role of the words around it. The sentinel in
any other position — a command word, a redirect target, a loop
item, an assignment value or inside a concatenation — is
refused, so a real file of that name cannot be mistaken for a
descriptor. -/
def procSubstOk (cmd : Word) (args : List Word) (redirs : List Redir)
    (envs : List (String × Word)) : Bool :=
  !isProcSubstWord cmd && !redirs.any (fun r => isProcSubstWord r.target) &&
    !envs.any (fun kv => isProcSubstWord kv.2)

/-- Structural depth of a word, for bounding the placeholder scan
below without a well-founded recursion. -/
def wordDepth : Word → Nat
  | .concat ws => ws.foldl (fun acc w => max acc (wordDepth w)) 0 + 1
  | .split inner => wordDepth inner + 1
  | .default _ _ _ repl => wordDepth repl + 1
  | .assign _ _ repl => wordDepth repl + 1
  | .error _ _ msg => wordDepth msg + 1
  | .subst _ _ _ repl => wordDepth repl + 1
  | _ => 0

def hasCmdSubstFuel : Nat → Word → Bool
  | 0, _ => false
  | _ + 1, .lit s => s == "\x00cmdsubst"
  | n + 1, .concat ws => ws.any (hasCmdSubstFuel n)
  | n + 1, .split inner => hasCmdSubstFuel n inner
  | n + 1, .default _ _ _ repl => hasCmdSubstFuel n repl
  | n + 1, .assign _ _ repl => hasCmdSubstFuel n repl
  | n + 1, .error _ _ msg => hasCmdSubstFuel n msg
  | n + 1, .subst _ _ _ repl => hasCmdSubstFuel n repl
  | _ + 1, _ => false

def hasCmdSubst (w : Word) : Bool := hasCmdSubstFuel (wordDepth w + 1) w

/-- Whether a command-substitution placeholder occurs in a word at
any nesting: a whole word, inside a concatenation, a split or a
parameter expansion. The placeholder is only ever an assignment
value, so any occurrence is a sentinel the checker must not read
as a file. -/

theorem hasCmdSubst_lit (s : String) :
    hasCmdSubst (.lit s) = (s == "\x00cmdsubst") := rfl

theorem hasCmdSubst_lit_ne {s : String} (h : s ≠ "\x00cmdsubst") :
    hasCmdSubst (.lit s) = false := by
  rw [hasCmdSubst_lit]
  cases hb : (s == "\x00cmdsubst") with
  | false => rfl
  | true => exact absurd (beq_iff_eq.mp hb) h

theorem hasCmdSubst_lit_procsubst :
    hasCmdSubst (.lit "\x00procsubst") = false :=
  hasCmdSubst_lit_ne (by simp)

theorem hasCmdSubst_lit_procsubstSentinel :
    hasCmdSubst (.lit procSubstSentinel) = false := by
  unfold procSubstSentinel
  exact hasCmdSubst_lit_procsubst

theorem hasCmdSubst_lit_cmdsubst :
    hasCmdSubst (.lit "\x00cmdsubst") = true := by
  rw [hasCmdSubst_lit]; rfl

/-- The command-substitution placeholder gate: the placeholder may
occur only in an assignment value, where the substituted value is
discarded and `evalWord` decides it as ordinary literal text. In
the command word, an argument or a redirect target it would name
a file, so any occurrence there refuses the command, exactly as
the frontend refuses a substitution in those positions. -/
def cmdSubstOk (cmd : Word) (args : List Word) (redirs : List Redir) : Bool :=
  !hasCmdSubst cmd && !args.any hasCmdSubst &&
    !redirs.any (fun r => hasCmdSubst r.target)

theorem any_lit_ne {xs : List String} (h : ∀ x ∈ xs, x ≠ "\x00cmdsubst") :
    (xs.map Word.lit).any hasCmdSubst = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [hasCmdSubst_lit_ne (h x (by simp)),
      ih (fun y hy => h y (by simp [hy]))]

theorem any_lit_redir_ne {rs : List (RedirKind × String)}
    (h : ∀ r ∈ rs, r.2 ≠ "\x00cmdsubst") :
    (rs.map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)).any
      (fun r => hasCmdSubst r.target) = false := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [hasCmdSubst_lit_ne (h r (by simp)),
      ih (fun r' hr' => h r' (by simp [hr']))]

theorem cmdSubstOk_of_ne {cmd : String} {args : List String}
    {redirs : List (RedirKind × String)}
    (hcmd : cmd ≠ "\x00cmdsubst") (hargs : ∀ a ∈ args, a ≠ "\x00cmdsubst")
    (hredirs : ∀ r ∈ redirs, r.2 ≠ "\x00cmdsubst") :
    cmdSubstOk (.lit cmd) (args.map .lit)
      (redirs.map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)) = true := by
  simp [cmdSubstOk, hasCmdSubst_lit_ne hcmd, any_lit_ne hargs,
    any_lit_redir_ne hredirs]

/-- A herestring names no file: the word is inline data on stdin, so it
adds no read and no flow source. The result is the command's own events
plus its own reads flowing to stdout, exactly as with no redirection. -/
theorem simpleEvents_herestring {cwd : NormPath} {cmd : String}
    {args : List String} {cevs : List OsEvent} {word : String}
    (hc : cmdEvents cwd cmd args = some cevs) :
    simpleEvents cwd cmd args [(.herestring, word)] =
      some (cevs ++ (cevs.filterMap fun ev => match ev with
        | .read p => some p | _ => none).flatMap fun src =>
          [.flow src stdoutPath]) := by
  simp [simpleEvents, hc]

/-- A heredoc names no file: the body lines are inline data on stdin, so it
adds no read and no flow source, exactly as with a herestring. -/
theorem simpleEvents_heredoc {cwd : NormPath} {cmd : String}
    {args : List String} {cevs : List OsEvent} {body : String}
    (hc : cmdEvents cwd cmd args = some cevs) :
    simpleEvents cwd cmd args [(.heredoc, body)] =
      some (cevs ++ (cevs.filterMap fun ev => match ev with
        | .read p => some p | _ => none).flatMap fun src =>
          [.flow src stdoutPath]) := by
  simp [simpleEvents, hc]

/-- Retarget embedded-Python stdout flows to the command's output redirections. -/
def retargetFlows (redirs : List (RedirKind × String)) (cwd : NormPath)
    (evs : List OsEvent) : List OsEvent :=
  let outs := redirs.filterMap fun r => match r.1 with
    | .outRedir => if r.2 == "/dev/null" then none else some (joinPath cwd r.2)
    | .append => if r.2 == "/dev/null" then none else some (joinPath cwd r.2)
    | .errOut => if r.2 == "/dev/null" then none else some (joinPath cwd r.2)
    | .errAppend => if r.2 == "/dev/null" then none else some (joinPath cwd r.2)
    | .inRedir => none
    | .herestring => none
    | .heredoc => none
    | .fdIn => none
    | .fdOut => none
    | .fdHerestring => none
    | .fdDup => none
    | .fdDupOut => some stdoutPath
    | .errMerge => some stdoutPath
  let flows := evs.filterMap fun ev => match ev with
    | .flow src dst =>
      if dst == stdoutPath then some (src, outs) else none
    | _ => none
  flows.flatMap fun p => p.2.map fun dst => OsEvent.flow p.1 dst

/-- Run embedded Python attached to a simple command, if present. -/
def embeddedEvents (cwd : NormPath) (ast : ShAst) (redirs : List (RedirKind × String)) :
    Option (List OsEvent) :=
  match ast with
  | .simple _ _ _ _ (some py) =>
    match Verish.Py.runPy cwd py with
    | none => none
    | some evs => some (evs ++ retargetFlows redirs cwd evs)
  | _ => some []

/-- Taint flows across a command boundary: each path read in the first trace
becomes a flow to each path written in the second trace. -/
def crossFlows (t1 t2 : List OsEvent) : List OsEvent :=
  let reads := t1.filterMap fun ev => match ev with
    | .read p => some p
    | _ => none
  let writes := t2.filterMap fun ev => match ev with
    | .write p => some p
    | _ => none
  reads.flatMap fun src => writes.map fun dst => OsEvent.flow src dst

/-- Concatenate two consecutive traces, adding cross-boundary flows. -/
def joinTraces (t1 t2 : List OsEvent) : List OsEvent :=
  t1 ++ t2 ++ crossFlows t1 t2
end Verish.Sh

namespace Verish.Sh

/-- Concrete evaluation carrying the working directory across commands:
`cd DIR` and `pushd DIR` update it (the latter also pushes the
previous directory onto the stack, which no accepted command reads
back, so only the current directory is tracked), sequential/pipe/and/or
threads the left result into the right, and a loop threads each
iteration's cwd. This assumes that every `cd`/`pushd` succeeds and
runs in the main shell. `evalSh` refuses programs where that matters,
see `cdOk`. -/
def evalShCwd (env : List (String × String)) (cwd : NormPath) :
    ShAst → Option (NormPath × List OsEvent)
  | .opaque _ => none
  | .simple cmd args redirs envs emb =>
    -- A process substitution leaves whole-word placeholders in the
    -- argument list. Outside the argument list the placeholder is
    -- refused. In the argument list it keeps its position, where
    -- the operand scans see it as a stream that names no file.
    if procSubstOk cmd args redirs envs && cmdSubstOk cmd args redirs then
    match envs.mapM (fun kv => match evalWord env kv.2 with
      | some v => some (kv.1, v) | none => none) with
    | none => none
    | some _ =>
      -- The shell expands these words before the assignments take effect.
      match evalWord env cmd, args.mapM (evalWord env),
        redirs.mapM (fun r => match evalWord env r.target with
          | some t => some (r.kind, t) | none => none), emb with
      | some c, some as, some rs, _ =>
        if c == "cd" || c == "pushd" then
          -- A redirection would name a file the trace does not record.
          match as, rs with
          | [d], [] =>
            if d.isEmpty then none
            else some (joinPath cwd d, [])
          | _, _ => none
        else
          match embeddedEvents cwd (.simple cmd args redirs envs emb) rs with
          | some pe =>
            match simpleEvents cwd c as rs with
            | some se => some (cwd, se ++ pe)
            | none => none
          | none => none
      | _, _, _, _ => none
    else none
  | .neg inner => evalShCwd env cwd inner
  -- A `cd` in a subshell ends with the subshell.
  | .subshell inner => (evalShCwd env cwd inner).map fun r => (cwd, r.2)
  | .pipe l r | .seq l r | .and l r | .or l r =>
    match evalShCwd env cwd l with
    | none => none
    | some (c1, t1) =>
      match evalShCwd env c1 r with
      | none => none
      | some (c2, t2) => some (c2, joinTraces t1 t2)
  | .forIn v items body =>
    -- A placeholder as a loop item names no value, so the loop
    -- has no evaluation.
    if items.any isProcSubstWord then none else
    let rec go (is : List Word) (cur : NormPath) (acc : List OsEvent) :
        Option (NormPath × List OsEvent) :=
      match is with
      | [] => some (cur, acc)
      | w :: ws =>
        match evalWord env w with
        | none => none
        | some val =>
          match evalShCwd ((v, val) :: env.filter (fun kv => kv.1 != v)) cur body with
          | some (c', t) => go ws c' (acc ++ t)
          | none => none
    go items cwd []
  | .ifElse c t e =>
    -- The condition runs first: its effects and directory change apply to
    -- both branches. Its events are part of the trace, so a condition that
    -- reads or writes cannot hide behind the branches.
    match evalShCwd env cwd c with
    | none => none
    | some (cc, tc) =>
      match evalShCwd env cc t, evalShCwd env cc e with
      | some (ct, tt), some (ce, te) =>
        if ct == ce then some (ct, tc ++ tt ++ te) else none
      | _, _ => none
  | .whileDo c body =>
    -- The condition runs first. The body is modelled once: a loop that
    -- never iterates contributes only the condition trace, and a loop
    -- that iterates at least once contributes the body trace too, so
    -- both traces are evaluated from the condition directory and joined.
    -- The directory must agree, so a `cd` in either part is refused by
    -- `cdOk` below rather than by guessing the iteration count.
    match evalShCwd env cwd c with
    | none => none
    | some (cc, tc) =>
      match evalShCwd env cc body with
      | some (cb, tb) =>
        if cb == cc then some (cb, tc ++ tb) else none
      | none => none

/-- May this program change the directory of the commands after it? A command
name that is not literal may be `cd`. -/
def usesCd : ShAst → Bool
  | .opaque _ => false
  | .simple cmd _ _ _ _ => match cmd with
    | .lit c => c == "cd" || c == "pushd"
    | _ => true
  | .neg inner => usesCd inner
  | .subshell _ => false
  | .pipe l r | .seq l r | .and l r | .or l r => usesCd l || usesCd r
  | .forIn _ _ body => usesCd body
  | .ifElse c t e => usesCd c || usesCd t || usesCd e
  | .whileDo c body => usesCd c || usesCd body

/-- Is the working directory of every command known? A failed `cd` leaves the
directory unchanged, so only commands joined by `&&` may follow one. Pipeline
stages run in subshells, where `cd` does not affect the next command, so it is
refused there. So are `cd -`, options, which select `$OLDPWD` or `$HOME`, and
assignments, which may set `CDPATH`. An inherited `CDPATH` is assumed unset. -/
def cdOk : ShAst → Bool
  | .opaque _ => true
  | .simple cmd args _ envs _ => match cmd with
    | .lit c => if c == "cd" then
        envs.isEmpty && args.all fun a => match a with
          | .lit d => !d.startsWith "-"
          | _ => false
      else if c == "pushd" then
        -- `+N`/`-N` select a stack entry by depth, which is not
        -- modeled, so only a plain directory name is accepted.
        envs.isEmpty && args.all fun a => match a with
          | .lit d => !d.startsWith "-" && !d.startsWith "+"
          | _ => false
      else true
    | _ => true
  -- `! cd d && c` runs `c` only when `cd` fails, so in the old directory.
  | .neg inner => !usesCd inner
  | .subshell inner => cdOk inner
  | .and l r => cdOk l && cdOk r
  | .seq l r => !usesCd l && cdOk r
  | .pipe l r | .or l r => !usesCd l && !usesCd r
  | .forIn _ _ body => !usesCd body
  | .ifElse c t e => !usesCd c && !usesCd t && !usesCd e
  | .whileDo c body => !usesCd c && !usesCd body

/-- Concrete word evaluation over a string environment, resolving redirects.
A program whose working directory is not known has no evaluation. -/
def evalSh (env : List (String × String)) (cwd : NormPath) (ast : ShAst) :
    Option (List OsEvent) :=
  if cdOk ast then (evalShCwd env cwd ast).map (fun p => p.2) else none

theorem evalSh_of_cdOk {env : List (String × String)} {cwd : NormPath} {ast : ShAst}
    (h : cdOk ast = true) : evalSh env cwd ast = (evalShCwd env cwd ast).map (·.2) := by
  simp [evalSh, h]

theorem evalSh_cd_refused {env : List (String × String)} {cwd : NormPath} {ast : ShAst}
    (h : cdOk ast = false) : evalSh env cwd ast = none := by
  simp [evalSh, h]

-- `cd` and `pushd DIR` accept one nonempty directory and thread it
-- into the next command; extra arguments, no argument and an empty
-- directory are refused, matching the frontend's
-- single-literal-argument check. `pushd` also pushes the previous
-- directory onto the stack, which no accepted command reads back:
-- `popd` and the `+N`/`-N` stack forms stay refused.
theorem evalShCwd_cd (cwd : NormPath) (d : String) (hd : d ≠ "") (hph : d ≠ "\x00cmdsubst") :
    evalShCwd [] cwd (.simple (.lit "cd") [.lit d] [] [] none)
      = some (joinPath cwd d, []) := by
  unfold evalShCwd
  simp [evalWord, hd, procSubstOk, isProcSubstWord, procSubstSentinel,
    cmdSubstOk, hasCmdSubst_lit_ne (s := "cd") (by simp),
    hasCmdSubst_lit_ne (s := d) hph]

-- A command-substitution placeholder in an assignment value is
-- ordinary literal text: the inner program runs in the subshell
-- before the enclosing command, and the value is discarded.
theorem evalShCwd_cmdsubst_assignment (cwd : NormPath) :
    evalShCwd [] cwd (.simple (.lit "true") [] [] [("x", .lit "\x00cmdsubst")] none)
      = some (cwd, []) := by
  unfold evalShCwd
  have htrue : hasCmdSubst (.lit "true") = false :=
    hasCmdSubst_lit_ne (by simp)
  have hok : (procSubstOk (.lit "true") [] [] [("x", .lit "\x00cmdsubst")] &&
      cmdSubstOk (.lit "true") [] []) = true := by
    simp [procSubstOk, isProcSubstWord, procSubstSentinel, cmdSubstOk, htrue,
      hasCmdSubst_lit_cmdsubst]
  rw [if_pos hok]
  have hgate : (cmdSpecOk "true" [] = true ∧ toolOptionsOk "true" [] = true) := by decide +kernel
  have hse : simpleEvents cwd "true" [] [] = some [] := by
    simp [simpleEvents, cmdEvents, hgate, cmdEventsList]
  simp [evalWord, embeddedEvents, hse]

-- The same placeholder as an argument or a redirect target names
-- a file, so the command is refused.
theorem evalShCwd_cmdsubst_argument (cwd : NormPath) :
    evalShCwd [] cwd (.simple (.lit "cat") [.lit "\x00cmdsubst"] [] [] none) = none := by
  unfold evalShCwd
  have hcat : hasCmdSubst (.lit "cat") = false :=
    hasCmdSubst_lit_ne (by simp)
  have hph : hasCmdSubst (.lit "\x00cmdsubst") = true := by
    rw [hasCmdSubst_lit]; rfl
  simp only [procSubstOk, isProcSubstWord, procSubstSentinel, cmdSubstOk,
    hcat, hph, List.any_cons, List.any_nil, Bool.not_true, Bool.and_false]
  rfl

theorem evalShCwd_cmdsubst_redirect (cwd : NormPath) :
    evalShCwd [] cwd (.simple (.lit "true") [] [⟨.outRedir, .lit "\x00cmdsubst"⟩] [] none)
      = none := by
  unfold evalShCwd
  have htrue : hasCmdSubst (.lit "true") = false :=
    hasCmdSubst_lit_ne (by simp)
  have hph : hasCmdSubst (.lit "\x00cmdsubst") = true := by
    rw [hasCmdSubst_lit]; rfl
  simp only [procSubstOk, isProcSubstWord, procSubstSentinel, cmdSubstOk,
    htrue, hph, List.any_cons, List.any_nil, Bool.not_true, Bool.and_false]
  rfl

theorem evalShCwd_cd_no_arg (cwd : NormPath) :
    evalShCwd [] cwd (.simple (.lit "cd") [] [] [] none) = none := by
  unfold evalShCwd
  simp [evalWord]

theorem evalShCwd_cd_empty (cwd : NormPath) :
    evalShCwd [] cwd (.simple (.lit "cd") [.lit ""] [] [] none) = none := by
  unfold evalShCwd
  simp [evalWord]

theorem evalShCwd_cd_two_args (cwd : NormPath) (a b : String) :
    evalShCwd [] cwd (.simple (.lit "cd") [.lit a, .lit b] [] [] none) = none := by
  unfold evalShCwd
  simp [evalWord]

-- A single redirection evaluates to either `none` or a one-element list,
-- so the accepting `cd` arm (`[d], []`) is never reached.
theorem mapM_single_redir (env : List (String × String)) (r : Redir) :
    ([r].mapM (fun (r : Redir) => match evalWord env r.target with
      | some t => some (r.kind, t) | none => none))
      = none ∨ ∃ t, ([r].mapM (fun (r : Redir) => match evalWord env r.target with
      | some t => some (r.kind, t) | none => none)) = some [(r.kind, t)] := by
  cases h : evalWord env r.target with
  | none => left; simp [h]
  | some t => right; exact ⟨t, by simp [h]⟩

theorem evalShCwd_cd_redirected (cwd : NormPath) (d : String) (r : Redir) :
    evalShCwd [] cwd (.simple (.lit "cd") [.lit d] [r] [] none) = none := by
  unfold evalShCwd
  simp only [evalWord, List.mapM_cons, List.mapM_nil]
  cases h : evalWord [] r.target with
  | none => simp
  | some t => simp

-- `pushd` threads the same directory as `cd DIR` for a plain literal
-- directory: no argument, an empty directory, extra arguments or a
-- redirection are refused, and a `+N`/`-N` stack index is refused by
-- `cdOk`, so `evalSh` has no evaluation for it.
theorem evalShCwd_pushd (cwd : NormPath) (d : String) (hd : d ≠ "") (hph : d ≠ "\x00cmdsubst") :
    evalShCwd [] cwd (.simple (.lit "pushd") [.lit d] [] [] none)
      = some (joinPath cwd d, []) := by
  unfold evalShCwd
  simp [evalWord, hd, procSubstOk, isProcSubstWord, procSubstSentinel,
    cmdSubstOk, hasCmdSubst_lit_ne (s := "pushd") (by simp),
    hasCmdSubst_lit_ne (s := d) hph]

theorem evalShCwd_pushd_no_arg (cwd : NormPath) :
    evalShCwd [] cwd (.simple (.lit "pushd") [] [] [] none) = none := by
  unfold evalShCwd
  simp [evalWord]

theorem evalShCwd_pushd_empty (cwd : NormPath) :
    evalShCwd [] cwd (.simple (.lit "pushd") [.lit ""] [] [] none) = none := by
  unfold evalShCwd
  simp [evalWord]

theorem evalShCwd_pushd_two_args (cwd : NormPath) (a b : String) :
    evalShCwd [] cwd (.simple (.lit "pushd") [.lit a, .lit b] [] [] none) = none := by
  unfold evalShCwd
  simp [evalWord]

theorem evalShCwd_pushd_redirected (cwd : NormPath) (d : String) (r : Redir) :
    evalShCwd [] cwd (.simple (.lit "pushd") [.lit d] [r] [] none) = none := by
  unfold evalShCwd
  simp only [evalWord, List.mapM_cons, List.mapM_nil]
  cases h : evalWord [] r.target with
  | none => simp
  | some t => simp

theorem cdOk_pushd_plus_index (n : String) :
    cdOk (.simple (.lit "pushd") [.lit ("+" ++ n)] [] [] none) = false := by
  simp [cdOk]

theorem cdOk_pushd_minus_index (n : String) :
    cdOk (.simple (.lit "pushd") [.lit ("-" ++ n)] [] [] none) = false := by
  simp [cdOk]

private def cd (d : String) : ShAst := .simple (.lit "cd") [.lit d] [] [] none
private def catData : ShAst := .simple (.lit "cat") [.lit "data"] [] [] none

#guard [cd "sub", .and (cd "sub") catData, .and (.and (cd "a") (cd "..")) catData,
    .seq catData (.and (cd "sub") catData), .or catData catData, .pipe catData catData,
    .seq (.subshell (.and (cd "sub") catData)) catData].all cdOk
-- The directory of a subshell ends with it, and its own `cd` rules still hold.
#guard reprStr (evalSh [] ["w"] (.and (.subshell (cd "sub")) catData)) == reprStr (evalSh [] ["w"] catData)
#guard reprStr (evalSh [] ["w"] (.subshell (.and (cd "sub") catData))) == reprStr (evalSh [] ["w", "sub"] catData)
#guard !cdOk (.subshell (.seq (cd "sub") catData))
-- A failed `cd`, a pipeline, another branch, `cd -`, `cd -P`, `CDPATH=/ cd sub`
-- and a command name that may be `cd`.
-- Repeated `-e` scripts: the checker validates every script and reads every
-- file operand, so a multi-`-e` call yields the same events as one script.
theorem cmdEvents_sed_multi_e :
    cmdEvents ["w"] "sed" ["-n", "-e", "1,2p", "-e", "4p", "data"] =
      some [OsEvent.read (joinPath ["w"] "data")] := by
  simp [cmdEvents, cmdEventsList, sedFiles, sedEFiles, sedScriptsOf, sedScripts,
    toolOptionsOk, sedScriptOk, sedAddress, sedInPlaceOk, sedInPlace, sedNCluster,
    optionsOk, cmdSpecOk, valueOk, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_sed_multi_e_subst :
    cmdEvents ["w"] "sed" ["-e", "s/a/b/", "-e", "s/c/d/", "data"] =
      some [OsEvent.read (joinPath ["w"] "data")] := by
  simp [cmdEvents, cmdEventsList, sedFiles, sedEFiles, sedScriptsOf, sedScripts,
    toolOptionsOk, sedScriptOk, sedAddress, sedSegment, sedInPlaceOk, sedInPlace,
    optionsOk, cmdSpecOk, valueOk, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_sed_multi_e_bad_script :
    cmdEvents ["w"] "sed" ["-n", "-e", "1,2p", "-e", "2p;6p", "data"] = none := by
  simp [cmdEvents, toolOptionsOk, sedScriptsOf, sedScripts, sedScriptOk,
    sedAddress, optionsOk]

-- A bare `-i` edits in place: each file operand is read and written,
-- while the script is still checked and `-i.bak`, `--in-place` and
-- stdin stay refused.
theorem cmdEvents_sed_in_place :
    cmdEvents ["w"] "sed" ["-i", "s/a/b/", "data"] =
      some [OsEvent.read (joinPath ["w"] "data"), OsEvent.write (joinPath ["w"] "data")] := by
  simp [cmdEvents, cmdEventsList, sedFiles, sedInPlace, sedInPlaceOk, sedScriptsOf,
    sedScriptOk, sedAddress, sedSegment, toolOptionsOk, optionsOk,
    cmdSpecOk, operandsSkipping, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

-- `-in` writes the backup `datan`.
theorem cmdEvents_sed_in_place_cluster_refused :
    cmdEvents ["w"] "sed" ["-in", "1,2p", "data"] = none := by
  have hlen : "-in".length = 3 := rfl
  simp [cmdEvents, toolOptionsOk, sedInPlaceOk, sedNCluster, hlen]

theorem cmdEvents_sed_in_place_multi_e :
    cmdEvents ["w"] "sed" ["-i", "-e", "s/a/b/", "-e", "s/c/d/", "data"] =
      some [OsEvent.read (joinPath ["w"] "data"), OsEvent.write (joinPath ["w"] "data")] := by
  simp [cmdEvents, cmdEventsList, sedFiles, sedEFiles, sedInPlace, sedInPlaceOk,
    sedScriptsOf, sedScripts, sedScriptOk, sedAddress, sedSegment, toolOptionsOk,
    optionsOk, valueOk, cmdSpecOk, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_sed_in_place_backup_refused :
    cmdEvents ["w"] "sed" ["-i.bak", "s/a/b/", "data"] = none := by
  have hlen : "-i.bak".length = 6 := rfl
  simp [cmdEvents, toolOptionsOk, sedInPlaceOk, optionsOk, clusterOk,
    cmdSpecOk, sedScriptsOf, sedScriptOk, sedAddress, hlen]

theorem cmdEvents_sed_in_place_stdin_refused :
    cmdEvents ["w"] "sed" ["-i", "p", "-"] = none := by
  simp [cmdEvents, toolOptionsOk, sedInPlace, sedFiles, sedInPlaceOk, sedScriptsOf,
    sedScriptOk, sedAddress, optionsOk, valueOk, operandsSkipping]

-- Awk `-F` separators and `$NF` prints: the separator is consumed, so
-- the program is never read as a file operand, and every file operand
-- after the program is read.
theorem cmdEvents_awk_sep_attached :
    cmdEvents ["w"] "awk" ["-F,", "NR>1 {n+=$2} END {print n}", "out/functions.csv"] =
      some [OsEvent.read (joinPath ["w"] "out/functions.csv")] := by
  have hlen : "-F,".length = 3 := rfl
  simp [cmdEvents, cmdEventsList, awkFiles, awkOptionsOk, awkBodyOk, awkSepOk,
    cmdSpecOk, toolOptionsOk, hlen, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_awk_sep_separate :
    cmdEvents ["w"] "awk" ["-F", ".", "{print $NF}", "data"] =
      some [OsEvent.read (joinPath ["w"] "data")] := by
  simp [cmdEvents, cmdEventsList, awkFiles, awkOptionsOk, awkBodyOk, awkSepOk,
    cmdSpecOk, toolOptionsOk, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_awk_last_field :
    cmdEvents ["w"] "awk" ["{print $NF}", "data"] =
      some [OsEvent.read (joinPath ["w"] "data")] := by
  simp [cmdEvents, cmdEventsList, awkFiles, awkOptionsOk, awkBodyOk, awkSepOk,
    cmdSpecOk, toolOptionsOk, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_awk_bad_separator :
    cmdEvents ["w"] "awk" ["-F,,", "{print $1}", "data"] = none := by
  simp [cmdEvents, cmdEventsList, awkFiles, awkOptionsOk, awkBodyOk, awkSepOk,
    cmdSpecOk, toolOptionsOk, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

-- `tee` writes each file operand (appending under `-a`), and `touch`
-- writes each named file; unmodelled options fail closed.
theorem cmdEvents_tee_writes_operands :
    cmdEvents ["w"] "tee" ["-a", "out/log", "out/extra"] =
      some [.write (joinPath ["w"] "out/log"), .write (joinPath ["w"] "out/extra")] := by
  have h1 : optionsOk "a" "" "" false ["-a", "out/log", "out/extra"] = true := by
    simp [optionsOk]
  have h2 : filesOf ["-a", "out/log", "out/extra"] = ["out/log", "out/extra"] := by
    simp [filesOf]
  have h3 : operandsSkipping [] ["-a", "out/log", "out/extra"] = ["out/log", "out/extra"] := by
    simp only [operandsSkipping]
    decide +kernel
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, h1, h2, h3, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_tee_bad_option :
    cmdEvents ["w"] "tee" ["-x", "out/log"] = none := by
  simp [cmdEvents, toolOptionsOk, optionsOk]

theorem cmdEvents_tee_no_operand :
    cmdEvents ["w"] "tee" ["-a"] = none := by
  simp [cmdEvents, toolOptionsOk, optionsOk, filesOf]

theorem cmdEvents_touch_writes_operands :
    cmdEvents ["w"] "touch" ["-c", "out/log", "data"] =
      some [.write (joinPath ["w"] "out/log"), .write (joinPath ["w"] "data")] := by
  have h1 : optionsOk "acfhLmn" "" "" false ["-c", "out/log", "data"] = true := by
    simp [optionsOk]
  have h2 : filesOf ["-c", "out/log", "data"] = ["out/log", "data"] := by
    simp [filesOf]
  have h3 : operandsSkipping ["-d", "-t"] ["-c", "out/log", "data"] = ["out/log", "data"] := by
    simp only [operandsSkipping]
    decide +kernel
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, h1, h2, h3, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_touch_reference :
    cmdEvents ["w"] "touch" ["-r", "ref", "out/log"] = none := by
  simp [cmdEvents, toolOptionsOk, optionsOk]

theorem cmdEvents_touch_value_option :
    cmdEvents ["w"] "touch" ["-t", "202701010101", "data"] = none := by
  simp [cmdEvents, toolOptionsOk, optionsOk]

-- `chmod` and `chown` write exactly the metadata of their named
-- operands: no read, and the mode or owner specification names no
-- file. Recursion, a reference file, malformed modes or owner
-- specifications, and missing operands stay refused.
theorem cmdEvents_chmod_octal_writes_operands :
    cmdEvents ["w"] "chmod" ["-v", "755", "out/log", "data"] =
      some [.write (joinPath ["w"] "out/log"), .write (joinPath ["w"] "data")] := by
  have h1 : chmodOk ["-v", "755", "out/log", "data"] = true := by decide +kernel
  have h2 : chmodOperands ["-v", "755", "out/log", "data"] = ["out/log", "data"] := by decide +kernel
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, h1, h2, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_chmod_symbolic_writes_operands :
    cmdEvents ["w"] "chmod" ["u=rw,g=r,o=", "data"] =
      some [.write (joinPath ["w"] "data")] := by
  have h1 : chmodOk ["u=rw,g=r,o=", "data"] = true := by decide +kernel
  have h2 : chmodOperands ["u=rw,g=r,o=", "data"] = ["data"] := by decide +kernel
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, h1, h2, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_chmod_recursive :
    cmdEvents ["w"] "chmod" ["-R", "755", "data"] = none := by
  decide +kernel

theorem cmdEvents_chmod_bad_mode :
    cmdEvents ["w"] "chmod" ["888", "data"] = none := by
  decide +kernel

theorem cmdEvents_chmod_missing_operand :
    cmdEvents ["w"] "chmod" ["755"] = none := by
  decide +kernel

theorem cmdEvents_chmod_reference :
    cmdEvents ["w"] "chmod" ["--reference", "ref", "data"] = none := by
  decide +kernel

theorem cmdEvents_chown_writes_operands :
    cmdEvents ["w"] "chown" ["-f", "alice:staff", "data"] =
      some [.write (joinPath ["w"] "data")] := by
  have h1 : chownOk ["-f", "alice:staff", "data"] = true := by decide +kernel
  have h2 : chownOperands ["-f", "alice:staff", "data"] = ["data"] := by decide +kernel
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, h1, h2, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_chown_group_only :
    cmdEvents ["w"] "chown" [":staff", "data"] =
      some [.write (joinPath ["w"] "data")] := by
  have h1 : chownOk [":staff", "data"] = true := by decide +kernel
  have h2 : chownOperands [":staff", "data"] = ["data"] := by decide +kernel
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, h1, h2, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_chown_recursive :
    cmdEvents ["w"] "chown" ["-R", "alice", "data"] = none := by
  decide +kernel

theorem cmdEvents_chown_bad_spec :
    cmdEvents ["w"] "chown" ["a:b:c", "data"] = none := by
  decide +kernel

-- Stdin filters read only their file operands; value-taking options
-- are consumed, and unknown or long options fail closed.
theorem cmdEvents_base64_reads_operands :
    cmdEvents ["w"] "base64" ["-w", "0", "data"] =
      some [.read (joinPath ["w"] "data")] := by
  have h1 : optionsOk "di" "w" "w" true ["-w", "0", "data"] = true := by
    simp [optionsOk, valueOk]
  have h3 : operandsSkipping ["-w"] ["-w", "0", "data"] = ["data"] := by
    simp only [operandsSkipping]
    decide +kernel
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, h1, h3, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_base64_bad_option :
    cmdEvents ["w"] "base64" ["-x", "data"] = none := by
  simp [cmdEvents, toolOptionsOk, optionsOk]

theorem cmdEvents_base64_long_option :
    cmdEvents ["w"] "base64" ["--decode", "data"] = none := by
  simp [cmdEvents, toolOptionsOk, optionsOk, clusterOk]

theorem cmdEvents_od_reads_operands :
    cmdEvents ["w"] "od" ["-j", "4", "-N", "8", "data"] =
      some [.read (joinPath ["w"] "data")] := by
  have h1 : optionsOk "bcdfovwxX" "jNAt" "jNAwt" true ["-j", "4", "-N", "8", "data"] = true := by
    simp [optionsOk, valueOk]
  have h3 : operandsSkipping ["-j", "-N", "-A", "-t"] ["-j", "4", "-N", "8", "data"] = ["data"] := by
    simp only [operandsSkipping]
    decide +kernel
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, h1, h3, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_xxd_reads_operands :
    cmdEvents ["w"] "xxd" ["-s", "16", "-l", "32", "data"] =
      some [.read (joinPath ["w"] "data")] := by
  have h1 : optionsOk "ipuCr" "slgcoR" "slgcoR" false ["-s", "16", "-l", "32", "data"] = true := by
    simp [optionsOk, valueOk]
  have h3 : operandsSkipping ["-s", "-l", "-g", "-c", "-o", "-R"] ["-s", "16", "-l", "32", "data"] = ["data"] := by
    simp only [operandsSkipping]
    decide +kernel
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, h1, h3, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_nl_reads_operands :
    cmdEvents ["w"] "nl" ["-v", "5", "data"] =
      some [.read (joinPath ["w"] "data")] := by
  have h1 : optionsOk "p" "bdfhilsnvw" "bdfhilsnvw" true ["-v", "5", "data"] = true := by
    simp [optionsOk, valueOk]
  have h3 : operandsSkipping ["-b", "-d", "-f", "-h", "-i", "-l", "-n", "-s", "-v", "-w"] ["-v", "5", "data"] = ["data"] := by
    simp only [operandsSkipping]
    decide +kernel
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, h1, h3, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_nl_bad_option :
    cmdEvents ["w"] "nl" ["-q", "data"] = none := by
  simp [cmdEvents, toolOptionsOk, optionsOk]

theorem cmdEvents_awk_option_after_program :
    cmdEvents ["w"] "awk" ["{print $1}", "-F,", "data"] = none := by
  simp [cmdEvents, awkOptionsOk, awkBodyOk, toolOptionsOk]

-- Path and name inspection: `basename`/`dirname` report no reads,
-- `realpath`/`readlink` read each operand, and `stat` reads each
-- file operand with its `-c` format consumed.
theorem cmdEvents_basename_no_reads :
    cmdEvents ["w"] "basename" ["-s", ".txt", "a/b.txt"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, optionsOk,
    filesOf, valueOk, clusterOk, operandsSkipping, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_realpath_reads_operand :
    cmdEvents ["w"] "realpath" ["-m", "a/b"] =
      some [OsEvent.read (joinPath ["w"] "a/b")] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, optionsOk,
    filesOf, valueOk, clusterOk, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_stat_reads_file_operand :
    cmdEvents ["w"] "stat" ["-c", "%s", "data"] =
      some [OsEvent.read (joinPath ["w"] "data")] := by
  have hstat : statOperands ["-c", "%s", "data"] = ["data"] := by
    simp [statOperands]
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, optionsOk,
    valueOk, clusterOk, hstat, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_file_reads_file_operand :
    cmdEvents ["w"] "file" ["-b", "data"] =
      some [OsEvent.read (joinPath ["w"] "data")] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, optionsOk,
    filesOf, valueOk, clusterOk, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_basename_no_operand :
    cmdEvents ["w"] "basename" [] = none := by
  simp [cmdEvents, toolOptionsOk, optionsOk, operandsSkipping]

theorem cmdEvents_realpath_bad_option :
    cmdEvents ["w"] "realpath" ["--relative-to=other", "a"] = none := by
  simp [cmdEvents, toolOptionsOk, optionsOk, filesOf, valueOk, clusterOk]

-- `:` and `set` report no effects; `set` accepts only the option
-- forms above, so `-a`, `--`, positional parameters and other `-o`
-- names stay refused.
theorem cmdEvents_colon_no_events :
    cmdEvents ["w"] ":" ["data", "other"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_set_no_events :
    cmdEvents ["w"] "set" ["-e", "-u", "-o", "pipefail", "+x", "-f"] = some [] := by
  have h : setOk ["-e", "-u", "-o", "pipefail", "+x", "-f"] = true := by
    simp [setOk, setRestOk, clusterOk]
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, h, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_set_bad_option :
    cmdEvents ["w"] "set" ["-a"] = none := by
  simp [cmdEvents, toolOptionsOk, setOk, setRestOk, clusterOk]

theorem cmdEvents_set_bad_name :
    cmdEvents ["w"] "set" ["-o", "errexit"] = none := by
  simp [cmdEvents, toolOptionsOk, setOk, setRestOk]

theorem cmdEvents_set_positional :
    cmdEvents ["w"] "set" ["--", "arg"] = none := by
  simp [cmdEvents, toolOptionsOk, setOk, setRestOk, clusterOk]

-- `[[ string =~ pattern ]]` desugars to the `test` node: both operands
-- are decided, the pattern is never matched, and neither names a file,
-- so the event list is empty. A leading `=~`, a dangling `=~` and a
-- missing operand stay refused.
theorem cmdEvents_regex_match_no_events :
    cmdEvents ["w"] "test" ["data", "=~", "^d.*a$"] = some [] := by
  decide +kernel

theorem cmdEvents_regex_match_and_join :
    cmdEvents ["w"] "test" ["data", "=~", "^d", "-a", "-n", "x"] = some [] := by
  decide +kernel

theorem cmdEvents_regex_match_leading :
    cmdEvents ["w"] "test" ["=~", "data"] = none := by
  decide +kernel

theorem cmdEvents_regex_match_dangling :
    cmdEvents ["w"] "test" ["data", "=~"] = none := by
  decide +kernel

theorem cmdEvents_printf_no_events :
    cmdEvents ["w"] "printf" ["-v", "out", "%s", "data"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, printfOk, isName,
    procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_printf_joined_no_events :
    cmdEvents ["w"] "printf" ["-vout", "%s", "data"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, printfOk, isName,
    procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_printf_subscript_refused :
    cmdEvents ["w"] "printf" ["-v", "a[0]", "%s", "data"] = none := by
  simp [cmdEvents, toolOptionsOk, printfOk, isName]

theorem cmdEvents_printf_joined_subscript_refused :
    cmdEvents ["w"] "printf" ["-va[0]", "%s", "data"] = none := by
  simp [cmdEvents, toolOptionsOk, printfOk, isName]

theorem cmdEvents_printf_unknown_flag_refused :
    cmdEvents ["w"] "printf" ["-q", "%s"] = none := by
  simp [cmdEvents, toolOptionsOk, printfOk]

theorem cmdEvents_printf_missing_name_refused :
    cmdEvents ["w"] "printf" ["-v"] = none := by
  simp [cmdEvents, toolOptionsOk, printfOk]

theorem cmdEvents_unset_no_events :
    cmdEvents ["w"] "unset" ["FOO", "-v", "x_1"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, unsetOk, isName, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_read_no_events :
    cmdEvents ["w"] "read" ["-r", "x"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, readOk, isName, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_read_two_names :
    cmdEvents ["w"] "read" ["-s", "-r", "x", "y_1"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, readOk, isName, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_read_value_flag :
    cmdEvents ["w"] "read" ["-p", "prompt", "x"] = none := by
  simp [cmdEvents, toolOptionsOk, readOk]

theorem cmdEvents_read_timeout_flag :
    cmdEvents ["w"] "read" ["-t", "5", "x"] = none := by
  simp [cmdEvents, toolOptionsOk, readOk]

theorem cmdEvents_read_array_flag :
    cmdEvents ["w"] "read" ["-a", "arr"] = none := by
  simp [cmdEvents, toolOptionsOk, readOk]

theorem cmdEvents_read_unknown_flag :
    cmdEvents ["w"] "read" ["-z", "x"] = none := by
  simp [cmdEvents, toolOptionsOk, readOk]

theorem cmdEvents_read_bad_name :
    cmdEvents ["w"] "read" ["1x"] = none := by
  simp [cmdEvents, toolOptionsOk, readOk, isName]

theorem cmdEvents_decl_no_events :
    cmdEvents ["w"] "declare" ["-i", "count=3"] = some [] :=
  by decide +kernel

theorem cmdEvents_decl_bare_name :
    cmdEvents ["w"] "export" ["EDITOR"] = some [] := 
  by decide +kernel

theorem cmdEvents_decl_cluster :
    cmdEvents ["w"] "readonly" ["-r", "FLAG"] = some [] := 
  by decide +kernel

theorem cmdEvents_decl_local_no_events :
    cmdEvents ["w"] "local" ["-a", "items"] = some [] := 
  by decide +kernel

theorem cmdEvents_decl_typeset_no_events :
    cmdEvents ["w"] "typeset" ["-x", "name=value"] = some [] := 
  by decide +kernel

theorem cmdEvents_decl_listing_no_args :
    cmdEvents ["w"] "declare" ["-p"] = some [] := 
  by decide +kernel

theorem cmdEvents_decl_listing_name :
    cmdEvents ["w"] "declare" ["-p", "count"] = some [] := 
  by decide +kernel

theorem cmdEvents_decl_listing_cluster :
    cmdEvents ["w"] "declare" ["-ip", "count"] = some [] := 
  by decide +kernel

theorem cmdEvents_decl_function_listing :
    cmdEvents ["w"] "declare" ["-f"] = some [] := 
  by decide +kernel

theorem cmdEvents_decl_function_name_listing :
    cmdEvents ["w"] "declare" ["-F", "f"] = some [] := 
  by decide +kernel

theorem cmdEvents_decl_listing_assignment :
    cmdEvents ["w"] "declare" ["-p", "count=3"] = none := 
  by decide +kernel

theorem cmdEvents_decl_listing_bad_name :
    cmdEvents ["w"] "declare" ["-p", "1x"] = none := 
  by decide +kernel

theorem cmdEvents_decl_listing_subscript :
    cmdEvents ["w"] "declare" ["-p", "arr[0]"] = none := 
  by decide +kernel

theorem cmdEvents_decl_listing_value_flag :
    cmdEvents ["w"] "declare" ["-pu", "count"] = none := 
  by decide +kernel

theorem cmdEvents_decl_nameref_flag :
    cmdEvents ["w"] "declare" ["-u", "other", "count"] = none := 
  by decide +kernel

theorem cmdEvents_decl_unknown_flag :
    cmdEvents ["w"] "declare" ["-z", "count"] = none := 
  by decide +kernel

theorem cmdEvents_decl_subscript :
    cmdEvents ["w"] "declare" ["arr[0]=1"] = none := 
  by decide +kernel

theorem cmdEvents_decl_bad_name :
    cmdEvents ["w"] "declare" ["1x"] = none := 
  by decide +kernel

theorem cmdEvents_decl_no_args :
    cmdEvents ["w"] "declare" [] = none := 
  by decide +kernel

theorem cmdEvents_decl_flag_only :
    cmdEvents ["w"] "export" ["-r"] = none := 
  by decide +kernel

theorem cmdEvents_mapfile_no_events :
    cmdEvents ["w"] "mapfile" ["-t", "lines"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, mapfileOk, isName, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_mapfile_readarray_no_events :
    cmdEvents ["w"] "readarray" ["-r", "-t", "arr"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, mapfileOk, isName, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

theorem cmdEvents_mapfile_callback_flag :
    cmdEvents ["w"] "mapfile" ["-C", "callback", "lines"] = none := by
  simp [cmdEvents, toolOptionsOk, mapfileOk]

theorem cmdEvents_mapfile_count_flag :
    cmdEvents ["w"] "mapfile" ["-n", "2", "lines"] = none := by
  simp [cmdEvents, toolOptionsOk, mapfileOk]

theorem cmdEvents_mapfile_delimiter_flag :
    cmdEvents ["w"] "mapfile" ["-d", ",", "lines"] = none := by
  simp [cmdEvents, toolOptionsOk, mapfileOk]

theorem cmdEvents_mapfile_skip_flag :
    cmdEvents ["w"] "mapfile" ["-s", "1", "lines"] = none := by
  simp [cmdEvents, toolOptionsOk, mapfileOk]

theorem cmdEvents_mapfile_two_names :
    cmdEvents ["w"] "mapfile" ["a", "b"] = none := by
  simp [cmdEvents, toolOptionsOk, mapfileOk]

theorem cmdEvents_mapfile_bad_name :
    cmdEvents ["w"] "mapfile" ["1x"] = none := by
  simp [cmdEvents, toolOptionsOk, mapfileOk, isName]

theorem cmdEvents_mapfile_no_args :
    cmdEvents ["w"] "mapfile" [] = none := by
  simp [cmdEvents, toolOptionsOk, mapfileOk]

theorem cmdEvents_read_no_args :
    cmdEvents ["w"] "read" [] = none := by
  simp [cmdEvents, toolOptionsOk, readOk]

theorem cmdEvents_umask_octal :
    cmdEvents ["w"] "umask" ["022"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, umaskOk]

theorem cmdEvents_umask_no_args :
    cmdEvents ["w"] "umask" [] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, umaskOk]

theorem cmdEvents_umask_symbolic :
    cmdEvents ["w"] "umask" ["u=rwx,go=rx"] = none := by
  simp [cmdEvents, toolOptionsOk, umaskOk]

theorem cmdEvents_umask_two_args :
    cmdEvents ["w"] "umask" ["022", "077"] = none := by
  simp [cmdEvents, toolOptionsOk, umaskOk]

theorem cmdEvents_ulimit_resource :
    cmdEvents ["w"] "ulimit" ["-n", "1024"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, ulimitOk,
    ulimitResourceOk, ulimitValueOk, isDigitsStr]

theorem cmdEvents_ulimit_unknown_resource :
    cmdEvents ["w"] "ulimit" ["-z", "1"] = none := by
  simp [cmdEvents, toolOptionsOk, ulimitOk, ulimitResourceOk, ulimitValueOk]

theorem cmdEvents_dirs_no_args :
    cmdEvents ["w"] "dirs" [] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, dirsOk]

theorem cmdEvents_dirs_numbered :
    cmdEvents ["w"] "dirs" ["-v"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, dirsOk]

theorem cmdEvents_dirs_long_cluster :
    cmdEvents ["w"] "dirs" ["-vl"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, dirsOk]

theorem cmdEvents_dirs_clear :
    cmdEvents ["w"] "dirs" ["-c"] = none := by
  simp [cmdEvents, toolOptionsOk, dirsOk]

theorem cmdEvents_dirs_separator :
    cmdEvents ["w"] "dirs" ["-p"] = none := by
  simp [cmdEvents, toolOptionsOk, dirsOk]

theorem cmdEvents_dirs_index :
    cmdEvents ["w"] "dirs" ["0"] = none := by
  simp [cmdEvents, toolOptionsOk, dirsOk]

theorem cmdEvents_dirs_plus_index :
    cmdEvents ["w"] "dirs" ["+1"] = none := by
  simp [cmdEvents, toolOptionsOk, dirsOk]

theorem cmdEvents_dirs_unknown_flag :
    cmdEvents ["w"] "dirs" ["-x"] = none := by
  simp [cmdEvents, toolOptionsOk, dirsOk]
theorem cmdEvents_shopt_o :
    cmdEvents ["w"] "shopt" ["-o"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, shoptOk]

theorem cmdEvents_shopt_o_name :
    cmdEvents ["w"] "shopt" ["-o", "errexit"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, shoptOk]

theorem cmdEvents_shopt_set :
    cmdEvents ["w"] "shopt" ["-s", "histappend"] = none := by
  simp [cmdEvents, toolOptionsOk, shoptOk]

theorem cmdEvents_enable_a :
    cmdEvents ["w"] "enable" ["-a"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, enableOk]

theorem cmdEvents_trap_p :
    cmdEvents ["w"] "trap" ["-p"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, trapOk]

theorem cmdEvents_trap_p_signal :
    cmdEvents ["w"] "trap" ["-p", "INT"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, trapOk]

theorem cmdEvents_trap_l :
    cmdEvents ["w"] "trap" ["-l"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, trapOk]

theorem cmdEvents_trap_install :
    cmdEvents ["w"] "trap" ["echo hi", "INT"] = none := by
  simp [cmdEvents, toolOptionsOk, trapOk]

theorem cmdEvents_trap_delete :
    cmdEvents ["w"] "trap" ["", "INT"] = none := by
  simp [cmdEvents, toolOptionsOk, trapOk]
theorem cmdEvents_alias_no_args :
    cmdEvents ["w"] "alias" [] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, aliasOk]

theorem cmdEvents_alias_print :
    cmdEvents ["w"] "alias" ["-p"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, aliasOk]

theorem cmdEvents_alias_name :
    cmdEvents ["w"] "alias" ["ll"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, aliasOk]

theorem cmdEvents_alias_define :
    cmdEvents ["w"] "alias" ["ll=ls -l"] = none := by
  simp [cmdEvents, toolOptionsOk, aliasOk]

theorem cmdEvents_unalias_all :
    cmdEvents ["w"] "unalias" ["-a"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, unaliasOk]

theorem cmdEvents_unalias_names :
    cmdEvents ["w"] "unalias" ["ll", "la"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, unaliasOk]

theorem cmdEvents_unalias_define_word :
    cmdEvents ["w"] "unalias" ["ll=ls -l"] = none := by
  simp [cmdEvents, toolOptionsOk, unaliasOk]

theorem cmdEvents_unalias_verbose :
    cmdEvents ["w"] "unalias" ["-v", "ll"] = none := by
  simp [cmdEvents, toolOptionsOk, unaliasOk]

theorem cmdEvents_unalias_no_args :
    cmdEvents ["w"] "unalias" [] = none := by
  simp [cmdEvents, toolOptionsOk, unaliasOk]

theorem cmdEvents_getopts_basic :
    cmdEvents ["w"] "getopts" ["ab:c", "opt"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, getoptsOk, getoptsSpecOk, isName]

theorem cmdEvents_getopts_leading_colon :
    cmdEvents ["w"] "getopts" [":ab:c", "opt"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, getoptsOk, getoptsSpecOk, isName]

theorem cmdEvents_getopts_named_program :
    cmdEvents ["w"] "getopts" ["-n", "prog", "ab:c", "opt"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, getoptsOk, getoptsSpecOk, isName]

theorem cmdEvents_getopts_empty_optstring :
    cmdEvents ["w"] "getopts" ["", "opt"] = none := by
  simp [cmdEvents, toolOptionsOk, getoptsOk, getoptsSpecOk]

theorem cmdEvents_getopts_marker_only :
    cmdEvents ["w"] "getopts" ["::", "opt"] = none := by
  simp [cmdEvents, toolOptionsOk, getoptsOk, getoptsSpecOk]

theorem cmdEvents_getopts_bad_char :
    cmdEvents ["w"] "getopts" ["a-b", "opt"] = none := by
  simp [cmdEvents, toolOptionsOk, getoptsOk, getoptsSpecOk]

theorem cmdEvents_getopts_bad_name :
    cmdEvents ["w"] "getopts" ["ab:c", "1opt"] = none := by
  simp [cmdEvents, toolOptionsOk, getoptsOk, isName]

theorem cmdEvents_getopts_named_flag_program :
    cmdEvents ["w"] "getopts" ["-n", "-x", "ab:c", "opt"] = none := by
  simp [cmdEvents, toolOptionsOk, getoptsOk]

theorem cmdEvents_getopts_missing_name :
    cmdEvents ["w"] "getopts" ["ab:c"] = none := by
  simp [cmdEvents, toolOptionsOk, getoptsOk]

theorem cmdEvents_getopts_extra :
    cmdEvents ["w"] "getopts" ["ab:c", "opt", "extra"] = none := by
  simp [cmdEvents, toolOptionsOk, getoptsOk]

theorem cmdEvents_times_no_args :
    cmdEvents ["w"] "times" [] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, timesOk]

theorem cmdEvents_times_argument :
    cmdEvents ["w"] "times" ["1"] = none := by
  simp [cmdEvents, toolOptionsOk, timesOk]

theorem cmdEvents_times_flag :
    cmdEvents ["w"] "times" ["-p"] = none := by
  simp [cmdEvents, toolOptionsOk, timesOk]

theorem cmdEvents_kill_l :
    cmdEvents ["w"] "kill" ["-l"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, killOk]

theorem cmdEvents_kill_L :
    cmdEvents ["w"] "kill" ["-L"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, killOk]

theorem cmdEvents_kill_l_signal :
    cmdEvents ["w"] "kill" ["-l", "9"] = none := by
  simp [cmdEvents, toolOptionsOk, killOk]

theorem cmdEvents_kill_pid :
    cmdEvents ["w"] "kill" ["1"] = none := by
  simp [cmdEvents, toolOptionsOk, killOk]

theorem cmdEvents_kill_signal :
    cmdEvents ["w"] "kill" ["-9", "1"] = none := by
  simp [cmdEvents, toolOptionsOk, killOk]

theorem cmdEvents_kill_no_args :
    cmdEvents ["w"] "kill" [] = none := by
  simp [cmdEvents, toolOptionsOk, killOk]

theorem cmdEvents_alias_two_names :
    cmdEvents ["w"] "alias" ["ll", "la"] = none := by
  simp [cmdEvents, toolOptionsOk, aliasOk]

theorem cmdEvents_alias_unknown_flag :
    cmdEvents ["w"] "alias" ["-x"] = none := by
  simp [cmdEvents, toolOptionsOk, aliasOk]

theorem cmdEvents_history_no_args :
    cmdEvents ["w"] "history" [] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, historyOk]

theorem cmdEvents_history_count :
    cmdEvents ["w"] "history" ["5"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, historyOk, isDigitsStr]

theorem cmdEvents_history_print :
    cmdEvents ["w"] "history" ["-p", "echo", "hi"] = some [] := by
  simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, historyOk, historyArgsOk]

theorem cmdEvents_history_clear :
    cmdEvents ["w"] "history" ["-c"] = none := by
  simp [cmdEvents, toolOptionsOk, historyOk, isDigitsStr]

theorem cmdEvents_history_delete :
    cmdEvents ["w"] "history" ["-d", "1"] = none := by
  simp [cmdEvents, toolOptionsOk, historyOk]

theorem cmdEvents_history_file :
    cmdEvents ["w"] "history" ["-w", "hist"] = none := by
  simp [cmdEvents, toolOptionsOk, historyOk]

theorem cmdEvents_history_append :
    cmdEvents ["w"] "history" ["-s", "echo hi"] = none := by
  simp [cmdEvents, toolOptionsOk, historyOk]

theorem cmdEvents_history_bad_count :
    cmdEvents ["w"] "history" ["x"] = none := by
  simp [cmdEvents, toolOptionsOk, historyOk, isDigitsStr]

theorem cmdEvents_history_print_no_arg :
    cmdEvents ["w"] "history" ["-p"] = none := by
  simp [cmdEvents, toolOptionsOk, historyOk, isDigitsStr]

theorem cmdEvents_unset_function_flag :
    cmdEvents ["w"] "unset" ["-f", "f"] = none := by
  simp [cmdEvents, toolOptionsOk, unsetOk]

theorem cmdEvents_unset_bad_name :
    cmdEvents ["w"] "unset" ["1x"] = none := by
  simp [cmdEvents, toolOptionsOk, unsetOk, isName]

theorem cmdEvents_unset_no_args :
    cmdEvents ["w"] "unset" [] = none := by
  simp [cmdEvents, toolOptionsOk, unsetOk]

theorem cmdEvents_stat_bad_format :
    cmdEvents ["w"] "stat" ["-c"] = none := by
  simp [cmdEvents, toolOptionsOk, optionsOk, statOperands, valueOk, clusterOk]

theorem cmdEvents_file_bad_option :
    cmdEvents ["w"] "file" ["-m", "magic", "data"] = none := by
  simp [cmdEvents, toolOptionsOk, optionsOk, filesOf, valueOk, clusterOk]

theorem cmdEvents_sed_multi_e_option_after_file :
    cmdEvents ["w"] "sed" ["-n", "-e", "1,2p", "data", "-e", "y/a/b/"] = none := by
  simp [cmdEvents, toolOptionsOk, sedScriptsOf, sedScripts, sedScriptOk,
    sedAddress, sedSegment, optionsOk, clusterOk]

-- Process substitution: the frontend sequences a producer before
-- and a consumer after the enclosing command, with the sentinel
-- standing in for the placeholder argument. The sentinel keeps
-- its argument position, so the words around it keep their roles
-- and it names no file, and the `Seq` join flows the producer's reads into
-- the enclosing command's writes and its reads into the consumer's
-- writes. A sentinel anywhere else is refused.
/-- The sentinel keeps its argument position, so `diff <(…) b`
is decided as a two-operand diff whose first operand is a stream:
only `b` is read, and its flow to stdout is the command's own. -/
theorem evalShCwd_procsubst_sentinel (cwd : NormPath) :
    evalShCwd [] cwd (.simple (.lit "diff") [.lit procSubstSentinel, .lit "b"] [] [] none) =
      some (cwd, [.read (joinPath cwd "b"), .read (joinPath cwd "b" ++ [treeMark]),
        .flow (joinPath cwd "b") stdoutPath, .flow (joinPath cwd "b" ++ [treeMark]) stdoutPath]) := by
  have hok : (procSubstOk (.lit "diff") [.lit procSubstSentinel, .lit "b"] [] [] &&
      cmdSubstOk (.lit "diff") [.lit procSubstSentinel, .lit "b"] []) = true := by
    simp only [procSubstOk, cmdSubstOk, isProcSubstWord,
      hasCmdSubst_lit_ne (s := "diff") (by simp),
      hasCmdSubst_lit_procsubstSentinel,
      hasCmdSubst_lit_ne (s := "b") (by simp),
      List.any_cons, List.any_nil, Bool.not_false, Bool.and_true]
    decide
  unfold evalShCwd
  rw [if_pos hok]
  have hdiff : diffOperands [procSubstSentinel, "b"] = [procSubstSentinel, "b"] := by decide +kernel
  have hread : procSubstReads cwd [procSubstSentinel, "b"] = [.read (joinPath cwd "b")] := by
    simp [procSubstReads, isProcSubstArg, procSubstSentinel]
  have hgate : toolOptionsOk "diff" [procSubstSentinel, "b"] = true := by decide +kernel
  have htree : treeReads cwd ([procSubstSentinel, "b"].filter (· != "-")) = [.read (joinPath cwd "b" ++ [treeMark])] := by
    simp [treeReads, procSubstSentinel, isProcSubstArg]
  have hcevs : cmdEvents cwd "diff" [procSubstSentinel, "b"] =
      some ([.read (joinPath cwd "b")] ++ [.read (joinPath cwd "b" ++ [treeMark])]) := by
    simp [cmdEvents, cmdSpecOk, hgate, cmdEventsList, hdiff, hread, htree]
  have hse : simpleEvents cwd "diff" [procSubstSentinel, "b"] [] =
      some ([.read (joinPath cwd "b"), .read (joinPath cwd "b" ++ [treeMark])] ++
        [.flow (joinPath cwd "b") stdoutPath, .flow (joinPath cwd "b" ++ [treeMark]) stdoutPath]) := by
    simp [simpleEvents, hcevs]
  simp [evalWord, embeddedEvents, hse]

theorem evalShCwd_procsubst_sentinel_cmd (cwd : NormPath) :
    evalShCwd [] cwd (.simple (.lit procSubstSentinel) [.lit "b"] [] [] none) = none := by
  have hok : ¬ ((procSubstOk (.lit procSubstSentinel) [.lit "b"] [] [] &&
      cmdSubstOk (.lit procSubstSentinel) [.lit "b"] []) = true) := by
    simp [procSubstOk, isProcSubstWord, procSubstSentinel]
  unfold evalShCwd
  rw [if_neg hok]

/-- Keeping the sentinel in place keeps the role of the words
around it: `grep <(…) secret` reads `secret` as a file, not as
the pattern, and the pattern position stays a stream, so the
read of `secret` remains in the trace. -/
theorem evalShCwd_procsubst_pattern_position (cwd : NormPath) :
    evalShCwd [] cwd (.simple (.lit "grep") [.lit procSubstSentinel, .lit "secret"] [] [] none) =
      some (cwd, [.read (joinPath cwd "secret"),
        .flow (joinPath cwd "secret") stdoutPath]) := by
  have hok : (procSubstOk (.lit "grep") [.lit procSubstSentinel, .lit "secret"] [] [] &&
      cmdSubstOk (.lit "grep") [.lit procSubstSentinel, .lit "secret"] []) = true := by
    simp only [procSubstOk, cmdSubstOk, isProcSubstWord,
      hasCmdSubst_lit_ne (s := "grep") (by simp),
      hasCmdSubst_lit_procsubstSentinel,
      hasCmdSubst_lit_ne (s := "secret") (by simp),
      List.any_cons, List.any_nil, Bool.not_false, Bool.and_true]
    decide
  unfold evalShCwd
  rw [if_pos hok]
  have hgrep : grepFiles [procSubstSentinel, "secret"] = ["secret"] := by decide +kernel
  have hread : procSubstReads cwd ["secret"] = [.read (joinPath cwd "secret")] := by
    simp [procSubstReads, isProcSubstArg, procSubstSentinel]
  have hgate : toolOptionsOk "grep" [procSubstSentinel, "secret"] = true := by decide +kernel
  have hrec : hasShort "rR" [procSubstSentinel, "secret"] = false := by
    simp [hasShort, procSubstSentinel]
  have hcevs : cmdEvents cwd "grep" [procSubstSentinel, "secret"] =
      some [.read (joinPath cwd "secret")] := by
    simp [cmdEvents, cmdSpecOk, hgate, cmdEventsList, hgrep, hread, hrec]
  have hse : simpleEvents cwd "grep" [procSubstSentinel, "secret"] [] =
      some [.read (joinPath cwd "secret"), .flow (joinPath cwd "secret") stdoutPath] := by
    simp [simpleEvents, hcevs]
  simp [evalWord, embeddedEvents, hse]

theorem evalShCwd_procsubst_sentinel_redir (cwd : NormPath) :
    evalShCwd [] cwd (.simple (.lit "cat") [] [{ kind := .outRedir, target := .lit procSubstSentinel }] [] none) =
      none := by
  have hok : ¬ ((procSubstOk (.lit "cat") [] [{ kind := .outRedir, target := .lit procSubstSentinel }] [] &&
      cmdSubstOk (.lit "cat") [] [{ kind := .outRedir, target := .lit procSubstSentinel }]) = true) := by
    simp [procSubstOk, isProcSubstWord, procSubstSentinel]
  unfold evalShCwd
  rw [if_neg hok]

/-- A `cat` of one operand reads it and flows it to stdout. -/
theorem evalShCwd_cat_one (cwd : NormPath) (f : String) (hf : f ≠ procSubstSentinel)
    (hph : f ≠ "\x00cmdsubst")
    (hcat : cmdEvents cwd "cat" [f] = some [.read (joinPath cwd f)]) :
    evalShCwd [] cwd (.simple (.lit "cat") [.lit f] [] [] none) =
      some (cwd, [.read (joinPath cwd f), .flow (joinPath cwd f) stdoutPath]) := by
  have hok : (procSubstOk (.lit "cat") [.lit f] [] [] &&
      cmdSubstOk (.lit "cat") [.lit f] []) = true := by
    simp [procSubstOk, isProcSubstWord, procSubstSentinel, hf, cmdSubstOk,
      hasCmdSubst_lit_ne (s := "cat") (by simp),
      hasCmdSubst_lit_ne (s := f) hph]
  unfold evalShCwd
  rw [if_pos hok]
  simp [evalWord, hf, embeddedEvents, simpleEvents, hcat]

/-- A `sort -o out` writes `out`. -/
theorem evalShCwd_sort_out (cwd : NormPath) :
    evalShCwd [] cwd (.simple (.lit "sort") [.lit "-o", .lit "out"] [] [] none) =
      some (cwd, [.write (joinPath cwd "out")]) := by
  have hok : (procSubstOk (.lit "sort") [.lit "-o", .lit "out"] [] [] &&
      cmdSubstOk (.lit "sort") [.lit "-o", .lit "out"] []) = true := by
    simp [procSubstOk, isProcSubstWord, procSubstSentinel, cmdSubstOk,
      hasCmdSubst_lit_ne (s := "sort") (by simp),
      hasCmdSubst_lit_ne (s := "-o") (by simp),
      hasCmdSubst_lit_ne (s := "out") (by simp)]
  have hsort : sortOut ["-o", "out"] = some "out" := by decide +kernel
  unfold evalShCwd
  rw [if_pos hok]
  simp [evalWord, embeddedEvents, simpleEvents, cmdEvents, cmdEventsList,
    toolOptionsOk, cmdSpecOk, optionsOk, clusterOk, filesOf, operandsSkipping,
    valueOk, procSubstSentinel, hsort, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]

/-- A producer's read flows to the enclosing command's stdout,
through the same `Seq` join as any sequence. -/
theorem evalShCwd_procsubst_producer_join (cwd : NormPath) :
    evalShCwd [] cwd (.seq (.simple (.lit "cat") [.lit "a"] [] [] none)
      (.simple (.lit "diff") [.lit procSubstSentinel, .lit "b"] [] [] none)) =
      some (cwd, [.read (joinPath cwd "a"), .flow (joinPath cwd "a") stdoutPath,
        .read (joinPath cwd "b"), .read (joinPath cwd "b" ++ [treeMark]),
        .flow (joinPath cwd "b") stdoutPath, .flow (joinPath cwd "b" ++ [treeMark]) stdoutPath]) := by
  have ha : "a" ≠ procSubstSentinel := by decide
  have hcat : cmdEvents cwd "cat" ["a"] = some [.read (joinPath cwd "a")] := by
    simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, optionsOk, clusterOk,
      filesOf, valueOk, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]
  have h1 : evalShCwd [] cwd (.simple (.lit "cat") [.lit "a"] [] [] none) =
      some (cwd, [.read (joinPath cwd "a"), .flow (joinPath cwd "a") stdoutPath]) :=
    evalShCwd_cat_one cwd "a" ha (by simp) hcat
  have h2 : evalShCwd [] cwd (.simple (.lit "diff") [.lit procSubstSentinel, .lit "b"] [] [] none) =
      some (cwd, [.read (joinPath cwd "b"), .read (joinPath cwd "b" ++ [treeMark]),
        .flow (joinPath cwd "b") stdoutPath, .flow (joinPath cwd "b" ++ [treeMark]) stdoutPath]) :=
    evalShCwd_procsubst_sentinel cwd
  unfold evalShCwd
  simp only [h1, h2]
  simp [joinTraces, crossFlows]

/-- A consumer's write receives the enclosing command's reads,
through the same `Seq` join as any sequence. -/
theorem evalShCwd_procsubst_consumer_join (cwd : NormPath) :
    evalShCwd [] cwd (.seq (.simple (.lit "cat") [.lit "data"] [] [] none)
      (.simple (.lit "sort") [.lit "-o", .lit "out"] [] [] none)) =
      some (cwd, [.read (joinPath cwd "data"), .flow (joinPath cwd "data") stdoutPath,
        .write (joinPath cwd "out"), .flow (joinPath cwd "data") (joinPath cwd "out")]) := by
  have ha : "data" ≠ procSubstSentinel := by decide
  have hcat : cmdEvents cwd "cat" ["data"] = some [.read (joinPath cwd "data")] := by
    simp [cmdEvents, cmdEventsList, toolOptionsOk, cmdSpecOk, optionsOk, clusterOk,
      filesOf, valueOk, procSubstReads, procSubstWrites, isProcSubstArg, procSubstSentinel]
  have h1 : evalShCwd [] cwd (.simple (.lit "cat") [.lit "data"] [] [] none) =
      some (cwd, [.read (joinPath cwd "data"), .flow (joinPath cwd "data") stdoutPath]) :=
    evalShCwd_cat_one cwd "data" ha (by simp) hcat
  have h2 : evalShCwd [] cwd (.simple (.lit "sort") [.lit "-o", .lit "out"] [] [] none) =
      some (cwd, [.write (joinPath cwd "out")]) := evalShCwd_sort_out cwd
  unfold evalShCwd
  simp only [h1, h2]
  simp [joinTraces, crossFlows]

#guard [.seq (cd "sub") catData, .seq (.and (cd "sub") (cd "..")) catData, .or (cd "sub") catData,
    .and (.or catData (cd "sub")) catData, .pipe (cd "sub") catData, .pipe catData (cd "sub"),
    .ifElse (cd "sub") catData catData, .ifElse catData (cd "sub") catData,
    .forIn "d" [.lit "a"] (cd "sub"), .and (cd "-") catData, .and (cd "-P") catData,
    .and (.simple (.lit "cd") [.var "d"] [] [] none) catData,
    .simple (.lit "cd") [.lit "sub"] [] [("CDPATH", .lit "/")] none,
    .seq (.simple (.var "c") [.lit "sub"] [] [] none) catData].all (!cdOk ·)

end Verish.Sh
