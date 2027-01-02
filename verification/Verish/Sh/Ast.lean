import Verish.Py.Ast

/-!
# Shell IR AST (matches the shared JSON IR contract)
-/
namespace Verish.Sh

/-- A shell word: literal, variable, concatenation, or opaque. -/
inductive Word : Type where
  | lit : String → Word
  | var : String → Word
  | concat : List Word → Word
  /-- `${name:-word}`, `${name-word}`, `${name:+word}` or
  `${name+word}`. `useDefault` is true for `-`, false for `+`;
  `colon` is the `:` form, which also treats an empty value as unset. -/
  | default : String → Bool → Bool → Word → Word
  /-- `${name:=word}` or `${name=word}`. `colon` is true for the
  `:` form, which also treats an empty value as unset. The
  assignment itself is unmodeled, so only the expanded value is
  decided: the bound value when usable, the replacement when
  unset (or empty under `:`), and `none` when unset. -/
  | assign : String → Bool → Word → Word
  /-- `${name:?word}` or `${name?word}`. `colon` is true for the
  `:` form, which also treats an empty value as unset. The
  message word is never evaluated: a usable value expands to
  itself and an unusable one is `none`. -/
  | error : String → Bool → Word → Word
  /-- `${name#pat}`, `${name##pat}`, `${name%pat}` or
  `${name%%pat}` with a literal pattern. `prefix` is true for `#`,
  `longest` distinguishes the doubled form; a literal matches at
  one length only, so both forms agree on the value. -/
  | trim : String → Bool → Bool → String → Word
  /-- `${name/pat/repl}`, `${name//pat/repl}`, `${name/pat}` or
  `${name//pat}` with a literal pattern. `all` is true for the
  doubled form, which replaces every occurrence; otherwise only
  the first occurrence is replaced. The replacement is a general
  word evaluated from the environment. -/
  | subst : String → Bool → String → Word → Word
  /-- `${#name}`: the length of the value. -/
  | length : String → Word
  /-- `${name:offset[:length]}` with integer-literal bounds, in
  bytes. A negative offset counts from the end of the value, and
  a negative length counts from the end as well. -/
  | sub : String → Int → Option Int → Word
  /-- `${name^^}`, `${name^}`, `${name,,}`, `${name,}`,
  `${name@U}` or `${name@L}`. `upper` is true for the `^` and
  `@U` forms; `all` distinguishes the doubled and `@` forms,
  which convert every character rather than only the first. -/
  | case : String → Bool → Bool → Word
  /-- `${!name}`: the value of the variable named by the value of
  `name`. Both bindings must be present for a single result. -/
  | indirect : String → Word
  /-- A word with an expansion that is not in quotes. -/
  | split : Word → Word
  | opaqueWord : String → Word
  deriving Repr, Inhabited

inductive RedirKind : Type where
  | inRedir : RedirKind
  | outRedir : RedirKind
  | append : RedirKind
  /-- `2>FILE` (stderr to a file). -/
  | errOut : RedirKind
  /-- `2>>FILE` (stderr appended to a file). -/
  | errAppend : RedirKind
  /-- `2>&1` (stderr merged into stdout). -/
  | errMerge : RedirKind
  /-- `<<<WORD` (herestring: the word plus a newline on stdin). -/
  | herestring : RedirKind
  /-- `<<DELIM` / `<<-DELIM` (heredoc: the body lines on stdin). -/
  | heredoc : RedirKind
  /-- `N<FILE` for a descriptor other than `0` (a read of the file). -/
  | fdIn : RedirKind
  /-- `N>FILE` or `N>>FILE` for a descriptor other than `1` (a write). -/
  | fdOut : RedirKind
  /-- `N<<<WORD` (herestring on descriptor `N`). -/
  | fdHerestring : RedirKind
  /-- `N>&M` or `N<&M` for other `N` and `M`, or any
  close (`N>&-` / `N<&-`): a dup or close names no file. -/
  | fdDup : RedirKind
  /-- `N>&1` for a descriptor other than `2`, or `1>&M`: the output can
  reach the caller, so it counts as a flow to stdout. -/
  | fdDupOut : RedirKind
  deriving Repr, Inhabited, DecidableEq

structure Redir where
  kind : RedirKind
  target : Word
  deriving Repr, Inhabited

inductive ShAst : Type where
  | simple : Word → List Word → List Redir → List (String × Word) → Option Verish.Py.PyAst → ShAst
  | pipe : ShAst → ShAst → ShAst
  | neg : ShAst → ShAst
  | seq : ShAst → ShAst → ShAst
  | and : ShAst → ShAst → ShAst
  | or : ShAst → ShAst → ShAst
  | forIn : String → List Word → ShAst → ShAst
  | ifElse : ShAst → ShAst → ShAst → ShAst
  | whileDo : ShAst → ShAst → ShAst
  | subshell : ShAst → ShAst
  | opaque : String → ShAst
  deriving Repr, Inhabited

end Verish.Sh
