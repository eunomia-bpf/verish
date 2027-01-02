import PyLean.PyGrammar.Peg.Interp
import Verish.Py.Analyzer

/-!
# Python source frontend

`translate` parses Python source with the in-tree model of CPython's PEG parser
and lowers the tree to `PyAst`.  It accepts only straight-line code in which
every file path is a compile-time constant.  Any other construct yields `none`,
which the analyzer maps to the rejecting summary.

The soundness statements below are relative to the trace semantics `runPy`.
That the lowering and `runPy` agree with CPython is not proved.  Allowlisted
imports are assumed to reach the standard library, as under `python3 -I`.
-/
namespace Verish.Py.Source

open PyLean.PyGrammar
open PyLean.PyGrammar.Peg (seqOf)

/-- What a module-level name is known to hold. -/
inductive Bind where
  /-- A string constant. -/
  | lit (s : String)
  /-- A `pathlib.Path` of a constant string. -/
  | path (s : String)
  /-- A value of a builtin type whose contents are unknown. -/
  | data
  /-- An open file on a constant path. -/
  | file (path mode : String)
  | osMod
  | sysMod
  | pathlibMod
  | pathCls
  /-- A name bound by `from os import path` to the `os.path` submodule. -/
  | pathMod
  /-- A name bound by `from <module> import <fn>`: the modeled
  function of that module, lowered as the qualified form. -/
  | modFn (module fn : String)
  /-- A closed file: every use is rejected. -/
  | closed

abbrev Scope := List (String × Bind)

def text (cps : List Nat) : String := String.ofList (cps.map Char.ofNat)

/-- The number of elements in a `.seq` field. -/
def assemblySeqLen : Ast → Nat
  | .seq xs => xs.length
  | _ => 0

/-- Whether every element of a `.seq` field after the first satisfies `p`. -/
def seqTailAll (p : Ast → Bool) : Ast → Bool
  | .seq (_ :: rest) => rest.all p
  | _ => false

/-- A string assembly method of the given arity: `join` and
`format_map` take exactly one argument, `format` at least one. -/
def assemblyList (meth : String) (args : List Ast) : Bool :=
  ((meth == "join" || meth == "format_map") && args.length == 1 ||
    meth == "format" && !args.isEmpty)

/-- `assemblyList` for a `.seq` argument field. -/
def assemblySeq (meth : String) (args : Ast) : Bool :=
  match args with
  | .seq xs => assemblyList meth xs
  | _ => false

/-- Whether `e` is a call to the `set` builtin, whose iterable the
`sorted(..., reverse=...)` arm keeps behind the Rust frontend's
line-set gate. -/
def isSetCall : Ast → Bool
  | .node .Call [.node .Name (.ident g :: _) _, _, _] _ => text g == "set"
  | _ => false

/-- The accepted argument-count range of a value-only string
method, or `none` for any other name. Every form lowers through
the one generic `callPure` rule over the receiver and the
arguments, exactly as the zero-argument `strip`/`lower` forms do.
`split` and `splitlines` take value arguments only, as for the
other string methods in this table. -/
def stringValueArity : String → Option (Nat × Nat)
  | "strip" | "lstrip" | "rstrip" | "removeprefix" | "removesuffix" => some (0, 1)
  | "replace" | "partition" | "rpartition" => some (2, 2)
  | "startswith" | "endswith" | "center" | "zfill" => some (1, 1)
  | "find" | "index" | "rfind" | "rindex" | "count" => some (1, 3)
  | "rsplit" => some (0, 2)
  | "split" => some (0, 2)
  | "splitlines" => some (0, 1)
  | "encode" | "decode" => some (0, 2)
  | "translate" => some (1, 1)
  | "ljust" | "rjust" => some (1, 2)
  -- Set algebra and `copy` build a new set, dict or list, and
  -- `hex` renders a bytes value as text: each returns a fresh
  -- value, so the receiver and every operand decide through the
  -- same generic `callPure` rule. Class methods on a type name
  -- (`dict.fromkeys`, `bytes.fromhex`) stay refused.
  | "union" | "intersection" | "difference" | "symmetric_difference" => some (1, 1000000)
  | "issubset" | "issuperset" | "isdisjoint" => some (1, 1)
  | "copy" => some (0, 0)
  | "hex" => some (0, 2)
  | "isalnum" | "isalpha" | "isdecimal" | "isdigit" | "isidentifier" | "islower"
    | "isnumeric" | "isprintable" | "isspace" | "istitle" | "isupper" | "isascii"
    | "title" | "capitalize" | "swapcase" | "casefold" => some (0, 0)
  | "expandtabs" => some (0, 1)
  | _ => none

/-- The accepted argument-count range of a pure `os.path` value
function, or `none` for any other name. Every form lowers through
the one generic `callPure` rule over every argument, exactly as a
value-only builtin does; the name and the range are the only
per-name facts, so a count outside the range or a keyword stays
refused. -/
def pathValueArity : String → Option (Nat × Nat)
  | "basename" | "dirname" | "normpath" | "splitext" => some (1, 1)
  | "relpath" | "commonpath" => some (1, 1000000)
  | _ => none

/-- Whether a call on the `os.path` module matches `pathValueArity`,
for the `.seq` argument field of a call node. -/
def pathValueAritySeq : String → Ast → Bool
  | meth, .seq args =>
    match pathValueArity meth with
    | some (lo, hi) => lo ≤ args.length ∧ args.length ≤ hi
    | none => false
  | _, _ => false

/-- Whether a call matches `stringValueArity`, for the `.seq`
argument field of a call node. -/
def stringValueAritySeq : String → Ast → Bool
  | meth, .seq args =>
    match stringValueArity meth with
    | some (lo, hi) => lo ≤ args.length ∧ args.length ≤ hi
    | none => false
  | _, _ => false

/-- The accepted argument-count range of a value-only builtin, or
`none` for any other name. Every form lowers through the one
generic `callPure` rule over every argument, exactly as the
single-argument forms do; the range is the only per-name fact,
so a count outside it and keyword forms stay refused. -/
def valueOnlyArity : String → Option (Nat × Nat)
  | "pow" | "isinstance" | "issubclass" => some (2, 3)
  -- `divmod` takes exactly two arguments; a third is a type error
  -- in Python, not a modulus form as with `pow`.
  | "divmod" => some (2, 2)
  | "hasattr" => some (2, 2)
  -- The three-argument form carries a default value, which
  -- decides through the same rule as the other arguments.
  | "getattr" => some (2, 3)
  | "ascii" => some (1, 1)
  -- `int()`, `float()` and `str()` are valid zero-argument calls;
  -- `round`, `sum` and `next` raise with none.
  | "int" | "float" | "str" => some (0, 2)
  | "round" | "sum" | "next" => some (1, 2)
  | "min" | "max" => some (1, 1000000)
  | "zip" => some (0, 1000000)
  | "enumerate" => some (1, 2)
  | "reversed" | "any" | "all" | "iter" | "memoryview" => some (1, 1)
  | "slice" => some (1, 3)
  -- `vars()` returns the value of each variable, also of a secret one, but
  -- the call names none of them. `dir()` returns only names.
  | "dir" => some (0, 1)
  | "vars" => some (1, 1)
  -- `input` reads one line from stdin, which names no file, so it
  -- reports no event of its own; `expr` prints a prompt.
  | "input" => some (0, 1)
  | "tuple" => some (0, 1)
  -- `list()`, `set()` and `frozenset()` are valid zero-argument
  -- calls, like `tuple()`.
  | "list" | "set" | "frozenset" => some (0, 1)
  | "bool" => some (0, 1)
  | "complex" | "bytes" | "bytearray" | "dict" => some (0, 2)
  | _ => none

/-- Is a node the literal name of an attribute that does not start with `_`?
`f.__globals__` has the value of each global variable, also of a secret one, but
the expression names none of them. -/
def publicAttribute : Ast → Bool
  | .node .Constant (.const (.str s) :: _) _ => !(text s).startsWith "_"
  | _ => false

/-- Whether a call matches `valueOnlyArity`, for the `.seq`
argument field of a call node. `getattr` also needs a `publicAttribute`. -/
def valueOnlyAritySeq : String → Ast → Bool
  | f, .seq args =>
    (f != "getattr" || (args[1]?.map publicAttribute).getD false) &&
    match valueOnlyArity f with
    | some (lo, hi) => lo ≤ args.length ∧ args.length ≤ hi
    | none => false
  | _, _ => false

/-- The accepted argument-count range of a value-only class
constructor on a bare type name (`bytes.fromhex`, `str.maketrans`,
`dict.fromkeys`), or `none` for any other class or method. Every
form lowers through the one generic `callPure` rule over every
argument, exactly as a value-only builtin does; the class name and
the range are the only per-name facts, so a wrong class, a count
outside the range or a keyword stays refused. -/
def classValueArity : String → String → Option (Nat × Nat)
  | "bytes", "fromhex" => some (1, 1)
  | "str", "maketrans" => some (1, 3)
  | "dict", "fromkeys" => some (1, 2)
  | _, _ => none

/-- Whether a call on the bare class name matches `classValueArity`,
for the `.seq` argument field of a call node. -/
def classValueAritySeq : String → String → Ast → Bool
  | cls, meth, .seq args =>
    match classValueArity cls meth with
    | some (lo, hi) => lo ≤ args.length ∧ args.length ≤ hi
    | none => false
  | _, _, _ => false

/-- Is a node a literal such as `'a'` or `1`? -/
def isConstantNode : Ast → Bool
  | .node .Constant _ _ => true
  | _ => false

/-- Builtins the lowering gives a meaning to; rebinding one is rejected. -/
def reserved (x : String) : Bool :=
  ["open", "print", "len", "str", "int", "repr", "abs", "float", "bool", "round", "chr",
    "ord", "hex", "oct", "bin", "type", "format", "range", "hash", "callable", "id", "list",
    "tuple", "set", "frozenset", "bytes", "bytearray", "dict", "complex",
    "pow", "divmod", "zip", "enumerate", "reversed", "sum", "next", "any", "all",
    "iter", "isinstance", "issubclass", "hasattr", "getattr", "slice", "memoryview", "dir", "vars", "ascii", "input",
    "map", "filter"].contains x
    || x.startsWith "__"

/-- The plain names a `for` target unpacks into, or `none` for a
starred or non-name element and for an empty target. A tuple or list
target recurses through its elements, in order. -/
def forTargetNames : Ast → Option (List String)
  | .node .Name (.ident x :: _) _ => some [text x]
  | .node .Tuple [.seq elts, _] _ => elts.foldrM (fun e acc => (forTargetNames e).bind fun ns => some (ns ++ acc)) ([] : List String)
  | .node .List [.seq elts, _] _ => elts.foldrM (fun e acc => (forTargetNames e).bind fun ns => some (ns ++ acc)) ([] : List String)
  | _ => none

/-- The targets of the `for` loops inside a branch or another loop. -/
def nestedTargets : Nat → Bool → Ast → List String
  | 0, _, _ => []
  | n + 1, nested, .node .For (target :: rest) _ =>
    (if nested then (forTargetNames target).getD [] else []) ++ rest.flatMap (nestedTargets n true)
  | n + 1, _, .node .If xs _ | n + 1, _, .node .Match xs _ | n + 1, _, .node .While xs _ =>
    xs.flatMap (nestedTargets n true)
  | n + 1, nested, .node _ xs _ | n + 1, nested, .seq xs => xs.flatMap (nestedTargets n nested)
  | _, _, _ => []

/-- Does a tree have the name `x` outside the bodies of the loops with the
target `x`? -/
def usedOutsideLoop (x : String) : Nat → Ast → Bool
  | 0, _ => true
  | n + 1, .node .For [target, iter, body, orelse, _] _ =>
    let own := ((forTargetNames target).getD []).contains x
    (!own && (usedOutsideLoop x n target || usedOutsideLoop x n body)) ||
      usedOutsideLoop x n iter || usedOutsideLoop x n orelse
  | _, .node .Name (.ident y :: _) _ => text y == x
  | n + 1, .node _ xs _ | n + 1, .seq xs => xs.any (usedOutsideLoop x n)
  | _, _ => false

/-- The checker drops the assignments of a branch after it and decides only one
iteration of a loop. So the target of a nested loop must not be used outside its
loop: the use would not get the value. -/
def nestedTargetsLocal (n : Nat) (e : Ast) : Bool :=
  (nestedTargets n false e).all fun x => !usedOutsideLoop x n e

/-- A `for` target is usable when every unpacked name is fresh and
unreserved, no name repeats, and at least one name is unpacked: the
body is decided against the outer scope, so an already-bound name
would be read as the stale value. -/
def forTargetsOk (Γ : Scope) (target : Ast) : Bool :=
  match forTargetNames target with
  | some names => !names.isEmpty && names.all (fun x =>
      !reserved x && (Γ.lookup x).isNone)
    && names.length == names.eraseDups.length
  | none => false

def bind (Γ : Scope) (x : String) (b : Bind) : Option Scope :=
  -- Importing the `Path` class — under its own name or an `as`
  -- alias — is the modeled form, not an assignment to a reserved name.
  if reserved x then none else some ((x, b) :: Γ)

/-- `..` is rejected: lexical normalisation disagrees with symlink resolution. -/
def plainPath (s : String) : Option String :=
  if (s.splitOn "/").contains ".." then none else some s

/-- Join relative constant components; an absolute or empty one is rejected. -/
def joinConst (a b : String) : Option String :=
  if b.startsWith "/" || b.isEmpty || a.isEmpty then none else some (a ++ "/" ++ b)

/-- Open modes, normalised to the spelling `runPy` interprets. A
`+` mode is the same access with both directions enabled, so it
normalises to the one read-write class `rw`, in either spelling
order and with either text or binary suffix. -/
def openMode : String → Option String
  | "r" | "rt" => some "r"
  | "rb" => some "rb"
  | "w" | "wb" | "a" | "ab" | "x" | "xb" => some "w"
  | "r+" | "rb+" | "r+b" | "w+" | "wb+" | "w+b" | "a+" | "ab+" | "a+b"
  | "x+" | "xb+" | "x+b" => some "rw"
  | _ => none

/-- The value of a constant string expression. -/
def constStr (Γ : Scope) : Nat → Ast → Option String
  | 0, _ => none
  | n + 1, e =>
    match e with
    | .node .Constant (.const (.str s) :: _) _ => some (text s)
    | .node .Name (.ident x :: _) _ =>
      match Γ.lookup (text x) with
      | some (.lit s) => some s
      | _ => none
    | .node .BinOp [l, .node .Add _ _, r] _ =>
      match constStr Γ n l, constStr Γ n r with
      | some a, some b => some (a ++ b)
      | _, _ => none
    | .node .Call [.node .Attribute (.node .Attribute (.node .Name (.ident m :: _) _ ::
        .ident p :: _) _ :: .ident j :: _) _, .seq (a :: rest), .seq []] _ =>
      match Γ.lookup (text m), text p, text j with
      | some .osMod, "path", "join" =>
        rest.foldl (fun acc b => acc.bind fun s => (constStr Γ n b).bind (joinConst s))
          (constStr Γ n a)
      | _, _, _ => none
    -- `from os import path` binds the same `join`.
    | .node .Call [.node .Attribute (.node .Name (.ident m :: _) _ :: .ident j :: _) _,
        .seq (a :: rest), .seq []] _ =>
      match Γ.lookup (text m), text j with
      | some .pathMod, "join" =>
        rest.foldl (fun acc b => acc.bind fun s => (constStr Γ n b).bind (joinConst s))
          (constStr Γ n a)
      | _, _ => none
    | _ => none

/-- The path of a constant `pathlib.Path` expression. -/
def constPath (Γ : Scope) : Nat → Ast → Option String
  | 0, _ => none
  | n + 1, e =>
    match e with
    | .node .Name (.ident x :: _) _ =>
      match Γ.lookup (text x) with
      | some (.path s) => some s
      | _ => none
    | .node .Call [.node .Name (.ident c :: _) _, .seq [a], .seq []] _ =>
      match Γ.lookup (text c) with
      | some .pathCls => constStr Γ n a
      | _ => none
    | .node .BinOp [l, .node .Div _ _, r] _ =>
      match constPath Γ n l, constStr Γ n r with
      | some a, some b => joinConst a b
      | _, _ => none
    | _ => none

/-- Whether an `open` option value is a literal: a number, a
boolean, `None` or a string, with a unary minus on a numeric
literal as the one signed spelling. The options carry no effect
of their own, so a literal decides nothing; a non-literal would
be a value the frontend cannot re-check, and stays refused. -/
def openOptionLit : Ast → Bool
  | .node .Constant (.const (.int _) :: _) _ => true
  | .node .Constant (.const .true_ :: _) _ => true
  | .node .Constant (.const .false_ :: _) _ => true
  | .node .Constant (.const .none :: _) _ => true
  | .node .Constant (.const (.str _) :: _) _ => true
  | .node .Constant (.const (.bytes _) :: _) _ => true
  | .node .UnaryOp [_, .node .Constant (.const (.int _) :: _) _] _ => true
  | _ => false

/-- Whether one `open` keyword is an accepted option: a literal
`buffering`, a literal-string or `None` `encoding`, `errors` or
`newline`, or a boolean or numeric `closefd`. `file` and `mode`
are handled by the caller. -/
def openOptionKw : Ast → Bool
  | .node .keyword_ [.ident k, v] _ =>
    match text k with
    | "buffering" => openOptionLit v
    | "encoding" | "errors" | "newline" =>
      match v with
      | .node .Constant (.const (.str _) :: _) _ => true
      | .node .Constant (.const .none :: _) _ => true
      | _ => false
    | "closefd" =>
      match v with
      | .node .Constant (.const (.int _) :: _) _ => true
      | .node .Constant (.const .true_ :: _) _ => true
      | .node .Constant (.const .false_ :: _) _ => true
      | _ => false
    | _ => false
  | _ => false

/-- `open(file, mode, buffering, encoding, errors, newline, closefd)`
with constant arguments, in either spelling of the first two
slots. The path and the mode decide as before; the remaining
options are literals only, so they decide nothing. A positional
option past the mode, an unknown or duplicated keyword, or a
`**` unpacking stays refused. -/
def openCall (Γ : Scope) (n : Nat) : Ast → Option (String × String)
  | .node .Call [.node .Name (.ident o :: _) _, .seq args, .seq kws] _ =>
    if text o != "open" || args.length > 2 then none else
    -- Split the keyword list into the `file`/`mode` slots and the
    -- effect-free options, rejecting any other or repeated name.
    let rec split : List Ast → Option Ast → Option Ast → List String → Option (Option Ast × Option Ast × List String)
      | [], p, m, seen => some (p, m, seen)
      | (.node .keyword_ [.ident k, v] _ :: rest), p, m, seen =>
        if seen.contains (text k) then none
        else match text k with
          | "file" => if p.isSome then none else split rest (some v) m (seen ++ [text k])
          | "mode" => if m.isSome then none else split rest p (some v) (seen ++ [text k])
          | "buffering" | "encoding" | "errors" | "newline" | "closefd" =>
            if openOptionKw (.node .keyword_ [.ident k, v] none) then split rest p m (seen ++ [text k]) else none
          | _ => none
      | _, _, _, _ => none
    match args, split kws none none [] with
    | [p], some (none, none, _) => ((constStr Γ n p).bind plainPath).map (·, "r")
    | [p], some (none, some mv, _) =>
      match (constStr Γ n p).bind plainPath, (constStr Γ n mv).bind openMode with
      | some p, some m => some (p, m)
      | _, _ => none
    | [p, m], some (none, none, _) =>
      match (constStr Γ n p).bind plainPath, (constStr Γ n m).bind openMode with
      | some p, some m => some (p, m)
      | _, _ => none
    | [p, m], some (none, some mv, _) =>
      -- `mode` given twice, once positionally and once by name.
      none
    | [], some (some pv, none, _) =>
      match (constStr Γ n pv).bind plainPath with
      | some p => some (p, "r")
      | none => none
    | [], some (some pv, some mv, _) =>
      match (constStr Γ n pv).bind plainPath, (constStr Γ n mv).bind openMode with
      | some p, some m => some (p, m)
      | _, _ => none
    | _, _ => none
  | _ => none

/-- The file a method receiver denotes, when it is used with mode class `write`, as the
checker expression that reads it. A bound handle is read through a plain
`pathRead`: its opening already emitted its own event. An inline `open`
receiver whose mode is read-only or write-only is the same, since its
single event is the one the method carries. An inline `rw` receiver is
kept as the `.open` node instead, so its read and write both reach the
checker: replacing it with a `pathRead` would drop the write. -/
def target (Γ : Scope) (n : Nat) (write : Bool) (e : Ast) : Option PyExpr :=
  -- `rw` opens for both directions, so it satisfies either gate.
  let ok (m : String) := m == "rw" || (m == "w") == write
  match e with
  | .node .Name (.ident x :: _) _ =>
    match Γ.lookup (text x) with
    | some (.file p m) => if ok m then some (.pathRead (.litStr p)) else none
    | _ => none
  | _ => (openCall Γ n e).bind fun (p, m) =>
    if ok m then if m == "rw" then some (.open (.litStr p) m)
                 else some (.pathRead (.litStr p))
    else none

/-- Does the tree contain an assignment expression? -/
def hasNamedExpr : Nat → Ast → Bool
  | 0, _ => false
  | n + 1, .node .NamedExpr _ _ => true
  | n + 1, .node _ xs _ | n + 1, .seq xs => xs.any (hasNamedExpr n)
  | _, _ => false

/-- Does the tree load a name other than `param`, other than a
reserved builtin or module name? Such a load would read a stale
value, since the body is decided against a scope with no bindings.
A nested lambda's own parameters shadow, so their loads are not
counted, and a nested lambda's body is refused outright by the
caller through `hasNamedExpr`-style handling only when it carries
a walrus; a nested lambda is therefore refused here too, since
its parameter scope is not tracked. -/
def bodyFreeName : Nat → Ast → String → Bool
  | 0, _, _ => false
  | n + 1, .node .Lambda _ _, _ => true
  | n + 1, .node .Name [.ident x, _] _, param =>
    let x := text x
    x != param && !reserved x && !(["os", "sys", "pathlib", "csv", "json", "re", "statistics", "tomllib", "ast"].contains x)
  | n + 1, .node _ xs _, param => xs.any (bodyFreeName n · param)
  | n + 1, .seq xs, param => xs.any (bodyFreeName n · param)
  | _, _, _ => false
/-- Is this an attribute chain, such as `os.path`? A string method
called on one is a module call, not a string assembly. -/
def isAttribute : Ast → Bool
  | .node .Attribute _ _ => true
  | _ => false

/-- Is an annotation a type expression? A name, literal, attribute or
subscript chain, a list or tuple of types, or a union joined by `|`.
Calls and other expressions are rejected, so an annotation cannot
carry an effect when it is evaluated. -/
def pureType : Ast → Bool
  | .node .Name _ _ | .node .Constant _ _ => true
  | .node .Attribute [v, _] _ => pureType v
  | .node .Subscript [v, s, _] _ => pureType v && pureType s
  | .node .BinOp [l, .node .BitOr _ _, r] _ => pureType l && pureType r
  | .node .Tuple [.seq [], _] _ | .node .List [.seq [], _] _ => true
  | .node .Tuple [.seq (x :: xs), _] _ | .node .List [.seq (x :: xs), _] _ =>
      pureType x && pureType (.seq xs)
  | .seq [] => true
  | .seq (a :: rest) => pureType a && pureType (.seq rest)
  | _ => false
  termination_by a => sizeOf a

/-- Lower a type argument of `isinstance` or `issubclass`: a name, attribute chain,
subscript, union or tuple of types carries no effect, so it lowers
to a constant. A reserved name such as `str` is a type here, not a
value load, so it does not go through `expr`'s reserved-name gate. -/
def typeArg : Ast → Option PyExpr
  | .node .Name _ _ | .node .Constant _ _ => some .litOther
  | .node .Attribute [v, _] _ => typeArg v
  | .node .Subscript [v, s, _] _ => (typeArg v).bind fun _ => typeArg s
  | .node .BinOp [l, .node .BitOr _ _, r] _ => (typeArg l).bind fun _ => typeArg r
  | .node .Tuple [.seq [], _] _ | .node .List [.seq [], _] _ => some .litOther
  | .node .Tuple [.seq (x :: xs), _] _ | .node .List [.seq (x :: xs), _] _ =>
      (typeArg x).bind fun _ => typeArg (.seq xs)
  | .seq [] => some .litOther
  | .seq (x :: xs) => (typeArg x).bind fun _ => typeArg (.seq xs)
  | _ => none
  termination_by a => sizeOf a

/-- The keyword-only value arguments a pure builtin accepts, as a
`(builtin, keywords, positional count)` form: each value carries no
effect of its own beyond the value expression it names. Every other
pairing stays refused, so this table is the only per-name fact for
keyword forms, exactly as the arity table is for positional ones.
`zip` alone takes no positional, as in its arity range; the others
name the keyword's own argument. The decoding conversions take
`encoding` alone or with `errors`, in either order, so the pair is
one form; `bytes`/`bytearray` with no positional argument encode a
constant source instead, which is the same value rule over the
keyword values alone. -/
def kwValueNames : String → List String → Nat → Bool
  | "sorted", ["reverse"], n => n ≥ 1
  | "sum", ["start"], n => n ≥ 1
  | "enumerate", ["start"], n => n ≥ 1
  | "zip", ["strict"], _ => true
  | "round", ["ndigits"], n => n ≥ 1
  -- `pow` names its third argument `mod` only with exactly two
  -- positionals, and `min`/`max` name a `default` only over one
  -- positional iterable, as in CPython.
  | "pow", ["mod"], 2 => true
  | "min", ["default"], 1 => true
  | "max", ["default"], 1 => true
  | "int", ["base"], 1 => true
  | "str", ["encoding"], 1 => true
  | "str", ["encoding", "errors"], 1 => true
  | "str", ["errors", "encoding"], 1 => true
  | "bytes", ["encoding"], n => n ≤ 1
  | "bytearray", ["encoding"], n => n ≤ 1
  | "bytes", ["encoding", "errors"], n => n ≤ 1
  | "bytes", ["errors", "encoding"], n => n ≤ 1
  | "bytearray", ["encoding", "errors"], n => n ≤ 1
  | "bytearray", ["errors", "encoding"], n => n ≤ 1
  | _, _, _ => false

/-- The names of a call's keyword list, or `none` for a `**`
unpacking, which carries no name. -/
def kwNames : Ast → Option (List String)
  | .seq kws =>
    kws.mapM fun kw => match kw with
      | .node .keyword_ [.ident k, _] _ => some (text k)
      | _ => none
  | _ => none

/-- Whether a call's keyword list is exactly the keyword-only value
arguments of its builtin, as decided by `kwValueNames`. -/
def kwValueCall : String → Ast → Ast → Bool
  | f, args, kws =>
    match kwNames kws with
    | some names => kwValueNames f names (assemblySeqLen args)
    | none => false

/-- Whether a `map` or `filter` callback is a fixed function with no
inputs beyond the item: `int`, `len`, or `json.loads` on the `json`
module. -/
def fixedCallback : Ast → Bool
  | .node .Name (.ident f :: _) _ => text f == "int" || text f == "len"
  | .node .Attribute (.node .Name (.ident m :: _) _ :: .ident a :: _) _ =>
      text m == "json" && text a == "loads"
  | _ => false

mutual
/-- Whether an `open` call in a comprehension is a read-only open.
A writable open decides nothing, so the specialised gates keep
refusing it, as does a `mode` keyword whose literal is not a
read mode; an effect-free option keyword does not change the
mode, and a literal `mode` of `r` or `rb` is read-only. -/
def openIsRead : Ast → Bool
  | .node .Call [.node .Name (.ident o :: _) _, .seq args, .seq kws] _ =>
    if text o != "open" then true
    else
      let modeOk := match args with
        | _ :: (.node .Constant (.const (.str m) :: _) _) :: _ => text m == "r" || text m == "rb"
        | _ :: _ :: _ => false
        | _ => true
      let kwOk := kws.all fun kw => match kw with
        | .node .keyword_ [.ident k, v] _ =>
          match text k with
          | "mode" =>
            match v with
            | .node .Constant (.const (.str m) :: _) _ => text m == "r" || text m == "rb"
            | _ => false
          | "file" | "buffering" | "encoding" | "errors" | "newline" | "closefd" => true
          | _ => false
        | _ => false
      args.length ≤ 2 && modeOk && kwOk
  | _ => true

/-- Whether every name load in `e` is a target bound by an earlier
generator (or a module), so a comprehension decides no stale
enclosing-scope value. Nested comprehensions start their own
target scope. -/
def compClosed : Nat → List String → Ast → Bool
  | 0, _, _ => false
  | n + 1, bound, .node .Call args _ => openIsRead (.node .Call args none) && args.all (compClosed n bound)
  | n + 1, bound, .node .Name (.ident x :: ctx :: _) _ =>
    match ctx with
    | .node .Store _ _ => true
    | _ => bound.contains (text x) || reserved (text x) || ["os", "sys", "pathlib", "csv", "json", "re", "statistics", "tomllib", "ast", "min", "max", "sorted", "open"].contains (text x)
  | n + 1, _, .node .Lambda _ _ => false
  | n + 1, _, .node .ListComp [elt, .seq gens] _ | n + 1, _, .node .SetComp [elt, .seq gens] _ |
      n + 1, _, .node .GeneratorExp [elt, .seq gens] _ =>
    compGens n [] gens [elt]
  | n + 1, _, .node .DictComp [key, value, .seq gens] _ => compGens n [] gens [key, value]
  | n + 1, bound, .node _ fields _ => fields.all (compClosed n bound)
  | n + 1, bound, .seq xs => xs.all (compClosed n bound)
  | _, _, _ => true

/-- `compClosed` over a generator list, accumulating its targets
as each generator is checked. -/
def compGens : Nat → List String → List Ast → List Ast → Bool
  | 0, _, _, _ => false
  | n + 1, bound, [], parts => parts.all (compClosed n bound)
  | n + 1, bound, (.node .comprehension_ [target, iter, .seq ifs, .int async] _ :: rest), parts =>
    async == 0 && match forTargetNames target with
    | some names => names.all (fun x => !reserved x) && compClosed n bound iter &&
        ifs.all (compClosed n bound) && compGens n (bound ++ names) rest parts
    | none => false
  | _, _, _, _ => false

/-- Lower a comprehension through the one generic `callPure` rule,
when every free name in its iterables, filters and output parts
is a target bound by an earlier generator. Each generator lowers
in turn against the scope accumulated from the earlier targets,
so a read in any part reaches the checker and a target shadows
the outer scope only inside the comprehension. A non-plain
target, an async generator, or a part that does not lower stays
refused. -/
def comprehension (Γ : Scope) : Nat → List Ast → List Ast → Option PyExpr
  | 0, _, _ => none
  | n + 1, gens, parts =>
    if !compGens n [] gens parts then none
    else comprehension' Γ n gens parts

/-- The `comprehension` lowering once `compGens` has accepted it. -/
def comprehension' (Γ : Scope) : Nat → List Ast → List Ast → Option PyExpr
  | 0, _, _ => none
  | n + 1, [], parts => (parts.mapM (expr Γ n)).map .callPure
  | n + 1, (.node .comprehension_ [target, iter, .seq ifs, .int async] _ :: rest), parts =>
    if async != 0 then none
    else match forTargetNames target with
    | some names => if names.isEmpty || !names.all (fun x => !reserved x) ||
        names.length != names.eraseDups.length then none
      else
      let Γ' := names.foldl (fun s x => (x, .data) :: s) Γ
      match (expr Γ n iter) with
      | some it =>
        (ifs.mapM (expr Γ n)).bind fun fs =>
          (comprehension' Γ' n rest parts).bind fun rest' =>
            some (.callPure (it :: fs ++ [rest']))
      | none => none
    | none => none
  | _, _, _ => none

/-- A bare-name call bound by `from` import: the same gates as the
qualified `module.name` form, over the bound module and function
name, so the two spellings cannot drift. Only forms the qualified
form already models are accepted here. -/
def modFnCall (Γ : Scope) (n : Nat) (module fn : String) (args : List Ast) : Option PyExpr :=
  match module, fn with
  | "os", "getenv" =>
      match args with
      | [key] => (constStr Γ n key).map fun k => .envRead (.litStr k)
      | _ => none
  | "os", "listdir" | "os", "scandir" =>
      match args with
      | [] => some (.pathRead (.litStr "."))
      | [a] =>
          ((constStr Γ n a).bind plainPath).bind fun p =>
            if p.isEmpty then none else some (.pathRead (.litStr p))
      | _ => none
  | "os", "remove" | "os", "unlink" =>
      match args with
      | [a] => ((constStr Γ n a).bind plainPath).map fun p => .pathDelete (.litStr p)
      | _ => none
  | "os", "replace" =>
      match args with
      | [src, dst] =>
          match (constStr Γ n src).bind plainPath, (constStr Γ n dst).bind plainPath with
          | some s, some d => some (.callPure [.pathRead (.litStr s), .pathRead (.litStr d)])
          | _, _ => none
      | _ => none
  | "json", "loads" =>
      match args with
      | [v] => (expr Γ n v).map fun a => .callPure [a]
      | _ => none
  | "json", "load" =>
      match args with
      | [input] =>
          (openCall Γ n input).bind fun (p, m) =>
            if m == "r" || m == "rb" || m == "rw" then some (.callPure [.open (.litStr p) m]) else none
      | _ => none
  | "tomllib", "loads" =>
      match args with
      | [text] => (expr Γ n text).map fun a => .callPure [a]
      | _ => none
  | "tomllib", "load" =>
      match args with
      | [input] =>
          (openCall Γ n input).bind fun (p, m) =>
            if m == "rb" || m == "rw" then some (.callPure [.open (.litStr p) m]) else none
      | _ => none
  | "ast", "parse" =>
      match args with
      | [text] => (expr Γ n text).map fun a => .callPure [a]
      | _ => none
  | "re", "findall" =>
      match args with
      | [pattern, text] =>
          ((constStr Γ n pattern).bind fun p =>
            (expr Γ n text).map fun t => .callPure [.litStr p, t])
      | _ => none
  | "statistics", "median" | "statistics", "stdev" =>
      match args with
      -- A name or a direct `open` is the only data source the
      -- qualified form accepts for a statistic.
      | [input] => match input with
        | .node .Name _ _ => (expr Γ n input).map fun a => .callPure [a]
        | .node .Call [.node .Name (.ident o :: _) _, _, _] _ =>
            if text o == "open" then
              (openCall Γ n input).map fun (p, m) => .callPure [.open (.litStr p) m]
            else none
        | _ => none
      | _ => none
  | "csv", "reader" | "csv", "DictReader" =>
      match args with
      | [input] =>
          (openCall Γ n input).bind fun (p, m) =>
            if m == "r" then some (.callPure [.open (.litStr p) m]) else none
      | _ => none
  | "json", "dumps" =>
      -- `json.dumps` renders a value: only its argument's effects
      -- reach the checker, as for the qualified form.
      match args with
      | [v] => (expr Γ n v).map fun a => .callPure [a]
      | _ => none
  | "ast", "walk" =>
      match args with
      | [tree] => (expr Γ n tree).map fun a => .callPure [a]
      | _ => none
  | _, _ => none

/-- Lower a value expression. -/
def expr (Γ : Scope) : Nat → Ast → Option PyExpr
  | 0, _ => none
  | n + 1, e =>
    match e with
    | .node .Constant (.const (.str s) :: _) _ => some (.litStr (text s))
    | .node .Constant _ _ => some .litOther
    | .node .Name (.ident x :: _) _ =>
      match Γ.lookup (text x) with
      | some (.lit _) | some .data => some (.var (text x))
      | some (.modFn _ _) | some .pathMod | some .pathCls => none
      -- An unbound name is data of unknown contents, as the Rust
      -- frontend's plain `Var` is: the checker decides no effect
      -- for it. The `reserved` names are the builtins and modules
      -- the frontends model, so an unbound one is refused here
      -- instead of being read as data.
      | none => if reserved (text x) then none else some (.var (text x))
      | _ => none
    | .node .BinOp [l, .node .Add _ _, r] _ =>
      match expr Γ n l, expr Γ n r with
      | some a, some b => some (.binop a b)
      | _, _ => none
    -- Any other binary operation decides both operands through the
    -- same generic `callPure` rule as a comparison: the checker
    -- needs each operand's effects, not the operation's result, and
    -- the `pureTest` gate at the `if`/`while`/`for` sites still
    -- rejects a guard or iterable carrying a read.
    | .node .BinOp [l, _, r] _ =>
      match expr Γ n l, expr Γ n r with
      | some a, some b => some (.callPure [a, b])
      | _, _ => none
    | .node .BoolOp [_op, .seq vs] _ =>
      -- `and`/`or` evaluate only until the deciding operand, so
      -- deciding every operand through `call_pure` keeps a superset
      -- of the effects, as the Rust frontend does.
      (vs.mapM (expr Γ n)).map .callPure
    | .node .IfExp [b, t, e] _ =>
      -- A conditional expression takes one branch, but which one the
      -- test picks is not decided here; deciding both branches and
      -- the test keeps every effect either branch could perform.
      match expr Γ n b, expr Γ n t, expr Γ n e with
      | some a, some c, some d => some (.callPure [a, c, d])
      | _, _, _ => none
    | .node .UnaryOp [_, v] _ =>
      -- `not`, unary `+`/`-` and `~` change only the value, not the
      -- effects or taint of their operand.
      (expr Γ n v).map fun a => .callPure [a]
    | .node .JoinedStr [.seq parts] _ => (parts.mapM (expr Γ n)).map .callPure
    -- A collection literal is data: every element decides through the
    -- generic `callPure` rule, as a `JoinedStr` decides its parts, so
    -- a read in any element reaches the checker. An empty literal
    -- decides nothing.
    | .node .List [.seq elts, _] _ => (elts.mapM (expr Γ n)).map .callPure
    | .node .Tuple [.seq elts, _] _ => (elts.mapM (expr Γ n)).map .callPure
    | .node .Set [.seq elts] _ => (elts.mapM (expr Γ n)).map .callPure
    | .node .Dict [keys, .seq values] _ =>
      -- Every evaluated key and value decides through the generic
      -- `callPure` rule, as for a list or tuple literal: a `**`
      -- unpacking contributes its `.null` key and its value, so the
      -- value alone decides. Keys and values pair in order, and a
      -- key count that differs from the value count (only a
      -- malformed tree) stays refused.
      if (seqOf keys).length != values.length then none
      else ((List.zip (seqOf keys) values).mapM fun (k, v) =>
        match k with
        | Ast.null => (expr Γ n v).map fun e => [e]
        | _ => match expr Γ n k, expr Γ n v with
          | some a, some b => some [a, b]
          | _, _ => none).map fun (parts : List (List PyExpr)) => .callPure parts.flatten
    -- A starred element unpacks a value into its enclosing list,
    -- tuple, set or call: the unpacking carries no effect of its
    -- own, so only the unpacked value decides, through the one
    -- generic `callPure` rule, as a plain element does. The
    -- `pureTest` gate at the `if`/`while`/`for` sites still rejects
    -- a guard or iterable carrying a read through a starred value.
    | .node .Starred [v, _] _ => (expr Γ n v).map fun e => .callPure [e]
    | .node .ListComp [elt, .seq generators] _ =>
      comprehension Γ n generators [elt]
    | .node .SetComp [elt, .seq generators] _ =>
      comprehension Γ n generators [elt]
    | .node .DictComp [key, value, .seq generators] _ =>
      comprehension Γ n generators [key, value]
    | .node .GeneratorExp [elt, .seq generators] _ =>
      comprehension Γ n generators [elt]
    | .node .FormattedValue [v, _, .null] _ => expr Γ n v
    -- A format spec is an evaluated expression: a nested interpolation
    -- inside it can read, exactly like the value itself. Decide both
    -- through the one generic `callPure` rule, as for an f-string's
    -- parts. The `pureTest` gate at the `if`/`while`/`for` sites still
    -- rejects a guard or iterable carrying a read in either.
    | .node .FormattedValue [v, _, spec] _ =>
      match expr Γ n v, expr Γ n spec with
      | some a, some b => some (.callPure [a, b])
      | _, _ => none
    -- An assignment expression decides its value through the one
    -- generic `callPure` rule, as `assert` and an augmented assignment
    -- do. The target binds nothing, so `targetsUnused` refuses any other
    -- use of its name.
    | .node .NamedExpr [_target, v] _ => (expr Γ n v).map fun e => .callPure [e]
    -- Indexing only selects a value: the container and the key
    -- decide through the generic `callPure` rule, as for a
    -- comparison, so a read in either reaches the checker. A
    -- slice decides the container and each present bound through
    -- the same rule, in order; an absent bound contributes
    -- nothing. `os.environ` keeps its constant-key
    -- environment-read gate, so a slice on it stays refused.
    | .node .Subscript [recv, key, _] _ =>
      match recv with
      | .node .Attribute (.node .Name (.ident m :: _) _ :: .ident a :: _) _ =>
        match Γ.lookup (text m), text a with
        | some .osMod, "environ" => (constStr Γ n key).map fun k => .envRead (.litStr k)
        | _, _ => (expr Γ n recv).bind fun v => (expr Γ n key).map fun k => .callPure [v, k]
      | _ => match key with
        | .node .Slice [lower, upper, step] _ =>
          (expr Γ n recv).bind fun v =>
            ([lower, upper, step].foldl (fun acc b => match b, acc with
              | .null, some xs => some xs
              | _, some xs => (expr Γ n b).map fun e => xs ++ [e]
              | _, none => none) (some [] : Option (List PyExpr))).map
              fun bounds => .callPure (v :: bounds)
        | _ => match expr Γ n recv, expr Γ n key with
          | some v, some k => some (.callPure [v, k])
          | _, _ => none
    | .node .Call [.node .Name (.ident f :: _) _, .seq args, .seq []] _ =>
      -- A bare name bound by a `from` import lowers exactly as its
      -- qualified form (`from os import getenv` is `os.getenv`).
      match Γ.lookup (text f) with
      | some (.modFn module fn) => modFnCall Γ n module fn args
      | some .pathCls =>
          -- `Path('a')` in value position is its single argument,
          -- as in the Rust frontend.
          if args.length == 1 then expr Γ n args.head! else none
      | _ =>
      if text f == "open" then
        (openCall Γ n e).map fun (p, m) => .open (.litStr p) m
      else if args.length == 1 && ["len", "str", "int", "repr", "abs", "float", "bool", "round",
          "chr", "ord", "hex", "oct", "bin", "type", "hash", "callable", "id", "list",
          "tuple", "set", "frozenset", "bytes", "bytearray", "dict", "complex"].contains (text f)
      then
        (expr Γ n args.head!).map fun a => .callPure [a]
      else if args.length == 1 && ["min", "max", "sorted"].contains (text f) then
        (expr Γ n args.head!).map fun a => .callPure [a]
      else if text f == "format" && args.length == 2 then
        -- `format(value, spec)` renders a value with a format spec:
        -- both inputs decide through the one generic `callPure` rule,
        -- as for an f-string's parts. A third argument stays refused.
        (args.mapM (expr Γ n)).map fun as => .callPure as
      else if text f == "range" && !args.isEmpty && args.length ≤ 3 then
        -- `range` bounds are values only: lowering each through the
        -- generic `callPure` rule decides any read they carry, and
        -- the `pureTest` gate at the `for` site rejects one.
        -- Keywords and excess bounds stay refused.
        (args.mapM (expr Γ n)).map fun as => .callPure as
      else if (text f == "map" || text f == "filter") && args.length == 2 then
        -- A `map` or `filter` with a fixed callback changes only
        -- which items reach the caller, so the source decides
        -- through the one generic `callPure` rule, as for `map`
        -- in the Rust frontend. The source is a plain name, a
        -- direct text `open`, or a nested `map`, `filter` or
        -- `list` call, lowered in the empty scope so a bound
        -- handle stays a plain name; an arbitrary callback, a
        -- write-mode `open`, or any other source stays refused.
        match args with
        | cb :: src :: [] =>
            if !fixedCallback cb then none
            else match src with
              | .node .Name _ _ => (expr [] n src).map fun v => .callPure [v]
              | .node .Call [.node .Name (.ident g :: _) _, _, .seq []] _ =>
                  if text g == "open" then
                    (openCall [] n src).bind fun (p, m) =>
                      if m == "r" then some (.callPure [.open (.litStr p) m]) else none
                  else if ["map", "filter", "list"].contains (text g) then
                    (expr [] n src).map fun v => .callPure [v]
                  else none
              | _ => none
        | _ => none
      else if false then
        -- Unreachable: the `modFn` match above owns bound names.
        (args.mapM (expr Γ n)).map .callPure
      else if valueOnlyAritySeq (text f) (.seq args) then
        -- Multi-argument, value-only builtins carry no effect of
        -- their own: every argument decides through the one generic
        -- `callPure` rule, exactly as the single-argument forms
        -- above do, so a read in any argument reaches the checker.
        -- `isinstance` and `issubclass` test only their first
        -- arguments against type arguments, so every argument after
        -- the first must stay a type shape, as in the Rust frontend:
        -- a read smuggled in a class argument would otherwise lower
        -- as a plain variable and hide behind the gate. The arity
        -- table is the only other per-name fact; a count outside it,
        -- a keyword, or a name an earlier arm claims with a narrower
        -- shape stays refused.
        if text f == "isinstance" || text f == "issubclass" then
          match args with
          | first :: rest =>
              (expr Γ n first).bind fun a => (rest.mapM typeArg).map fun cs => .callPure (a :: cs)
          | _ => none
        else if text f == "input" && !(args.all isConstantNode) then
          -- `input` prints its prompt.
          (args.mapM (expr Γ n)).map fun as => .callPure (as.map .stdout)
        else (args.mapM (expr Γ n)).map fun as => .callPure as
      else none
    -- A `min`/`max`/`sorted` with a `key=` lambda: the key is
    -- applied to each item, so lowering the input and the body
    -- through the one generic `callPure` rule decides every
    -- effect either could carry, as the Rust frontend does. The
    -- single parameter must be a fresh, non-reserved name with no
    -- default; the body is decided against a scope with no
    -- bindings, so a free name in it stays unbound. A
    -- `NamedExpr` in the body rebinds, and a walrus-free body
    -- with no `open`/`print` effect is required by `expr` itself.
    -- The walrus check is a local scan: `names` is defined after
    -- this function, so the body is refused by a direct match
    -- on the tree below instead.
    -- `sorted(iterable, reverse=<bool literal>)` only changes the
    -- order of the result, not which values it is built from, so
    -- the iterable and the flag decide through the one generic
    -- `callPure` rule, as the Rust frontend does. A non-literal
    -- flag, a `key=`, or any other keyword stays refused, as does
    -- `reverse` on `min`/`max`. This arm precedes the `key=`
    -- arm below, whose single-keyword shape it would otherwise
    -- fall through to. A `set(...)` iterable keeps the line-set
    -- gate in the Rust frontend, so it stays refused here too.
    | .node .Call [.node .Name (.ident f :: _) _, .seq args,
        .seq [.node .keyword_ [.ident k, flag] _]] _ =>
      if text f == "dict" && args.isEmpty then
        -- A single named argument is the `dict(name=value, ...)`
        -- form; `fromkeys` is a reserved keyword of its own.
        if text k == "fromkeys" then none
        else (expr Γ n flag).map fun e => .callPure [e]
      else if text f == "sorted" && text k == "reverse" then
        -- A bool-literal flag decides through the one generic
        -- `callPure` rule, as the Rust frontend does; a non-literal
        -- flag falls through to the keyword-value rule below.
        match flag with
        | .node .Constant (.const .true_ :: _) _
        | .node .Constant (.const .false_ :: _) _ =>
          match args with
          | [input] =>
            if isSetCall input then none
            else match expr Γ n input, expr Γ n flag with
            | some a, some b => some (.callPure [a, b])
            | _, _ => none
          | _ => none
        | _ => if kwValueNames (text f) ["reverse"] args.length && !isSetCall args.head! then
            (args.mapM (expr Γ n)).bind fun as => (expr Γ n flag).map fun c => .callPure (as ++ [c])
          else none
      else if text k == "key" && (["min", "max", "sorted"].contains (text f)) && args.length == 1
        then match flag with
        | .node .Lambda [.node .arguments_ [.seq [], .seq [param], .null, .seq [], .seq [], .null, .seq []] _, b] _ =>
          match param with
          | .node .arg_ [.ident x, .null, .null] _ =>
            if reserved (text x) || (text x).startsWith "__" then none
            else if hasNamedExpr n b then none
            else if bodyFreeName n b (text x) then none
            else match expr Γ n args.head!, expr [] n b with
            | some a, some c => some (.callPure [a, c])
            | _, _ => none
          | _ => none
        | _ => none
      else if kwValueNames (text f) [text k] args.length then
        -- Keyword-only value arguments on pure builtins: `start`
        -- on `sum` and `enumerate`, `strict` on `zip`, `ndigits`
        -- on `round`, `base` on `int` and `encoding` on `str`,
        -- `bytes` and `bytearray` are ordinary value expressions,
        -- so they decide through the one generic `callPure` rule
        -- alongside the positional arguments, and a read in any of
        -- them reaches the checker. Only the listed keyword of
        -- each builtin is accepted, so `reverse` on `min`/`max`
        -- and any other keyword stays refused. The two-keyword
        -- `encoding`/`errors` pair keeps its own arm below.
        (args.mapM (expr Γ n)).bind fun as => (expr Γ n flag).map fun c => .callPure (as ++ [c])
      else none
    -- The `encoding`/`errors` pair on the decoding conversions,
    -- in either order: both values decide through the one generic
    -- `callPure` rule alongside the positional argument, exactly
    -- as the single-keyword forms do. `str` keeps its one
    -- positional argument; `bytes`/`bytearray` take zero or one,
    -- encoding a constant source when none is given. Two named
    -- arguments on `dict` are the `dict(name=value, ...)` form,
    -- with distinct, non-`fromkeys` names.
    | .node .Call [.node .Name (.ident f :: _) _, .seq args,
        .seq [.node .keyword_ [.ident k1, v1] _,
          .node .keyword_ [.ident k2, v2] _]] _ =>
      if text f == "dict" && args.isEmpty then
        if text k1 == text k2 || text k1 == "fromkeys" || text k2 == "fromkeys" then none
        else (expr Γ n v1).bind fun c1 => (expr Γ n v2).map fun c2 => .callPure [c1, c2]
      else if kwValueNames (text f) [text k1, text k2] args.length then
        (args.mapM (expr Γ n)).bind fun as =>
          (expr Γ n v1).bind fun c1 => (expr Γ n v2).map fun c2 => .callPure (as ++ [c1, c2])
      else none
    -- `dict(name=value, ...)` with only named arguments builds a
    -- mapping from those values: each value decides through the
    -- one generic `callPure` rule, as the Rust frontend does.
    -- A `**` unpacking lowers to a `.null` key and a positional
    -- argument is not a keyword, so both stay refused, as does a
    -- duplicate name, and `fromkeys` is a reserved `dict`
    -- keyword with its own form, not a mapping key.
    | .node .Call [.node .Name (.ident f :: _) _, .seq [], .seq kws] _ =>
      if text f != "dict" || kws.isEmpty then none else
      let values := kws.filterMap (fun kw => match kw with
          | .node .keyword_ [.ident key, v] _ =>
            if text key != "fromkeys" && (kws.filter fun other => match other with
                | .node .keyword_ [.ident otherKey, _] _ => text otherKey == text key
                | _ => false).length == 1
            then (expr Γ n v).map fun e => (text key, e)
            else none
          | _ => none)
        if !values.isEmpty && values.length == kws.length
        then some (.callPure (values.map Prod.snd))
        else none
    | .node .Call [.node .Attribute (recv :: .ident meth :: _) _, .seq args, .seq []] _ =>
      match text meth, args with
      -- `from os import path` binds the same `os.path` submodule,
      -- so a `join` on a `pathMod` name lowers as the qualified
      -- join. Any other receiver — a string literal, a bound string,
      -- an `open` handle — is a string `join` and falls through to
      -- the assembly gate below.
      | "join", _ =>
        match recv with
        | .node .Name (.ident m :: _) _ =>
          match Γ.lookup (text m) with
          | some .pathMod =>
              if !args.isEmpty then (args.mapM (expr Γ n)).map .joinPath else none
          | _ =>
            -- A plain name: a string `join` through the assembly rule.
            if args.length == 1 && !isAttribute recv then
              (expr Γ n recv).bind fun v => (args.mapM (expr Γ n)).map fun as => .callPure (v :: as)
            else none
        | _ =>
          -- A string `join` on a literal, handle or other receiver:
          -- the same assembly rule the tail below applies.
          if args.length == 1 && !isAttribute recv then
            (expr Γ n recv).bind fun v => (args.mapM (expr Γ n)).map fun as => .callPure (v :: as)
          else none
      -- `sys.stdin.read()` / `.readline()` / `.readlines()` with no
      -- argument reads the process input, which names no file: a
      -- `stdinRead` carrying the `__stdin__` taint, as in the Rust
      -- frontend. A sized read, a read on another stream, or a read
      -- through a bound name stays refused below.
      | "read", [] =>
        match recv with
        | .node .Attribute (.node .Name (.ident m :: _) _ :: .ident o :: _) _ =>
          match Γ.lookup (text m), text o with
          | some .sysMod, "stdin" => some .stdinRead
          | _, _ => target Γ n false recv
        | _ => target Γ n false recv
      | "readlines", [] =>
        match recv with
        | .node .Attribute (.node .Name (.ident m :: _) _ :: .ident o :: _) _ =>
          match Γ.lookup (text m), text o with
          | some .sysMod, "stdin" => some .stdinRead
          | _, _ => none
        | _ => none
      | "readline", [] =>
        match recv with
        | .node .Attribute (.node .Name (.ident m :: _) _ :: .ident o :: _) _ =>
          match Γ.lookup (text m), text o with
          | some .sysMod, "stdin" => some .stdinRead
          | _, _ => target Γ n false recv
        | _ => target Γ n false recv
      -- Existence and type are weaker than the size and identity
      -- metadata, so the same read gate covers them. A bound
      -- `from os import path` name is the same submodule.
      | "getsize", [a] | "exists", [a] | "isfile", [a] | "isdir", [a] |
          "lexists", [a] | "islink", [a] =>
        match recv with
        | .node .Attribute (.node .Name (.ident m :: _) _ :: .ident p :: _) _ =>
          match Γ.lookup (text m), text p with
          | some .osMod, "path" => ((constStr Γ n a).bind plainPath).map fun p => .pathRead (.litStr p)
          | _, _ => none
        | .node .Name (.ident m :: _) _ =>
          match Γ.lookup (text m) with
          | some .pathMod => ((constStr Γ n a).bind plainPath).map fun p => .pathRead (.litStr p)
          | _ => none
        | _ => none
      | "exists", [] | "is_file", [] | "is_dir", [] | "is_symlink", [] =>
        ((constPath Γ n recv).bind plainPath).map fun p => .pathRead (.litStr p)
      -- Enumerating a directory discloses its entry names, and nothing
      -- else: a read of the directory, as `exists` above. A glob
      -- pattern must stay inside the directory, so a `..` segment or an
      -- absolute pattern is refused.
      | "iterdir", [] =>
        ((constPath Γ n recv).bind plainPath).map fun p => .pathRead (.litStr p)
      | "glob", [pat] | "rglob", [pat] =>
        match (constPath Γ n recv).bind plainPath, constStr Γ n pat with
        | some p, some pat =>
          if pat.isEmpty || pat.startsWith "/" || (pat.splitOn "/").contains ".." then none
          else some (.pathRead (.litStr p))
        | _, _ => none
      | "read_text", [] | "read_bytes", [] =>
        ((constPath Γ n recv).bind plainPath).map fun p => .pathRead (.litStr p)
      -- Listing a directory discloses its entry names only: a read of
      -- the directory, as `getsize` above. No argument reads the
      -- current directory.
      | "listdir", [] | "scandir", [] =>
        match recv with
        | .node .Name (.ident m :: _) _ =>
          match Γ.lookup (text m) with
          | some .osMod => some (.pathRead (.litStr "."))
          | _ => none
        | _ => none
      | "listdir", [a] | "scandir", [a] =>
        match recv with
        | .node .Name (.ident m :: _) _ =>
          match Γ.lookup (text m) with
          | some .osMod =>
            ((constStr Γ n a).bind plainPath).bind fun p =>
              if p.isEmpty then none else some (.pathRead (.litStr p))
          | _ => none
        | _ => none
      | "getenv", [key] =>
        match recv with
        | .node .Name (.ident m :: _) _ =>
          match Γ.lookup (text m) with
          | some .osMod => (constStr Γ n key).map fun k => .envRead (.litStr k)
          | _ => none
        | _ => none
      | "replace", [src, dst] =>
        -- In value position `os.replace` is the same rename as at
        -- statement level: the two literal paths as metadata reads.
        -- Any other receiver is the string method, through the same
        -- generic `callPure` rule as the tail below.
        match recv with
        | .node .Name (.ident m :: _) _ =>
          match Γ.lookup (text m) with
          | some .osMod =>
              match (constStr Γ n src).bind plainPath, (constStr Γ n dst).bind plainPath with
              | some s, some d => some (.callPure [.pathRead (.litStr s), .pathRead (.litStr d)])
              | _, _ => none
          | _ =>
            if !isAttribute recv then
              (expr Γ n recv).bind fun v => (args.mapM (expr Γ n)).map fun as => .callPure (v :: as)
            else none
        | _ =>
          if !isAttribute recv then
            (expr Γ n recv).bind fun v => (args.mapM (expr Γ n)).map fun as => .callPure (v :: as)
          else none
      | "strip", [] | "lower", [] | "upper", [] =>
        (expr Γ n recv).map fun v => .callPure [v]
      -- `sep.join(items)`, `tmpl.format(...)`, `tmpl.format_map(mapping)`
      -- and the mapping projections only assemble values: the receiver
      -- and every argument decide through the one generic `callPure`
      -- rule, as for an f-string. An `os.path` receiver is the path join
      -- above, not a string join; a keyword stays refused by the empty
      -- keyword list in the caller. The `pureTest` gate at the
      -- control-flow sites still rejects a guard or iterable carrying
      -- a read. A mapping projection's receiver must stay a plain
      -- name or a pure expression, as for `keys()` in the Rust
      -- frontend, and mutating methods (`setdefault`, `pop`,
      -- `update`, ...) never reach this arm.
      | meth, args =>
        -- A value-only class constructor on a bare type name carries
        -- no effect of its own: every argument decides through the
        -- one generic `callPure` rule, exactly as a value-only
        -- builtin does, as in the Rust frontend. A rebound class
        -- name, a qualified or attribute receiver, a keyword or a
        -- count outside the table stays refused, and any other
        -- receiver falls through to the arms below.
        let classArgs : Option PyExpr :=
          match recv with
          | .node .Name (.ident cls :: _) _ =>
              if (Γ.lookup (text cls)).isNone &&
                  classValueAritySeq (text cls) meth (.seq args) then
                (args.mapM (expr Γ n)).map .callPure
              else none
          | _ => none
        match classArgs with
        | some v => some v
        | none =>
          -- Pure `os.path` value functions touch no file, unlike
          -- the metadata gates above: every argument decides
          -- through the one generic `callPure` rule, exactly as
          -- in the Rust frontend. The `osMod` binding check keeps
          -- a rebound `os` refused, and a count outside the table
          -- or a keyword stays refused.
          let pathArgs : Option PyExpr :=
            match recv with
            | .node .Attribute (.node .Name (.ident m :: _) _ :: .ident p :: _) _ =>
              match Γ.lookup (text m), text p with
              | some .osMod, "path" =>
                if pathValueAritySeq meth (.seq args) then
                  (args.mapM (expr Γ n)).map .callPure
                else none
              | _, _ => none
            -- `from os import path` binds the same submodule.
            | .node .Name (.ident m :: _) _ =>
              match Γ.lookup (text m) with
              | some .pathMod =>
                if pathValueAritySeq meth (.seq args) then
                  (args.mapM (expr Γ n)).map .callPure
                else none
              | _ => none
            | _ => none
          match pathArgs with
          | some v => some v
          | none =>
            if (["keys", "values", "items"].contains meth && args.isEmpty ||
                meth == "get" && (args.length == 1 || args.length == 2)) &&
                !isAttribute recv then
              match expr Γ n recv with
              | some v => match v with
                | .var _ | .callPure _ | .pathRead _ =>
                    (args.mapM (expr Γ n)).map fun as => .callPure (v :: as)
                | _ => none
              | none => none
            else if (assemblyList meth args || stringValueAritySeq meth (.seq args))
                && !isAttribute recv then
              (expr Γ n recv).bind fun v => (args.mapM (expr Γ n)).map fun as => .callPure (v :: as)
            else none
    | _ => none
end

/-- A literal string value, or `none` for any other shape. Only a
literal decides here: a bound name or a concatenation is a value
the frontend cannot re-check as a literal at the print site, so it
stays refused, as in the Rust frontend's `labelled_print`. -/
def litStr : Ast → Option String
  | .node .Constant (.const (.str s) :: _) _ => some (text s)
  | _ => none

/-- Whether `e` is a literal boolean constant: `True` or `False`. -/
def constBool : Ast → Bool
  | .node .Constant (.const .true_ :: _) _ => true
  | .node .Constant (.const .false_ :: _) _ => true
  | _ => false

/-- The printed columns of a `print` call: every positional argument
decides through the one generic `callPure` rule, so a read in any
column reaches the checker. The separator and terminator only choose
how the columns join on stdout, and flushing only changes when they
arrive, so a literal string `sep=` or `end=` value is appended to
the columns, as in the Rust frontend, and a literal boolean
`flush=` flag decides nothing. A computed separator, terminator or
flush flag, a `file=` target, an unknown keyword, or a duplicate
keyword stays refused. -/
def printArgs (Γ : Scope) (n : Nat) (seenSep seenEnd seenFlush : Bool) :
    List Ast → List Ast → Option (List PyExpr)
  | args, [] => (args.mapM (expr Γ n)).map fun a => a
  | args, .node .keyword_ [.ident k, v] _ :: rest =>
    if text k == "sep" && !seenSep then
      (litStr v).bind fun s => printArgs Γ n true seenEnd seenFlush (args ++ [Ast.node .Constant [.const (.str (s.toList.map Char.toNat))] none]) rest
    else if text k == "end" && !seenEnd then
      (litStr v).bind fun s => printArgs Γ n seenSep true seenFlush (args ++ [Ast.node .Constant [.const (.str (s.toList.map Char.toNat))] none]) rest
    else if text k == "flush" && !seenFlush then
      if constBool v then printArgs Γ n seenSep seenEnd true args rest else none
    else none
  | _, _ => none

/-- The accepted argument-count range of a bare in-place mutator call
on a plain name, or `false` for any other method. Every form lowers
through the one generic `callPure` rule over the receiver and the
arguments, exactly as an augmented assignment does; the range is the
only per-name fact, as for `stringValueArity`. -/
def inPlaceMutatorArity (meth : String) (args : List Ast) : Bool :=
  match meth with
  | "append" | "add" | "discard" | "remove" | "extend" => args.length == 1
  | "insert" => args.length == 2
  | "update" => true
  | "pop" => args.length ≤ 2
  | "setdefault" => args.length == 1 || args.length == 2
  | "clear" | "sort" | "reverse" => args.isEmpty
  | _ => false

/-- The variable and the arguments of an expression such as `rows.append(v)`,
which changes the object of a variable in place. -/
def mutatorCall : Ast → Option (String × List Ast)
  | .node .Call [.node .Attribute (.node .Name (.ident x :: _) _ :: .ident meth :: _) _,
      .seq args, .seq []] _ =>
    if inPlaceMutatorArity (text meth) args then some (text x, args) else none
  | _ => none

/-- Lower a mutator call to the assignment that an augmented assignment
produces. The variable must hold a value that the program assigned: `os.remove(p)`
deletes a file. `updateShared` needs exactly two operands, so more arguments are
one inner `callPure`. -/
def inPlaceMutator (Γ : Scope) (n : Nat) (e : Ast) : Option (String × Scope × List PyStmt) :=
  match mutatorCall e with
  | none => none
  | some (x, args) =>
    match Γ.lookup x, args.mapM (expr Γ n) with
    | some .data, some es =>
      let es := if es.length > 1 then [.callPure es] else es
      some (x, Γ, [.assign x (.callPure (.var x :: es))])
    | _, _ => none

/-- Lower an expression evaluated for its effect. -/
def effect (Γ : Scope) (n : Nat) (e : Ast) : Option PyExpr :=
  match e with
  | .node .Call [.node .Name (.ident f :: _) _, .seq args, .seq kws] _ =>
    if text f == "print" then
      -- A lone column with no keyword keeps its bare value, as
      -- before; every other form joins its columns through
      -- `callPure`, as in the Rust frontend.
      if args.length == 1 && kws.isEmpty then
        (args.head?.bind (expr Γ n)).map .stdout
      else (printArgs Γ n false false false args kws).map fun a => .stdout (.callPure a)
    else if kws.isEmpty then
      if text f == "open" then
        (openCall Γ n e).map fun (p, m) => .open (.litStr p) m
      else expr Γ n e
    else none
  | .node .Call [.node .Attribute (recv :: .ident meth :: _) _, .seq args, .seq kws] _ =>
    if !kws.isEmpty then none
    else match text meth, args with
    -- `sys.stdin.read()` / `.readline()` / `.readlines()` with no
    -- argument reads the process input, which names no file: a
    -- `stdinRead` carrying the `__stdin__` taint, as in the Rust
    -- frontend. A sized read, a read on another stream, or a read
    -- through a bound name stays refused below.
    | "read", [] | "readlines", [] =>
      match recv with
      | .node .Attribute (.node .Name (.ident m :: _) _ :: .ident o :: _) _ =>
        match Γ.lookup (text m), text o with
        | some .sysMod, "stdin" => some .stdinRead
        | _, _ => none
      | _ => none
    | "readline", [] =>
      match recv with
      | .node .Attribute (.node .Name (.ident m :: _) _ :: .ident o :: _) _ =>
        match Γ.lookup (text m), text o with
        | some .sysMod, "stdin" => some .stdinRead
        | _, _ => target Γ n false recv
      | _ => target Γ n false recv
    | "write", [d] =>
      match recv with
      | .node .Attribute (.node .Name (.ident m :: _) _ :: .ident o :: _) _ =>
        match Γ.lookup (text m), text o with
        | some .sysMod, "stdout" => (expr Γ n d).map .stdout
        | _, _ => none
      | _ =>
        match target Γ n true recv, expr Γ n d with
        -- A bound handle, or an inline read-only/write-only open, is
        -- read through its plain `pathRead`. An inline `rw` receiver
        -- stays the `.open` node, so the write of its opening and the
        -- write of the payload both reach the checker.
        | some (.pathRead (.litStr p)), some d => some (.pathWrite (.litStr p) d)
        | some (.open (.litStr p) "rw"), some d => some (.callPure [.open (.litStr p) "rw", .pathWrite (.litStr p) d])
        | _, _ => none
    | "write_text", [d] | "write_bytes", [d] =>
      match (constPath Γ n recv).bind plainPath, expr Γ n d with
      | some p, some d => some (.pathWrite (.litStr p) d)
      | _, _ => none
    | "unlink", [] =>
      ((constPath Γ n recv).bind plainPath).map fun p => .pathDelete (.litStr p)
    | "remove", [a] | "unlink", [a] =>
      match recv with
      | .node .Name (.ident m :: _) _ =>
        match Γ.lookup (text m) with
        | some .osMod => ((constStr Γ n a).bind plainPath).map fun p => .pathDelete (.litStr p)
        | _ => none
      | _ => none
    | "replace", [src, dst] =>
      match recv with
      | .node .Name (.ident m :: _) _ =>
        match Γ.lookup (text m) with
        | some .osMod =>
            match (constStr Γ n src).bind plainPath, (constStr Γ n dst).bind plainPath with
            | some s, some d => some (.callPure [.pathRead (.litStr s), .pathRead (.litStr d)])
            | _, _ => none
        | _ => none
      | _ => none
    | _, _ => expr Γ n e
  | _ => expr Γ n e

/-- The binding a `from` import alias receives, or `none` for a name
the module does not model. The local name is the `as` name, or the
imported name; the statement records the canonical module and name. -/
def fromBind (module name : String) : Option Bind :=
  match module, name with
  | "os", "getenv" | "os", "listdir" | "os", "scandir" | "os", "remove" | "os", "unlink" | "os", "replace" =>
      some (.modFn "os" name)
  | "os", "path" => some .pathMod
  | "pathlib", "Path" => some .pathCls
  | "json", "loads" | "json", "dumps" | "json", "load" | "json", "dump" =>
      some (.modFn "json" name)
  | "re", "findall" => some (.modFn "re" name)
  | "statistics", "median" | "statistics", "stdev" | "statistics", "quantiles" =>
      some (.modFn "statistics" name)
  | "tomllib", "loads" | "tomllib", "load" => some (.modFn "tomllib" name)
  | "ast", "parse" | "ast", "walk" => some (.modFn "ast" name)
  | "csv", "reader" | "csv", "DictReader" => some (.modFn "csv" name)
  | _, _ => none

/-- `import a`, with optional `as`. -/
def importAlias (Γ : Scope) : Ast → Option (Scope × PyStmt)
  | .node .alias_ (.ident name :: asName :: _) _ =>
    let name := text name
    let local? := match asName with
      | .ident a => some (text a)
      | .null => some name
      | _ => none
    let found : Option Bind := match name with
      | "os" => some .osMod
      | "sys" => some .sysMod
      | "pathlib" => some .pathlibMod
      | _ => none
    match local?, found with
    | some x, some b => (bind Γ x b).map (·, .import name [])
    | _, _ => none
  | _ => none

def imports : Scope → List Ast → Option (Scope × List PyStmt)
  | Γ, [] => some (Γ, [])
  | Γ, a :: rest => do
    let (Γ, s) ← importAlias Γ a
    let (Γ, ss) ← imports Γ rest
    return (Γ, s :: ss)

/-- `from <module> import <name>`, with optional `as`: the local name
binds to the modeled function, class or submodule, and the statement
records the canonical module and name. -/
def fromImport (module : String) (Γ : Scope) : List Ast → Option (Scope × List PyStmt)
  | [] => some (Γ, [])
  | .node .alias_ (.ident name :: asName :: _) _ :: rest => do
    let name := text name
    let local? := match asName with
      | .ident a => some (text a)
      | .null => some name
      | _ => none
    let b ← fromBind module name
    let x ← local?
    let Γ ← bind Γ x b
    let (Γ, ss) ← fromImport module Γ rest
    return (Γ, .import module [name] :: ss)
  | _ => none

/-- Lower an assignment `x = v`.  A file handle is bound like a `Path`
value, so `f = open('a')` then `f.read()` lowers through the same
`target` gate as a `with` handle.  Binding an `open` with a non-constant
path still rejects through `openCall`. -/
def assign (Γ : Scope) (n : Nat) (x : String) (v : Ast) : Option (Scope × List PyStmt) :=
  match openCall Γ n v, constStr Γ n v, constPath Γ n v with
  | some (p, m), _, _ => (bind Γ x (.file p m)).map (·, [.expr (.open (.litStr p) m)])
  | none, some s, _ => (bind Γ x (.lit s)).map (·, [.assign x (.litStr s)])
  | none, none, some p => (bind Γ x (.path p)).map (·, [])
  | none, none, none =>
    match (expr Γ n v).or (effect Γ n v), bind Γ x .data with
    | some e, some Γ => some (Γ, [.assign x e])
    | _, _ => none

/-- Is a condition or iterable effect-free? The checker decides only the
branches of an `if` and one iteration of a loop, so an effect nested in
the test or iterable would be dropped. A call to `open` or `print`, a
method that reads or writes, or an environment read is rejected; pure
builtins and string methods with pure arguments stay. A subscript
stays only when its container and key are pure and the container
is not an attribute, as in the Rust frontend's `pure` gate: an
attribute container is a module read such as `os.environ`, so it
stays rejected.
An assignment expression is rejected, since it rebinds a name. -/
def pureTest : Nat → Ast → Bool
  | 0, _ => false
  | n + 1, .node .Call [.node .Name (.ident f :: _) _, args, kws] _ =>
    (["len", "str", "int", "repr", "abs", "float", "bool", "round", "chr", "ord", "hex", "oct",
      "bin", "type", "hash", "callable", "id", "list", "tuple", "set", "frozenset",
      "bytes", "bytearray", "dict", "complex"].contains (text f) && assemblySeqLen args == 1 ||
      text f == "format" && assemblySeqLen args == 2 ||
      text f == "range" && assemblySeqLen args ≠ 0 && assemblySeqLen args ≤ 3 ||
      (valueOnlyAritySeq (text f) args &&
        -- `input` prints a prompt, which is an effect if it is not a literal.
        (text f != "input" || (match args with | .seq as => as.all isConstantNode | _ => false)) &&
        (text f != "isinstance" && text f != "issubclass" || seqTailAll pureType args)) ||
      kwValueCall (text f) args kws) &&
      pureTest n args && pureTest n kws
    | n + 1, .node .Call [.node .Attribute (recv :: .ident meth :: _) _, args, kws] _ =>
    (["strip", "lower", "upper"].contains (text meth) ||
      (assemblySeq (text meth) args && !isAttribute recv) ||
      (stringValueAritySeq (text meth) args && !isAttribute recv) ||
      (match recv with
       | .node .Name (.ident cls :: _) _ =>
         classValueAritySeq (text cls) (text meth) args
       | .node .Attribute (.node .Name (.ident _ :: _) _ :: .ident p :: _) _ =>
         -- As for a class constructor, the binding check happens in
         -- `expr`; this gate only fixes the shape.
         text p == "path" && pathValueAritySeq (text meth) args
       | _ => false) ||
      ((["keys", "values", "items"].contains (text meth) && assemblySeqLen args == 0 ||
        text meth == "get" && (assemblySeqLen args == 1 || assemblySeqLen args == 2)) &&
        !isAttribute recv)) &&
      pureTest n recv && pureTest n args && pureTest n kws
  | n + 1, .node .Subscript [recv, key, _] _ =>
    !isAttribute recv && pureTest n recv && pureTest n key
  | _, .node .Call _ _ | _, .node .Subscript _ _ | _, .node .NamedExpr _ _ => false
  | n + 1, .node _ fields _ => fields.all (pureTest n)
  | n + 1, .seq xs => xs.all (pureTest n)
  | _, _ => true

/-- Is a `match` pattern free of effects and captures? Value and
singleton patterns, and nested structural patterns, qualify when
every consulted value is effect-free. A capture, a wildcard binding,
a mapping rest or a guard is refused: a capture would change what a
later statement refers to, which the branch handling cannot
represent. -/
def purePattern : Nat → Ast → Bool
  | _, .node .MatchSingleton _ _ => true
  | n + 1, .node .MatchValue [v] _ => pureTest n v
  | n + 1, .node .MatchSequence [.seq ps] _ => ps.all (purePattern n)
  | n + 1, .node .MatchMapping [.seq keys, .seq ps, .null] _ =>
      keys.all (pureTest n) && ps.all (purePattern n)
  | n + 1, .node .MatchClass [cls, .seq ps, .seq _, .seq kps] _ =>
      pureTest n cls && ps.all (purePattern n) && kps.all (purePattern n)
  | _, .node .MatchStar [.null] _ => true
  | _, .node .MatchAs [.null, .null] _ => true
  | n + 1, .node .MatchAs [p, .null] _ => purePattern n p
  | n + 1, .node .MatchOr [.seq ps] _ => ps.all (purePattern n)
  | _, _ => false

/-- The exception expression of a `raise`: a value lowered as usual, or
a bare-name call whose arguments are lowered as usual, the constructor
name itself carrying no effect. -/
def raiseExc (Γ : Scope) : Nat → Ast → Option PyExpr
  | 0, _ => none
  | n + 1, e =>
    match expr Γ n e with
    | some v => some v
    | none =>
      match e with
      | .node .Call [.node .Name (.ident _ :: _) _, .seq args, .seq []] _ =>
        (args.mapM (expr Γ n)).map .callPure
      | _ => none

mutual
/-- Lower the cases of a `match` to nested `if` statements deciding
each case body in turn, the same over-approximation as an `if`:
the body of every case is decided, nested as the `else` arm of the
preceding case. A guarded case, or a pattern that binds a name, is
refused. -/
def matchCases : Nat → Scope → List Ast → Nat → Option (Scope × List PyStmt)
  | _, Γ, [], _ => some (Γ, [])
  | 0, _, _, _ => none
  | n + 1, Γ, c :: rest, depth =>
    match c with
    | .node .match_case_ [pat, .null, .seq body] _ =>
      if !purePattern n pat then none else do
      let (_, bodyOut) ← stmts n Γ body depth true
      let (_, elseOut) ← matchCases n Γ rest depth
      pure (Γ, [.ifStmt bodyOut elseOut])
    | _ => none

/-- Whether a statement in a nested statement list lowers as an
assignment: a bare in-place mutator on a plain name. The checker's
`isAssign` gate drops such assignments in a branch or a loop, so
`stmts` refuses them before dispatch, as the Rust frontend's
`branch` gate does. -/
def isNestedMutator (Γ : Scope) (n : Nat) (nested : Bool) (s : Ast) : Bool :=
  nested && match s with
  | .node .Expr [e] _ => (inPlaceMutator Γ n e).isSome
  | _ => false

/-- Lower a statement list; `none` rejects the whole program. The last
argument is the enclosing loop depth: `break`/`continue` are syntax
errors outside a loop in CPython, and the PEG parser does not check
that, so the depth gates them. -/
def stmts : Nat → Scope → List Ast → Nat → Bool → Option (Scope × List PyStmt)
  | _, Γ, [], _, _ => some (Γ, [])
  | 0, _, _, _, _ => none
  | n + 1, Γ, s :: rest, depth, nested => do
    -- A mutator inside a branch or a loop lowers as an assignment,
    -- which the checker's `isAssign` gate drops there. Refuse it
    -- before dispatch, as the Rust frontend's `branch` gate does.
    -- Only a top-level statement list assigns.
    guard !isNestedMutator Γ n nested s
    let (Γ, out) ← match s with
      | .node .Import [.seq names, .int 0] _ => imports Γ names
      | .node .ImportFrom [.ident m, .seq names, .int 0, .int 0] _ =>
        fromImport (text m) Γ names
      | .node .Assign [.seq [.node .Name (.ident x :: _) _], v, _] _ => assign Γ n (text x) v
      -- An item assignment on a plain data container only changes
      -- that container, so it decides through the one generic
      -- `callPure` rule over the container, the key and the value,
      -- exactly as `del name[key]` and a mutator do; a read in any
      -- of the three reaches the checker. `updateShared` needs
      -- exactly two operands, so the key and the value are one inner
      -- `callPure`, as for a multi-argument mutator, and the label
      -- reaches every other name of the container. A file handle, a
      -- `Path`, a module, a nested receiver or a slice key stays
      -- refused, and an item assignment inside a branch or a loop
      -- stays refused as an assignment there would be.
      | .node .Assign [.seq [.node .Subscript [.node .Name (.ident x :: _) _, key, _] _], v, _] _ =>
        if nested then none
        else match Γ.lookup (text x), key with
          | some .data, .node .Slice _ _ => none
          | some .data, _ =>
            match expr Γ n key, expr Γ n v with
            | some k, some rhs =>
              some (Γ, [.assign (text x) (.callPure [.var (text x), .callPure [k, rhs]])])
            | _, _ => none
          | _, _ => none
      -- An annotated assignment with a value is an ordinary assignment
      -- once the annotation is a type expression; a bare annotation
      -- binds nothing. The operator is not recorded: the assignment
      -- rule above already decides the value.
      | .node .AnnAssign [.node .Name (.ident _x :: _) _, ann, .null, _] _ =>
        if pureType ann then some (Γ, []) else none
      | .node .AnnAssign [.node .Name (.ident x :: _) _, ann, v, _] _ =>
        if pureType ann then assign Γ n (text x) v else none
      -- An augmented assignment reads the old value and stores the
      -- result. Every operator lowers through the one generic
      -- `callPure` rule over the old value and the right-hand side, so
      -- the checker decides both sides' effects and no per-operator
      -- semantics is written. The name's binding is invalidated
      -- afterwards: the new value is not the old one.
      | .node .AugAssign [.node .Name (.ident x :: _) _, _, v] _ =>
        match expr Γ n v, ((text x, .data) :: Γ.filter fun p => p.1 != text x) with
        | some rhs, Γ' => some (Γ', [.assign (text x) (.callPure [.var (text x), rhs])])
        | _, _ => none
      -- An augmented item assignment reads the old entry and stores
      -- the result, so it decides the container, the key and the
      -- right-hand side through the same generic `callPure` rule as
      -- an item assignment, keeping the container binding. A slice
      -- key, or a non-data receiver, stays refused.
      | .node .AugAssign [.node .Subscript [.node .Name (.ident x :: _) _, key, _] _, _, v] _ =>
        if nested then none
        else match Γ.lookup (text x), key with
          | some .data, .node .Slice _ _ => none
          | some .data, _ =>
            match expr Γ n key, expr Γ n v with
            | some k, some rhs =>
              some (Γ, [.assign (text x) (.callPure [.var (text x), .callPure [k, rhs]])])
            | _, _ => none
          | _, _ => none
      -- `del name` removes a name binding and touches no file. Drop the
      -- binding so a later use does not resolve to a stale file handle
      -- or path. `del name[key]` removes one entry from a plain data
      -- container, so it changes the object the name refers to: lower
      -- it as an assignment of the one generic `callPure` rule over
      -- the old value and the key, exactly as an in-place mutator
      -- does, so `updateShared` gives the key's label to every other
      -- name of the object. A `del` inside a branch or a loop lowers
      -- as an assignment there, which the checker's `isAssign` gate
      -- drops, so it is refused below, as the Rust frontend's `branch`
      -- gate does. A file handle, a `Path`, a module or a nested
      -- receiver, or a slice key, stays refused, so no read in the
      -- receiver or the key is dropped.
      | .node .Delete [.seq [.node .Name (.ident x :: _) _]] _ =>
        if nested then none
        else some (Γ.filter fun p => p.1 != text x, [.expr .litOther])
      | .node .Delete [.seq [.node .Subscript [.node .Name (.ident x :: _) _, key, _] _]] _ =>
        if nested then none
        else match Γ.lookup (text x), key with
          | some .data, .node .Slice _ _ => none
          | some .data, _ =>
            (expr Γ n key).map fun k =>
              (Γ, [.assign (text x) (.callPure [.var (text x), k])])
          | _, _ => none
      -- `assert test` always evaluates the test; a message is evaluated
      -- only when the test fails. Decide both parts through the one
      -- generic `callPure` rule, the same over-approximation as the
      -- branches of an `if`. Python prints the message when the test
      -- fails, so the message also flows to the output.
      | .node .Assert [t, .null] _ =>
        (expr Γ n t).map fun e => (Γ, [.expr (.callPure [e])])
      | .node .Assert [t, m] _ =>
        match expr Γ n t, expr Γ n m with
        | some e, some d => some (Γ, [.expr (.callPure [e, .stdout d])])
        | _, _ => none
      -- A `raise` decides its exception and cause, in that order, through
      -- the one generic `callPure` rule, as `assert` does. A bare-name
      -- call is an exception constructor, so only its arguments are
      -- decided; a call with keywords, or an attribute call, is refused
      -- as an ordinary unmodelled call. A bare `raise` decides nothing.
      | .node .Raise [.null, .null] _ => some (Γ, [.expr (.callPure [])])
      | .node .Raise [exc, .null] _ =>
        match raiseExc Γ n exc with
        | some e => some (Γ, [.expr (.callPure [e])])
        | none => none
      | .node .Raise [exc, cause] _ =>
        match raiseExc Γ n exc, expr Γ n cause with
        | some e, some c => some (Γ, [.expr (.callPure [e, c])])
        | _, _ => none
      -- A bare in-place mutator on a plain name (`rows.append(v)`)
      -- changes the object the name refers to. Lower it as an
      -- assignment of the one generic `callPure` rule over the old
      -- value and every argument, exactly as an augmented assignment
      -- does, so the checker's `updateShared` pass propagates the
      -- update to every name sharing the object and a later use of
      -- the name keeps the argument's taint. The binding is
      -- invalidated afterwards, and a mutator inside a branch or a
      -- loop stays refused by the `isAssign` gate, as an assignment
      -- there does.
      | .node .Expr [e] _ =>
        match inPlaceMutator Γ n e with
        | some (x, Γ', out) => some (Γ', out)
        | none => (effect Γ n e).map fun e => (Γ, [.expr e])
      | .node .Pass _ _ => some (Γ, [])
      -- A `global` declaration names module-scope variables, which
      -- is already the scope of every accepted statement: it binds
      -- nothing and carries no effect, so it lowers to nothing. A
      -- `nonlocal` has no enclosing function scope at module level,
      -- so CPython rejects it and it stays opaque.
      | .node .Global [.seq _] _ => some (Γ, [])
      | .node .Nonlocal [.seq _] _ => none
      -- `break`/`continue` only steer the enclosing loop, which the
      -- checker decides once over-approximately, so they lower to
      -- nothing like `pass`; a stray one outside a loop is rejected.
      | .node .Break _ _ | .node .Continue _ _ => if depth = 0 then none else some (Γ, [])
      | .node .If [test, .seq tb, .seq eb] _ =>
        if !pureTest n test then none else do
        let (_, tbOut) ← stmts n Γ tb depth true
        let (_, ebOut) ← stmts n Γ eb depth true
        pure (Γ, [.ifStmt tbOut ebOut])
      | .node .Try [.seq body, .seq handlers, .seq orelse, .seq finalbody] _ =>
        -- A `try` decides every part against the entry scope, like the
        -- arms of an `if`: the body, every handler body, the `else`
        -- and the `finally`, sequenced as one loop body. No binding
        -- is threaded between parts, so an assignment in a part
        -- stays local to it. A handler type is evaluated when the
        -- statement runs, so one carrying an effect is rejected, and
        -- a handler name binds nothing. `except*` stays opaque.
        if handlers.isEmpty && finalbody.isEmpty then none else do
        let (_, bodyOut) ← stmts n Γ body depth true
        let all ← handlers.foldlM (fun all h => match h with
          | .node .ExceptHandler [ty, .null, .seq hbody] _ =>
            if pureTest n ty then (stmts n Γ hbody depth true).map fun r => all ++ r.2 else none
          | _ => none) bodyOut
        let (_, orelseOut) ← stmts n Γ orelse depth true
        let (_, finalOut) ← stmts n Γ finalbody depth true
        pure (Γ, [.loop (all ++ orelseOut ++ finalOut)])
      | .node .While [test, .seq body, .seq orelse] _ =>
        if !pureTest n test then none else do
        -- The `else` runs after the loop, so `break`/`continue` in it
        -- steer an enclosing loop, not this one: it keeps `depth`
        -- while the body gets `depth + 1`. Both parts are decided as
        -- one loop body, over-approximating the else.
        let (_, bodyOut) ← stmts n Γ body (depth + 1) true
        let (_, orelseOut) ← stmts n Γ orelse depth true
        pure (Γ, [.loop (bodyOut ++ orelseOut)])
      | .node .For [target, iter, .seq body, .seq orelse, _] _ =>
        -- Each target holds a part of the iterable, or its old value if
        -- the iterable is empty, so the loop follows an assignment of both.
        -- The body is decided against the outer scope; an earlier binding
        -- of the same name would be used instead. A tuple or list target
        -- unpacks into plain names, checked the same way as a single name;
        -- a starred or non-name element, a repeated name or an
        -- already-bound name stays opaque. As for `While`, the `else`
        -- keeps the enclosing `depth`.
        if !pureTest n iter || !forTargetsOk Γ target then none else do
        let item ← expr Γ n iter
        let xs ← forTargetNames target
        let (_, bodyOut) ← stmts n Γ body (depth + 1) true
        let (_, orelseOut) ← stmts n Γ orelse depth true
        pure (Γ, [.seq (xs.map (fun x => .assign x (.callPure [.var x, item])) ++
          [.loop (bodyOut ++ orelseOut)])])
      | .node .Match [subj, .seq cases] _ =>
        if !pureTest n subj then none else matchCases n Γ cases depth
      | .node .With [.seq [.node .withitem_ [ctx, .node .Name (.ident f :: _) _] _],
          .seq body, _] _ => do
        let (p, m) ← openCall Γ n ctx
        let inner ← bind Γ (text f) (.file p m)
        let (after, out) ← stmts n inner body depth true
        let after ← bind after (text f) .closed
        pure (after, .expr (.open (.litStr p) m) :: out)
      | _ => none
    let (Γ, tail) ← stmts n Γ rest depth nested
    return (Γ, out ++ tail)
end

/-- The names in a tree, and the targets of its assignment expressions. A
target is in both lists. -/
def names : Nat → Ast → List (List Nat) × List (List Nat)
  | 0, _ => ([], [])
  | n + 1, .node .NamedExpr [.node .Name (.ident x :: _) _, v] _ =>
    let r := names n v
    (x :: r.1, x :: r.2)
  | n + 1, .node _ xs _ | n + 1, .seq xs =>
    let rs := xs.map (names n)
    (rs.flatMap (·.1), rs.flatMap (·.2))
  | _, .ident x => ([x], [])
  | _, _ => ([], [])

/-- Does no assignment expression assign a name that the program has in another
place? The lowering keeps the value but not the assignment. -/
def targetsUnused (n : Nat) (e : Ast) : Bool :=
  let (all, targets) := names n e
  targets.all fun x => all.count x == 1

/-! ### Variables that share an object

In `m = l; m += [x]`, the update also changes `l`, because `+=` changes a list
in place. -/

/-- Builtins that return a number, a string or another value that Python cannot
change in place. -/
def immutableResultCalls : List String :=
  ["abs", "all", "any", "ascii", "bin", "bool", "chr", "complex", "float", "format",
    "hash", "hex", "id", "int", "isinstance", "len", "oct", "ord", "repr", "round", "str"]

/-- Methods that return a number, a string or a truth value. A method that returns
a list, a set or a dict must not be here, also if the object is new: `l.copy()`
shares the items of `l`, and `d = s.union(t); e = d` shares `d`. -/
def immutableResultMethods : List String :=
  ["read", "readline", "read_text", "read_bytes", "strip", "lstrip", "rstrip",
    "removeprefix", "removesuffix", "lower", "upper", "title", "capitalize",
    "casefold", "swapcase", "expandtabs", "replace", "join", "format", "translate",
    "encode", "decode", "zfill", "center", "ljust", "rjust", "count", "find", "rfind",
    "index", "rindex", "startswith", "endswith", "hexdigest", "issubset",
    "issuperset", "isdisjoint", "hex"]

/-- Does an expression give a value that cannot change in place? `xs` has the
variables that hold only such values. -/
def isScalar (xs : List String) : Nat → Ast → Bool
  | n + 1, e =>
    match e with
    | .node .Constant _ _ | .node .JoinedStr _ _ | .node .Compare _ _
    | .node .UnaryOp _ _ => true
    | .node .Name (.ident x :: _) _ => xs.contains (text x)
    | .node .BinOp [l, _, r] _ => isScalar xs n l && isScalar xs n r
    | .node .IfExp [_, t, e] _ => isScalar xs n t && isScalar xs n e
    | .node .BoolOp [_, .seq vs] _ => vs.all (isScalar xs n)
    | .node .Call (.node .Name (.ident f :: _) _ :: _) _ => immutableResultCalls.contains (text f)
    | .node .Call (.node .Attribute (_ :: .ident m :: _) _ :: _) _ =>
      immutableResultMethods.contains (text m)
    | _ => false
  | 0, _ => false

/-- The names whose object can be a part of the value of an expression. -/
def sharedParts (xs : List String) : Nat → Ast → List String
  | n + 1, e =>
    if isScalar xs (n + 1) e then [] else
    match e with
    | .node .Name (.ident x :: _) _ => [text x]
    -- `d.keys()` changes with `d`.
    | .node .Call (.node .Name _ _ :: args) _ => args.flatMap (sharedParts xs n)
    | .node .Subscript (v :: _) _ => sharedParts xs n v
    | .node .IfExp [_, t, e] _ => sharedParts xs n t ++ sharedParts xs n e
    | .node _ ys _ | .seq ys => ys.flatMap (sharedParts xs n)
    | _ => []
  | 0, _ => []

/-- Each target with its value, and whether the target gets exactly this value
(and not, for example, one item of it). -/
def assignments : Nat → Ast → List (String × Ast × Bool)
  | n + 1, e =>
    match e with
    | .node .Assign [.seq targets, v, _] _ =>
      -- An item assignment makes the key and the value parts of the
      -- container, as a mutator's arguments are: a value put into a
      -- container is part of it, so a later update of either reaches
      -- the container and every other name of it.
      (targets.filterMap fun t => match t with
        | .node .Subscript [.node .Name (.ident x :: _) _, k, _] _ =>
          some ((text x, k, true) :: [(text x, v, true)])
        | _ => none).flatten ++
      targets.flatMap fun t => match t with
        | .node .Name (.ident x :: _) _ => [(text x, v, true)]
        | .node .Subscript _ _ => []
        | _ => ((forTargetNames t).getD []).map (·, v, false)
    | .node .AnnAssign [.node .Name (.ident x :: _) _, _, v, _] _
    | .node .AugAssign [.node .Name (.ident x :: _) _, _, v] _ => [(text x, v, true)]
    | .node .AugAssign [.node .Subscript [.node .Name (.ident x :: _) _, k, _] _, _, v] _ =>
      [(text x, k, true), (text x, v, true)]
    | .node .For (target :: iter :: rest) _ =>
      ((forTargetNames target).getD []).map (·, iter, false) ++ rest.flatMap (assignments n)
    | .node .withitem_ [ctx, .node .Name (.ident x :: _) _] _ => [(text x, ctx, false)]
    -- `p.append(l)` makes `l` a part of `p`.
    | .node .Expr [e] _ =>
      match mutatorCall e with
      | some (x, args) => args.map (x, ·, true)
      | none => []
    | .node _ ys _ | .seq ys => ys.flatMap (assignments n)
    | _ => []
  | 0, _ => []

/-- Remove each variable that has a value that is not a scalar. -/
def scalarNames (n : Nat) (assigned : List (String × Ast × Bool)) :
    Nat → List String → List String
  | 0, _ => []
  | k + 1, xs =>
    match assigned.find? fun (x, v, plain) => xs.contains x && !(plain && isScalar xs n v) with
    | some (x, _, _) => scalarNames n assigned k (xs.filter (· != x))
    | none => xs

/-- The names that `edges` connects to the names in `found`. -/
def connected (edges : List (String × String)) : Nat → List String → List String
  | 0, found => found
  | k + 1, found =>
    match edges.find? fun (a, b) => found.contains a != found.contains b with
    | some (a, b) => connected edges k ((if found.contains a then b else a) :: found)
    | none => found

/-- Does a value read no variable and no file? -/
def isConstant : Nat → PyExpr → Bool
  | _, .litStr _ | _, .litOther => true
  | n + 1, .callPure xs => xs.all (isConstant n)
  | _, _ => false

/-- After an update of a variable from its old value, give its value also to each
variable that can share its object. An update inside a branch or a loop is
refused, so only the top level has one. -/
def updateShared (n : Nat) (body : List Ast) (out : List PyStmt) : List PyStmt :=
  let assigned := assignments n (.seq body)
  let targets := (assigned.map (·.1)).eraseDups
  let scalars := scalarNames n assigned (targets.length + 1) targets
  let edges := assigned.flatMap fun (x, v, _) => (sharedParts scalars n v).map (x, ·)
  out.flatMap fun s =>
    match s with
    | .assign x (.callPure [.var y, rhs]) =>
      if x == y && !isConstant n rhs && !scalars.contains x then
        let others := (connected edges (2 * edges.length + 1) [x]).filter (· != x)
        s :: others.map fun o => .assign o (.callPure [.var o, .var x])
      else [s]
    | _ => [s]

/-- Parse and lower a program.  Non-ASCII source is rejected because identifier
normalisation tables are not loaded. -/
def translate (src : String) : Option PyAst :=
  let cps := src.toList.map Char.toNat
  if !cps.all (fun c => 0 < c && c < 128) then none else
  match Peg.parseStr {} cps .file with
  | .ok (.node .Module (.seq body :: _) _) =>
    if !targetsUnused (cps.length + 16) (.seq body) then none else
    if !nestedTargetsLocal (cps.length + 16) (.seq body) then none else
    (stmts (cps.length + 16) [] body 0 false).map fun r => ⟨updateShared (cps.length + 16) body r.2⟩
  | _ => none

/-- Events of a source program; `none` when it is outside the accepted subset. -/
def runSource (cwd : NormPath) (src : String) : Option (List OsEvent) :=
  (translate src).bind (runPy cwd)

/-- Abstract summary of a source program. -/
def analyzeSource (cwd : NormPath) (src : String) : EffectSummary :=
  match translate src with
  | some p => analyzePy cwd p
  | none => EffectSummary.top

theorem analyzeSource_sound (cwd : NormPath) (src : String) (τ : List OsEvent)
    (h : runSource cwd src = some τ) : traceCovered τ (analyzeSource cwd src) := by
  unfold runSource at h
  unfold analyzeSource
  cases ht : translate src with
  | none => simp [ht] at h
  | some p =>
    simp [ht] at h
    exact analyzePy_sound cwd p τ h

/-- Source outside the accepted subset is rejected by every policy. -/
theorem analyzeSource_rejected (cwd : NormPath) (src : String) (P : Policy)
    (h : runSource cwd src = none) : checkPolicy (analyzeSource cwd src) P = false := by
  unfold runSource at h
  unfold analyzeSource
  cases ht : translate src with
  | none => exact opaque_rejected _ P rfl
  | some p =>
    simp [ht] at h
    exact analyzePy_stuck_rejected cwd p P h

/-- An accepted summary makes every event of the source run policy-safe. -/
theorem analyzeSource_safe (cwd : NormPath) (src : String) (P : Policy) (τ : List OsEvent)
    (h : runSource cwd src = some τ)
    (hc : checkPolicy (analyzeSource cwd src) P = true) : TraceSafe τ P :=
  checkPolicy_sound _ P τ hc (analyzeSource_sound cwd src τ h)

end Verish.Py.Source
