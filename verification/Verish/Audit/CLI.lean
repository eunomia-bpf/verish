import Lean.Data.Json
import Verish
import Verish.OS.EnvModel

/-!
# `proofbox-check` CLI

Reads one v1 JSON request on stdin and prints one v1 JSON report on stdout.
The shell and Python analyzers produce a summary that is checked against the
policy; an opaque program or summary fails closed as `OPAQUE`.
-/
namespace Verish.Audit

open Lean (Json JsonNumber Json.mkObj)

namespace J

/-- Look up a string field. -/
def str? (j : Json) (k : String) : Option String :=
  (j.getObjVal? k).toOption.bind (·.getStr?.toOption)

def arr? (j : Json) (k : String) : List Json :=
  match (j.getObjVal? k).toOption with
  | some (.arr a) => a.toList
  | _ => []

def strs (j : Json) (k : String) : List String :=
  (arr? j k).filterMap (·.getStr?.toOption)

def bool? (j : Json) (k : String) (d : Bool) : Bool :=
  match (j.getObjVal? k).toOption with
  | some (.bool b) => b
  | _ => d

/-- An integer from a JSON value. Only a number whose text is a
plain integer counts, so a bound like `1.5` or `1e2` rejects the
program. -/
def intOf (v : Json) : Option Int :=
  match v with
  | .num n =>
    let txt := n.toString
    let neg := txt.startsWith "-"
    let digits := (if neg then txt.drop 1 else txt).toString
    if digits.isEmpty || !digits.all Char.isDigit then none
    else String.toInt? (if neg then "-" ++ digits else digits)
  | _ => none

/-- Look up an integer field. -/
def int? (j : Json) (k : String) : Option Int :=
  (j.getObjVal? k).toOption.bind intOf

def nat? (j : Json) (k : String) (d : Nat) : Nat :=
  match (j.getObjVal? k).toOption with
  | some v => v.getNat?.toOption.getD d
  | none => d

def obj? (j : Json) : Option Json :=
  match j with
  | .obj _ => some j
  | _ => none

def field? (j : Json) (k : String) : Option Json :=
  (j.getObjVal? k).toOption

end J

/-- Successive path-set elements from JSON string list. -/
def parsePathSet (cwd : NormPath) (l : List String) (under : Bool := false) : PathSet :=
  l.foldl (fun acc s =>
    let p := joinPath cwd s
    .union acc (if under then .under p else .single p)) .empty

/-- Parse a policy object. -/
def parsePolicy (cwd : NormPath) (j : Json) : Policy :=
  let envSecret := (J.strs j "secret_env").foldl (fun (acc : PathSet) k =>
    .union acc (.single ["__env__", k])) .empty
  { reads := parsePathSet cwd (J.strs j "read_allow") true
    writes := parsePathSet cwd (J.strs j "write_allow") true
    deletes := parsePathSet cwd (J.strs j "delete_allow") true
    net := J.strs j "net_allow"
    execs := []
    secretReads := PathSet.union (parsePathSet cwd (J.strs j "secret_paths") true) envSecret
    allowSecretToStdout := J.bool? j "allow_secret_to_stdout" false
    allowSecretToNet := J.bool? j "allow_secret_to_net" false }

/-- Parse a word. -/
partial def parseWord : Json → Option Sh.Word
  | .str s => some (.lit s)
  | j =>
    match J.str? j "lit" with
    | some s => some (.lit s)
    | none =>
      match J.str? j "var" with
      | some v => some (.var v)
      | none =>
        match J.field? j "concat" with
        | some (.arr ws) =>
          let ps := ws.toList.mapM parseWord
          ps.map fun ls => Sh.Word.concat ls
        | _ =>
          match J.field? j "default" with
          | some d =>
            match J.str? d "name", J.field? d "replacement" with
            | some name, some r => (parseWord r).map fun repl =>
                Sh.Word.default name (J.bool? d "use_default" false)
                  (J.bool? d "colon" false) repl
            | _, _ => none
          | none =>
            match J.field? j "assign" with
            | some a =>
              match J.str? a "name", J.field? a "replacement" with
              | some name, some r => (parseWord r).map fun repl =>
                  Sh.Word.assign name (J.bool? a "colon" false) repl
              | _, _ => none
            | none =>
              match J.field? j "error" with
              | some e =>
                match J.str? e "name", J.field? e "message" with
                | some name, some m => (parseWord m).map fun msg =>
                    Sh.Word.error name (J.bool? e "colon" false) msg
                | _, _ => none
              | none =>
                match J.field? j "trim" with
                | some t =>
                  match J.str? t "name", J.str? t "pattern" with
                  | some name, some pat => some (Sh.Word.trim name
                      (J.bool? t "prefix" false) (J.bool? t "longest" false) pat)
                  | _, _ => none
                | none =>
                  match J.field? j "subst" with
                  | some t =>
                    match J.str? t "name", J.str? t "pattern",
                        J.field? t "replacement" with
                    | some name, some pat, some r => (parseWord r).map fun repl =>
                        Sh.Word.subst name (J.bool? t "all" false) pat repl
                    | _, _, _ => none
                  | none =>
                    match J.field? j "length" with
                    | some l => (J.str? l "name").map Sh.Word.length
                    | none =>
                      match J.field? j "sub" with
                      | some s =>
                        match J.str? s "name", J.int? s "offset", J.field? s "length" with
                        | some name, some off, none => some (Sh.Word.sub name off none)
                        | some name, some off, some len =>
                          match J.intOf len with
                          | some l => some (Sh.Word.sub name off (some l))
                          | none => none
                        | _, _, _ => none
                      | none =>
                        match J.field? j "case" with
                        | some c => match J.str? c "name" with
                          | some name => some (Sh.Word.case name (J.bool? c "upper" false) (J.bool? c "all" false))
                          | none => none
                        | none =>
                          match J.field? j "indirect" with
                          | some i => (J.str? i "name").map Sh.Word.indirect
                          | none => ((J.field? j "split").bind parseWord).map Sh.Word.split

/-- Parse a redirection kind from the v1 contract. -/
def parseRedirKind : String → Sh.RedirKind
  | "in" => .inRedir
  | "append" => .append
  | "err_out" => .errOut
  | "err_append" => .errAppend
  | "err_merge" => .errMerge
  | "herestring" => .herestring
  | "heredoc" => .heredoc
  | "fd_in" => .fdIn
  | "fd_out" => .fdOut
  | "fd_append" => .fdOut
  | "fd_herestring" => .fdHerestring
  | "fd_dup" => .fdDup
  | "fd_dup_out" => .fdDupOut
  | _ => .outRedir

/-- Parse embedded Python statements. -/
partial def parsePyExpr (j : Json) : Option Py.PyExpr :=
  match J.str? j "e" with
  | some "lit_str" => (J.str? j "v").map Py.PyExpr.litStr
  | some "lit_other" => some .litOther
  | some "var" => (J.str? j "name").map Py.PyExpr.var
  | some "join_path" =>
    match J.field? j "parts" with
    | some (.arr ps) => (ps.toList.mapM parsePyExpr).map Py.PyExpr.joinPath
    | _ => none
  | some "binop" =>
    match J.field? j "left", J.field? j "right" with
    | some l, some r =>
      match parsePyExpr l, parsePyExpr r with
      | some a, some b => some (.binop a b)
      | _, _ => none
    | _, _ => none
  | some "open" =>
    match J.field? j "path", J.str? j "mode" with
    | some p, some m => (parsePyExpr p).map fun pe => .open pe m
    | _, _ => none
  | some "path_read" => (J.field? j "path" >>= parsePyExpr).map .pathRead
  | some "path_write" =>
    match J.field? j "path", J.field? j "val" with
    | some p, some v =>
      (parsePyExpr p >>= fun pe => parsePyExpr v >>= fun ev => some (.pathWrite pe ev))
    | _, _ => none
  | some "path_delete" => (J.field? j "path" >>= parsePyExpr).map .pathDelete
  | some "env_read" => (J.field? j "key" >>= parsePyExpr).map .envRead
  | some "stdin_read" => some .stdinRead
  | some "net_call" =>
    match J.field? j "host", J.field? j "payload" with
    | some h, some p =>
      (parsePyExpr h >>= fun he => parsePyExpr p >>= fun pe => some (.netCall he 443 pe))
    | _, _ => none
  | some "subproc" =>
    match J.field? j "argv" with
    | some (.arr a) => (a.toList.mapM parsePyExpr).map fun es => .subproc es false none
    | _ => none
  | some "stdout" => (J.field? j "val" >>= parsePyExpr).map .stdout
  | some "call_pure" =>
    match J.field? j "args" with
    | some (.arr a) => (a.toList.mapM parsePyExpr).map Py.PyExpr.callPure
    | _ => none
  | some "opaque" => some (.opaque "opaque")
  | _ => none

partial def parsePyStmt (j : Json) : Option Py.PyStmt :=
  match J.str? j "op" with
  | some "assign" =>
    match J.str? j "var", J.field? j "expr" with
    | some v, some e => (parsePyExpr e).map fun pe => .assign v pe
    | _, _ => none
  | some "expr" => (J.field? j "expr" >>= parsePyExpr).map .expr
  | some "import" => (J.str? j "module").map fun m => .import m (J.strs j "names")
  | some "if" =>
    match J.field? j "then_body", J.field? j "else_body" with
    | some (.arr t), some (.arr e) =>
      (t.toList.mapM parsePyStmt >>= fun tb => (e.toList.mapM parsePyStmt).map fun eb => .ifStmt tb eb)
    | _, _ => none
  | some "loop" =>
    match J.field? j "body" with
    | some (.arr b) => (b.toList.mapM parsePyStmt).map .loop
    | _ => none
  | some "seq" =>
    match J.field? j "stmts" with
    | some (.arr b) => (b.toList.mapM parsePyStmt).map .seq
    | _ => none
  | some "opaque" => some (.opaque "opaque")
  | _ => none

def parsePyAst (j : Json) : Option Py.PyAst :=
  match J.field? j "stmts" with
  | some (.arr ss) => (ss.toList.mapM parsePyStmt).map fun l => .mk l
  | _ => none

/-- Parse a shell AST. -/
partial def parseShAst (j : Json) : Option Sh.ShAst :=
  match J.str? j "op" with
  | some "simple" =>
    -- A word that does not parse rejects the program. Dropping it would
    -- also drop the effects it names.
    match J.field? j "cmd" >>= parseWord, list j "args" parseWord,
      list j "redirects" parseRedir, list j "env_assigns" parseAssign with
    | some cmd, some args, some redirs, some envs =>
      some (.simple cmd args redirs envs (J.field? j "embedded_py" >>= parsePyAst))
    | _, _, _, _ => none
  | some "pipe" => bin j (fun l r => .pipe l r)
  | some "neg" => (J.field? j "child" >>= parseShAst).map .neg
  | some "subshell" => (J.field? j "child" >>= parseShAst).map .subshell
  | some "seq" => bin j (fun l r => .seq l r)
  | some "and" => bin j (fun l r => .and l r)
  | some "or" => bin j (fun l r => .or l r)
  | some "for_in" =>
    match J.str? j "var", list j "items" parseWord, J.field? j "body" >>= parseShAst with
    | some v, some items, some b => some (.forIn v items b)
    | _, _, _ => none
  | some "if_else" =>
    match J.field? j "cond" >>= parseShAst, J.field? j "then_branch" >>= parseShAst,
      J.field? j "else_branch" >>= parseShAst with
    | some c, some t, some e => some (.ifElse c t e)
    | _, _, _ => none
  | some "while_do" =>
    match J.field? j "cond" >>= parseShAst, J.field? j "body" >>= parseShAst with
    | some c, some b => some (.whileDo c b)
    | _, _ => none
  | some "opaque" => some (.opaque "opaque")
  | _ => none
where
  list {α : Type} (j : Json) (key : String) (f : Json → Option α) : Option (List α) :=
    match J.field? j key with
    | none => some []
    | some (.arr xs) => xs.toList.mapM f
    | some _ => none
  parseRedir (r : Json) : Option Sh.Redir :=
    (J.field? r "target" >>= parseWord).map fun t =>
      { kind := parseRedirKind (J.str? r "kind" |>.getD "out"), target := t }
  parseAssign : Json → Option (String × Sh.Word)
    | .arr #[name, word] =>
      match name.getStr?.toOption, parseWord word with
      | some n, some w => some (n, w)
      | _, _ => none
    | _ => none
  bin (j : Json) (f : Sh.ShAst → Sh.ShAst → Sh.ShAst) : Option Sh.ShAst :=
    match J.field? j "left" >>= parseShAst, J.field? j "right" >>= parseShAst with
    | some l, some r => some (f l r)
    | _, _ => none

/-- One PATH entry from JSON. -/
def parsePathEntry (e : Json) : Option OS.PathEntry :=
  match J.str? e "dir" with
  | some d =>
    some { dir := d,
           ownerOk := J.bool? e "owner_ok" true,
           writableByOthers := J.bool? e "writable_by_others" false }
  | none => none

/-- One resolved tool from JSON. -/
def parseTool (t : Json) : Option OS.ResolvedTool :=
  match J.str? t "name", J.str? t "path" with
  | some n, some p =>
    some { name := n, path := p,
           sha := (J.str? t "sha").getD "",
           inCertifiedDir := J.bool? t "in_certified_dir" true }
  | _, _ => none

/-- One symlink edge from JSON. -/
def parseEdge (e : Json) : Option OS.FsEdge :=
  match J.str? e "path", J.str? e "target" with
  | some p, some t =>
    some { path := p, target := t,
           secretSource := J.bool? e "secret_source" false,
           resolvedSecret := J.bool? e "resolved_secret" false,
           resolved := J.bool? e "resolved" true }
  | _, _ => none

/-- Parse an optional live environment snapshot (OS precondition input). -/
def parseSnapshot (j : Json) : OS.LiveEnvSnapshot :=
  let entries := match J.field? j "path" with
    | some p => J.arr? p "entries"
    | none => []
  let tools := J.arr? j "tools"
  let l := (J.field? j "loader").getD (Json.mkObj [])
  let it := (J.field? j "interp").getD (Json.mkObj [])
  let g := (J.field? j "git").getD (Json.mkObj [])
  let loader : OS.LoaderEnv :=
    { preload := J.strs l "preload"
      audit := J.strs l "audit"
      libraryPath := J.strs l "library_path"
      etcPreload := J.strs l "etc_preload"
      gconvPath := J.strs l "gconv_path"
      locPath := J.strs l "loc_path"
      tzDir := (J.str? l "tzdir").getD ""
      hostAliases := (J.str? l "hostaliases").getD ""
      rpath := J.strs l "rpath"
      output := J.strs l "output" }
  let interp : OS.InterpStartup :=
    { bashEnv := J.str? it "bash_env"
      en := J.str? it "en"
      ifs := J.str? it "ifs"
      bashFuncs := J.strs it "bash_funcs"
      pythonPath := J.strs it "python_path"
      pythonExe := (J.str? it "python_exe").getD ""
      pythonWritesSysPath := J.bool? it "python_writes_sys_path" false
      pythonPth := J.strs it "python_pth"
      siteCustomize := J.str? it "site_customize"
      pyvenvModified := J.bool? it "pyvenv_modified" false }
  let git : OS.GitConfigSnap :=
    { gitDir := (J.str? g "git_dir").getD ""
      fsmonitor := J.str? g "fsmonitor"
      pager := J.str? g "pager"
      diffExternal := J.str? g "diff_external"
      hooksPath := J.str? g "hooks_path"
      hooks := J.strs g "hooks"
      filters := J.strs g "filters"
      attributesPresent := J.bool? g "attributes_present" false }
  { path := entries.filterMap parsePathEntry
    tools := tools.filterMap parseTool
    loader := loader
    interp := interp
    git := git
    symlinks := (J.arr? j "symlinks").filterMap parseEdge
    homeOk := J.bool? j "home_ok" true
    noToctou := J.bool? j "no_toctou" true
    uniqueTools := J.bool? j "unique_tools" true }

/-- Run the interactive evaluator to obtain the trace, then summarize. -/
def evalProgram (cwd : NormPath) (kind : String) (ast : Json) : Option EffectSummary :=
  match kind with
  | "sh" =>
    match parseShAst ast with
    | none => none
    | some sh => Sh.evalShSummary [] cwd sh
  | "py" =>
    match parsePyAst ast with
    | none => none
    | some p => Py.evalPySummary cwd p
  | "py_source" =>
    (J.str? ast "source").bind fun src => (Py.Source.runSource cwd src).map Sh.summaryOf
  | _ => none

/-- Path-set to JSON string array. -/
partial def pathSetStrings (cwd : NormPath) : PathSet → List String
  | .empty => []
  | .single p => [normString cwd p]
  | .under p => [normString cwd p]
  | .any => ["/"]
  | .union a b => pathSetStrings cwd a ++ pathSetStrings cwd b
where
  normString (cwd : NormPath) (p : NormPath) : String :=
    "/" ++ String.intercalate "/" p

/-- JSON of the effects object. -/
def effectsJson (cwd : NormPath) (E : EffectSummary) (isOpq : Bool) : Json :=
  Json.mkObj
    [ ("reads", Lean.toJson (pathSetStrings cwd E.reads))
    , ("writes", Lean.toJson (pathSetStrings cwd E.writes))
    , ("deletes", Lean.toJson (pathSetStrings cwd E.deletes))
    , ("net", Lean.toJson E.net)
    , ("execs", Lean.toJson E.execs)
    , ("tainted_flows", Lean.toJson (E.taintFlows.map fun p =>
        s!"{norm cwd p.1}->{norm cwd p.2}"))
    , ("opaque", Lean.toJson isOpq) ]
where
  norm (cwd : NormPath) (p : NormPath) : String := "/" ++ String.intercalate "/" p

def jsonStr (s : String) : Json := Lean.toJson s

/-- Report object. -/
def reportJson (verdict reason : String) (effects : Json) : Json :=
  Json.mkObj [("version", Lean.toJson (1 : Nat)), ("verdict", jsonStr verdict),
    ("reason", jsonStr reason), ("effects", effects)]

def sanitize (cwd : NormPath) (E : EffectSummary) : EffectSummary := E

/-- Reason string for a policy failure. -/
def failReason (cwd : NormPath) (E : EffectSummary) (P : Policy) : String :=
  if E.opaq then "opaque effect summary"
  else if !PathSet.covers E.reads P.reads then "read outside policy"
  else if !PathSet.covers E.writes P.writes then "write outside policy"
  else if !PathSet.covers E.deletes P.deletes then "delete outside policy"
  else if !E.net.all (fun h => inList h P.net) then "network outside policy"
  else if !E.execs.all (fun x => inList x P.execs) then "exec outside policy"
  else if !E.taintFlows.all (fun p => flowOk P p.1) then "secret flow to stdout"
  else if !E.taintNet.all (fun p => netFlowOk P p.1) then "secret flow to network"
  else ""

/-- Handle one request. -/
def handle (req : Json) : Json :=
  let cwdStr := (J.str? req "cwd").getD "/"
  let cwd := joinPath [] cwdStr
  let polJ := (J.field? req "policy").getD (Json.mkObj [])
  let P := parsePolicy cwd polJ
  let prog := (J.field? req "program").getD (Json.mkObj [])
  let kind := (J.str? prog "kind").getD ""
  let ast := (J.field? prog "ast").getD (Json.mkObj [])
  let envFail : Option String :=
    match J.field? req "env_snapshot" with
    | none => none
    | some sq =>
      if OS.checkEnvPrecondition (parseSnapshot sq) then none
      else some "env precondition failed"
  match envFail with
  | some why => reportJson "OPAQUE" why (effectsJson cwd {} true)
  | none =>
  match evalProgram cwd kind ast with
  | none =>
    reportJson "OPAQUE" "unsupported or unparsed program" (effectsJson cwd {} true)
  | some E =>
    if E.opaq then
      reportJson "OPAQUE" "opaque" (effectsJson cwd E true)
    else if checkPolicy E P then
      reportJson "PROVED" "effects within policy" (effectsJson cwd E false)
    else
      reportJson "VIOLATION" (failReason cwd E P) (effectsJson cwd E false)

/-- Streaming mode: one v1 JSON request per stdin line, one v1 JSON report per
stdout line, flushed after each line. -/
partial def runJsonl : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let rec loop : IO Unit := do
    let line ← stdin.getLine
    if line.isEmpty then pure ()
    else
      let text := line.trimAscii.toString
      if text.isEmpty then loop
      else
        match Json.parse text with
        | .error e =>
          stdout.putStrLn ((reportJson "OPAQUE" s!"invalid JSON: {e}"
            (effectsJson [] {} true)).compress)
          stdout.flush
        | .ok req =>
          stdout.putStrLn (handle req).compress
          stdout.flush
        loop
  loop
  return 0

/-- CLI entry point. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["--jsonl"] => runJsonl
  | _ =>
    let input ←
      match args with
      | ["--input", f] => IO.FS.readFile f
      | _ => (← IO.getStdin).readToEnd
    match Json.parse input with
    | .error e =>
      IO.eprintln s!"invalid JSON: {e}"
      return 1
    | .ok req =>
      IO.println (handle req).compress
      return 0

end Verish.Audit

def main (args : List String) : IO UInt32 := Verish.Audit.main args
