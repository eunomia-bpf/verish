import Verish.Sh.Analyzer
import Verish.Sh.Pipeline

/-!
# Composition: sequences, conditions, pipelines, redirects, assignments

`evalShCwd` threads the working directory through `seq`, `and`, `or` and
`pipe` alike, joining traces with `joinTraces`.  These theorems lift the
existing two-stage pipeline facts to the generic composition forms the
frontend produces: left-associative multi-stage pipelines, sequential and
conditional chains, output redirections (`>` and `>>` alike, which the
event model records as one `write`), and per-command `NAME=value`
assignments, which are evaluated and then discarded without changing the
command's events or the working directory.
-/
namespace Verish.Sh

variable {env : List (String × String)} {cwd mid final : NormPath}
variable {l r : ShAst} {t₁ t₂ : List OsEvent}

theorem evalSh_seq (ok : cdOk (.seq l r) = true)
    (hl : evalShCwd env cwd l = some (mid, t₁))
    (hr : evalShCwd env mid r = some (final, t₂)) :
    evalSh env cwd (.seq l r) = some (joinTraces t₁ t₂) := by
  simp [evalSh, evalShCwd, ok, hl, hr]

theorem evalSh_and (ok : cdOk (.and l r) = true)
    (hl : evalShCwd env cwd l = some (mid, t₁))
    (hr : evalShCwd env mid r = some (final, t₂)) :
    evalSh env cwd (.and l r) = some (joinTraces t₁ t₂) := by
  simp [evalSh, evalShCwd, ok, hl, hr]

theorem evalSh_or (ok : cdOk (.or l r) = true)
    (hl : evalShCwd env cwd l = some (mid, t₁))
    (hr : evalShCwd env mid r = some (final, t₂)) :
    evalSh env cwd (.or l r) = some (joinTraces t₁ t₂) := by
  simp [evalSh, evalShCwd, ok, hl, hr]

/-- A read in the left trace survives the join into a later stage. -/
theorem read_mem_joinTraces_left {a : NormPath} (hr : .read a ∈ t₁) :
    .read a ∈ joinTraces t₁ t₂ := List.mem_append_left _ (List.mem_append_left _ hr)

theorem analyzeSh_seq_flow (ok : cdOk (.seq l r) = true)
    (hl : evalShCwd env cwd l = some (mid, t₁))
    (hr : evalShCwd env mid r = some (final, t₂))
    {a b : NormPath} (hread : .read a ∈ t₁) (hwrite : .write b ∈ t₂) :
    EventMem (analyzeSh env cwd (.seq l r)) (.flow a b) :=
  analyzeSh_eventMem (evalSh_seq ok hl hr) (joinTraces_flow hread hwrite)

theorem analyzeSh_and_flow (ok : cdOk (.and l r) = true)
    (hl : evalShCwd env cwd l = some (mid, t₁))
    (hr : evalShCwd env mid r = some (final, t₂))
    {a b : NormPath} (hread : .read a ∈ t₁) (hwrite : .write b ∈ t₂) :
    EventMem (analyzeSh env cwd (.and l r)) (.flow a b) :=
  analyzeSh_eventMem (evalSh_and ok hl hr) (joinTraces_flow hread hwrite)

theorem analyzeSh_or_flow (ok : cdOk (.or l r) = true)
    (hl : evalShCwd env cwd l = some (mid, t₁))
    (hr : evalShCwd env mid r = some (final, t₂))
    {a b : NormPath} (hread : .read a ∈ t₁) (hwrite : .write b ∈ t₂) :
    EventMem (analyzeSh env cwd (.or l r)) (.flow a b) :=
  analyzeSh_eventMem (evalSh_or ok hl hr) (joinTraces_flow hread hwrite)

/-- A subshell keeps the inner trace but restores the directory:
the child evaluates from the same `cwd` and the result discards
its final directory. This is the fact the frontend's background
`&` desugar relies on, since a background job runs in its own
process. -/
theorem evalSh_subshell (ok : cdOk (.subshell inner) = true)
    (h : evalShCwd env cwd inner = some (mid, t₁)) :
    evalSh env cwd (.subshell inner) = some t₁ := by
  simp [evalSh, evalShCwd, ok, h]

/-- A read inside a subshell flows to a write after it: the
subshell restores the directory but not the trace, so the
sequence join pairs the inner read with the later write. -/
theorem analyzeSh_subshell_flow (ok : cdOk (.seq (.subshell inner) r) = true)
    (h : evalShCwd env cwd inner = some (mid, t₁))
    (hr : evalShCwd env cwd r = some (final, t₂))
    {a b : NormPath} (hread : .read a ∈ t₁) (hwrite : .write b ∈ t₂) :
    EventMem (analyzeSh env cwd (.seq (.subshell inner) r)) (.flow a b) := by
  have hsub : evalShCwd env cwd (.subshell inner) = some (cwd, t₁) := by
    simp [evalShCwd, h]
  exact analyzeSh_eventMem (evalSh_seq ok hsub hr)
    (joinTraces_flow hread hwrite)

/-- Three stages, left-associated as the frontend parses `a | b | c`.
The outer join pairs the joined first two stages with the third. -/
theorem evalSh_pipe3 {a b c : ShAst} {c1 c2 c3 : NormPath}
    {t1 t2 t3 : List OsEvent}
    (ok : cdOk (.pipe (.pipe a b) c) = true)
    (h1 : evalShCwd env cwd a = some (c1, t1))
    (h2 : evalShCwd env c1 b = some (c2, t2))
    (h3 : evalShCwd env c2 c = some (c3, t3)) :
    evalSh env cwd (.pipe (.pipe a b) c) =
      some (joinTraces (joinTraces t1 t2) t3) := by
  have h12 : evalShCwd env cwd (.pipe a b) = some (c2, joinTraces t1 t2) := by
    simp [evalShCwd, h1, h2]
  simp [evalSh, evalShCwd, ok, h12, h3]

/-- A read in the first stage flows to a write in the third: the join
keeps the read visible, and the outer join pairs it with the write. -/
theorem analyzeSh_pipe3_flow {a b c : ShAst} {c1 c2 c3 : NormPath}
    {t1 t2 t3 : List OsEvent} {x y : NormPath}
    (ok : cdOk (.pipe (.pipe a b) c) = true)
    (h1 : evalShCwd env cwd a = some (c1, t1))
    (h2 : evalShCwd env c1 b = some (c2, t2))
    (h3 : evalShCwd env c2 c = some (c3, t3))
    (hread : .read x ∈ t1) (hwrite : .write y ∈ t3) :
    EventMem (analyzeSh env cwd (.pipe (.pipe a b) c)) (.flow x y) :=
  analyzeSh_eventMem (evalSh_pipe3 ok h1 h2 h3)
    (joinTraces_flow (read_mem_joinTraces_left hread) hwrite)

/-- A secret read in the first stage of a three-stage pipeline that
reaches a write in the third is rejected by a policy denying secret
output, even though the middle stage writes nothing. -/
theorem pipe3_secret_rejected (P : Policy) {a b c : ShAst}
    {c1 c2 c3 : NormPath} {t1 t2 t3 : List OsEvent} {x y : NormPath}
    (ok : cdOk (.pipe (.pipe a b) c) = true)
    (h1 : evalShCwd env cwd a = some (c1, t1))
    (h2 : evalShCwd env c1 b = some (c2, t2))
    (h3 : evalShCwd env c2 c = some (c3, t3))
    (hread : .read x ∈ t1) (hwrite : .write y ∈ t3)
    (hs : P.secretReads.Mem x) (deny : P.allowSecretToStdout = false) :
    checkPolicy (analyzeSh env cwd (.pipe (.pipe a b) c)) P = false := by
  cases hc : checkPolicy (analyzeSh env cwd (.pipe (.pipe a b) c)) P with
  | false => rfl
  | true =>
    have allow := analyzeSh_secret_stdout _ _ _ P x y hc
      (analyzeSh_pipe3_flow ok h1 h2 h3 hread hwrite) hs
    exact Bool.noConfusion (deny.symm.trans allow)

theorem mapM_lit_args : ∀ (args : List String),
    (args.map Word.lit).mapM (evalWord []) = some args := by
  intro args
  induction args with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, List.mapM_cons, evalWord, ih]; rfl

theorem mapM_lit_redirs : ∀ (rs : List (RedirKind × String)),
    (rs.map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)).mapM
      (fun r => match evalWord [] r.target with
        | some t => some (r.kind, t) | none => none) = some rs := by
  intro rs
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, List.mapM_cons, evalWord, ih]; rfl

/-- A simple command evaluates its prefix assignments, command, arguments
and redirections, then runs the command in the caller's environment.
Assignments are validated (an unresolvable word makes the whole command
opaque) but do not change the events or the working directory. -/
theorem evalSh_simple {cwd : NormPath} {cmd : String} {args : List String}
    {rs : List (RedirKind × String)} {envs : List (String × Word)}
    {pe se : List OsEvent} {emb : Option Py.PyAst}
    (henv : envs.mapM (fun kv => match evalWord [] kv.2 with
      | some v => some (kv.1, v) | none => none) = some [])
    (hemb : embeddedEvents cwd (.simple (.lit cmd) (args.map .lit)
      (rs.map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)) envs emb) rs = some pe)
    (hse : simpleEvents cwd cmd args rs = some se)
    (hcd : cmd ≠ "cd" ∧ cmd ≠ "pushd")
    (hok : (procSubstOk (.lit cmd) (args.map .lit)
      (rs.map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)) envs &&
      cmdSubstOk (.lit cmd) (args.map .lit)
        (rs.map fun r => (⟨r.1, Word.lit r.2⟩ : Redir))) = true) :
    evalSh [] cwd (.simple (.lit cmd) (args.map .lit)
      (rs.map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)) envs emb) = some (se ++ pe) := by
  have hc : evalWord [] (.lit cmd) = some cmd := by simp [evalWord]
  have ha : (args.map Word.lit).mapM (evalWord []) = some args := mapM_lit_args args
  have hr : (rs.map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)).mapM
      (fun r => match evalWord [] r.target with
        | some t => some (r.kind, t) | none => none) = some rs := mapM_lit_redirs rs
  have hcwd : evalShCwd [] cwd (.simple (.lit cmd) (args.map .lit)
      (rs.map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)) envs emb) = some (cwd, se ++ pe) := by
    unfold evalShCwd
    rw [if_pos hok]
    cases h1 : envs.mapM (fun kv => match evalWord [] kv.2 with
        | some v => some (kv.1, v) | none => none) with
    | none => rw [h1] at henv; simp at henv
    | some _val =>
      cases h4 : (rs.map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)).mapM
          (fun r => match evalWord [] r.target with
            | some t => some (r.kind, t) | none => none) with
      | none => rw [h4] at hr; simp at hr
      | some evrs =>
        have hev : evrs = rs := Option.some.inj (h4.symm.trans hr)
        subst hev
        simp only [hc, ha, hemb, hse]
        have hbeq : (cmd == "cd" || cmd == "pushd") = false := by simp [hcd.1, hcd.2]
        rw [hbeq]
        rfl
  simp [evalSh, cdOk, hcd.1, hcd.2, hcwd]

/-- Truncating (`>`), appending (`>>`) and stderr (`2>`, `2>>`)
redirections all record a write of the resolved target, provided the
target is not the null device.  The event model has no distinct
truncate/append event, so both forms produce the same `write`; the
policy check therefore covers each the same way. -/
theorem simpleEvents_write_mem {cmd : String} {args : List String} {cevs : List OsEvent}
    (hc : cmdEvents cwd cmd args = some cevs)
    {k : RedirKind} {path : String}
    (hk : k = .outRedir ∨ k = .append ∨ k = .errOut ∨ k = .errAppend)
    (hn : path ≠ "/dev/null") :
    ∃ τ, simpleEvents cwd cmd args [(k, path)] = some τ ∧
      .write (joinPath cwd path) ∈ τ := by
  have hnd : (path == "/dev/null") = false := by simp [hn]
  rcases hk with rfl | rfl | rfl | rfl <;>
    rw [simpleEvents, hc] <;>
    simp only [List.flatMap_cons, List.flatMap_nil] <;>
    rw [hnd] <;>
    refine ⟨_, rfl, List.mem_append_left _ ?_⟩ <;>
    simp

/-- A read in the command's own events flows to a redirected output
target, for each output redirection kind. -/
theorem simpleEvents_flow_mem {cmd : String} {args : List String} {cevs : List OsEvent}
    (hc : cmdEvents cwd cmd args = some cevs)
    {k : RedirKind} {path src : String}
    (hk : k = .outRedir ∨ k = .append ∨ k = .errOut ∨ k = .errAppend)
    (hn : path ≠ "/dev/null")
    (hmem : .read (joinPath cwd src) ∈ cevs) :
    ∃ τ, simpleEvents cwd cmd args [(k, path)] = some τ ∧
      .flow (joinPath cwd src) (joinPath cwd path) ∈ τ := by
  have hnd : (path == "/dev/null") = false := by simp [hn]
  rcases hk with rfl | rfl | rfl | rfl <;>
    rw [simpleEvents, hc] <;>
    simp only [List.flatMap_cons, List.flatMap_nil] <;>
    rw [hnd]
  all_goals
    refine ⟨_, rfl, List.mem_append_right _ ?_⟩
    simp only [List.mem_flatMap, List.mem_map]
    refine ⟨joinPath cwd src, ?_, joinPath cwd path, ?_, rfl⟩
    · simp only [List.mem_filterMap]
      exact ⟨.read (joinPath cwd src), List.mem_append_right _ hmem, rfl⟩
    · simp only [List.mem_append, List.mem_filterMap]
      right
      exact ⟨_, List.mem_cons_self, by simp [hnd]⟩

/-- A literal command with one output redirection records the write. -/
theorem evalSh_simple_write {cmd : String} {args : List String} {cevs : List OsEvent}
    (hc : cmdEvents cwd cmd args = some cevs)
    {k : RedirKind} {path : String}
    (hk : k = .outRedir ∨ k = .append ∨ k = .errOut ∨ k = .errAppend)
    (hn : path ≠ "/dev/null") (hcd : cmd ≠ "cd" ∧ cmd ≠ "pushd")
    (hcmd : cmd ≠ procSubstSentinel) (hpath : path ≠ procSubstSentinel)
    (hcmds : cmd ≠ "\x00cmdsubst") (hpaths : ∀ a ∈ args, a ≠ "\x00cmdsubst")
    (hpath' : path ≠ "\x00cmdsubst") :
    ∃ τ, evalSh [] cwd (.simple (.lit cmd) (args.map .lit)
        [⟨k, .lit path⟩] [] none) = some τ ∧ .write (joinPath cwd path) ∈ τ := by
  obtain ⟨τ, hτ, hmem⟩ := simpleEvents_write_mem hc hk hn
  refine ⟨τ ++ [], ?_, List.mem_append_left _ hmem⟩
  exact evalSh_simple (by simp) rfl hτ hcd
    (by
      have h1 : cmd ≠ procSubstSentinel := hcmd
      have h2 : path ≠ procSubstSentinel := hpath
      have hcs : cmdSubstOk (.lit cmd) (args.map .lit)
          ([(k, path)].map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)) = true :=
        cmdSubstOk_of_ne hcmds hpaths (fun r hr => by
          obtain rfl : r = (k, path) := List.mem_singleton.mp hr
          exact hpath')
      show ((!isProcSubstWord (.lit cmd) &&
          !([⟨k, .lit path⟩] : List Redir).any (fun r => isProcSubstWord r.target) &&
          !(([] : List (String × Word)).any (fun kv => isProcSubstWord kv.2))) &&
        cmdSubstOk (.lit cmd) (args.map .lit)
          ([(k, path)].map fun r => (⟨r.1, Word.lit r.2⟩ : Redir))) = true
      have hcmd' : (cmd == procSubstSentinel) = false := by simp [h1]
      have hpath' : (path == procSubstSentinel) = false := by simp [h2]
      simp only [isProcSubstWord_lit, hcmd', hpath',
        List.any_cons, List.any_nil, Bool.not_false, Bool.and_true]
      exact hcs)

/-- The write of a redirected literal command is in its summary. -/
theorem analyzeSh_simple_write {cmd : String} {args : List String} {cevs : List OsEvent}
    (hc : cmdEvents cwd cmd args = some cevs)
    {k : RedirKind} {path : String}
    (hk : k = .outRedir ∨ k = .append ∨ k = .errOut ∨ k = .errAppend)
    (hn : path ≠ "/dev/null") (hcd : cmd ≠ "cd" ∧ cmd ≠ "pushd")
    (hcmd : cmd ≠ procSubstSentinel) (hpath : path ≠ procSubstSentinel)
    (hcmds : cmd ≠ "\x00cmdsubst") (hpaths : ∀ a ∈ args, a ≠ "\x00cmdsubst")
    (hpath' : path ≠ "\x00cmdsubst") :
    EventMem (analyzeSh [] cwd (.simple (.lit cmd) (args.map .lit)
        [⟨k, .lit path⟩] [] none)) (.write (joinPath cwd path)) := by
  obtain ⟨τ, hτ, hmem⟩ := evalSh_simple_write hc hk hn hcd hcmd hpath hcmds hpaths hpath'
  exact analyzeSh_eventMem hτ hmem

/-- A redirected write of a secret read is rejected by a policy that
denies secret output, for both `>` and `>>` (and `2>` / `2>>`). -/
theorem analyzeSh_simple_write_rejected {cmd : String} {args : List String}
    {cevs : List OsEvent} {P : Policy} (hc : cmdEvents cwd cmd args = some cevs)
    {k : RedirKind} {path src : String}
    (hk : k = .outRedir ∨ k = .append ∨ k = .errOut ∨ k = .errAppend)
    (hn : path ≠ "/dev/null") (hcd : cmd ≠ "cd" ∧ cmd ≠ "pushd")
    (hmem : .read (joinPath cwd src) ∈ cevs)
    (hcmd : cmd ≠ procSubstSentinel) (hpath : path ≠ procSubstSentinel)
    (hcmds : cmd ≠ "\x00cmdsubst") (hpaths : ∀ a ∈ args, a ≠ "\x00cmdsubst")
    (hpath' : path ≠ "\x00cmdsubst")
    (hs : P.secretReads.Mem (joinPath cwd src))
    (deny : P.allowSecretToStdout = false) :
    checkPolicy (analyzeSh [] cwd (.simple (.lit cmd) (args.map .lit)
        [⟨k, .lit path⟩] [] none)) P = false := by
  cases hcp : checkPolicy (analyzeSh [] cwd (.simple (.lit cmd) (args.map .lit)
      [⟨k, .lit path⟩] [] none)) P with
  | false => rfl
  | true =>
    obtain ⟨τ, hτ, hflow⟩ := simpleEvents_flow_mem hc hk hn hmem
    have he := evalSh_simple (cmd := cmd) (args := args)
      (rs := [(k, path)]) (envs := []) (pe := []) (emb := none)
      (by simp) rfl hτ hcd
        (by
          have h1 : cmd ≠ procSubstSentinel := hcmd
          have h2 : path ≠ procSubstSentinel := hpath
          have hcs : cmdSubstOk (.lit cmd) (args.map .lit)
              ([(k, path)].map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)) = true :=
            cmdSubstOk_of_ne hcmds hpaths (fun r hr => by
              obtain rfl : r = (k, path) := List.mem_singleton.mp hr
              exact hpath')
          show ((!isProcSubstWord (.lit cmd) &&
              !([⟨k, .lit path⟩] : List Redir).any (fun r => isProcSubstWord r.target) &&
              !(([] : List (String × Word)).any (fun kv => isProcSubstWord kv.2))) &&
            cmdSubstOk (.lit cmd) (args.map .lit)
              ([(k, path)].map fun r => (⟨r.1, Word.lit r.2⟩ : Redir))) = true
          have hcmd' : (cmd == procSubstSentinel) = false := by simp [h1]
          have hpath' : (path == procSubstSentinel) = false := by simp [h2]
          simp only [isProcSubstWord_lit, hcmd', hpath',
            List.any_cons, List.any_nil, Bool.not_false, Bool.and_true]
          exact hcs)
    have allow := analyzeSh_secret_stdout _ _ _ P _ _ hcp
      (analyzeSh_eventMem he (List.mem_append_left _ hflow)) hs
    exact Bool.noConfusion (deny.symm.trans allow)

private def catData : ShAst :=
  .simple (.lit "cat") [.lit "data"] [] [] none
private def sortToOut : ShAst :=
  .simple (.lit "sort") [.lit "-o", .lit "out"] [] [] none
private def allowed : Policy :=
  { reads := .single ["work", "data"], writes := .single ["work", "out"] }
private def classified : Policy := { allowed with secretReads := allowed.reads }

-- Multi-stage pipeline: `cat data | cat | sort -o out`. Each stage also
-- flows to stdout, so the first read appears once per downstream write.
#guard (analyzeSh [] ["work"] (.pipe (.pipe catData catData) sortToOut)).taintFlows ==
  [(["work", "data"], ["__stdout__"]), (["work", "data"], ["__stdout__"]),
   (["work", "data"], ["work", "out"]), (["work", "data"], ["work", "out"])]
#guard checkPolicy (analyzeSh [] ["work"] (.pipe (.pipe catData catData) sortToOut)) allowed
#guard !checkPolicy (analyzeSh [] ["work"] (.pipe (.pipe catData catData) sortToOut)) classified

-- Sequence: `cat data; sort -o out` flows across the boundary.
#guard (analyzeSh [] ["work"] (.seq catData sortToOut)).taintFlows ==
  [(["work", "data"], ["__stdout__"]), (["work", "data"], ["work", "out"])]

-- Append and truncate redirections record the same write and flow.
#guard (analyzeSh [] ["work"] (.simple (.lit "cat") [.lit "data"]
    [⟨.append, .lit "out"⟩] [] none)).writes.mem ["work", "out"]
#guard (analyzeSh [] ["work"] (.simple (.lit "cat") [.lit "data"]
    [⟨.outRedir, .lit "out"⟩] [] none)).taintFlows ==
  [(["work", "data"], ["work", "out"])]
#guard !checkPolicy (analyzeSh [] ["work"] (.simple (.lit "cat") [.lit "data"]
    [⟨.append, .lit "out"⟩] [] none)) classified

-- A leading redirection lowers to the same simple command as the
-- trailing form, so the inert `true` of a bare redirection records
-- its write (and, for input, its read) with no command events.
#guard (analyzeSh [] ["work"] (.simple (.lit "true") [] [⟨.outRedir, .lit "out"⟩] [] none)).writes.mem ["work", "out"]
#guard (analyzeSh [] ["work"] (.simple (.lit "true") [] [⟨.inRedir, .lit "data"⟩] [] none)).reads.mem ["work", "data"]
#guard checkPolicy (analyzeSh [] ["work"] (.simple (.lit "true") [] [⟨.outRedir, .lit "out"⟩] [] none)) allowed

-- Descriptor-numbered forms keep their file events without the
-- stdout suppression of a plain output redirect: `3>log` writes
-- the file but reads still flow to stdout, `3<data` reads the
-- file, and a `3>&1` dup flows reads to stdout.
#guard (analyzeSh [] ["work"] (.simple (.lit "true") [] [⟨.fdOut, .lit "out"⟩] [] none)).writes.mem ["work", "out"]
#guard (analyzeSh [] ["work"] (.simple (.lit "cat") [.lit "data"] [⟨.fdOut, .lit "out"⟩] [] none)).taintFlows ==
  [(["work", "data"], ["__stdout__"])]
#guard (analyzeSh [] ["work"] (.simple (.lit "true") [] [⟨.fdIn, .lit "data"⟩] [] none)).reads.mem ["work", "data"]
#guard (analyzeSh [] ["work"] (.simple (.lit "cat") [.lit "data"] [⟨.fdDupOut, .lit "1"⟩] [] none)).taintFlows ==
  [(["work", "data"], ["__stdout__"]), (["work", "data"], ["__stdout__"])]
-- `cat data >/dev/null 1>&2` prints to stderr.
#guard (analyzeSh [] ["work"] (.simple (.lit "cat") [.lit "data"]
  [⟨.outRedir, .lit "/dev/null"⟩, ⟨.fdDupOut, .lit "2"⟩] [] none)).taintFlows ==
  [(["work", "data"], ["__stdout__"])]
#guard (analyzeSh [] ["work"] (.simple (.lit "cat") [.lit "data"] [⟨.fdDup, .lit "2"⟩] [] none)).taintFlows ==
  [(["work", "data"], ["__stdout__"])]
#guard (analyzeSh [] ["work"] (.simple (.lit "cat") [.lit "data"] [⟨.fdHerestring, .lit "word"⟩] [] none)).taintFlows ==
  [(["work", "data"], ["__stdout__"])]
#guard checkPolicy (analyzeSh [] ["work"] (.simple (.lit "true") [] [⟨.fdOut, .lit "out"⟩] [] none)) allowed

-- Prefix assignments do not change the command's effects; an
-- unresolvable assignment makes the command opaque.
#guard (analyzeSh [] ["work"] (.simple (.lit "cat") [.lit "data"] []
    [("FOO", .lit "bar")] none)).reads.mem ["work", "data"]
#guard (analyzeSh [] ["work"] (.simple (.lit "cat") [.lit "data"] []
    [("FOO", .var "UNBOUND")] none)).opaq

end Verish.Sh
