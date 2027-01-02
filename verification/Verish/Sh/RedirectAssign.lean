import Verish.Sh.Analyzer
import Verish.Sh.Compose

/-!
# Redirections, multi-stage pipes and assignment prefixes

The checker already models `2>FILE`, `2>>FILE` and `2>&1`, records
append and truncate redirections as the same write effect, threads
assignment prefixes through a simple command without changing its
effects, and joins every stage of a pipeline.  These theorems pin
those behaviours so a later edit cannot drop an err-redirection
write, a flow from an early stage, or the fail-closed treatment of
an unbound assignment value.
-/
namespace Verish.Sh

/-- Paths read by a trace, in order. -/
def readsOf (τ : List OsEvent) : List NormPath :=
  τ.filterMap fun ev => match ev with | .read p => some p | _ => none

/-- `2>FILE` writes the file and flows every command read to the file
and to stdout, exactly as the checker records it. -/
theorem simpleEvents_errOut {cwd : NormPath} {cmd : String} {args : List String}
    {cevs : List OsEvent} {path : String}
    (hc : cmdEvents cwd cmd args = some cevs) (hn : path ≠ "/dev/null") :
    simpleEvents cwd cmd args [(.errOut, path)] =
      some ((.write (joinPath cwd path) :: cevs) ++
        (readsOf cevs).flatMap fun src =>
          [.flow src stdoutPath, .flow src (joinPath cwd path)]) := by
  simp [simpleEvents, hc, hn, readsOf]
  rfl

/-- `2>>FILE` has the same effect model as `2>FILE`: the checker
records a write, not whether the file was truncated or appended. -/
theorem simpleEvents_errAppend {cwd : NormPath} {cmd : String} {args : List String}
    {cevs : List OsEvent} {path : String}
    (hc : cmdEvents cwd cmd args = some cevs) (hn : path ≠ "/dev/null") :
    simpleEvents cwd cmd args [(.errAppend, path)] =
      some ((.write (joinPath cwd path) :: cevs) ++
        (readsOf cevs).flatMap fun src =>
          [.flow src stdoutPath, .flow src (joinPath cwd path)]) := by
  simp [simpleEvents, hc, hn, readsOf]
  rfl

/-- `2>&1` adds no file event; every read flows to stdout twice,
once for the command's own output and once for the merged stderr. -/
theorem simpleEvents_errMerge {cwd : NormPath} {cmd : String} {args : List String}
    {cevs : List OsEvent}
    (hc : cmdEvents cwd cmd args = some cevs) :
    simpleEvents cwd cmd args [(.errMerge, "1")] =
      some (cevs ++ (readsOf cevs).flatMap fun src =>
        [.flow src stdoutPath, .flow src stdoutPath]) := by
  simp [simpleEvents, hc, readsOf]
  rfl

/-- Truncate and append redirections are indistinguishable in the
effect model: both are a write of the same target. -/
theorem simpleEvents_outRedir_eq_append {cwd : NormPath} {cmd : String}
    {args : List String} {cevs : List OsEvent} {path : String}
    (hc : cmdEvents cwd cmd args = some cevs) (hn : path ≠ "/dev/null") :
    simpleEvents cwd cmd args [(.outRedir, path)] =
      simpleEvents cwd cmd args [(.append, path)] := by
  simp [simpleEvents, hc, hn]

theorem mapM_evalWord_lit (e : List (String × String)) (xs : List String) :
    List.mapM (evalWord e) (xs.map Word.lit) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [evalWord, ih]

theorem mapM_evalRedir_lit (e : List (String × String))
    (rs : List (RedirKind × String)) :
    List.mapM
      ((fun (r : Redir) => match evalWord e r.target with
        | some t => some (r.kind, t) | none => none) ∘
        fun (r : RedirKind × String) =>
          ({ kind := r.fst, target := Word.lit r.snd } : Redir)) rs = some rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [evalWord, ih]

theorem mapM_evalRedir_lit_map (e : List (String × String))
    (rs : List (RedirKind × String)) :
    List.mapM
      (fun (r : Redir) => match evalWord e r.target with
        | some t => some (r.kind, t) | none => none)
      (rs.map fun (r : RedirKind × String) =>
        ({ kind := r.fst, target := Word.lit r.snd } : Redir)) = some rs := by
  have h := mapM_evalRedir_lit e rs
  simpa [Function.comp_def] using h

/-- A literal simple command evaluates to exactly its `simpleEvents`
trace, provided it is not `cd` (whose effect is a directory change,
not an event list). -/
theorem evalSh_simple_literal {env : List (String × String)} {cwd : NormPath}
    {cmd : String} {args : List String} {redirs : List (RedirKind × String)}
    {se : List OsEvent} (hcd : cmd ≠ "cd" ∧ cmd ≠ "pushd")
    (he : simpleEvents cwd cmd args redirs = some se)
    (hok : (procSubstOk (.lit cmd) (args.map .lit)
      (redirs.map fun r => (⟨r.1, .lit r.2⟩ : Redir)) [] &&
      cmdSubstOk (.lit cmd) (args.map .lit)
        (redirs.map fun r => (⟨r.1, .lit r.2⟩ : Redir))) = true) :
    evalSh env cwd (.simple (.lit cmd) (args.map .lit)
        (redirs.map fun r => ⟨r.1, .lit r.2⟩) [] none) = some se := by
  have hred : List.mapM
      (fun (r : Redir) => match evalWord (env ++ env) r.target with
        | some t => some (r.kind, t) | none => none)
      (redirs.map fun (r : RedirKind × String) =>
        ({ kind := r.fst, target := Word.lit r.snd } : Redir)) = some redirs :=
    mapM_evalRedir_lit_map (env ++ env) redirs
  have hargs : List.mapM (evalWord (env ++ env)) (args.map Word.lit) = some args :=
    mapM_evalWord_lit (env ++ env) args
  rw [evalSh_of_cdOk (by simp [cdOk, hcd.1, hcd.2])]
  unfold evalShCwd
  rw [if_pos hok]
  simp only [List.mapM_nil]
  show Option.map (fun p => p.2)
      (match (pure ([] : List (String × String))) with
      | none => none
      | some newEnv =>
        match evalWord (newEnv ++ env) (.lit cmd),
          List.mapM (evalWord (newEnv ++ env)) (args.map .lit),
          (redirs.map fun (r : RedirKind × String) =>
            (⟨r.1, .lit r.2⟩ : Redir)).mapM (fun (r : Redir) =>
            match evalWord (newEnv ++ env) r.target with
            | some t => some (r.kind, t) | none => none),
          (none : Option Py.PyAst) with
        | some c, some as, some rs, x =>
          if (c == "cd" || c == "pushd") = true then
            match as, rs with
            | [d], [] => if d.isEmpty = true then none else some (joinPath cwd d, [])
            | x, x_1 => none
          else
            match embeddedEvents cwd
                (.simple (.lit cmd) (args.map .lit)
                  (redirs.map fun (r : RedirKind × String) =>
                    (⟨r.1, .lit r.2⟩ : Redir)) [] none) rs with
            | some pe =>
              match simpleEvents cwd c as rs with
              | some se => some (cwd, se ++ pe)
              | none => none
            | none => none
        | x, x_1, x_2, x_3 => none) = some se
  simp only [mapM_evalWord_lit, mapM_evalRedir_lit_map,
    evalWord, embeddedEvents, beq_iff_eq]
  rw [if_neg (by simp [hcd.1, hcd.2])]
  simp [he]

/-- A literal assignment prefix does not change a simple command's
trace: the checker evaluates the prefix words and then runs the
command with the same events. -/
theorem evalSh_assignPrefix {env : List (String × String)} {cwd : NormPath}
    {cmd : String} {args : List String} {redirs : List (RedirKind × String)}
    {se : List OsEvent} {name val : String} (hcd : cmd ≠ "cd" ∧ cmd ≠ "pushd")
    (he : simpleEvents cwd cmd args redirs = some se)
    (hok : (procSubstOk (.lit cmd) (args.map .lit)
      (redirs.map fun r => (⟨r.1, .lit r.2⟩ : Redir)) [(name, .lit val)] &&
      cmdSubstOk (.lit cmd) (args.map .lit)
        (redirs.map fun r => (⟨r.1, .lit r.2⟩ : Redir))) = true) :
    evalSh env cwd (.simple (.lit cmd) (args.map .lit)
        (redirs.map fun r => ⟨r.1, .lit r.2⟩) [(name, .lit val)] none) =
      some se := by
  have henv : List.mapM (fun (kv : String × Word) =>
      match evalWord env kv.snd with
      | some v => some (kv.fst, v) | none => none)
      [(name, .lit val)] = some [(name, val)] := by
    simp [evalWord]
  rw [evalSh_of_cdOk (by simp [cdOk, hcd.1, hcd.2])]
  unfold evalShCwd
  rw [if_pos hok]
  show Option.map (fun p => p.2)
      (match List.mapM (fun (kv : String × Word) =>
          match evalWord env kv.snd with
          | some v => some (kv.fst, v) | none => none)
          ([(name, .lit val)] : List (String × Word)) with
      | none => none
      | some _ =>
        match evalWord env (.lit cmd),
          List.mapM (evalWord env) (args.map .lit),
          (redirs.map fun (r : RedirKind × String) =>
            (⟨r.1, .lit r.2⟩ : Redir)).mapM (fun (r : Redir) =>
            match evalWord env r.target with
            | some t => some (r.kind, t) | none => none),
          (none : Option Py.PyAst) with
        | some c, some as, some rs, x =>
          if (c == "cd" || c == "pushd") = true then
            match as, rs with
            | [d], [] => if d.isEmpty = true then none else some (joinPath cwd d, [])
            | x, x_1 => none
          else
            match embeddedEvents cwd
                (.simple (.lit cmd) (args.map .lit)
                  (redirs.map fun (r : RedirKind × String) =>
                    (⟨r.1, .lit r.2⟩ : Redir)) [(name, .lit val)] none) rs with
            | some pe =>
              match simpleEvents cwd c as rs with
              | some se => some (cwd, se ++ pe)
              | none => none
            | none => none
        | x, x_1, x_2, x_3 => none) = some se
  simp only [henv, mapM_evalWord_lit, mapM_evalRedir_lit_map,
    evalWord, embeddedEvents, beq_iff_eq]
  rw [if_neg (by simp [hcd.1, hcd.2])]
  simp [he]

/-- An assignment prefix whose value does not resolve is opaque:
the command never runs, so no effect is assumed. -/
theorem evalSh_assignPrefix_unbound {env : List (String × String)} {cwd : NormPath}
    {cmd : String} {args : List String} {redirs : List (RedirKind × String)}
    {name v : String} (hv : evalWord env (.var v) = none) :
    evalSh env cwd (.simple (.lit cmd) (args.map .lit)
        (redirs.map fun r => ⟨r.1, .lit r.2⟩) [(name, .var v)] none) = none := by
  unfold evalSh
  split
  case isFalse => rfl
  unfold evalShCwd
  by_cases hok : (procSubstOk (.lit cmd) (args.map .lit)
      (redirs.map fun r => (⟨r.1, .lit r.2⟩ : Redir)) [(name, .var v)] &&
      cmdSubstOk (.lit cmd) (args.map .lit)
        (redirs.map fun r => (⟨r.1, .lit r.2⟩ : Redir))) = true
  · rw [if_pos hok]
    show Option.map (fun p => p.2)
      (match List.mapM (fun (kv : String × Word) =>
          match evalWord env kv.snd with
          | some v => some (kv.fst, v) | none => none)
          ([(name, .var v)] : List (String × Word)) with
      | none => none
      | some _ =>
        match evalWord env (.lit cmd),
          List.mapM (evalWord env) (args.map .lit),
          (redirs.map fun (r : RedirKind × String) =>
            (⟨r.1, .lit r.2⟩ : Redir)).mapM (fun (r : Redir) =>
            match evalWord env r.target with
            | some t => some (r.kind, t) | none => none),
          (none : Option Py.PyAst) with
        | some c, some as, some rs, x =>
          if (c == "cd" || c == "pushd") = true then
            match as, rs with
            | [d], [] => if d.isEmpty = true then none else some (joinPath cwd d, [])
            | x, x_1 => none
          else
            match embeddedEvents cwd
                (.simple (.lit cmd) (args.map .lit)
                  (redirs.map fun (r : RedirKind × String) =>
                    (⟨r.1, .lit r.2⟩ : Redir)) [(name, .var v)] none) rs with
            | some pe =>
              match simpleEvents cwd c as rs with
              | some se => some (cwd, se ++ pe)
              | none => none
            | none => none
        | x, x_1, x_2, x_3 => none) = none
    simp [hv]
  · rw [if_neg hok]
    rfl

variable {env : List (String × String)} {cwd : NormPath}
  {l m r : ShAst} {mid mid2 final : NormPath}
  {t₁ t₂ t₃ : List OsEvent} {a b : NormPath}

/-- A read in the first stage flows to a write in the second stage. -/
theorem analyzeSh_pipe3_first_flow (ok : cdOk (.pipe (.pipe l m) r) = true)
    (hl : evalShCwd env cwd l = some (mid, t₁))
    (hm : evalShCwd env mid m = some (mid2, t₂))
    (hr : evalShCwd env mid2 r = some (final, t₃))
    (hread : .read a ∈ t₁) (hwrite : .write b ∈ t₂) :
    EventMem (analyzeSh env cwd (.pipe (.pipe l m) r)) (.flow a b) :=
  analyzeSh_eventMem (evalSh_pipe3 ok hl hm hr)
    (List.mem_append_left _
      (List.mem_append_left _
        (List.mem_append_right _ (crossFlows_mem hread hwrite))))

/-- A read in the second stage flows to a write in the third stage. -/
theorem analyzeSh_pipe3_second_flow (ok : cdOk (.pipe (.pipe l m) r) = true)
    (hl : evalShCwd env cwd l = some (mid, t₁))
    (hm : evalShCwd env mid m = some (mid2, t₂))
    (hr : evalShCwd env mid2 r = some (final, t₃))
    (hread : .read a ∈ t₂) (hwrite : .write b ∈ t₃) :
    EventMem (analyzeSh env cwd (.pipe (.pipe l m) r)) (.flow a b) :=
  analyzeSh_eventMem (evalSh_pipe3 ok hl hm hr)
    (List.mem_append_right _
      (crossFlows_mem
        (List.mem_append_left _ (List.mem_append_right _ hread)) hwrite))

/-- The `2>FILE` write of a literal command appears in its summary,
whatever its other effects. -/
theorem analyzeSh_errOut_write {cwd : NormPath} {cmd : String} {args : List String}
    {cevs : List OsEvent} {path : String} (hcd : cmd ≠ "cd" ∧ cmd ≠ "pushd")
    (hc : cmdEvents cwd cmd args = some cevs) (hn : path ≠ "/dev/null")
    (hcmd : cmd ≠ procSubstSentinel) (hpath : path ≠ procSubstSentinel)
    (hcmds : cmd ≠ "\x00cmdsubst") (hpaths : ∀ a ∈ args, a ≠ "\x00cmdsubst")
    (hpath' : path ≠ "\x00cmdsubst") :
    EventMem (analyzeSh env cwd (.simple (.lit cmd) (args.map .lit)
      [⟨.errOut, .lit path⟩] [] none)) (.write (joinPath cwd path)) :=
  analyzeSh_eventMem
    (evalSh_simple_literal hcd (simpleEvents_errOut hc hn)
      (by
        have h1 : cmd ≠ procSubstSentinel := hcmd
        have h2 : path ≠ procSubstSentinel := hpath
        have hcs : cmdSubstOk (.lit cmd) (args.map .lit)
            ([(.errOut, path)].map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)) = true :=
          cmdSubstOk_of_ne hcmds hpaths (fun r hr => by
            obtain rfl : r = (.errOut, path) := List.mem_singleton.mp hr
            exact hpath')
        simp only [procSubstOk, isProcSubstWord_lit,
          show (cmd == procSubstSentinel) = false from by simp [h1],
          show (path == procSubstSentinel) = false from by simp [h2],
          List.map_cons, List.map_nil, List.any_cons, List.any_nil,
          Bool.not_false, Bool.and_true, Bool.and_self]
        exact hcs))
    List.mem_cons_self

/-- A command read flows to the `2>FILE` target in the summary. -/
theorem analyzeSh_errOut_flow {cwd : NormPath} {cmd : String} {args : List String}
    {cevs : List OsEvent} {path : String} (hcd : cmd ≠ "cd" ∧ cmd ≠ "pushd")
    (hc : cmdEvents cwd cmd args = some cevs) (hn : path ≠ "/dev/null")
    (hread : .read a ∈ cevs)
    (hcmd : cmd ≠ procSubstSentinel) (hpath : path ≠ procSubstSentinel)
    (hcmds : cmd ≠ "\x00cmdsubst") (hpaths : ∀ a ∈ args, a ≠ "\x00cmdsubst")
    (hpath' : path ≠ "\x00cmdsubst") :
    EventMem (analyzeSh env cwd (.simple (.lit cmd) (args.map .lit)
      [⟨.errOut, .lit path⟩] [] none)) (.flow a (joinPath cwd path)) := by
  apply analyzeSh_eventMem
    (evalSh_simple_literal hcd (simpleEvents_errOut hc hn)
      (by
        have h1 : cmd ≠ procSubstSentinel := hcmd
        have h2 : path ≠ procSubstSentinel := hpath
        have hcs : cmdSubstOk (.lit cmd) (args.map .lit)
            ([(.errOut, path)].map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)) = true :=
          cmdSubstOk_of_ne hcmds hpaths (fun r hr => by
            obtain rfl : r = (.errOut, path) := List.mem_singleton.mp hr
            exact hpath')
        simp only [procSubstOk, isProcSubstWord_lit,
          show (cmd == procSubstSentinel) = false from by simp [h1],
          show (path == procSubstSentinel) = false from by simp [h2],
          List.map_cons, List.map_nil, List.any_cons, List.any_nil,
          Bool.not_false, Bool.and_true, Bool.and_self]
        exact hcs)) _
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨a, ?_, by simp⟩
  simp only [readsOf, List.mem_filterMap]
  exact ⟨.read a, hread, rfl⟩

/-- `N>FILE` and `N>>FILE` record a write of the file but no flow
to it: the write is on another descriptor, so the command's own
reads still flow only to stdout, exactly as with no redirection. -/
theorem simpleEvents_fdOut {cwd : NormPath} {cmd : String} {args : List String}
    {cevs : List OsEvent} {path : String}
    (hc : cmdEvents cwd cmd args = some cevs) (hn : path ≠ "/dev/null") :
    simpleEvents cwd cmd args [(.fdOut, path)] =
      some ((.write (joinPath cwd path) :: cevs) ++
        (readsOf cevs).flatMap fun src => [.flow src stdoutPath]) := by
  simp [simpleEvents, hc, hn, readsOf]
  rfl

/-- `N<FILE` records a read of the file, and the command's own
reads flow to stdout as usual. -/
theorem simpleEvents_fdIn {cwd : NormPath} {cmd : String} {args : List String}
    {cevs : List OsEvent} {path : String}
    (hc : cmdEvents cwd cmd args = some cevs) :
    simpleEvents cwd cmd args [(.fdIn, path)] =
      some ((OsEvent.read (joinPath cwd path) :: cevs) ++
        (joinPath cwd path :: readsOf cevs).flatMap fun src =>
          [.flow src stdoutPath]) := by
  simp [simpleEvents, hc, readsOf]
  rfl

/-- A dup or close names no file: `N>&M` for `M` other than `1`,
`N<&M` and `N>&-` record only the command's own events plus their
stdout flows, never a read or write of a file. -/
theorem simpleEvents_fdDup {cwd : NormPath} {cmd : String} {args : List String}
    {cevs : List OsEvent} {target : String}
    (hc : cmdEvents cwd cmd args = some cevs) :
    simpleEvents cwd cmd args [(.fdDup, target)] =
      some (cevs ++ (readsOf cevs).flatMap fun src => [.flow src stdoutPath]) := by
  simp [simpleEvents, hc, readsOf]
  rfl

/-- `N>&1` dups into stdout: every read flows to stdout twice,
once for the command's own output and once for the dup, exactly
as `2>&1` does. -/
theorem simpleEvents_fdDupOut {cwd : NormPath} {cmd : String} {args : List String}
    {cevs : List OsEvent}
    (hc : cmdEvents cwd cmd args = some cevs) :
    simpleEvents cwd cmd args [(.fdDupOut, "1")] =
      some (cevs ++ (readsOf cevs).flatMap fun src =>
        [.flow src stdoutPath, .flow src stdoutPath]) := by
  simp [simpleEvents, hc, readsOf]
  rfl

/-- `N<<<WORD` feeds inline data on descriptor `N`, like a
herestring: no read or write of a file named by the word. -/
theorem simpleEvents_fdHerestring {cwd : NormPath} {cmd : String} {args : List String}
    {cevs : List OsEvent} {word : String}
    (hc : cmdEvents cwd cmd args = some cevs) :
    simpleEvents cwd cmd args [(.fdHerestring, word)] =
      some (cevs ++ (readsOf cevs).flatMap fun src => [.flow src stdoutPath]) := by
  simp [simpleEvents, hc, readsOf]
  rfl

/-- A herestring adds no read and no flow source: `grep x <<< data`
records only the command's own effects plus their stdout flows,
never a read of a file named by the word. -/
theorem analyzeSh_herestring_no_events {cwd : NormPath} {cmd : String}
    {args : List String} {cevs : List OsEvent} {word : String}
    (hcd : cmd ≠ "cd" ∧ cmd ≠ "pushd") (hc : cmdEvents cwd cmd args = some cevs)
    (hcmd : cmd ≠ procSubstSentinel) (hword' : word ≠ procSubstSentinel)
    (hcmds : cmd ≠ "\x00cmdsubst") (hpaths : ∀ a ∈ args, a ≠ "\x00cmdsubst")
    (hword'' : word ≠ "\x00cmdsubst") :
    evalSh [] cwd (.simple (.lit cmd) (args.map .lit)
      [⟨.herestring, .lit word⟩] [] none) =
      some ((cevs ++ (cevs.filterMap fun ev => match ev with
        | .read p => some p | _ => none).flatMap fun src =>
          [.flow src stdoutPath]) ++ []) :=
  evalSh_simple (by simp) rfl (simpleEvents_herestring hc) hcd
    (by
      have h1 : cmd ≠ procSubstSentinel := hcmd
      have h2 : word ≠ procSubstSentinel := hword'
      have hcs : cmdSubstOk (.lit cmd) (args.map .lit)
          ([(.herestring, word)].map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)) = true :=
        cmdSubstOk_of_ne hcmds hpaths (fun r hr => by
          obtain rfl : r = (.herestring, word) := List.mem_singleton.mp hr
          exact hword'')
      simp only [procSubstOk, isProcSubstWord_lit,
        show (cmd == procSubstSentinel) = false from by simp [h1],
        show (word == procSubstSentinel) = false from by simp [h2],
        List.map_cons, List.map_nil, List.any_cons, List.any_nil,
        Bool.not_false, Bool.and_true, Bool.and_self]
      exact hcs)

/-- A heredoc adds no read and no flow source: `cat <<EOF` records only
the command's own effects plus their stdout flows, never a read of a
file named by the body. -/
theorem analyzeSh_heredoc_no_events {cwd : NormPath} {cmd : String}
    {args : List String} {cevs : List OsEvent} {body : String}
    (hcd : cmd ≠ "cd" ∧ cmd ≠ "pushd") (hc : cmdEvents cwd cmd args = some cevs)
    (hcmd : cmd ≠ procSubstSentinel) (hbody' : body ≠ procSubstSentinel)
    (hcmds : cmd ≠ "\x00cmdsubst") (hpaths : ∀ a ∈ args, a ≠ "\x00cmdsubst")
    (hbody'' : body ≠ "\x00cmdsubst") :
    evalSh [] cwd (.simple (.lit cmd) (args.map .lit)
      [⟨.heredoc, .lit body⟩] [] none) =
      some ((cevs ++ (cevs.filterMap fun ev => match ev with
        | .read p => some p | _ => none).flatMap fun src =>
          [.flow src stdoutPath]) ++ []) :=
  evalSh_simple (by simp) rfl (simpleEvents_heredoc hc) hcd
    (by
      have h1 : cmd ≠ procSubstSentinel := hcmd
      have h2 : body ≠ procSubstSentinel := hbody'
      have hcs : cmdSubstOk (.lit cmd) (args.map .lit)
          ([(.heredoc, body)].map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)) = true :=
        cmdSubstOk_of_ne hcmds hpaths (fun r hr => by
          obtain rfl : r = (.heredoc, body) := List.mem_singleton.mp hr
          exact hbody'')
      simp only [procSubstOk, isProcSubstWord_lit,
        show (cmd == procSubstSentinel) = false from by simp [h1],
        show (body == procSubstSentinel) = false from by simp [h2],
        List.map_cons, List.map_nil, List.any_cons, List.any_nil,
          Bool.not_false, Bool.and_true, Bool.and_self]
      exact hcs)


/-- A command read flows to stdout under `2>&1`. -/
theorem analyzeSh_errMerge_flow {cwd : NormPath} {cmd : String} {args : List String}
    {cevs : List OsEvent} (hcd : cmd ≠ "cd" ∧ cmd ≠ "pushd")
    (hc : cmdEvents cwd cmd args = some cevs) (hread : .read a ∈ cevs)
    (hcmd : cmd ≠ procSubstSentinel)
    (hcmds : cmd ≠ "\x00cmdsubst") (hpaths : ∀ a ∈ args, a ≠ "\x00cmdsubst") :
    EventMem (analyzeSh env cwd (.simple (.lit cmd) (args.map .lit)
      [⟨.errMerge, .lit "1"⟩] [] none)) (.flow a stdoutPath) := by
  apply analyzeSh_eventMem
    (evalSh_simple_literal hcd (simpleEvents_errMerge hc)
      (by
        have h1 : cmd ≠ procSubstSentinel := hcmd
        have hcs : cmdSubstOk (.lit cmd) (args.map .lit)
            ([(.errMerge, "1")].map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)) = true :=
          cmdSubstOk_of_ne hcmds hpaths (fun r hr => by
            obtain rfl : r = (.errMerge, "1") := List.mem_singleton.mp hr
            simp)
        simp only [procSubstOk, isProcSubstWord_lit,
          show (cmd == procSubstSentinel) = false from by simp [h1],
          show (("1" : String) == procSubstSentinel) = false from by decide,
          List.map_cons, List.map_nil, List.any_cons, List.any_nil,
          Bool.not_false, Bool.and_true, Bool.and_self]
        exact hcs)) _
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨a, ?_, by simp⟩
  simp only [readsOf, List.mem_filterMap]
  exact ⟨.read a, hread, rfl⟩

/-- A `3>log` write is recorded in the summary. -/
theorem analyzeSh_fdOut_write {cwd : NormPath} {cmd : String} {args : List String}
    {cevs : List OsEvent} {path : String} (hcd : cmd ≠ "cd" ∧ cmd ≠ "pushd")
    (hc : cmdEvents cwd cmd args = some cevs) (hn : path ≠ "/dev/null")
    (hcmd : cmd ≠ procSubstSentinel) (hpath : path ≠ procSubstSentinel)
    (hcmds : cmd ≠ "\x00cmdsubst") (hpaths : ∀ a ∈ args, a ≠ "\x00cmdsubst")
    (hpath' : path ≠ "\x00cmdsubst") :
    EventMem (analyzeSh env cwd (.simple (.lit cmd) (args.map .lit)
      [⟨.fdOut, .lit path⟩] [] none)) (.write (joinPath cwd path)) :=
  analyzeSh_eventMem
    (evalSh_simple_literal hcd (simpleEvents_fdOut hc hn)
      (by
        have h1 : cmd ≠ procSubstSentinel := hcmd
        have h2 : path ≠ procSubstSentinel := hpath
        have hcs : cmdSubstOk (.lit cmd) (args.map .lit)
            ([(.fdOut, path)].map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)) = true :=
          cmdSubstOk_of_ne hcmds hpaths (fun r hr => by
            obtain rfl : r = (.fdOut, path) := List.mem_singleton.mp hr
            exact hpath')
        simp only [procSubstOk, isProcSubstWord_lit,
          show (cmd == procSubstSentinel) = false from by simp [h1],
          show (path == procSubstSentinel) = false from by simp [h2],
          List.map_cons, List.map_nil, List.any_cons, List.any_nil,
          Bool.not_false, Bool.and_true, Bool.and_self]
        exact hcs))
    List.mem_cons_self

/-- A `3>&1` dup flows every command read to stdout. -/
theorem analyzeSh_fdDupOut_flow {cwd : NormPath} {cmd : String} {args : List String}
    {cevs : List OsEvent} (hcd : cmd ≠ "cd" ∧ cmd ≠ "pushd")
    (hc : cmdEvents cwd cmd args = some cevs) (hread : .read a ∈ cevs)
    (hcmd : cmd ≠ procSubstSentinel)
    (hcmds : cmd ≠ "\x00cmdsubst") (hpaths : ∀ a ∈ args, a ≠ "\x00cmdsubst") :
    EventMem (analyzeSh env cwd (.simple (.lit cmd) (args.map .lit)
      [⟨.fdDupOut, .lit "1"⟩] [] none)) (.flow a stdoutPath) := by
  apply analyzeSh_eventMem
    (evalSh_simple_literal hcd (simpleEvents_fdDupOut hc)
      (by
        have h1 : cmd ≠ procSubstSentinel := hcmd
        have hcs : cmdSubstOk (.lit cmd) (args.map .lit)
            ([(.fdDupOut, "1")].map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)) = true :=
          cmdSubstOk_of_ne hcmds hpaths (fun r hr => by
            obtain rfl : r = (.fdDupOut, "1") := List.mem_singleton.mp hr
            simp)
        simp only [procSubstOk, isProcSubstWord_lit,
          show (cmd == procSubstSentinel) = false from by simp [h1],
          show (("1" : String) == procSubstSentinel) = false from by decide,
          List.map_cons, List.map_nil, List.any_cons, List.any_nil,
          Bool.not_false, Bool.and_true, Bool.and_self]
        exact hcs)) _
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨a, ?_, by simp⟩
  simp only [readsOf, List.mem_filterMap]
  exact ⟨.read a, hread, rfl⟩

end Verish.Sh
