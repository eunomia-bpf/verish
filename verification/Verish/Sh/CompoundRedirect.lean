import Verish.Sh.Compose
import Verish.Sh.RedirectAssign

/-!
# Redirects on compound commands

The frontend desugars a trailing redirection list on a compound
command (`if`, `for`, `while`, `until`, `case`, `{ …; }`, `( … )`)
to the compound followed by an inert `true` carrying the redirect
list.  These theorems pin what that desugar means in the checker:
the compound's trace is joined with the redirect command's trace,
so an output redirection records its write once, an input
redirection records its read once, and every read inside the
compound flows to the redirect's write, exactly as for a simple
command.  No compound form is special-cased: the result holds for
any left-hand trace, and the redirect half is the existing
`simpleEvents` rule for `true`.
-/
namespace Verish.Sh

variable {env : List (String × String)} {cwd : NormPath} {l : ShAst}
  {mid final : NormPath} {t₁ t₂ : List OsEvent}

/-- The redirect half of the desugar: an inert `true` with a
redirection list evaluates to exactly its `simpleEvents` trace. -/
theorem evalShCwd_true_redirs {rs : List (RedirKind × String)} {se : List OsEvent}
    (hse : simpleEvents cwd "true" [] rs = some se)
    (hok : (procSubstOk (.lit "true") []
      (rs.map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)) [] &&
      cmdSubstOk (.lit "true") []
        (rs.map fun r => (⟨r.1, Word.lit r.2⟩ : Redir))) = true) :
    evalShCwd env cwd (.simple (.lit "true") []
        (rs.map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)) [] none)
      = some (cwd, se) := by
  have hr : (rs.map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)).mapM
      (fun r => match evalWord env r.target with
        | some t => some (r.kind, t) | none => none) = some rs :=
    mapM_evalRedir_lit_map env rs
  unfold evalShCwd
  simp only [List.mapM_nil]
  rw [if_pos hok]
  cases h1 : (rs.map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)).mapM
      (fun r => match evalWord env r.target with
        | some t => some (r.kind, t) | none => none) with
  | none => rw [h1] at hr; simp at hr
  | some evrs =>
    have hev : evrs = rs := Option.some.inj (h1.symm.trans hr)
    subst hev
    simp [evalWord, embeddedEvents, hse]

theorem evalSh_true_redirs {rs : List (RedirKind × String)} {se : List OsEvent}
    (hse : simpleEvents cwd "true" [] rs = some se)
    (hok : (procSubstOk (.lit "true") []
      (rs.map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)) [] &&
      cmdSubstOk (.lit "true") []
        (rs.map fun r => (⟨r.1, Word.lit r.2⟩ : Redir))) = true) :
    evalSh env cwd (.simple (.lit "true") []
        (rs.map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)) [] none) = some se := by
  rw [evalSh_of_cdOk (by simp [cdOk]), evalShCwd_true_redirs hse hok]
  rfl

/-- A compound command followed by a redirect evaluates to the
join of the compound's trace and the redirect command's trace. -/
theorem evalSh_compound_redirect {rs : List (RedirKind × String)} {se : List OsEvent}
    (ok : cdOk (.seq l
    (.simple (.lit "true") []
      (rs.map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)) [] none)) = true)
    (hl : evalShCwd env cwd l = some (mid, t₁))
    (hse : simpleEvents mid "true" [] rs = some se)
    (hok : (procSubstOk (.lit "true") []
      (rs.map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)) [] &&
      cmdSubstOk (.lit "true") []
        (rs.map fun r => (⟨r.1, Word.lit r.2⟩ : Redir))) = true) :
    evalSh env cwd (.seq l
        (.simple (.lit "true") []
          (rs.map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)) [] none))
      = some (joinTraces t₁ se) := by
  rw [evalSh_of_cdOk ok]
  simp [evalShCwd, hl, evalShCwd_true_redirs hse hok]

/-- The write of a compound redirect appears in the summary,
whatever the compound itself does. -/
theorem analyzeSh_compound_redirect_write (ok : cdOk (.seq l
    (.simple (.lit "true") [] [⟨k, .lit path⟩] [] none)) = true)
    (hl : evalShCwd env cwd l = some (mid, t₁))
    {k : RedirKind} {path : String}
    (hk : k = .outRedir ∨ k = .append ∨ k = .errOut ∨ k = .errAppend)
    (hn : path ≠ "/dev/null") (hpath : path ≠ procSubstSentinel)
    (hpath' : path ≠ "\x00cmdsubst") :
    EventMem (analyzeSh env cwd (.seq l
      (.simple (.lit "true") [] [⟨k, .lit path⟩] [] none)))
      (.write (joinPath mid path)) := by
  obtain ⟨τ, hτ, hmem⟩ := simpleEvents_write_mem (cwd := mid)
    (cmd := "true") (args := []) (cevs := [])
    (by simp [cmdEvents, cmdEventsList, cmdSpecOk, toolOptionsOk]) hk hn
  apply analyzeSh_eventMem
    (evalSh_compound_redirect ok hl hτ
      (by
        have h1 : path ≠ procSubstSentinel := hpath
        have hcs : cmdSubstOk (.lit "true") []
            ([(k, path)].map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)) = true :=
          cmdSubstOk_of_ne (args := ([] : List String)) (redirs := [(k, path)])
            (show ("true" : String) ≠ "\x00cmdsubst" by decide)
            (by simp) (fun r hr => by
            obtain rfl : r = (k, path) := List.mem_singleton.mp hr
            exact hpath')
        simp only [procSubstOk, isProcSubstWord_lit,
          show (("true" : String) == procSubstSentinel) = false from by decide,
          show (path == procSubstSentinel) = false from by simp [h1],
          List.map_cons, List.map_nil, List.any_cons, List.any_nil,
          Bool.not_false, Bool.and_true, Bool.and_self]
        exact hcs)) _
  exact List.mem_append_left _ (List.mem_append_right _ hmem)

/-- A read inside the compound flows to the redirect's write in
the summary: the sequence join pairs every left read with every
right write, so the redirect's write is visible from any body
read. -/
theorem analyzeSh_compound_redirect_flow (ok : cdOk (.seq l
    (.simple (.lit "true") [] [⟨k, .lit path⟩] [] none)) = true)
    (hl : evalShCwd env cwd l = some (mid, t₁))
    {k : RedirKind} {path : String} {a : NormPath}
    (hk : k = .outRedir ∨ k = .append ∨ k = .errOut ∨ k = .errAppend)
    (hn : path ≠ "/dev/null") (hread : .read a ∈ t₁)
    (hpath : path ≠ procSubstSentinel) (hpath' : path ≠ "\x00cmdsubst") :
    EventMem (analyzeSh env cwd (.seq l
      (.simple (.lit "true") [] [⟨k, .lit path⟩] [] none)))
      (.flow a (joinPath mid path)) := by
  obtain ⟨τ, hτ, hmem⟩ := simpleEvents_write_mem (cwd := mid)
    (cmd := "true") (args := []) (cevs := [])
    (by simp [cmdEvents, cmdEventsList, cmdSpecOk, toolOptionsOk]) hk hn
  apply analyzeSh_eventMem
    (evalSh_compound_redirect ok hl hτ
      (by
        have h1 : path ≠ procSubstSentinel := hpath
        have hcs : cmdSubstOk (.lit "true") []
            ([(k, path)].map fun r => (⟨r.1, Word.lit r.2⟩ : Redir)) = true :=
          cmdSubstOk_of_ne (args := ([] : List String)) (redirs := [(k, path)])
            (show ("true" : String) ≠ "\x00cmdsubst" by decide)
            (by simp) (fun r hr => by
            obtain rfl : r = (k, path) := List.mem_singleton.mp hr
            exact hpath')
        simp only [procSubstOk, isProcSubstWord_lit,
          show (("true" : String) == procSubstSentinel) = false from by decide,
          show (path == procSubstSentinel) = false from by simp [h1],
          List.map_cons, List.map_nil, List.any_cons, List.any_nil,
          Bool.not_false, Bool.and_true, Bool.and_self]
        exact hcs)) _
  exact joinTraces_flow hread hmem

/-- A secret read inside a compound that is redirected to a file
is rejected by a policy denying secret output: the flow from the
read to the redirect's write is in the summary. -/
theorem analyzeSh_compound_redirect_secret_rejected (P : Policy)
    (ok : cdOk (.seq l
      (.simple (.lit "true") [] [⟨k, .lit path⟩] [] none)) = true)
    (hl : evalShCwd env cwd l = some (mid, t₁))
    {k : RedirKind} {path : String} {a : NormPath}
    (hk : k = .outRedir ∨ k = .append ∨ k = .errOut ∨ k = .errAppend)
    (hn : path ≠ "/dev/null") (hread : .read a ∈ t₁)
    (hpath : path ≠ procSubstSentinel) (hpath' : path ≠ "\x00cmdsubst")
    (hs : P.secretReads.Mem a) (deny : P.allowSecretToStdout = false) :
    checkPolicy (analyzeSh env cwd (.seq l
      (.simple (.lit "true") [] [⟨k, .lit path⟩] [] none))) P = false := by
  cases hcp : checkPolicy (analyzeSh env cwd (.seq l
      (.simple (.lit "true") [] [⟨k, .lit path⟩] [] none))) P with
  | false => rfl
  | true =>
    have allow := analyzeSh_secret_stdout env cwd
      (.seq l (.simple (.lit "true") [] [⟨k, .lit path⟩] [] none)) P a
      (joinPath mid path) hcp
      (analyzeSh_compound_redirect_flow ok hl hk hn hread hpath hpath') hs
    exact Bool.noConfusion (deny.symm.trans allow)

-- The literal form checked by the CLI: a group reading `data`,
-- redirected to `out/log`, records the write and the flow.
private def groupRead : ShAst :=
  .simple (.lit "cat") [.lit "data"] [] [] none

#guard (analyzeSh [] ["work"] (.seq groupRead
    (.simple (.lit "true") [] [⟨.outRedir, .lit "out/log"⟩] [] none))).writes.mem
  ["work", "out", "log"]
#guard (analyzeSh [] ["work"] (.seq groupRead
    (.simple (.lit "true") [] [⟨.outRedir, .lit "out/log"⟩] [] none))).taintFlows ==
  [(["work", "data"], stdoutPath), (["work", "data"], ["work", "out", "log"])]

-- An input redirection on a compound records its read, exactly as
-- a simple command's `<` does.
#guard (analyzeSh [] ["work"] (.seq
    (.simple (.lit "echo") [.lit "x"] [] [] none)
    (.simple (.lit "true") [] [⟨.inRedir, .lit "in"⟩] [] none))).reads.mem
  ["work", "in"]

-- `/dev/null` discards: no write is recorded for the redirect.
#guard !(analyzeSh [] ["work"] (.seq groupRead
    (.simple (.lit "true") [] [⟨.outRedir, .lit "/dev/null"⟩] [] none))).writes.mem
  ["work", "dev", "null"]

end Verish.Sh
