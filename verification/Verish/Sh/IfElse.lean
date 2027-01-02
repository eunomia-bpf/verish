import Verish.Sh.Analyzer

/-!
# Shell `if` conditions

An `if` runs its condition first, and keeps the condition trace alongside the branch traces.
A condition effect therefore cannot hide behind benign branches.
-/
namespace Verish.Sh

variable {env : List (String × String)} {cwd : NormPath} {cond t e : ShAst}
variable {cc ct ce : NormPath} {tc tt te : List OsEvent}

/-- The whole `if` evaluates to the condition trace followed by the
branch traces, in the directory the branches agree on. -/
theorem evalSh_ifElse
    (ok : cdOk (.ifElse cond t e) = true)
    (hc : evalShCwd env cwd cond = some (cc, tc))
    (ht : evalShCwd env cc t = some (ct, tt))
    (he : evalShCwd env cc e = some (ce, te))
    (hcd : (ct == ce) = true) :
    evalSh env cwd (.ifElse cond t e) = some (tc ++ tt ++ te) := by
  simp [evalSh, evalShCwd, ok, hc, ht, he, hcd]

/-- An event of the condition is present in the summary of the `if`. -/
theorem analyzeSh_ifElse_cond_eventMem
    (ok : cdOk (.ifElse cond t e) = true)
    (hc : evalShCwd env cwd cond = some (cc, tc))
    (ht : evalShCwd env cc t = some (ct, tt))
    (he : evalShCwd env cc e = some (ce, te))
    (hcd : (ct == ce) = true)
    {ev : OsEvent} (hm : ev ∈ tc) :
    EventMem (analyzeSh env cwd (.ifElse cond t e)) ev :=
  analyzeSh_eventMem (evalSh_ifElse ok hc ht he hcd)
    (List.mem_append_left _ (List.mem_append_left _ hm))

/-- The same for an event of the then branch. -/
theorem analyzeSh_ifElse_then_eventMem
    (ok : cdOk (.ifElse cond t e) = true)
    (hc : evalShCwd env cwd cond = some (cc, tc))
    (ht : evalShCwd env cc t = some (ct, tt))
    (he : evalShCwd env cc e = some (ce, te))
    (hcd : (ct == ce) = true)
    {ev : OsEvent} (hm : ev ∈ tt) :
    EventMem (analyzeSh env cwd (.ifElse cond t e)) ev :=
  analyzeSh_eventMem (evalSh_ifElse ok hc ht he hcd)
    (List.mem_append_left _ (List.mem_append_right _ hm))

/-- The same for an event of the else branch. -/
theorem analyzeSh_ifElse_else_eventMem
    (ok : cdOk (.ifElse cond t e) = true)
    (hc : evalShCwd env cwd cond = some (cc, tc))
    (ht : evalShCwd env cc t = some (ct, tt))
    (he : evalShCwd env cc e = some (ce, te))
    (hcd : (ct == ce) = true)
    {ev : OsEvent} (hm : ev ∈ te) :
    EventMem (analyzeSh env cwd (.ifElse cond t e)) ev :=
  analyzeSh_eventMem (evalSh_ifElse ok hc ht he hcd)
    (List.mem_append_right (tc ++ tt) hm)

/-- A condition that flows a secret to stdout is rejected by a policy
that denies secret output, even when both branches are benign. -/
theorem ifElse_secret_condition_rejected (P : Policy) {a : NormPath}
    (ok : cdOk (.ifElse cond t e) = true)
    (hc : evalShCwd env cwd cond = some (cc, tc))
    (ht : evalShCwd env cc t = some (ct, tt))
    (he : evalShCwd env cc e = some (ce, te))
    (hcd : (ct == ce) = true)
    (hm : .flow a stdoutPath ∈ tc)
    (hs : P.secretReads.Mem a) (deny : P.allowSecretToStdout = false) :
    checkPolicy (analyzeSh env cwd (.ifElse cond t e)) P = false := by
  cases hcp : checkPolicy (analyzeSh env cwd (.ifElse cond t e)) P with
  | false => rfl
  | true =>
    have allow := analyzeSh_secret_stdout env cwd (.ifElse cond t e) P a stdoutPath
      hcp (analyzeSh_ifElse_cond_eventMem ok hc ht he hcd hm) hs
    exact Bool.noConfusion (deny.symm.trans allow)

/-- An omitted `else` lowers to the inert `true` command.  Its event
list is empty, so the `if` trace is the condition trace followed by
the then-branch trace, with no else contribution. -/
theorem evalSh_ifElse_true_else
    (ok : cdOk (.ifElse cond t (.simple (.lit "true") [] [] [] none)) = true)
    (hc : evalShCwd env cwd cond = some (cc, tc))
    (ht : evalShCwd env cc t = some (ct, tt))
    (hcd : (ct == cc) = true) :
    evalSh env cwd (.ifElse cond t (.simple (.lit "true") [] [] [] none))
      = some (tc ++ tt) := by
  have htrue : evalShCwd env cc (.simple (.lit "true") [] [] [] none)
      = some (cc, []) := by
    have hok : (procSubstOk (.lit "true") [] [] [] &&
        cmdSubstOk (.lit "true") [] []) = true := by decide
    unfold evalShCwd
    rw [if_pos hok]
    simp [simpleEvents, cmdEvents, cmdEventsList, cmdSpecOk,
      toolOptionsOk, embeddedEvents, evalWord]
  simp [evalSh, evalShCwd, ok, hc, ht, htrue, hcd]

/-- An `elif` chain lowers to an `ifElse` whose else branch is the
nested `ifElse`.  The outer condition and then-branch traces stay in
front, and the nested condition runs in the same directory as the
outer condition's result. -/
theorem evalSh_ifElse_elif
    (ok : cdOk (.ifElse cond t (.ifElse cond' t' e')) = true)
    (hc : evalShCwd env cwd cond = some (cc, tc))
    (ht : evalShCwd env cc t = some (ct, tt))
    (hn : evalShCwd env cc (.ifElse cond' t' e') = some (ce, tn))
    (hcd : (ct == ce) = true) :
    evalSh env cwd (.ifElse cond t (.ifElse cond' t' e'))
      = some (tc ++ tt ++ tn) := by
  simp [evalSh, evalShCwd, ok, hc, ht, hn, hcd]

-- An `if` without `else` lowers to `true` as the else branch: a secret
-- read in the condition is still recorded, and the trace has no
-- else-branch events.  An `elif` chain nests the second condition
-- under the first's else branch.
#guard reprStr (evalSh [] ["work"] (.ifElse
    (.simple (.lit "cat") [.lit "data"] [] [] none)
    (.simple (.lit "echo") [.lit "yes"] [] [] none)
    (.simple (.lit "true") [] [] [] none)))
  == reprStr (some [OsEvent.read ["work", "data"],
    OsEvent.flow ["work", "data"] stdoutPath])
#guard reprStr (evalSh [] ["work"] (.ifElse
    (.simple (.lit "cat") [.lit "data"] [] [] none)
    (.simple (.lit "echo") [.lit "yes"] [] [] none)
    (.ifElse (.simple (.lit "cat") [.lit "other"] [] [] none)
      (.simple (.lit "echo") [.lit "second"] [] [] none)
      (.simple (.lit "true") [] [] [] none))))
  == reprStr (some [OsEvent.read ["work", "data"],
    OsEvent.flow ["work", "data"] stdoutPath,
    OsEvent.read ["work", "other"],
    OsEvent.flow ["work", "other"] stdoutPath])
#guard cdOk (.ifElse (.simple (.lit "echo") [.lit "x"] [] [] none)
    (.simple (.lit "true") [] [] [] none)
    (.simple (.lit "true") [] [] [] none)) = true
#guard !cdOk (.ifElse (.simple (.lit "cd") [.lit "sub"] [] [] none)
    (.simple (.lit "true") [] [] [] none)
    (.simple (.lit "true") [] [] [] none))

-- The literal form checked by the CLI: `cat` a secret file in the
-- condition, benign branches. The condition read and stdout flow are in
-- the summary, so a policy that denies secret output rejects the program.
private def condCat : ShAst := .ifElse
  (.simple (.lit "cat") [.lit "private"] [] [] none)
  (.simple (.lit "echo") [.lit "yes"] [] [] none)
  (.simple (.lit "echo") [.lit "no"] [] [] none)

private def onlyData : Policy := { reads := .single ["work", "data"] }
private def classified : Policy := { onlyData with secretReads := .single ["work", "private"] }

#guard PathSet.mem ["work", "private"] (analyzeSh [] ["work"] condCat).reads
#guard (analyzeSh [] ["work"] condCat).taintFlows == [(["work", "private"], stdoutPath)]
#guard !checkPolicy (analyzeSh [] ["work"] condCat) onlyData
#guard !checkPolicy (analyzeSh [] ["work"] condCat) classified
#guard checkPolicy (analyzeSh [] ["work"] (.ifElse
    (.simple (.lit "cat") [.lit "data"] [] [] none)
    (.simple (.lit "echo") [.lit "yes"] [] [] none)
    (.simple (.lit "echo") [.lit "no"] [] [] none))) onlyData

-- In the else branch `cd` has failed, so a condition must not run it.
#guard !cdOk (.ifElse (.simple (.lit "cd") [.lit "sub"] [] [] none) condCat condCat)

end Verish.Sh
