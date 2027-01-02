import Verish.OS.Soundness

/-!
# Checking without the caller's environment

The shell checker starts with no variable values.  A word that needs one is
opaque there, so a summary it does return holds in every environment.
-/
namespace Verish.Sh

/-- Every binding visible in `e` is visible in `e'` with the same value. -/
def Extends (e e' : List (String × String)) : Prop :=
  ∀ x kv, e.find? (fun p => p.1 == x) = some kv → e'.find? (fun p => p.1 == x) = some kv

theorem extends_nil (env : List (String × String)) : Extends [] env := by
  intro x kv h; simp at h

theorem Extends.bind {e e' : List (String × String)} (h : Extends e e') (v s : String) :
    Extends ((v, s) :: e.filter (fun p => p.1 != v)) ((v, s) :: e'.filter (fun p => p.1 != v)) := by
  intro x kv hx
  by_cases hv : v = x
  · subst hv; simpa using hx
  · have key (l : List (String × String)) :
        (l.filter (fun p => p.1 != v)).find? (fun p => p.1 == x) =
          l.find? (fun p => p.1 == x) := by
      rw [List.find?_filter]
      congr 1; funext p
      by_cases hp : p.1 = x <;> simp [hp, Ne.symm hv]
    have miss : (v == x) = false := by simpa using hv
    simp only [List.find?_cons, miss, key] at hx ⊢
    exact h x kv hx

theorem evalWord_extends {e e' : List (String × String)} (h : Extends e e') :
    ∀ (n : Nat) (w : Word) (s : String), sizeOf w < n → evalWord e w = some s →
      evalWord e' w = some s := by
  intro n
  induction n with
  | zero => intro w s hw; omega
  | succ n ih =>
    intro w s hw he
    cases w with
    | lit => simpa [evalWord] using he
    | opaqueWord => simp [evalWord] at he
    | split w =>
      simp only [evalWord, Option.filter_eq_some_iff] at he ⊢
      exact ⟨ih w s (by simp only [Word.split.sizeOf_spec] at hw; omega) he.1, he.2⟩
    | var x =>
      simp only [evalWord] at he ⊢
      cases hf : e.find? (fun p => p.1 == x) with
      | none => simp [hf] at he
      | some kv => rw [h x kv hf]; simpa [hf] using he
    | assign name colon repl =>
      have hsz : sizeOf repl < n := by
        simp only [Word.assign.sizeOf_spec] at hw
        omega
      cases hf : e.find? (fun p => p.1 == name) with
      | none =>
        simp only [evalWord, hf] at he
        cases hfe' : e'.find? (fun p => p.1 == name) with
        | none =>
          simp only [evalWord, hfe'] at ⊢
          exact absurd he (by simp)
        | some _ =>
          exact absurd he (by simp)
      | some kv =>
        have hkv : e'.find? (fun p => p.1 == name) = some kv := h name kv hf
        have hkey : kv.1 = name := by
          have := List.find?_some hf
          simpa using this
        have hfind' : e'.find? (fun p => p.1 == name) = some (name, kv.2) := by
          rw [hkv]; subst hkey; rfl
        simp only [evalWord, hf, hfind'] at he ⊢
        by_cases hcond : (colon && kv.2 == "") = true
        · simp only [hcond] at he ⊢
          exact ih repl s hsz he
        · simp only [hcond] at he ⊢
          simpa using he
    | error name _colon _message =>
      cases hf : e.find? (fun p => p.1 == name) with
      | none =>
        simp only [evalWord, hf] at he
        cases hfe' : e'.find? (fun p => p.1 == name) with
        | none =>
          simp only [evalWord, hfe'] at ⊢
          exact absurd he (by simp)
        | some _ =>
          exact absurd he (by simp)
      | some kv =>
        have hkv : e'.find? (fun p => p.1 == name) = some kv := h name kv hf
        simp only [evalWord, hf, hkv] at he ⊢
        exact he
    | default name useDefault colon repl =>
      have hsz : sizeOf repl < n := by
        simp only [Word.default.sizeOf_spec] at hw
        omega
      cases hf : e.find? (fun p => p.1 == name) with
      | none =>
        simp only [evalWord, hf] at he
        cases hfe' : e'.find? (fun p => p.1 == name) with
        | none =>
          simp only [evalWord, hfe'] at ⊢
          exact absurd he (by simp)
        | some _ =>
          -- `e` left the name unset, so `evalWord` returned `none`
          -- regardless of `useDefault`; `he` is already impossible.
          exact absurd he (by simp)
      | some kv =>
        have hkv : e'.find? (fun p => p.1 == name) = some kv := h name kv hf
        have hkey : kv.1 = name := by
          have := List.find?_some hf
          simpa using this
        have hfind' : e'.find? (fun p => p.1 == name) = some (name, kv.2) := by
          rw [hkv]; subst hkey; rfl
        simp only [evalWord, hf, hfind'] at he ⊢
        by_cases hcond : (colon && kv.2 == "") = true
        · simp only [hcond] at he ⊢
          by_cases huse : useDefault = true
          · simp only [huse] at he ⊢
            exact ih repl s hsz he
          · simp only [huse] at he ⊢
            simpa using he
        · simp only [hcond] at he ⊢
          by_cases huse : useDefault = true
          · simp only [huse] at he ⊢
            simpa using he
          · simp only [huse] at he ⊢
            exact ih repl s hsz he
    | trim name isPrefix _longest pat =>
      cases hf : e.find? (fun kv => kv.1 == name) with
      | none => simp [evalWord, hf] at he
      | some kv =>
        have hkv : e'.find? (fun kv => kv.1 == name) = some kv := h name kv hf
        simp only [evalWord, hf, hkv] at he ⊢
        exact he
    | subst name all pat repl =>
      have hsz : sizeOf repl < n := by
        simp only [Word.subst.sizeOf_spec] at hw
        omega
      cases hf : e.find? (fun kv => kv.1 == name) with
      | none => simp [evalWord, hf] at he
      | some kv =>
        have hkv : e'.find? (fun kv => kv.1 == name) = some kv := h name kv hf
        cases hre : evalWord e repl with
        | none => simp [evalWord, hf, hre] at he
        | some r =>
          have hre' : evalWord e' repl = some r := ih repl r hsz hre
          simp only [evalWord, hf, hkv, hre, hre'] at he ⊢
          exact he
    | length name =>
      cases hf : e.find? (fun kv => kv.1 == name) with
      | none => simp [evalWord, hf] at he
      | some kv =>
        have hkv : e'.find? (fun kv => kv.1 == name) = some kv := h name kv hf
        simp only [evalWord, hf, hkv] at he ⊢
        exact he
    | sub name offset length =>
      cases hf : e.find? (fun kv => kv.1 == name) with
      | none => simp [evalWord, hf] at he
      | some kv =>
        have hkv : e'.find? (fun kv => kv.1 == name) = some kv := h name kv hf
        simp only [evalWord, hf, hkv] at he ⊢
        exact he
    | case name upper all =>
      cases hf : e.find? (fun kv => kv.1 == name) with
      | none => simp [evalWord, hf] at he
      | some kv =>
        have hkv : e'.find? (fun kv => kv.1 == name) = some kv := h name kv hf
        simp only [evalWord, hf, hkv] at he ⊢
        exact he
    | indirect name =>
      cases hf : e.find? (fun kv => kv.1 == name) with
      | none => simp [evalWord, hf] at he
      | some kv =>
        have hkv : e'.find? (fun kv => kv.1 == name) = some kv := h name kv hf
        have hkey : kv.1 = name := by
          have := List.find?_some hf
          simpa using this
        cases hgt : e.find? (fun pair => pair.1 == kv.2) with
        | none => simp [evalWord, hf, hgt] at he
        | some target =>
          have hkey2 : target.1 = kv.2 := by
            have := List.find?_some hgt
            simpa using this
          have hgt' : e'.find? (fun pair => pair.1 == kv.2) = some target :=
            h kv.2 target (hkey2 ▸ hgt)
          simp only [evalWord, hf, hkv, hgt, hgt'] at he ⊢
          exact he
    | concat ws =>
      have go : ∀ (ws' : List Word) (pre : String), (∀ w ∈ ws', w ∈ ws) →
          concatConcrete e ws' pre = some s → concatConcrete e' ws' pre = some s := by
        intro ws'
        induction ws' with
        | nil => intro pre _ hc; exact hc
        | cons w ws' ihw =>
          intro pre sub hc
          have small := List.sizeOf_lt_of_mem (sub w List.mem_cons_self)
          simp only [concatConcrete] at hc ⊢
          cases ha : evalWord e w with
          | none => simp [ha] at hc
          | some a =>
            rw [ih w a (by simp only [Word.concat.sizeOf_spec] at hw; omega) ha]
            exact ihw _ (fun w hw => sub w (List.mem_cons_of_mem _ hw)) (by simpa [ha] using hc)
      simp only [evalWord] at he ⊢
      rw [foldl_concatConcrete_eq] at he ⊢
      exact go ws "" (fun _ hw => hw) he

private theorem mapM_extends {α β : Type} {f g : α → Option β}
    (h : ∀ x y, f x = some y → g x = some y) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys → xs.mapM g = some ys := by
  intro xs
  induction xs with
  | nil => intro ys hx; exact hx
  | cons x xs ih =>
    intro ys hx
    rw [List.mapM_cons] at hx ⊢
    cases hf : f x with
    | none => simp [hf] at hx
    | some y =>
      cases ht : xs.mapM f with
      | none => simp [hf, ht] at hx
      | some t => rw [h x y hf, ih t ht]; simpa [hf, ht] using hx

/-- An evaluation that succeeds keeps its directory and events when the
environment gains variables. -/
theorem evalShCwd_extends (ast : ShAst) : ∀ {e e' : List (String × String)} {cwd : NormPath}
    {r : NormPath × List OsEvent}, Extends e e' →
    evalShCwd e cwd ast = some r → evalShCwd e' cwd ast = some r := by
  induction ast with
  | «opaque» => intro e e' cwd r _ he; simp [evalShCwd] at he
  | simple cmd args rs envs py =>
    intro e e' cwd r h he
    have word {w : Word} {s : String} (hw : evalWord e w = some s) : evalWord e' w = some s :=
      evalWord_extends h _ w s (Nat.lt_succ_self _) hw
    unfold evalShCwd at he ⊢
    by_cases hok : (procSubstOk cmd args rs envs && cmdSubstOk cmd args rs) = true
    · rw [if_pos hok] at he ⊢
      split at he
      · simp at he
      · rename_i bound hb
        rw [mapM_extends (fun kv y hk => by
          cases hv : evalWord e kv.2 with
          | none => simp [hv] at hk
          | some v => rw [word hv]; simpa [hv] using hk) envs bound hb]
        split at he
        · rename_i c as rs' hc ha hr
          simp only
          rw [word hc, mapM_extends (fun _ _ => word) args as ha,
            mapM_extends (fun r y hk => by
              cases hv : evalWord e r.target with
              | none => simp [hv] at hk
              | some v => rw [word hv]; simpa [hv] using hk) rs rs' hr]
          exact he
        · simp at he
    · rw [if_neg hok] at he; simp at he
  | neg inner ih =>
    intro e e' cwd r h he
    simp only [evalShCwd] at he ⊢
    exact ih h he
  | subshell inner ih =>
    intro e e' cwd r h he
    simp only [evalShCwd, Option.map_eq_some_iff] at he ⊢
    obtain ⟨a, ha, rfl⟩ := he
    exact ⟨a, ih h ha, rfl⟩
  | pipe l r ihl ihr | seq l r ihl ihr | and l r ihl ihr | or l r ihl ihr =>
    intro e e' cwd res h he
    simp only [evalShCwd] at he ⊢
    cases hl : evalShCwd e cwd l with
    | none => simp [hl] at he
    | some a =>
      cases hr : evalShCwd e a.1 r with
      | none => simp [hl, hr] at he
      | some b => rw [ihl h hl]; simp only; rw [ihr h hr]; simpa [hl, hr] using he
  | ifElse c t f ihc iht ihf =>
    intro e e' cwd res h he
    simp only [evalShCwd] at he ⊢
    cases hc : evalShCwd e cwd c with
    | none => simp [hc] at he
    | some k =>
      cases hl : evalShCwd e k.1 t with
      | none => simp [hc, hl] at he
      | some a =>
        cases hr : evalShCwd e k.1 f with
        | none => simp [hc, hl, hr] at he
        | some b =>
          rw [ihc h hc]; simp only; rw [iht h hl, ihf h hr]; simpa [hc, hl, hr] using he
  | whileDo c body ihc ihb =>
    intro e e' cwd res h he
    simp only [evalShCwd] at he ⊢
    cases hc : evalShCwd e cwd c with
    | none => simp [hc] at he
    | some k =>
      cases hb : evalShCwd e k.1 body with
      | none => simp [hc, hb] at he
      | some b =>
        rw [ihc h hc]; simp only; rw [ihb h hb]; simpa [hc, hb] using he
  | forIn v items body ih =>
    intro e e' cwd res h he
    simp only [evalShCwd] at he ⊢
    by_cases hgate : items.any isProcSubstWord = true
    · rw [if_pos hgate] at he; simp at he
    · rw [if_neg hgate] at he ⊢
      have go : ∀ (is : List Word) (cur : NormPath) (acc : List OsEvent),
          evalShCwd.go e v body is cur acc = some res →
          evalShCwd.go e' v body is cur acc = some res := by
        intro is
        induction is with
        | nil => intro cur acc hg; simpa [evalShCwd.go] using hg
        | cons w ws ihw =>
          intro cur acc hg
          simp only [evalShCwd.go] at hg ⊢
          cases hv : evalWord e w with
          | none => simp [hv] at hg
          | some val =>
            rw [evalWord_extends h _ w val (Nat.lt_succ_self _) hv]
            simp only [hv] at hg ⊢
            cases hb : evalShCwd ((v, val) :: e.filter (fun kv => kv.1 != v)) cur body with
            | none => simp [hb] at hg
            | some p => rw [ih (h.bind v val) hb]; exact ihw _ _ (by simpa [hb] using hg)
      exact go items cwd [] he

end Verish.Sh

namespace Verish.OS

variable {s : LiveEnvSnapshot} {w : World} {ast : Sh.ShAst}

/-- The checker evaluates without the caller's variables. A summary it accepts
is the summary of the modeled run in the caller's world, and every prefix of
that run is safe. No condition on the program's variables is needed. -/
theorem checked_shell_sound (P : Policy) {E : EffectSummary} (hcap : Captures s w)
    (henv : checkEnvPrecondition s = true)
    (he : Sh.evalShSummary [] w.cwd ast = some E) (hc : checkPolicy E P = true) :
    (∃ full, evalOS w (.sh ast) = some full ∧ Sh.summaryOf full = E) ∧
    ∀ τ, RunPrefix w (.sh ast) τ → TraceSafe τ P := by
  obtain ⟨full, hfull, rfl⟩ := Option.map_eq_some_iff.mp he
  have hcd : Sh.cdOk ast = true := by
    cases h : Sh.cdOk ast with
    | true => rfl
    | false => simp [Sh.evalSh_cd_refused h] at hfull
  rw [Sh.evalSh_of_cdOk hcd] at hfull
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hfull
  have hw : Sh.evalSh w.envp w.cwd ast = some r.2 := by
    rw [Sh.evalSh_of_cdOk hcd, Sh.evalShCwd_extends ast (Sh.extends_nil _) hr]; rfl
  refine ⟨⟨r.2, ?_, rfl⟩, fun τ hrun => ?_⟩
  · simp [evalOS, bodyEvents, hw, hookEvents_nil w _ _ (payloads_nil s w hcap henv)]
  · apply native_execution_sound s w P ast τ hcap henv hrun
    rwa [Sh.analyzeSh, hw]

-- `SRC=data cat "$SRC"` reads the caller's `SRC`, and a target with an unknown
-- part has no path. A loop binds its variable before the body is expanded.
private def assigned : Sh.ShAst :=
  .simple (.lit "cat") [.var "SRC"] [] [("SRC", .lit "data")] none
private def target : Sh.ShAst :=
  .simple (.lit "echo") [.lit "hi"] [⟨.outRedir, .concat [.lit "out", .var "N"]⟩] [] none
private def loop : Sh.ShAst :=
  .forIn "f" [.lit "data"] (.simple (.lit "cat") [.var "f"] [] [] none)

private def paths (env : List (String × String)) (ast : Sh.ShAst) :
    Option (List NormPath × List NormPath) :=
  (Sh.evalSh env ["w"] ast).map fun es =>
    (es.filterMap (fun | .read p => some p | _ => none),
      es.filterMap (fun | .write p => some p | _ => none))

#guard (paths [] assigned).isNone
#guard paths [("SRC", "other")] assigned == some ([["w", "other"]], [])
#guard (paths [] target).isNone
#guard paths [("N", "2")] target == some ([], [["w", "out2"]])
#guard paths [] loop == some ([["w", "data"]], [])

-- Without quotes, `$f` is one word only if its value has no blank or pattern.
private def unquoted (item : String) : Sh.ShAst :=
  .forIn "f" [.lit item] (.simple (.lit "cat") [.split (.var "f")] [] [] none)

#guard paths [] (unquoted "data") == some ([["w", "data"]], [])
#guard ["", "a b", "a\tb", "a\nb", "*", "a?", "[a]", "\\*"].all fun item =>
  (paths [] (unquoted item)).isNone

end Verish.OS
