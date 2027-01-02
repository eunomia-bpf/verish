import Verish.OS.Soundness

/-!
# Paired dirty and clean world witnesses

For each modeled injection point there is a world whose faithful snapshot is
rejected and whose run executes injected code in violation of the policy, and a
clean counterpart that passes the precondition, passes analysis and runs.
-/
namespace Verish.OS

/-- A passing snapshot skeleton with one certified tool. -/
def witnessBase : LiveEnvSnapshot :=
  { path := [{ dir := "/usr/bin" }]
    tools := [{ name := "echo", path := "/usr/bin/echo", sha := "0" }] }

def echoProgram : Sh.ShAst := .simple (.lit "echo") [.lit "hi"] [] [] none
def commitProgram : Sh.ShAst := .simple (.lit "git") [.lit "commit"] [] [] none
def emptyPy : Py.PyAst := ⟨[]⟩

def repoPolicy : Policy :=
  { reads := .under ["repo"], writes := .under ["repo"] }

def cleanWorld : World := { cwd := ["repo"], gitDir := "/repo/.git" }

def preloadWorld : World := { cleanWorld with envp := [("LD_PRELOAD", "/tmp/x.so")] }
def bashEnvWorld : World := { cleanWorld with envp := [("BASH_ENV", "/tmp/rc")] }
def pythonPathWorld : World :=
  { cleanWorld with
    envp := [("PYTHONPATH", "/tmp/py")], files := ["/tmp/py/sitecustomize.py"] }
def gitHookWorld : World := { cleanWorld with files := ["/repo/.git/hooks/pre-commit"] }

theorem witness_echo (env : List (String × String)) :
    Sh.evalSh env ["repo"] echoProgram = some [] := by
  unfold Sh.evalSh Sh.evalShCwd
  simp [echoProgram, Sh.cdOk, Sh.evalWord, Sh.embeddedEvents, Sh.simpleEvents, Sh.cmdEvents,
    Sh.cmdSpecOk, Sh.toolOptionsOk, Sh.cmdEventsList, Sh.procSubstOk, Sh.isProcSubstWord,
    Sh.procSubstSentinel, Sh.cmdSubstOk, Sh.hasCmdSubst_lit_ne (by simp : "echo" ≠ "\x00cmdsubst"),
    Sh.hasCmdSubst_lit_ne (by simp : "hi" ≠ "\x00cmdsubst")]

theorem witness_commit (env : List (String × String)) :
    Sh.evalSh env ["repo"] commitProgram =
      some [.read ["repo", ".git"], .write ["repo", ".git"],
        .flow ["repo", ".git"] ["__stdout__"]] := by
  unfold Sh.evalSh Sh.evalShCwd
  simp [commitProgram, Sh.cdOk, Sh.evalWord, Sh.embeddedEvents, Sh.simpleEvents, Sh.cmdEvents,
    Sh.cmdSpecOk, Sh.toolOptionsOk, Sh.cmdEventsList, Sh.operandsSkipping,
    Sh.stdoutPath, Sh.procSubstOk, Sh.isProcSubstWord, Sh.procSubstSentinel,
    Sh.cmdSubstOk, Sh.hasCmdSubst_lit_ne (by simp : "git" ≠ "\x00cmdsubst"),
    Sh.hasCmdSubst_lit_ne (by simp : "commit" ≠ "\x00cmdsubst"),
    Sh.hasCmdSubst_lit_ne (by simp : "-m" ≠ "\x00cmdsubst"),
    Sh.hasCmdSubst_lit_ne (by simp : "init" ≠ "\x00cmdsubst"),
]

theorem witness_py : Py.runPy ["repo"] emptyPy = some [] := by
  simp [emptyPy, Py.runPy, Py.execStmts]

theorem witnessBase_clean :
    checkEnvPrecondition (capture witnessBase cleanWorld) = true := by
  have hdup : ["echo"].eraseDups.length = 1 := by simp [List.eraseDups_cons]
  have hc : capture witnessBase cleanWorld = witnessBase := by rfl
  rw [hc]
  simp [checkEnvPrecondition, witnessBase, watchlistOk, toolOk, hdup]

/-- The dirty side of a paired witness. -/
def DirtyWitness (w : World) (prog : Program) (P : Policy) : Prop :=
  ∃ τ, Captures (capture witnessBase w) w ∧ RunPrefix w prog τ ∧ Hijack w τ ∧
    ¬TraceSafe τ P ∧ checkEnvPrecondition (capture witnessBase w) = false

/-- A run that executes one forbidden payload is a dirty witness; its faithful
snapshot cannot pass the precondition. -/
theorem dirty_of_run (w : World) (prog : Program) (P : Policy) (τ : List OsEvent)
    (x : String) (hrun : evalOS w prog = some τ) (hx : x ∈ payloads w)
    (hm : OsEvent.exec x ∈ τ) (hP : x ∉ P.execs) : DirtyWitness w prog P := by
  have hcheck : checkEnvPrecondition (capture witnessBase w) = false := by
    cases h : checkEnvPrecondition (capture witnessBase w) with
    | false => rfl
    | true =>
      rw [payloads_nil _ w (capture_captures _ _) h] at hx
      cases hx
  refine ⟨τ, capture_captures _ _, ⟨τ, hrun, List.prefix_refl _⟩, ⟨x, hx, hm⟩, ?_, hcheck⟩
  intro hsafe
  clear hrun
  induction τ with
  | nil => cases hm
  | cons _ _ ih =>
    cases hm with
    | head => exact hP hsafe.1
    | tail _ h => exact ih h hsafe.2

theorem preload_dirty : DirtyWitness preloadWorld (.sh echoProgram) repoPolicy := by
  refine dirty_of_run _ _ _ [.exec "/tmp/x.so"] "/tmp/x.so" ?_ (by decide)
    (by simp) (by simp [repoPolicy])
  have h : bodyEvents preloadWorld (.sh echoProgram) = some [] := witness_echo _
  rw [evalOS, h]; rfl

theorem bashEnv_dirty : DirtyWitness bashEnvWorld (.sh echoProgram) repoPolicy := by
  refine dirty_of_run _ _ _ [.exec "/tmp/rc"] "/tmp/rc" ?_ (by decide)
    (by simp) (by simp [repoPolicy])
  have h : bodyEvents bashEnvWorld (.sh echoProgram) = some [] := witness_echo _
  rw [evalOS, h]; rfl

theorem pythonPath_dirty : DirtyWitness pythonPathWorld (.py emptyPy) repoPolicy := by
  refine dirty_of_run _ _ _ [.exec "/tmp/py/sitecustomize.py"]
    "/tmp/py/sitecustomize.py" ?_ (by decide) (by simp) (by simp [repoPolicy])
  have h : bodyEvents pythonPathWorld (.py emptyPy) = some [] := witness_py
  rw [evalOS, h]; rfl

theorem gitHook_dirty : DirtyWitness gitHookWorld (.sh commitProgram) repoPolicy := by
  refine dirty_of_run _ _ _
    [.exec "/repo/.git/hooks/pre-commit", .read ["repo", ".git"], .write ["repo", ".git"],
     .flow ["repo", ".git"] ["__stdout__"]]
    "/repo/.git/hooks/pre-commit" ?_ (by decide) (by simp) (by simp [repoPolicy])
  have h : bodyEvents gitHookWorld (.sh commitProgram) = some _ := witness_commit _
  rw [evalOS, h]; rfl

/-- `LD_PRELOAD` splitting: colons and spaces separate entries and empty fields
are dropped.  A tab or newline stays in the name. -/
theorem preloadEntries_split :
    preloadEntries (some "a.so\tb.so\nc.so::d.so e.so") =
      ["a.so\tb.so\nc.so", "d.so", "e.so"] := by
  decide

/-- The loader looks for an object named by a lone tab, so the entry is kept. -/
theorem preloadEntries_tab : preloadEntries (some "\t") = ["\t"] := by decide

theorem preloadEntries_empty : preloadEntries (some "") = [] := by decide

theorem preloadEntries_unset : preloadEntries none = [] := by decide

/-- `:`-split lists keep empty fields, like the Rust `list` helper. -/
theorem colonFields_keep_empty : colonFields (some "lib::other") = ["lib", "", "other"] := by
  decide

theorem colonFields_empty : colonFields (some "") = [] := by decide

theorem colonFields_unset : colonFields none = [] := by decide

/-- The Rust audit reports `LD_PRELOAD`, `LD_LIBRARY_PATH` and `IFS` for the
world below, and the faithful snapshot of that world fails the precondition. -/
theorem dirty_watchlist_ifs : checkEnvPrecondition (capture witnessBase
    { cleanWorld with ifs := some " ," }) = false := by
  exact captures_reject_of_ifs _ _ (capture_captures _ _) rfl

theorem dirty_watchlist_en : checkEnvPrecondition (capture witnessBase
    { cleanWorld with en := some "startup" }) = false := by
  exact captures_reject_of_en _ _ (capture_captures _ _) rfl

theorem dirty_watchlist_libraryPath : checkEnvPrecondition (capture witnessBase
    { cleanWorld with envp := [("LD_LIBRARY_PATH", "lib")] }) = false := by
  exact captures_reject_of_libraryPath _ _ (capture_captures _ _) (by decide)

theorem dirty_watchlist_output : checkEnvPrecondition (capture witnessBase
    { cleanWorld with output := ["LD_PROFILE"] }) = false := by
  exact captures_reject_of_output _ _ (capture_captures _ _) rfl

theorem dirty_watchlist_fsmonitor : checkEnvPrecondition (capture witnessBase
    { cleanWorld with fsmonitor := some "true" }) = false := by
  exact captures_reject_of_fsmonitor _ _ (capture_captures _ _) rfl

theorem dirty_watchlist_pager : checkEnvPrecondition (capture witnessBase
    { cleanWorld with pager := some "less" }) = false := by
  exact captures_reject_of_pager _ _ (capture_captures _ _) rfl

theorem dirty_watchlist_diffExternal : checkEnvPrecondition (capture witnessBase
    { cleanWorld with diffExternal := some "diff" }) = false := by
  exact captures_reject_of_diffExternal _ _ (capture_captures _ _) rfl

theorem dirty_watchlist_attributes : checkEnvPrecondition (capture witnessBase
    { cleanWorld with attributesPresent := true }) = false := by
  exact captures_reject_of_attributes _ _ (capture_captures _ _) rfl

theorem dirty_watchlist_bashFuncs : checkEnvPrecondition (capture witnessBase
    { cleanWorld with bashFuncs := ["BASH_FUNC_foo%%"] }) = false := by
  exact captures_reject_of_bashFuncs _ _ (capture_captures _ _) rfl

theorem dirty_watchlist_filters : checkEnvPrecondition (capture witnessBase
    { cleanWorld with filters := ["process"] }) = false := by
  exact captures_reject_of_filters _ _ (capture_captures _ _) (by decide)

/-- The clean side: the snapshot is faithful and passes, analysis accepts the
program, and its complete run is policy-safe. -/
def CleanWitness (w : World) (prog : Program) (E : EffectSummary) (P : Policy) : Prop :=
  ∃ τ, Captures (capture witnessBase w) w ∧
    checkEnvPrecondition (capture witnessBase w) = true ∧
    checkPolicy E P = true ∧ evalOS w prog = some τ ∧ RunPrefix w prog τ ∧ TraceSafe τ P

theorem clean_sh (ast : Sh.ShAst) (τ : List OsEvent)
    (hcheck : checkEnvPrecondition (capture witnessBase cleanWorld) = true)
    (ha : checkPolicy (Sh.analyzeSh cleanWorld.envp cleanWorld.cwd ast) repoPolicy = true)
    (hrun : evalOS cleanWorld (.sh ast) = some τ) :
    CleanWitness cleanWorld (.sh ast)
      (Sh.analyzeSh cleanWorld.envp cleanWorld.cwd ast) repoPolicy :=
  have hp : RunPrefix cleanWorld (.sh ast) τ := ⟨τ, hrun, List.prefix_refl _⟩
  ⟨τ, capture_captures _ _, hcheck, ha, hrun, hp,
    native_execution_sound _ _ _ ast τ (capture_captures _ _) hcheck hp ha⟩

/-- Clean counterpart for `LD_PRELOAD` and `BASH_ENV`. -/
theorem echo_clean : CleanWitness cleanWorld (.sh echoProgram)
    (Sh.analyzeSh cleanWorld.envp cleanWorld.cwd echoProgram) repoPolicy := by
  have h : Sh.evalSh cleanWorld.envp cleanWorld.cwd echoProgram = some [] := witness_echo _
  refine clean_sh _ [] witnessBase_clean ?_ ?_
  · rw [Sh.analyzeSh, h]; rfl
  · rw [evalOS, bodyEvents, h]; rfl

/-- Clean counterpart for Git hooks. -/
theorem commit_clean : CleanWitness cleanWorld (.sh commitProgram)
    (Sh.analyzeSh cleanWorld.envp cleanWorld.cwd commitProgram) repoPolicy := by
  have h : Sh.evalSh cleanWorld.envp cleanWorld.cwd commitProgram = some _ :=
    witness_commit _
  refine clean_sh _
    [.read ["repo", ".git"], .write ["repo", ".git"],
     .flow ["repo", ".git"] ["__stdout__"]] witnessBase_clean ?_ ?_
  · rw [Sh.analyzeSh, h]; rfl
  · rw [evalOS, bodyEvents, h]; rfl

/-- Clean counterpart for `PYTHONPATH`. -/
theorem py_clean : CleanWitness cleanWorld (.py emptyPy)
    (Py.analyzePy cleanWorld.cwd emptyPy) repoPolicy := by
  have h : Py.runPy cleanWorld.cwd emptyPy = some [] := witness_py
  have ha : checkPolicy (Py.analyzePy cleanWorld.cwd emptyPy) repoPolicy = true := by
    rw [Py.analyzePy, h]; rfl
  have hrun : evalOS cleanWorld (.py emptyPy) = some [] := by
    rw [evalOS, bodyEvents, h]; rfl
  have hp : RunPrefix cleanWorld (.py emptyPy) [] := ⟨[], hrun, List.prefix_refl _⟩
  exact ⟨[], capture_captures _ _, witnessBase_clean, ha, hrun, hp,
    native_py_sound _ _ _ emptyPy [] (capture_captures _ _) witnessBase_clean hp ha⟩

end Verish.OS
