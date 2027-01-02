import Verish.Sh.Analyzer

/-!
# Embedded Python output redirections

The shell retains the Python trace and adds a file flow for each source
printed to stdout. A read whose value was discarded need not flow to the file.
-/
namespace Verish.Sh

variable {cwd a : NormPath} {k : RedirKind} {path : String} {τ : List OsEvent}

/-- A resolved output target receives each printed source. The null device
test in the evaluator uses the original string before path normalization. -/
theorem retargetFlows_mem {rs : List (RedirKind × String)}
    (hf : .flow a Py.stdoutPath ∈ τ) (hm : (k, path) ∈ rs)
    (hk : k = .outRedir ∨ k = .append) (hn : path ≠ "/dev/null") :
    .flow a (joinPath cwd path) ∈ retargetFlows rs cwd τ := by
  simp only [retargetFlows, List.mem_flatMap, List.mem_filterMap, List.mem_map]
  refine ⟨_, ⟨_, hf, rfl⟩, joinPath cwd path, List.mem_filterMap.mpr ⟨_, hm, ?_⟩, rfl⟩
  rcases hk with rfl | rfl <;> simp [hn]

/-- The decoded shape of a redirected `python3 -c` report. The relationship
between the source string and the embedded AST is a frontend obligation. -/
def redirectedPython (src : String) (py : Py.PyAst) (k : RedirKind) (target : Word) : ShAst :=
  .simple (.lit "python3") [.lit "-c", .lit src] [⟨k, target⟩] [] (some py)

variable {env : List (String × String)} {py : Py.PyAst} {target : Word}

/-- No separate assumption on shell evaluation or its events is required. -/
theorem evalSh_redirectedPython (src : String)
    (hp : Py.runPy cwd py = some τ) (ht : evalWord env target = some path)
    (hk : k = .outRedir ∨ k = .append) (hn : path ≠ "/dev/null")
    (hword : isProcSubstWord target = false) (hsrc : src ≠ procSubstSentinel)
    (hsrc' : src ≠ "\x00cmdsubst")
    (hcs : hasCmdSubst target = false) :
    evalSh env cwd (redirectedPython src py k target) =
      some (.write (joinPath cwd path) :: (τ ++ retargetFlows [(k, path)] cwd τ)) := by
  have hc : cmdEvents cwd "python3" ["-c", src] = some [] := by rfl
  have he : simpleEvents cwd "python3" ["-c", src] [(k, path)] =
      some [.write (joinPath cwd path)] := by
    rcases hk with rfl | rfl <;> simp [simpleEvents, hc, hn]
  have hok : (procSubstOk (.lit "python3") [.lit "-c", .lit src] [⟨k, target⟩] [] &&
      cmdSubstOk (.lit "python3") [.lit "-c", .lit src] [⟨k, target⟩]) = true := by
    simp only [procSubstOk, cmdSubstOk, isProcSubstWord_lit, hword,
      hasCmdSubst_lit_ne (s := "python3") (by simp),
      hasCmdSubst_lit_ne (s := "-c") (by simp),
      hasCmdSubst_lit_ne (s := src) hsrc', hcs,
      List.any_cons, List.any_nil, Bool.not_false,
      Bool.and_true, Bool.not_false, Bool.and_true,
      Bool.or_false, Bool.and_self,
      show (!"python3" == procSubstSentinel) = true from by decide]
  simp [redirectedPython, evalSh, cdOk, evalShCwd, evalWord, embeddedEvents, hp, ht, he, hok]

/-- Both the original stdout dependency and its file destination occur
in the actual summary returned by the decoded shell checker. -/
theorem redirectedPython_summary (src : String)
    (hp : Py.runPy cwd py = some τ) (hf : .flow a Py.stdoutPath ∈ τ)
    (ht : evalWord env target = some path)
    (hk : k = .outRedir ∨ k = .append) (hn : path ≠ "/dev/null")
    (hword : isProcSubstWord target = false) (hsrc : src ≠ procSubstSentinel)
    (hsrc' : src ≠ "\x00cmdsubst")
    (hcs : hasCmdSubst target = false) :
    ∃ E, evalShSummary env cwd (redirectedPython src py k target) = some E ∧
      EventMem E (.write (joinPath cwd path)) ∧ EventMem E (.flow a Py.stdoutPath) ∧
      EventMem E (.flow a (joinPath cwd path)) := by
  have he := evalSh_redirectedPython src hp ht hk hn hword hsrc hsrc' hcs
  refine ⟨_, evalShSummary_of_eval he, analyzeSh_eventMem he List.mem_cons_self,
    analyzeSh_eventMem he (List.mem_cons_of_mem _ (List.mem_append_left _ hf)), ?_⟩
  apply analyzeSh_eventMem he
  exact List.mem_cons_of_mem _ (List.mem_append_right _
    (retargetFlows_mem hf List.mem_cons_self hk hn))

/-- The same policy flag covers flows to stdout and to files. -/
theorem redirectedPython_rejected (src : String) (P : Policy)
    (hp : Py.runPy cwd py = some τ) (hf : .flow a Py.stdoutPath ∈ τ)
    (ht : evalWord env target = some path)
    (hk : k = .outRedir ∨ k = .append) (hn : path ≠ "/dev/null")
    (hs : P.secretReads.Mem a) (deny : P.allowSecretToStdout = false)
    (hword : isProcSubstWord target = false) (hsrc : src ≠ procSubstSentinel)
    (hsrc' : src ≠ "\x00cmdsubst")
    (hcs : hasCmdSubst target = false) :
    ∃ E, evalShSummary env cwd (redirectedPython src py k target) = some E ∧
      EventMem E (.flow a (joinPath cwd path)) ∧ checkPolicy E P = false := by
  obtain ⟨E, he, _, _, flow⟩ := redirectedPython_summary src hp hf ht hk hn hword hsrc hsrc' hcs
  refine ⟨E, he, flow, Bool.eq_false_iff.mpr ?_⟩
  intro hc
  exact Bool.noConfusion (deny.symm.trans (checkPolicy_secret_flow _ P _ _ hc flow hs))

/-- A literal read printed directly needs no Python trace or flow premise. -/
theorem redirectedPython_open_rejected (src : String) (P : Policy) {file mode : String}
    (hm : mode = "r" ∨ mode = "rb") (ht : evalWord env target = some path)
    (hk : k = .outRedir ∨ k = .append) (hn : path ≠ "/dev/null")
    (hs : P.secretReads.Mem (joinPath cwd file)) (deny : P.allowSecretToStdout = false)
    (hword : isProcSubstWord target = false) (hsrc : src ≠ procSubstSentinel)
    (hsrc' : src ≠ "\x00cmdsubst")
    (hcs : hasCmdSubst target = false) :
    ∃ E, evalShSummary env cwd (redirectedPython src
        ⟨[.expr (.stdout (.open (.litStr file) mode))]⟩ k target) = some E ∧
      EventMem E (.flow (joinPath cwd file) (joinPath cwd path)) ∧ checkPolicy E P = false := by
  have hp : Py.runPy cwd ⟨[.expr (.stdout (.open (.litStr file) mode))]⟩ =
      some [.read (joinPath cwd file), .flow (joinPath cwd file) Py.stdoutPath] := by
    rcases hm with rfl | rfl <;> simp [Py.runPy, Py.execStmts, Py.evalExpr]
  exact redirectedPython_rejected src P hp
    (List.mem_cons_of_mem _ List.mem_cons_self) ht hk hn hs deny hword hsrc hsrc' hcs

private def input : Py.PyExpr := .open (.litStr "data") "r"
private def printed (k : RedirKind) (path : String) :=
  analyzeSh [] ["work"] (redirectedPython "print(open(\"data\").read())"
    ⟨[.expr (.stdout input)]⟩ k (.lit path))
private def allowed : Policy :=
  { reads := .single ["work", "data"], writes := .single ["work", "out"] }
private def classified : Policy := { allowed with secretReads := allowed.reads }

#guard (printed .outRedir "out").taintFlows ==
  [(["work", "data"], Py.stdoutPath), (["work", "data"], ["work", "out"])]
#guard (printed .append "./out").taintFlows == (printed .outRedir "out").taintFlows
#guard checkPolicy (printed .outRedir "out") allowed
#guard !checkPolicy (printed .append "./out") classified
#guard (printed .outRedir "/dev/null").taintFlows == [(["work", "data"], Py.stdoutPath)]

-- Both file events occur, but the printed value is independent of the read.
private def unused :=
  analyzeSh [] ["work"] (redirectedPython "x = open(\"data\").read(); print(\"ready\")"
    ⟨[.assign "x" input, .expr (.stdout (.litStr "ready"))]⟩ .outRedir (.lit "out"))

#guard unused.reads.mem ["work", "data"]
#guard unused.writes.mem ["work", "out"]
#guard unused.taintFlows.isEmpty
#guard checkPolicy unused classified

end Verish.Sh
