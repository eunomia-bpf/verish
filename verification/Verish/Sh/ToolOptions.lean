import Verish.Sh.Analyzer

/-!
# Unrecognised tool options

The effects in `cmdEventsList` are derived from operands.  An option can also
name a file, so a command whose options are not all recognised has no run.
-/
namespace Verish.Sh

/-- A command with an unrecognised option has no events to report. -/
theorem cmdEvents_options (cwd : NormPath) {cmd : String} {args : List String}
    (h : toolOptionsOk cmd args = false) : cmdEvents cwd cmd args = none := by
  simp [cmdEvents, h]

/-- The decoded shell command is then opaque, whatever its redirections,
assignments and embedded program. -/
theorem evalSh_options (env : List (String × String)) (cwd : NormPath)
    {cmd : String} {args : List String} (rs : List Redir) (envs : List (String × Word))
    (emb : Option Py.PyAst) (hcd : cmd ≠ "cd" ∧ cmd ≠ "pushd")
    (h : toolOptionsOk cmd args = false) :
    evalSh env cwd (.simple (.lit cmd) (args.map .lit) rs envs emb) = none := by
  have hargs (e : List (String × String)) :
      (args.map Word.lit).mapM (evalWord e) = some args := by
    clear h
    induction args with
    | nil => rfl
    | cons a as ih => simp [evalWord, ih]
  have hs (r : List (RedirKind × String)) : simpleEvents cwd cmd args r = none := by
    simp [simpleEvents, cmdEvents_options cwd h]
  rw [evalSh_of_cdOk (by simp [cdOk, hcd.1, hcd.2]), Option.map_eq_none_iff]
  unfold evalShCwd
  by_cases hok : procSubstOk (.lit cmd) (args.map .lit) rs envs = true
  · rw [if_pos hok]
    split
    · rfl
    · rw [hargs]
      simp only [evalWord, beq_iff_eq]
      split
      · obtain rfl := Option.some.inj ‹some cmd = some _›
        obtain rfl := Option.some.inj ‹some args = some _›
        rw [if_neg (by simp [hcd.1, hcd.2]), hs]
        split <;> rfl
      · rfl
  · rw [if_neg hok]
/-- No policy accepts it. -/
theorem analyzeSh_options_rejected (env : List (String × String)) (cwd : NormPath)
    {cmd : String} {args : List String} (rs : List Redir) (envs : List (String × Word))
    (emb : Option Py.PyAst) (P : Policy) (hcd : cmd ≠ "cd" ∧ cmd ≠ "pushd")
    (h : toolOptionsOk cmd args = false) :
    checkPolicy (analyzeSh env cwd (.simple (.lit cmd) (args.map .lit) rs envs emb)) P = false :=
  analyzeSh_stuck_rejected _ _ _ _ (evalSh_options env cwd rs envs emb hcd h)

-- Options that name a file, and operands the events would misread.  For
-- `find`, the values of predicates are consumed, so `-name -exec` is a
-- pattern, while a bare `-exec` runs a command the model does not describe.
#guard [("find", [".", "-exec", "rm", "{}", ";"]), ("find", [".", "-execdir", "rm", "{}", ";"]),
    ("find", [".", "-ok", "rm", "{}", "+"]), ("find", [".", "-fprintf", "out", "%p"]),
    ("find", [".", "-fls", "out"]), ("find", [".", "-fprint0", "out"]),
    ("find", [".", "-name"]),
    ("sort", ["-oout", "data"]), ("sort", ["-ro", "out", "data"]),
    ("sort", ["--output=out", "data"]), ("sort", ["-o", "-5", "data"]),
    ("sort", ["-t", "-o", "-o", "out", "data"]), ("sort", ["--files0-from=list"]),
    ("sort", ["-T", "dir", "data"]),     ("curl", ["-o", "out", "http://h/f"]), ("curl", ["-O", "http://h/f"]),
    ("curl", ["-d", "@data", "http://h"]), ("curl", ["-K", "rc", "http://h"]),
    ("curl", ["--output=out", "http://h/f"]), ("curl", ["-c", "cookies", "http://h"]),
    ("curl", ["http://h", "-o", "out"]), ("wget", ["-O", "out", "http://h/f"]),
    ("wget", ["http://h", "-q"]), ("wget", ["http://h/f"]),
    ("curl", ["localhost:8080/x"]), ("curl", ["-L", "http://h/f"]), ("curl", ["-sSL", "http://h/f"]),
    ("sort", ["data", "-o"]),
    ("du", ["--output=out", "a"]), ("du", ["--files-from", "list"]), ("du", ["-d"]),
    ("du", ["-d", "-x", "a"]), ("diff", ["--output=out", "a", "b"]), ("diff", ["-o", "out", "a", "b"]),
    ("diff", ["-r", "a", "b", "c"]), ("cmp", ["a"]), ("cmp", ["-i", "1", "a", "b"]),
    ("comm", []), ("comm", ["a", "b", "c"]),     ("sha256sum", ["-c", "out/sha256"]), ("sha256sum", ["--check", "out/sha256"]), ("md5sum", ["-c", "list"]), ("rg", ["--pre=sh", "a", "data"]),
    ("basename", []), ("basename", ["a", "b", "c"]), ("basename", ["-s"]), ("basename", ["-x", "a"]),
    ("basename", ["--suffix=x", "a"]), ("dirname", []), ("dirname", ["-x", "a"]),
    ("realpath", []), ("realpath", ["--relative-to=other", "a"]), ("realpath", ["-x", "a"]),
    ("readlink", []), ("readlink", ["-x", "a"]), ("readlink", ["--canonicalize", "a"]),
    ("stat", []), ("stat", ["--printf=%s", "a"]), ("stat", ["-c"]), ("stat", ["-x", "a"]),
    ("file", []), ("file", ["-f", "list"]), ("file", ["-m", "magic"]), ("file", ["--mime-type", "a"]),
    ("rg", ["--files-from", "list"]), ("rg", ["--pre-glob", "*.rs", "a", "data"]),
    ("cp", ["-t", "dest", "a", "b"]), ("cp", ["-t"]), ("cp", ["a"]),
    ("cp", ["a", "b", "c"]), ("cp", ["-t", "-x", "a"]),
    ("cp", ["--", "-a", "b"]), ("cp", ["--target-directory=dest", "a"]),
    ("mv", ["-t", "dest"]), ("rm", []), ("rm", ["-f"]),
    ("rm", ["--", "-file"]), ("mkdir", ["-m"]), ("mkdir", ["-m", "755"]),
    ("mkdir", ["--", "-d"]), ("mkdir", ["-z", "d"]), ("mkdir", ["-p", "new/../d"]),
    ("cp", ["-tdest", "a", "b"]), ("mv", ["-tdest", "a", "b"]), ("cp", ["-vt", "dest", "a"]),
    ("cp", ["-l", "a", "b"]), ("cp", ["-rs", "a", "b"]), ("cp", ["-S.bak", "a", "b"]),
    ("cp", ["-S", ".bak", "a"]), ("mv", ["-b", "a", "b"]),
    ("sed", ["--in-place", "s/a/b/", "data"]), ("sed", ["-i.bak", "s/a/b/", "data"]),
    ("sed", ["-iSUFFIX", "s/a/b/", "data"]), ("sed", ["-in", "1,2p", "data"]), ("sed", ["-i", "s/a/b/"]),
    ("sed", ["-i", "p", "-"]), ("sed", ["-i", "-n", "-e", "1,2p"]),
    ("sed", ["-f", "script", "data"]), ("sed", ["-fscript", "data"]),
    ("sed", ["-e"]), ("sed", ["-es/a/b/", "data"]), ("sed", ["-n", "-ep", "data"]),
    ("sed", ["--", "-n"]), ("sed", ["-ne", "34p", "data"]),
    ("sed", ["-x", "s/a/b/", "data"]),
    ("sed", ["-i", "-f", "script", "data"]),
    ("awk", ["-F,,", "{print $1}", "data"]), ("awk", ["-F", " ", "{print $1}", "data"]),
    ("awk", ["-F"]), ("awk", ["-v", "x=1", "{print $1}", "data"]),
    ("awk", ["-f", "script", "data"]), ("awk", ["{print $1}", "-F,", "data"]),
    ("wc", ["--files0-from=list"]), ("grep", ["-f", "list", "data"]),
    ("grep", ["-flist", "data"]), ("grep", ["-r", "a"]), ("grep", ["-", "data"]),
    ("grep", ["-ea", "data"]), ("uniq", ["-", "out"]), ("uniq", ["-cf", "1", "data", "out"]),
    ("grep", ["--include"]), ("grep", ["--exclude"]), ("grep", ["--include="]),
    ("grep", ["--exclude="]),     ("grep", ["--include", "-n", "a", "data"]),
    ("grep", ["--include", "--exclude", "a", "data"]),
    ("grep", ["--", "a", "-data"]), ("grep", ["-e", "a", "--", "-data"]),
    ("grep", ["-A", "-x", "data"]), ("grep", ["-e"]), ("grep", ["--"]),
    ("rg", ["-e", "a", "--", "-data"]),
    ("grep", ["--include", "", "a", "data"]),
    ("grep", ["--include=-x", "a", "data"]),
    ("grep", ["--include=-n", "a", "data"]),
    ("grep", ["--files-with-matches", "a", "data"]),
    ("grep", ["--color=auto", "a", "data"]),
    ("grep", ["--include", "*.rs", "--color", "a", "data"]),
    ("head", ["--", "-data"]), ("rg", ["a"]), ("rg", ["--pre=sh", "a", "data"]),
    ("base64", ["--decode", "data"]), ("base64", ["-x", "data"]),
    ("od", ["-z", "data"]), ("od", ["--address-radix=x", "data"]),
    ("xxd", ["--seek", "4", "data"]), ("xxd", ["-z", "data"]),
    ("nl", ["--body-numbering=a", "data"]), ("nl", ["-q", "data"]),
    ("xxd", ["data", "out"]), ("xxd", ["-r", "data", "out"]), ("xxd", ["-", "out"]),
    ("tee", ["-"]), ("tee", ["out", "-"]), ("tee", ["-a", "-", "out"])].all
  fun (cmd, args) => !toolOptionsOk cmd args

#guard [("find", [".", "-name", "-exec"]), ("find", [".", "-type", "f", "-print"]),
    ("find", [".", "-name", "*.log", "-delete"]), ("find", [".", "-printf", "%s %p\\n"]),
    ("find", [".", "-printf", "-exec"]), ("find", ["--", "-exec"]),
    ("find", ["src", "-maxdepth", "2", "-type", "f", "-name", "*.rs"]),
    ("find", [".", "-iname", "*.txt", "-size", "+1k", "-mtime", "-7", "-print"]),
    ("find", [".", "-ls"]), ("find", [".", "-prune"]),
    ("find", [".", "-name", "x", "-delete"]),
    ("find", [".", "-type", "f", "-print0"]),
    ("find", [".", "-type", "f", "-empty"]),
    ("find", [".", "-depth", "-type", "f", "-print"]),
    ("find", [".", "-type", "f", "-quit"]),
    ("find", [".", "-regextype", "posix-extended", "-regex", ".*"]),
    ("find", [".", "-fstype", "ext4", "-type", "f"]),
    ("find", [".", "-newermt", "2026-01-01", "-print"]),
    ("find", [".", "-flag", "nodump", "-print"]),
    ("find", [".", "-regextype", "-exec"]),
    ("du", ["-sh", "src"]), ("du", ["-d", "2", "src"]), ("du", ["-h", "a", "b"]),
    ("du", ["-B", "1K", "src"]), ("diff", ["-u", "a", "b"]), ("diff", ["-u", "-", "a"]),
    ("diff", ["a"]),
    ("diff", ["-I", "pattern", "a", "b"]), ("diff", ["-r", "a", "b"]), ("cmp", ["a", "b"]),
    ("cmp", ["-s", "a", "b"]), ("cmp", ["-", "a"]), ("comm", ["-13", "a", "b"]),
    ("comm", ["a", "b"]), ("comm", ["-1", "a"]), ("sha256sum", ["a", "b"]),
    ("md5sum", ["-b", "data"]), ("sha1sum", ["data"]), ("rg", ["-l", "Policy", "src"]),
    ("rg", ["-n", "fn", "src"]), ("rg", ["--files", "src"]), ("rg", ["-e", "a", "data"]),
    ("sort", ["-rn", "data"]), ("sort", ["-t,", "-k2,2nr", "data", "-o", "out"]),
    ("sort", ["-t", "-", "-k", "2", "data"]), ("wc", ["-lc", "data"]),
    ("grep", ["-nE", "-A", "1", "a", "data"]), ("grep", ["-e", "a", "-m1", "data"]),
    ("grep", ["-e", "--policy", "out/help"]),
    ("grep", ["-h", "--", "--checker", "out/check-help", "out/bench-help"]),
    ("grep", ["-e", "-n", "data"]), ("grep", ["-e", "a", "--", "data"]),
    ("rg", ["-e", "--policy", "data"]),
    ("grep", ["-rh", "a", "dir"]), ("grep", ["--", "a", "data"]), ("uniq", ["-c"]),
    ("grep", ["--include", "*.rs", "a", "data"]),
    ("grep", ["--include=*.rs", "a", "data"]), ("grep", ["--exclude=*.log", "a", "data"]),
    ("grep", ["-r", "--include", "*.rs", "--exclude", "*.log", "a", "src"]),
    ("grep", ["a", "--include", "*.rs", "data"]),
    ("grep", ["--include=*.rs", "--", "a", "data"]),
    ("grep", ["--include", "*.rs", "--include", "*.py", "a", "src"]),
    ("grep", ["-e", "a", "--include", "*.rs", "data"]),
    ("grep", ["--exclude", "*.log", "-n", "a", "data"]),
    ("uniq", ["-f", "1", "data", "out"]), ("head", ["-n", "-5", "data"]), ("head", ["-20"]),
    ("tail", ["-n", "+2", "--", "data", "-"]), ("sed", ["-n", "1,20p", "data"]),
    ("sed", ["-n", "-e", "34p", "data"]), ("sed", ["-e", "s/a/b/", "data"]), ("sed", ["-e", "p", "-n", "data"]),
    ("sed", ["-i", "s/a/b/", "data"]),
    ("sed", ["-n", "-i", "1,2p", "data"]),
    ("sed", ["-i", "-e", "s/a/b/", "-e", "s/c/d/", "data"]),
    ("sed", ["-i", "s/a/b/", "data", "other"]), ("sed", ["-i", "-n", "-e", "1,2p", "data"]),
    ("curl", ["http://h/f"]), ("curl", ["-sS", "http://h/f"]),
    ("curl", ["-s", "-S", "https://h/f"]), ("curl", ["--", "http://h/f"]),
    ("cut", ["-d:", "-f1", "data"]),
    ("cut", ["-d", " ", "-f2-", "data"]), ("ls", ["-la"]), ("cat", ["-n", "-", "data"]),
    ("cp", ["-rv", "a", "b"]), ("cp", ["-t", "dest", "a"]),
    ("cp", ["-t", "dest", "a", "-v"]), ("cp", ["--", "a", "b"]),
    ("mv", ["-v", "a", "b"]), ("mv", ["-t", "dest", "a"]),
    ("rm", ["-rf", "dir"]), ("rm", ["--", "file"]), ("rm", ["-f", "a", "b"]),
    ("mkdir", ["-p", "a/b"]),     ("mkdir", ["-m", "755", "d"]),
    ("mkdir", ["-m755", "d"]),
    ("basename", ["path/to/file"]), ("basename", ["file.txt", ".txt"]),
    ("basename", ["-s", ".txt", "file.txt"]), ("basename", ["-a", "-s", ".txt", "file.txt"]),
    ("basename", ["-s.txt", "file.txt"]),
    ("dirname", ["path/to/file"]), ("dirname", ["-z", "path/to/file"]),
    ("realpath", ["path/to/file"]), ("realpath", ["-m", "missing/path"]),
    ("readlink", ["link"]), ("readlink", ["-f", "link"]), ("readlink", ["-m", "link"]),
    ("stat", ["path"]), ("stat", ["-c", "%s %n", "path"]), ("stat", ["-c%s", "path"]),
    ("file", ["path"]), ("file", ["-b", "path"]), ("file", ["-h", "link"]),
    ("awk", ["-F,", "NR>1 {n+=$2} END {print n}", "out/functions.csv"]),
    ("awk", ["-F", ".", "{print $NF}", "data"]),
    ("awk", ["{print $NF}", "data"]),
    ("awk", ["{print $1}", "data"]),
    ("base64", ["-w", "0", "data"]), ("base64", ["-d", "data"]), ("base64", ["data"]),
    ("base64", ["-"]), ("od", ["-An", "-tx1", "data"]), ("od", ["-j", "4", "-N", "8", "data"]),
    ("xxd", ["-s", "16", "-l", "32", "data"]), ("xxd", ["-i", "data"]),
    ("nl", ["-ba", "data"]), ("nl", ["-v", "5", "data"]), ("nl", ["-n", "rz", "data"])].all
  fun (cmd, args) => toolOptionsOk cmd args

-- Stdin filters read only their file operands; a bare `-` names no file.
#guard [(["-w", "0", "data"], [OsEvent.read ["w", "data"]]),
    (["-d", "data"], [OsEvent.read ["w", "data"]]),
    (["-"], [])].all
  fun (args, evs) => reprStr (cmdEventsList ["w"] "base64" args) == reprStr evs
#guard [(["-An", "-tx1", "data"], [OsEvent.read ["w", "data"]]),
    (["-j", "4", "-N", "8", "data"], [OsEvent.read ["w", "data"]]),
    (["-w", "data"], [OsEvent.read ["w", "data"]]), (["-w16", "data"], [OsEvent.read ["w", "data"]])].all
  fun (args, evs) => reprStr (cmdEventsList ["w"] "od" args) == reprStr evs
#guard [(["-s", "16", "-l", "32", "data"], [OsEvent.read ["w", "data"]]),
    (["-i", "data"], [OsEvent.read ["w", "data"]])].all
  fun (args, evs) => reprStr (cmdEventsList ["w"] "xxd" args) == reprStr evs
#guard [(["-ba", "data"], [OsEvent.read ["w", "data"]]),
    (["-v", "5", "data"], [OsEvent.read ["w", "data"]])].all
  fun (args, evs) => reprStr (cmdEventsList ["w"] "nl" args) == reprStr evs

-- `grep --include`/`--exclude` patterns name no file: only the real
-- operands are read, in any position, attached or separate.
#guard [(["--include", "*.rs", "a", "data"], [OsEvent.read ["w", "data"]]),
    (["--include=*.rs", "a", "data"], [OsEvent.read ["w", "data"]]),
    (["--exclude=*.log", "-r", "a", "src"],
      [OsEvent.read ["w", "src"], OsEvent.read ["w", "src", "**"]]),
    (["-r", "--include", "*.rs", "--exclude", "*.log", "a", "src"],
      [OsEvent.read ["w", "src"], OsEvent.read ["w", "src", "**"]]),
    (["a", "--include", "*.rs", "data"], [OsEvent.read ["w", "data"]]),
    (["--include=*.rs", "--", "a", "data"], [OsEvent.read ["w", "data"]]),
    (["--include", "*.rs", "--include", "*.py", "a", "src"],
      [OsEvent.read ["w", "src"]]),
    (["-e", "a", "--include", "*.rs", "data"], [OsEvent.read ["w", "data"]]),
    (["--exclude", "*.log", "-n", "a", "data"], [OsEvent.read ["w", "data"]]),
    (["-e", "--include=x", "data"], [OsEvent.read ["w", "data"]]),
    (["-e", "--exclude", "a", "data"],
      [OsEvent.read ["w", "a"], OsEvent.read ["w", "data"]]),
    (["-m", "1", "-e", "--include=x", "--include=y", "data"],
      [OsEvent.read ["w", "data"]]),
    (["-e", "--policy", "out/help"], [OsEvent.read ["w", "out", "help"]]),
    (["-h", "--", "--checker", "out/check-help", "out/bench-help"],
      [OsEvent.read ["w", "out", "check-help"], OsEvent.read ["w", "out", "bench-help"]]),
    (["-e", "-n", "data"], [OsEvent.read ["w", "data"]]),
    (["-e", "a", "--", "data"], [OsEvent.read ["w", "data"]]),
    -- A file operand before a later `-e` is a file, not the pattern.
    (["data", "-e", "a"], [OsEvent.read ["w", "data"]]),
    (["-h", "data", "-e", "a", "other"], [OsEvent.read ["w", "data"], OsEvent.read ["w", "other"]]),
    (["-A", "2", "data", "-e", "a"], [OsEvent.read ["w", "data"]]),
    (["--", "data", "-e", "a"], [OsEvent.read ["w", "-e"], OsEvent.read ["w", "a"]])].all
  fun (args, evs) => reprStr (cmdEventsList ["w"] "grep" args) == reprStr evs
-- Path and name inspection: `basename`/`dirname` read no file, the
-- rest read exactly their path operands (a `stat -c` format is not
-- a file).
#guard [(["path/to/file"], ([] : List OsEvent)),
    (["file.txt", ".txt"], ([] : List OsEvent)),
    (["-s", ".txt", "file.txt"], ([] : List OsEvent))].all
  fun (args, evs) => reprStr (cmdEventsList ["w"] "basename" args) == reprStr evs
#guard [(["path/to/file"], ([] : List OsEvent)), (["-z", "a/b"], ([] : List OsEvent))].all
  fun (args, evs) => reprStr (cmdEventsList ["w"] "dirname" args) == reprStr evs
#guard [(["a/b"], [OsEvent.read ["w", "a", "b"]]),
    (["-m", "missing/path"], [OsEvent.read ["w", "missing", "path"]])].all
  fun (args, evs) => reprStr (cmdEventsList ["w"] "realpath" args) == reprStr evs
#guard [(["link"], [OsEvent.read ["w", "link"]]),
    (["-f", "link"], [OsEvent.read ["w", "link"]])].all
  fun (args, evs) => reprStr (cmdEventsList ["w"] "readlink" args) == reprStr evs
#guard [(["-c", "%s %n", "path"], [OsEvent.read ["w", "path"]]),
    (["-c%s", "path"], [OsEvent.read ["w", "path"]]),
    (["a", "b"], [OsEvent.read ["w", "a"], OsEvent.read ["w", "b"]])].all
  fun (args, evs) => reprStr (cmdEventsList ["w"] "stat" args) == reprStr evs
#guard [(["path"], [OsEvent.read ["w", "path"]]),
    (["-b", "a", "b"], [OsEvent.read ["w", "a"], OsEvent.read ["w", "b"]])].all
  fun (args, evs) => reprStr (cmdEventsList ["w"] "file" args) == reprStr evs

-- `du` reads only its path operands, and `diff` reads exactly one or two
-- operands, so their events are the reads of those operands.
#guard [(["-sh", "src"], [OsEvent.read ["w", "src"]]),
    (["-d", "2", "src"], [OsEvent.read ["w", "src"]]),
    (["-B", "1K", "a", "b"], [OsEvent.read ["w", "a"], OsEvent.read ["w", "b"]])].all
  fun (args, evs) => reprStr (cmdEventsList ["w"] "du" args) == reprStr evs
#guard [(["-u", "a", "b"], [OsEvent.read ["w", "a"], OsEvent.read ["w", "b"],
      OsEvent.read ["w", "a", "**"], OsEvent.read ["w", "b", "**"]]),
    (["-u", "-", "a"], [OsEvent.read ["w", "-"], OsEvent.read ["w", "a"],
      OsEvent.read ["w", "a", "**"]]),
    (["-I", "pattern", "a", "b"], [OsEvent.read ["w", "a"], OsEvent.read ["w", "b"],
      OsEvent.read ["w", "a", "**"], OsEvent.read ["w", "b", "**"]]),
    (["-r", "a", "b"], [OsEvent.read ["w", "a"], OsEvent.read ["w", "b"],
      OsEvent.read ["w", "a", "**"], OsEvent.read ["w", "b", "**"]])].all
  fun (args, evs) => reprStr (cmdEventsList ["w"] "diff" args) == reprStr evs
#guard [(["a", "b"], [OsEvent.read ["w", "a"], OsEvent.read ["w", "b"]]),
    (["-s", "a", "b"], [OsEvent.read ["w", "a"], OsEvent.read ["w", "b"]])].all
  fun (args, evs) => reprStr (cmdEventsList ["w"] "cmp" args) == reprStr evs
#guard [(["-13", "a", "b"], [OsEvent.read ["w", "a"], OsEvent.read ["w", "b"]]),
    (["-1", "a"], [OsEvent.read ["w", "a"]])].all
  fun (args, evs) => reprStr (cmdEventsList ["w"] "comm" args) == reprStr evs
#guard [(["a", "b"], [OsEvent.read ["w", "a"], OsEvent.read ["w", "b"]]),
    (["-b", "data"], [OsEvent.read ["w", "data"]])].all
  fun (args, evs) => reprStr (cmdEventsList ["w"] "sha256sum" args) == reprStr evs
#guard [(["-l", "Policy", "src"], [OsEvent.read ["w", "src"], OsEvent.read ["w", "src", "**"]]),
    (["-n", "fn", "src"], [OsEvent.read ["w", "src"], OsEvent.read ["w", "src", "**"]]),
    (["--files", "src"], [OsEvent.read ["w", "src"]])].all
  fun (args, evs) => reprStr (cmdEventsList ["w"] "rg" args) == reprStr evs

-- `cp`/`mv` with `-t` read the one source and write the target directory;
-- `mkdir -m` reads no mode file.
#guard [(["-t", "dest", "a"], [OsEvent.read ["w", "a"], OsEvent.write ["w", "dest"],
      OsEvent.flow ["w", "a"] ["w", "dest"]]),
    (["-rv", "a", "b"], [OsEvent.read ["w", "a"], OsEvent.write ["w", "b"],
      OsEvent.flow ["w", "a"] ["w", "b"], OsEvent.read ["w", "a", "**"],
      OsEvent.flow ["w", "a", "**"] ["w", "b"]])].all
  fun (args, evs) => reprStr (cmdEventsList ["w"] "cp" args) == reprStr evs
-- `mv` also deletes its source.
#guard [["-v", "a", "b"], ["-t", "b", "a"], ["a", "-t", "b"]].all fun args =>
  reprStr (cmdEventsList ["w"] "mv" args) == reprStr [OsEvent.read ["w", "a"],
    OsEvent.write ["w", "b"], OsEvent.flow ["w", "a"] ["w", "b"], OsEvent.delete ["w", "a"],
    OsEvent.read ["w", "a", "**"], OsEvent.flow ["w", "a", "**"] ["w", "b"]]
#guard [(["-m", "755", "d"], [OsEvent.write ["w", "d"]]),
    (["-p", "a/b"], [OsEvent.write ["w", "a", "b"]])].all
  fun (args, evs) => reprStr (cmdEventsList ["w"] "mkdir" args) == reprStr evs

-- `sed` scripts that touch only the input and the output, and scripts that
-- name a file, run a program or hide a second command.
#guard ["p", "1d", "$p", "1,20p", "/a/p", "/^## A/,/^}/p", "/^\\[deps\\]/,/^$/p", "s/a/b/", "s/a/b/g",
    "2,$s/^ *- //p", "s/a\\.b/\\n/", "s/w/e/"].all sedScriptOk
#guard ["w out", "wp", "/a/w p", "1,2w p", "r secret", "R p", "e id", "ep", "s/a/b/w out", "s/a/b/e",
    "s/a/b/;w p", "p;w p", "p\nw p", "s/a/b\nw p/", "s/a\\/b/w p/", "/[/]w p", "s,a,b,", "1,", "",
    "{w p", "$!p"].all (!sedScriptOk ·)
#guard !toolOptionsOk "sed" ["-e", "p", "-e", "w out", "data"]
#guard !toolOptionsOk "sed" ["-n"]
-- A bare `-i` edits each file operand in place; a suffix, a second
-- file-naming flag or stdin stays refused, as does an `-i` after the files.
#guard [(["-i", "s/a/b/", "data"], [OsEvent.read ["w", "data"], OsEvent.write ["w", "data"]]),
    (["-i", "-e", "s/a/b/", "-e", "s/c/d/", "data", "other"],
      [OsEvent.read ["w", "data"], OsEvent.read ["w", "other"],
       OsEvent.write ["w", "data"], OsEvent.write ["w", "other"]])].all
  fun (args, evs) => reprStr (cmdEventsList ["w"] "sed" args) == reprStr evs
#guard !toolOptionsOk "sed" ["-i", "-n"] && !toolOptionsOk "sed" ["-ni", "p"]
-- The frontend scan and the checker's predicate scan agree on what a
-- predicate consumes, so a bare `-exec` reached as a value is a pattern,
-- while a bare `-exec` or `-fprintf` action is refused. Unknown flags
-- and extra roots are the frontend's refusals: the checker reads them
-- as roots, which over-approximates the read.
#guard [("find", [".", "-exec", "rm", "{}"]), ("find", [".", "-execdir", "rm", "{}"]),
    ("find", [".", "-ok", "rm", "{}"]), ("find", [".", "-fprintf", "out", "%p"]),
    ("find", [".", "-fls", "out"]), ("find", [".", "-fprint0", "out"]),
    ("find", [".", "-name"]), ("find", [".", "-type"]), ("find", [".", "-printf"])].all
  fun (cmd, args) => !toolOptionsOk cmd args

-- `find` reads its starting directories and the files named by `-newer`.
-- `-printf` reads only its roots, like `-print`.
#guard [(["src", "-type", "f", "-printf", "%s %p\\n"], [["w", "src"]]),
    (["data", "-newer", "ref", "-type", "f"], [["w", "data"], ["w", "ref"]]),
    (["data", "-name", "-newer", "-print"], [["w", "data"]]),
    (["data", "-regex", ".*log", "-uid", "0"], [["w", "data"]])].all
  fun (args, paths) => reprStr (cmdEventsList ["w"] "find" args) ==
    reprStr (paths.map OsEvent.read)

-- `git grep` reads the working tree unless it searches the index.
-- Report-only flags (`-h`, `-q`, combined short flags, long forms)
-- and regex metacharacters in the pattern never change the paths
-- read: the pattern itself is not an operand.
#guard [(["-n", "a"], ["."]), (["a", "secret"], ["."]), (["-e", "--cached"], ["."]),
    (["a", "--cached"], ["."]), (["a", "--", "src", "*.rs"], ["."]), (["a", "--", ":/"], ["."]),
    (["a", "--", "src", "data"], ["src", "data"]), (["-n", "--cached", "a", "--", "src"], []),
    (["-h", "^fn ", "--", "tests"], ["tests"]), (["-nh", "use .*::", "--", "src"], ["src"]),
    (["--no-filename", "x+", "--", "data"], ["data"]), (["-q", "-i", "a"], ["."])].all
  fun (args, paths) => gitGrepPaths args == paths
#guard [(["grep", "-h", "^fn ", "--", "tests"], [OsEvent.read ["w", ".git"], OsEvent.read ["w", "tests"],
      OsEvent.read ["w", "tests", "**"]]),
    (["grep", "-nh", "use .*::", "--", "src"], [OsEvent.read ["w", ".git"], OsEvent.read ["w", "src"],
      OsEvent.read ["w", "src", "**"]]),
    (["grep", "a", "--", "data"], [OsEvent.read ["w", ".git"], OsEvent.read ["w", "data"],
      OsEvent.read ["w", "data", "**"]]),
    (["describe", "--always", "--dirty"], [OsEvent.read ["w", ".git"], .write ["w", ".git"], OsEvent.read ["w"]]),
    (["describe", "--always"], [OsEvent.read ["w", ".git"]]),
    (["show"], [OsEvent.read ["w", ".git"], OsEvent.flow ["w", "**"] ["__stdout__"]]),
    (["show", "HEAD:d/a"], [OsEvent.read ["w", ".git"], OsEvent.flow ["w", "d", "a", "**"] ["__stdout__"]]),
    (["diff", "HEAD~1", "HEAD", "--", "src"],
      [OsEvent.read ["w", ".git"], OsEvent.flow ["w", "src", "**"] ["__stdout__"]]),
    (["diff", "--cached", "--stat"], [OsEvent.read ["w", ".git"]])].all
  fun (args, evs) => reprStr (cmdEventsList ["w"] "git" args) == reprStr evs

-- The branch, remote and tag listing forms the frontend admits read
-- only `.git`: `git branch` and `git tag` with only listing flags
-- (including a `--list` pattern, which git matches against ref names
-- inside `.git`), `git remote`, `git remote show` and `git remote
-- get-url`. Creation, deletion, rename and other mutating forms are
-- refused by the frontend, as are `--sort` keys outside the admitted
-- set, since the checker does not interpret them.
#guard [(["branch"], [OsEvent.read ["w", ".git"]]),
    (["branch", "--list"], [OsEvent.read ["w", ".git"]]),
    (["branch", "-a", "--format=%(refname:short)"], [OsEvent.read ["w", ".git"]]),
    (["branch", "--list", "feat/*"], [OsEvent.read ["w", ".git"]]),
    (["branch", "--contains", "HEAD~1"], [OsEvent.read ["w", ".git"]]),
    (["branch", "--sort=-committerdate"], [OsEvent.read ["w", ".git"]]),
    (["branch", "--sort", "refname"], [OsEvent.read ["w", ".git"]]),
    (["branch", "-v"], [OsEvent.read ["w", ".git"]]),
    (["branch", "-vv"], [OsEvent.read ["w", ".git"]]),
    (["remote"], [OsEvent.read ["w", ".git"]]),
    (["remote", "-v"], [OsEvent.read ["w", ".git"]]),
    (["remote", "show", "origin"], [OsEvent.read ["w", ".git"]]),
    (["remote", "show", "origin", "HEAD~1"], [OsEvent.read ["w", ".git"]]),
    (["remote", "get-url", "origin"], [OsEvent.read ["w", ".git"]]),
    (["tag"], [OsEvent.read ["w", ".git"]]),
    (["tag", "--list"], [OsEvent.read ["w", ".git"]]),
    (["tag", "-l", "v1*"], [OsEvent.read ["w", ".git"]]),
    (["tag", "--sort=-version:refname", "--column"], [OsEvent.read ["w", ".git"]]),
    (["tag", "--points-at", "HEAD"], [OsEvent.read ["w", ".git"]]),
    (["tag", "--format=%(refname:short)"], [OsEvent.read ["w", ".git"]])].all
  fun (args, evs) => reprStr (cmdEventsList ["w"] "git" args) == reprStr evs

-- Every `git` report form the frontend admits reads only `.git` (the
-- `--dirty` describe form above is the one working-tree exception).
-- Summary diffs, log walks and show dumps differ only in their report.
#guard [(["diff", "--stat", "HEAD~1", "HEAD"], [OsEvent.read ["w", ".git"]]),
    (["diff", "--cached", "--stat"], [OsEvent.read ["w", ".git"]]),
    (["log", "--oneline", "-3"], [OsEvent.read ["w", ".git"]]),
    (["log", "--format=%h", "-3"], [OsEvent.read ["w", ".git"]]),
    (["log", "--stat"], [OsEvent.read ["w", ".git"]]),
    (["log", "HEAD~2"], [OsEvent.read ["w", ".git"]]),
    (["show", "--name-only", "HEAD"], [OsEvent.read ["w", ".git"]]),
    (["rev-parse", "--abbrev-ref", "HEAD"], [OsEvent.read ["w", ".git"]]),
    (["rev-parse", "--git-dir"], [OsEvent.read ["w", ".git"]]),
    (["rev-parse", "--show-prefix"], [OsEvent.read ["w", ".git"]])].all
  fun (args, evs) => reprStr (cmdEventsList ["w"] "git" args) == reprStr evs

-- `test` / `[` file primaries report reads of their operands, in order;
-- string, integer and `-t` primaries report none.  Negation, parentheses
-- and `-a` / `-o` joins pass through.
#guard [(("test", ["-f", "data"]), [OsEvent.read ["w", "data"]]),
    (("test", ["-s", "out/meta.json"]), [OsEvent.read ["w", "out", "meta.json"]]),
    (("[", ["-d", "src", "]"]), [OsEvent.read ["w", "src"]]),
    (("test", ["a", "-nt", "b"]), [OsEvent.read ["w", "a"], OsEvent.read ["w", "b"]]),
    (("test", ["-f", "a", "-a", "-d", "b"]), [OsEvent.read ["w", "a"], OsEvent.read ["w", "b"]]),
    (("test", ["!", "-f", "a", "-o", "1", "-eq", "1"]), [OsEvent.read ["w", "a"]]),
    (("test", ["(", "-e", "a", ")", "-a", "-t", "1"]), [OsEvent.read ["w", "a"]]),
    (("test", ["-n", "x", "-a", "a", "=", "b"]), []),
    (("test", ["(", "-f", "data", "-a", "-d", "dir", ")", "-o", "!", "-e", "missing"]),
      [OsEvent.read ["w", "data"], OsEvent.read ["w", "dir"], OsEvent.read ["w", "missing"]]),
    (("test", ["a", "<", "z", "-a", "b", ">", "a"]), [])].all
  fun ((cmd, args), evs) => reprStr (cmdEventsList ["w"] cmd args) == reprStr evs
#guard testExprOk "test" ["-f", "data"] && testExprOk "[" ["-s", "f", "]"] &&
  testExprOk "test" ["a", ">", "b"] && testExprOk "test" ["!"] = false
#guard [("test", []), ("test", ["-f"]), ("test", ["-Q", "a"]), ("test", ["1", "-eq", "x"]),
    ("test", ["-t", "fd"]), ("test", ["-f", "a", "-f", "b"]), ("test", ["-f", "a", "-a"]),
    ("[", ["-f", "a"]), ("[", ["-f", "a", "x"]), ("[", ["-f", "a", "]", "extra"])].all
  fun (cmd, args) => !testExprOk cmd args

-- The job builtins have no file effect, except for the forms that run a
-- command or set a variable. `fg`/`bg` take a job id only and `suspend`
-- takes at most one signal, so flags and extra words stay refused.
#guard [("wait", []), ("wait", ["-n", "%1", "42"]), ("jobs", ["-l"]), ("disown", ["-h", "%+"]),
    ("fg", []), ("fg", ["%1", "42"]), ("bg", ["%-"]), ("suspend", []),
    ("suspend", ["TERM"]), ("suspend", ["-9"]), ("suspend", ["+15"])].all
  fun (cmd, args) => reprStr (cmdEvents ["w"] cmd args) == reprStr (some ([] : List OsEvent))
#guard [("jobs", ["-x", "cat", "a"]), ("wait", ["-p", "PATH", "1"]), ("wait", ["-np", "x"]),
    ("jobs", ["cat"]), ("disown", ["%cat"]), ("fg", ["-n"]), ("bg", ["%cat"]),
    ("suspend", ["TERM", "INT"]), ("suspend", ["-"]), ("suspend", ["--"])].all
  fun (cmd, args) => (cmdEvents ["w"] cmd args).isNone
-- `shift` only discards positional parameters: no count or one
-- decimal count is accepted, and anything else stays refused.

-- Report-only shell-state queries: `caller`, `help`, `shopt`, `enable`,
-- `bind`, `fc` and `logout` name only call frames, help text, shell
-- options, builtin listings, readline bindings, in-memory history
-- entries and the login-shell exit status. None opens a file; the
-- mutating forms (setting options, enabling builtins, installing
-- bindings, editing history, reading or writing the history file)
-- stay refused.
#guard [("caller", []), ("caller", ["0"]), ("caller", ["12"]),
    ("help", []), ("help", ["cd"]), ("help", ["if"]),
    ("shopt", []), ("shopt", ["-p"]), ("shopt", ["-q", "histappend"]),
    ("shopt", ["-o"]), ("shopt", ["-o", "errexit"]),
    ("enable", []), ("enable", ["-p"]), ("enable", ["-a"]),
    ("trap", ["-p"]), ("trap", ["-p", "INT"]), ("trap", ["-l"]),
    ("bind", []), ("bind", ["-l"]), ("bind", ["-p"]), ("bind", ["-q"]),
    ("bind", ["-V"]), ("bind", ["-v", "bell-style"]),
    ("fc", ["-l"]), ("fc", ["-l", "10"]), ("fc", ["-l", "1", "10"]),
    ("logout", []), ("logout", ["0"]), ("logout", ["3"])].all
  fun (cmd, args) => reprStr (cmdEvents ["w"] cmd args) == reprStr (some ([] : List OsEvent))
#guard [("caller", ["-1"]), ("caller", ["x"]), ("caller", ["1", "2"]),
    ("help", ["-x"]), ("help", ["cd", "pwd"]), ("help", [""]),
    ("shopt", ["-s", "histappend"]), ("shopt", ["-u", "histappend"]),
    ("shopt", ["-o", "-x"]), ("shopt", ["-o", "errexit", "x"]),
    ("shopt", ["-q"]), ("shopt", ["-q", "-x"]),
    ("shopt", ["histappend"]), ("shopt", ["-p", "x"]),
    ("enable", ["cd"]), ("enable", ["-n", "cd"]), ("enable", ["-f", "x.sh"]),
    ("enable", ["-p", "cd"]), ("enable", ["-a", "cd"]), ("enable", ["-d", "cd"]),
    ("trap", []), ("trap", ["echo hi", "INT"]), ("trap", ["", "INT"]),
    ("trap", ["-p", "-x"]), ("trap", ["-p", "INT", "TERM"]), ("trap", ["-l", "INT"]),
    ("bind", ["-x"]), ("bind", ["-s", "x"]), ("bind", ["-w", "cd"]),
    ("bind", ["-P", "prompt"]), ("bind", ["-m", "emacs"]),
    ("bind", ["-f", "bindings"]), ("bind", ["-v"]), ("bind", ["-v", "-x"]),
    ("bind", ["-v", "a", "b"]),
    ("fc", []), ("fc", ["3"]), ("fc", ["-e", "vi"]), ("fc", ["-l", "x"]),
    ("fc", ["-l", "1", "x"]), ("fc", ["-l", "1", "2", "3"]),
    ("fc", ["-r", "hist"]), ("fc", ["-w", "hist"]),
    ("logout", ["x"]), ("logout", ["-1"]), ("logout", ["0", "1"])].all
  fun (cmd, args) => (cmdEvents ["w"] cmd args).isNone
-- `alias` with no argument, `-p` or one name only reports the
-- alias table; `history` with no argument, one count or `-p` with
-- words only reports the in-memory list. Defining, clearing,
-- deleting, appending or reading or writing the history file
-- stay refused.
#guard [("alias", []), ("alias", ["-p"]), ("alias", ["ll"]),
    ("history", []), ("history", ["5"]), ("history", ["-p", "echo", "hi"])].all
  fun (cmd, args) => reprStr (cmdEvents ["w"] cmd args) == reprStr (some ([] : List OsEvent))
#guard [("alias", ["ll=ls -l"]), ("alias", ["ll", "la"]), ("alias", ["-x"]),
    ("alias", [""]),
    ("history", ["-c"]), ("history", ["-d", "1"]), ("history", ["-a"]),
    ("history", ["-n"]), ("history", ["-r", "hist"]), ("history", ["-w", "hist"]),
    ("history", ["-s", "echo hi"]), ("history", ["x"]), ("history", ["-p"]),
    ("history", ["-p", "-x"]), ("history", ["1", "2"]), ("history", [""] )].all
  fun (cmd, args) => (cmdEvents ["w"] cmd args).isNone

-- `umask` prints or sets the file creation mask only, so it reports no
-- events; symbolic modes, non-octal words and extra operands refuse.
#guard [("umask", []), ("umask", ["022"]), ("umask", ["077"]), ("umask", ["0"])].all
  fun (cmd, args) => reprStr (cmdEvents ["w"] cmd args) == reprStr (some ([] : List OsEvent))
#guard [("umask", ["8"]), ("umask", ["0228"]), ("umask", ["u=rwx,go=rx"]),
    ("umask", ["022", "077"]), ("umask", [""])].all
  fun (cmd, args) => (cmdEvents ["w"] cmd args).isNone

-- `ulimit` prints or sets process limits only, so it reports no
-- events; unknown resources, bad values and extra operands refuse.
#guard [("ulimit", []), ("ulimit", ["-n"]), ("ulimit", ["-n", "1024"]),
    ("ulimit", ["-H", "-n", "unlimited"]), ("ulimit", ["-S", "-u", "soft"]),
    ("ulimit", ["-h", "-f"]), ("ulimit", ["1024"])].all
  fun (cmd, args) => reprStr (cmdEvents ["w"] cmd args) == reprStr (some ([] : List OsEvent))
#guard [("ulimit", ["-z", "1"]), ("ulimit", ["-n", "-1"]), ("ulimit", ["-n", "1x"]),
    ("ulimit", ["-n", "1", "2"]), ("ulimit", ["-HS", "-n"]), ("ulimit", ["-n", "1", "-u"]),
    ("ulimit", ["-n", "hard", "extra"])].all
  fun (cmd, args) => (cmdEvents ["w"] cmd args).isNone

#guard [("shift", []), ("shift", ["0"]), ("shift", ["1"]), ("shift", ["12"])].all
  fun (cmd, args) => reprStr (cmdEvents ["w"] cmd args) == reprStr (some ([] : List OsEvent))

-- `read -p` and `-t` take a prompt and a timeout only, so they
-- report no events; a missing value, a value-taking flag that
-- names unmodeled state, or a dynamic word stays refused.
#guard [("read", ["name"]), ("read", ["-r", "name"]), ("read", ["-p", "Name? ", "name"]),
    ("read", ["-t", "5", "name"]), ("read", ["-r", "-p", "Name? ", "-t", "5", "first", "second"]),
    ("read", ["-p", "-x", "name"])].all
  fun (cmd, args) => reprStr (cmdEvents ["w"] cmd args) == reprStr (some ([] : List OsEvent))
#guard [("read", []), ("read", ["-p"]), ("read", ["-t"]), ("read", ["-p", "Name? "]),
    ("read", ["-t", "5"]), ("read", ["-a", "arr"]), ("read", ["-a", "arr", "name"]),
    ("read", ["-d", "", "name"]), ("read", ["-n", "1", "name"]), ("read", ["-u", "3", "name"]),
    ("read", ["-e", "name"]), ("read", ["-x", "name"]), ("read", ["1name"])].all
  fun (cmd, args) => (cmdEvents ["w"] cmd args).isNone
#guard [("shift", ["-1"]), ("shift", ["+1"]), ("shift", ["1x"]), ("shift", ["x"]),
    ("shift", ["1", "2"]), ("shift", ["--"]), ("shift", [""])].all
  fun (cmd, args) => (cmdEvents ["w"] cmd args).isNone

-- `kill -l` and `kill -L` only print the fixed signal name/number
-- table: no signal is sent and no file is opened. Every signalling
-- form, a signal named for lookup and a bare `kill` stay refused.
#guard [("kill", ["-l"]), ("kill", ["-L"])].all
  fun (cmd, args) => reprStr (cmdEvents ["w"] cmd args) == reprStr (some ([] : List OsEvent))
#guard [("kill", []), ("kill", ["1"]), ("kill", ["-9", "1"]), ("kill", ["-s", "TERM", "1"]),
    ("kill", ["-l", "9"]), ("kill", ["-l", "-L"]), ("kill", ["$x"])].all
  fun (cmd, args) => (cmdEvents ["w"] cmd args).isNone

-- `type` and `hash` only report or forget command-table state, so
-- they have no file effect, except for the forms that would list
-- aliases or change later resolution.
#guard [("type", ["cat"]), ("type", ["-t", "cat"]), ("type", ["-a", "-P", "cat"]),
    ("hash", []), ("hash", ["-r"]), ("hash", ["cat"]), ("hash", ["cat", "ls"])].all
  fun (cmd, args) => reprStr (cmdEvents ["w"] cmd args) == reprStr (some ([] : List OsEvent))
#guard [("type", []), ("type", ["-a"]), ("type", ["-x", "cat"]), ("hash", ["-d", "cat"]),
    ("hash", ["-p", "/usr/bin/cat", "cat"]), ("hash", ["-r", "-d", "cat"])].all
  fun (cmd, args) => (cmdEvents ["w"] cmd args).isNone

end Verish.Sh
