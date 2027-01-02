use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{fs, os::unix::fs::symlink, process::Command};
use tempfile::{TempDir, tempdir};

#[path = "cli/environment.rs"]
mod environment;
#[path = "cli/python.rs"]
mod python;
#[path = "cli/shell.rs"]
mod shell;

struct Fixture(TempDir);

impl Fixture {
    fn new() -> Result<Self> {
        let dir = tempdir()?;
        fs::write(
            dir.path().join("rules.yaml"),
            "read_allow: [.]\nwrite_allow: [out]\nsecret_paths: [.env]\n",
        )?;
        fs::create_dir(dir.path().join("out"))?;
        Ok(Self(dir))
    }

    fn cli(&self) -> Command {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_proofbox"));
        cmd.current_dir(self.0.path())
            .args(["--policy", "rules.yaml", "--checker"])
            .arg(self.0.path().join("proofbox-check"));
        cmd
    }

    fn ast(&self, kind: &str, code: &str) -> Result<Value> {
        let output = self
            .cli()
            .args(["check", "--emit-ir", "--lang", kind, "-c", code])
            .output()?;
        ensure!(output.status.success(), "{:?}", output);
        let request: Value = serde_json::from_slice(&output.stdout)?;
        assert_eq!(request["version"], 1);
        assert_eq!(request["program"]["kind"], kind);
        Ok(request["program"]["ast"].clone())
    }

    // Test-only protocol peer. It exercises the process boundary without
    // attributing any result to a proof.
    fn peer(&self, response: &str, exit: i32) -> Result<()> {
        self.peer_with(response, exit, "")
    }

    fn peer_with(&self, response: &str, exit: i32, inspect: &str) -> Result<()> {
        let source = self.0.path().join("peer.py");
        let python = std::env::split_paths(&std::env::var_os("PATH").context("PATH")?)
            .map(|dir| dir.join("python3"))
            .find(|path| path.is_file())
            .context("python3 missing")?
            .canonicalize()?;
        fs::write(
            &source,
            format!(
                r#"#!{} -IS
import json, os, sys
request = json.load(sys.stdin)
assert request["version"] == 1
assert request["cwd"] == os.getcwd()
assert request["policy"]["read_allow"] == [os.getcwd()]
{inspect}
print({response:?})
sys.exit({exit})
"#,
                python.display()
            ),
        )?;
        // Only the installer opens the executable for writing. Parallel
        // tests can otherwise inherit a writable descriptor during fork,
        // causing the next exec to fail with ETXTBSY.
        let status = Command::new("install")
            .args(["-m", "700"])
            .arg(source)
            .arg(self.0.path().join("proofbox-check"))
            .status()?;
        ensure!(status.success(), "could not install test peer");
        Ok(())
    }
}

fn report(verdict: &str) -> Value {
    json!({"version": 1, "verdict": verdict, "reason": "fixture", "effects": {
        "reads": [], "writes": [], "deletes": [], "net": [], "execs": [],
        "tainted_flows": [], "opaque": verdict == "OPAQUE"
    }})
}

#[test]
fn precedence_quotes_and_redirects() -> Result<()> {
    let f = Fixture::new()?;
    let ast = f.ast(
        "sh",
        r#"cat < in | grep "two words" && echo '$x' >> out/log || false; true"#,
    )?;
    assert_eq!(ast["op"], "seq");
    assert_eq!(ast["left"]["op"], "or");
    let and = &ast["left"]["left"];
    assert_eq!(and["op"], "and");
    assert_eq!(and["left"]["op"], "pipe");
    assert_eq!(and["left"]["left"]["redirects"][0]["kind"], "in");
    assert_eq!(and["left"]["right"]["args"], json!([{"lit":"two words"}]));
    assert_eq!(and["right"]["args"], json!([{"lit":"$x"}]));
    assert_eq!(and["right"]["redirects"][0]["kind"], "append");
    Ok(())
}

#[test]
fn structured_shell_and_embedding() -> Result<()> {
    let f = Fixture::new()?;
    let tree = f.ast(
        "sh",
        r#"for x in a b; do
if true; then echo "item:$x"; else echo no; fi
done"#,
    )?;
    assert_eq!(tree["op"], "for_in");
    assert_eq!(tree["body"]["op"], "if_else");
    assert_eq!(
        tree["body"]["then_branch"]["args"][0],
        json!({"concat":[{"lit":"item:"},{"var":"x"}]})
    );
    let py = f.ast("py", "print('ok')")?;
    assert_eq!(py["stmts"][0]["expr"]["e"], "stdout");
    assert_eq!(
        f.ast("sh", r#"python3 -c "print('ok')""#)?["embedded_py"],
        py
    );
    let ast = f.ast(
        "py",
        "from pathlib import Path\nx = Path('data').read_text()\nprint(x)",
    )?;
    assert_eq!(ast["stmts"][1]["expr"]["e"], "path_read");
    Ok(())
}

#[test]
fn unsupported_constructs_are_opaque() -> Result<()> {
    let f = Fixture::new()?;
    for code in [
        "$cmd a",
        "echo $(pwd)",
        "echo `pwd`",
        "eval x",
        "echo a |",
        "echo '",
        "awk 'getline'",
        "find . -exec rm {} ;",
        "find . -name",
        "find . -type f -fprintf out %p",
        "find . -unknown",
        "git push",
        "python3 -c 'exec(x)'",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    for code in [
        "import ctypes",
        "exec(x)",
        "eval(x)",
        "compile(x)",
        "setattr(x,y,z)",
        "x.__class__",
        "'x'.format()",
        "__import__(x)",
    ] {
        let tree = f.ast("py", &format!("a = 1\n{code}"))?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
        assert_eq!(tree["stmts"][0]["line"], 2);
    }
    Ok(())
}

#[test]
fn untrusted_responses_cannot_authorize_writes() -> Result<()> {
    let f = Fixture::new()?;
    let run = || f.cli().args(["run", "-c", "echo ok > out/log"]).output();
    assert!(!run()?.status.success());
    let mut inconsistent = report("PROVED");
    inconsistent["effects"]["opaque"] = json!(true);
    let mut old = report("PROVED");
    old["version"] = json!(0);
    for (reply, exit) in [
        ("invalid".to_string(), 0),
        (json!({"verdict":"PROVED"}).to_string(), 0),
        (report("PROVED").to_string(), 1),
        (inconsistent.to_string(), 0),
        (old.to_string(), 0),
        (report("VIOLATION").to_string(), 0),
        (report("OPAQUE").to_string(), 0),
    ] {
        f.peer(&reply, exit)?;
        assert!(!run()?.status.success(), "{reply}");
    }
    assert!(!f.0.path().join("out/log").exists());
    Ok(())
}

#[test]
fn native_pipeline_and_python() -> Result<()> {
    let f = Fixture::new()?;
    f.peer(&report("PROVED").to_string(), 0)?;
    fs::write(f.0.path().join("data"), "green\nblue\ngreen\n")?;
    let output = f
        .cli()
        .args(["run", "-c", "cat data | grep green | wc -l > out/count"])
        .output()?;
    ensure!(output.status.success(), "{:?}", output);
    assert_eq!(fs::read_to_string(f.0.path().join("out/count"))?, "2\n");
    let output = f
        .cli()
        .args(["run", "--lang", "py", "-c", r#"print("a 'quoted' string")"#])
        .output()?;
    ensure!(output.status.success(), "{:?}", output);
    assert_eq!(output.stdout, b"a 'quoted' string\n");
    Ok(())
}

#[test]
fn native_guards_precede_truncation() -> Result<()> {
    let f = Fixture::new()?;
    f.peer(&report("PROVED").to_string(), 0)?;
    let path = f.0.path();
    fs::write(path.join("data"), "original")?;
    fs::write(path.join(".env"), "private")?;
    symlink("../data", path.join("out/link"))?;
    for code in [
        "echo new > out/link",
        "echo new > data",
        "cat .env > out/log",
        "cat ../data > out/log",
        "echo ok > out/log | wc",
        "echo ok > out/log; false",
        "echo $x > out/log",
        "echo ok | git status > out/log",
    ] {
        let output = f.cli().args(["run", "-c", code]).output()?;
        assert!(!output.status.success(), "{code}");
        assert!(output.stdout.is_empty());
        assert!(!path.join("out/log").exists());
    }
    assert_eq!(fs::read_to_string(path.join("data"))?, "original");
    Ok(())
}

#[test]
fn toml_replay_is_analysis_only() -> Result<()> {
    let f = Fixture::new()?;
    f.peer(&report("PROVED").to_string(), 0)?;
    let path = f.0.path();
    fs::write(
        path.join("rules.toml"),
        "read_allow = ['.']\nwrite_allow = ['out']",
    )?;
    fs::write(
        path.join("commands.jsonl"),
        r#"{"kind":"sh","source":"echo ok > out/log"}
{"kind":"py","source":"unknown()"}
"#,
    )?;
    let output = Command::new(env!("CARGO_BIN_EXE_proofbox"))
        .current_dir(path)
        .args([
            "replay",
            "commands.jsonl",
            "--policy",
            "rules.toml",
            "--checker",
        ])
        .arg(path.join("proofbox-check"))
        .output()?;
    assert_eq!(output.status.code(), Some(2));
    let lines = String::from_utf8(output.stdout)?
        .lines()
        .map(serde_json::from_str::<Value>)
        .collect::<Result<Vec<_>, _>>()?;
    assert_eq!(lines[0]["verdict"], "PROVED");
    assert_eq!(lines[1]["verdict"], "OPAQUE");
    assert!(!path.join("out/log").exists());
    Ok(())
}

#[test]
fn bounded_parsing_distinguishes_syntax_from_data() -> Result<()> {
    let f = Fixture::new()?;
    let literal = "/".repeat(500);
    let tree = f.ast("py", &format!("print('{literal}')"))?;
    assert_eq!(tree["stmts"][0]["expr"]["val"]["v"], literal);
    assert_eq!(
        f.ast("py", &"x = 1\n".repeat(100))?["stmts"][0]["op"],
        "opaque"
    );
    assert_eq!(f.ast("sh", &"if ".repeat(50))?["op"], "opaque");
    Ok(())
}

#[test]
fn policy_errors_stop_before_checking() -> Result<()> {
    let f = Fixture::new()?;
    f.peer(&report("PROVED").to_string(), 0)?;
    for invalid in [
        "write_alow: [out]",
        "read_allow: [../]",
        "write_allow: true",
    ] {
        fs::write(f.0.path().join("rules.yaml"), invalid)?;
        let output = f.cli().args(["check", "-c", "true"]).output()?;
        assert!(!output.status.success());
        assert!(output.stdout.is_empty());
    }
    Ok(())
}

#[test]
fn strict_replay_separates_opaque_syntax_from_checker_errors() -> Result<()> {
    let f = Fixture::new()?;
    fs::write(
        f.0.path().join("records.jsonl"),
        "{\"kind\":\"py\",\"source\":\"print(\"}\n{\"kind\":\"sh\",\"source\":\"echo ready\"}\n",
    )?;
    let replay = || {
        f.cli()
            .args(["replay", "--strict", "records.jsonl"])
            .output()
    };
    for reply in [None, Some("invalid")] {
        if let Some(body) = reply {
            f.peer(body, 0)?;
        }
        let out = replay()?;
        assert_eq!(out.status.code(), Some(1));
        assert!(String::from_utf8(out.stderr)?.contains("checker error at record 2"));
        let row: Value = serde_json::from_slice(&out.stdout)?;
        assert_eq!(row["verdict"], "OPAQUE");
    }
    f.peer(&report("VIOLATION").to_string(), 0)?;
    let out = replay()?;
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(String::from_utf8(out.stdout)?.lines().count(), 2);
    Ok(())
}

#[test]
fn observed_refusals_with_protocol_fixture() -> Result<()> {
    if Command::new("strace").arg("-V").output().is_err() {
        eprintln!("Skipping process observations because strace is unavailable");
        return Ok(());
    }
    let f = Fixture::new()?;
    f.peer(&report("PROVED").to_string(), 0)?;
    let traces = tempfile::Builder::new()
        .prefix("proofbox-observations-")
        .tempdir()?
        .keep();
    eprintln!("Process traces in {}", traces.display());
    let out = Command::new("python3")
        .args([
            "tests/redteam/refusals.py",
            "--proofbox",
            env!("CARGO_BIN_EXE_proofbox"),
            "--checker",
        ])
        .arg(f.0.path().join("proofbox-check"))
        .arg("--evidence")
        .arg(traces.join("observations"))
        .output()?;
    ensure!(out.status.success(), "{out:?}");
    let result: Value = serde_json::from_slice(&out.stdout)?;
    assert_eq!(result["control"], "proofbox run");
    assert_eq!(result["guarded"], 7);
    assert_eq!(result["passed"], result["total"]);
    Ok(())
}

#[test]
fn git_history_queries_preserve_literals() -> Result<()> {
    let f = Fixture::new()?;
    let ast = f.ast(
        "sh",
        "git log --reverse -3 --format='%h %s' -- docs src/main.rs > out/log",
    )?;
    assert_eq!(
        ast["args"],
        json!([
            {"lit":"log"}, {"lit":"--reverse"}, {"lit":"-3"}, {"lit":"--format=%h %s"},
            {"lit":"--"}, {"lit":"docs"}, {"lit":"src/main.rs"}
        ])
    );
    assert_eq!(ast["redirects"][0]["target"]["lit"], "out/log");
    for code in [
        "git log -1 --format=%cs -- docs/ir-schema.md",
        "git log --oneline",
        "git log --stat",
        "git log --oneline -3",
        "git log --format=%h",
        "git log HEAD~2",
        "git diff --numstat origin/main...HEAD",
        "git diff --stat origin/main HEAD -- src/main.rs",
        "git diff --cached --name-only",
        "git diff --cached --stat",
        "git show --name-only HEAD",
        "git show -s --format=%cs HEAD",
        "git show --stat --oneline HEAD",
        "git rev-parse --show-toplevel",
        // Object-store queries: search, tag report and object dump
        // all read only the repository state, so they keep their
        // literal patterns and paths like the other queries above.
        "git describe --always --dirty",
        "git describe --tags --long HEAD",
        "git grep -n 'openat2' -- src",
        "git grep -l 'read_allow'",
        "git grep -c 'ensure!' -- src",
        "git grep -n -F 'PROVED' -- tests",
        "git grep -n 'pub enum'",
        "git grep -n 'fn main'",
        "git grep -e 'derive(' -- src",
        "git grep -n HEAD -- src",
        "git grep -n 'fn ' -- src/main.rs",
        // Report-only flags (combined and long) and regex patterns
        // do not change the paths the checker reads.
        "git grep -h '^fn ' -- tests",
        "git grep -nh 'use .*::' -- src",
        "git grep -nF 'x+' -- data",
        "git grep --no-filename 'x+' -- data",
        "git grep --quiet -i 'pattern' -- src",
        "git grep -q 'fn '",
        "git grep -e '-leading' -- src",
        // A wildcard in the pattern is a regex, not a pathspec.
        "git grep -n '*.rs'",
        "git show HEAD",
        "git show -s HEAD",
        "git show HEAD:Cargo.toml",
        "git show --stat HEAD",
        // Branch, remote and tag listings read only `.git`; the
        // patterns are matched against ref names, not the tree.
        "git branch",
        "git branch --list",
        "git branch -a",
        "git branch --list 'feat/*'",
        "git branch --contains HEAD~1",
        "git branch --sort=-committerdate",
        "git branch --sort refname",
        "git branch -a --format='%(refname:short)'",
        "git branch -v",
        "git branch -vv",
        "git remote",
        "git remote -v",
        "git remote show -n origin",
        "git remote get-url origin",
        "git tag",
        "git tag --list",
        "git tag -l 'v1*'",
        "git tag --sort=-version:refname --column",
        "git tag --points-at HEAD",
        "git tag --format='%(refname:short)'",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "simple", "{code}");
    }
    for code in [
        "git log -0",
        "git log --format=%x",
        "git log --format=%s src",
        "git log --format=%s --",
        "git log --format=%cs -- ../docs",
        "git log --format=%h -- $file",
        "git log HEAD~",
        "git log HEAD~x",
        "git diff --stat HEAD -- ../x",
        "git diff --stat HEAD -- 'src/*'",
        "git diff --stat HEAD extra path",
        "git diff --cached HEAD",
        "git diff --numstat ...HEAD",
        "git diff --numstat main...v1...HEAD",
        "git diff --numstat main....HEAD",
        "git diff --stat main..v1 HEAD",
        "git diff --stat main HEAD extra",
        "git diff --stat main HEAD -- 'src/*'",
        "git show -s --format=%h HEAD extra",
        // Dynamic or file-writing variants of the queries above
        // stay opaque: a glob or positional path would change the
        // read set, `--no-index` escapes the repository, and extra
        // operands are not described by the model.
        "git grep --no-index 'fn ' src",
        "git grep -n",
        "git grep -e",
        "git grep -n 'fn ' -- ../src",
        "git grep -n 'fn ' src/*.rs",
        "git grep -z 'fn ' -- src",
        "git grep -n -e",
        "git grep --no-index -n 'fn '",
        "git grep -n 'fn ' -- 'src/*.rs'",
        "git describe --dirty HEAD extra",
        "git describe --dirty HEAD",
        "git describe HEAD -- src",
        "git show HEAD extra",
        "git show HEAD:src/*.rs",
        "git show --stat HEAD extra",
        "git show HEAD -- src",
        // Branch, remote and tag writes stay opaque: creating,
        // deleting or renaming a ref, or adding a remote, would
        // change `.git` state the checker does not model.
        "git branch new-feature",
        "git branch -D old-feature",
        "git branch -d old-feature",
        "git branch -m old new",
        "git branch -v new-feature",
        "git branch --list -x",
        "git branch --contains",
        "git branch --sort=unknown",
        "git branch --format=",
        "git branch --column",
        "git remote add origin https://example.invalid/repo.git",
        "git remote remove origin",
        "git remote rename origin upstream",
        "git remote set-url origin https://example.invalid/repo.git",
        "git remote show",
        "git remote show -n",
        "git remote show -n origin extra",
        // Without `-n`, `show` connects to the remote.
        "git remote show origin",
        "git remote show origin HEAD~1",
        "git tag v1.0.0",
        "git tag -d v1.0.0",
        "git tag -a v1.0.0 -m 'release'",
        "git tag -l -x",
        "git config user.name 'x'",
        "git config --local user.name 'x'",
        "git config --get user.name",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn awk_reports_preserve_program_and_input_order() -> Result<()> {
    let f = Fixture::new()?;
    let source = "NR > 1 { total += $3 } END { print total }";
    let ast = f.ast("sh", &format!("awk '{source}' a b | wc -l"))?;
    assert_eq!(
        ast["left"]["args"],
        json!([{"lit":source},{"lit":"a"},{"lit":"b"}])
    );
    for code in [
        "awk '{print}'",
        "awk 'NF {print $10}' data",
        "awk '{n += $1} END {print n}' data",
        "awk 'NF {n++} END {print n}' data",
        "awk 'length > max {max=length} END {print max}' data",
        "awk 'NR>1 {count++} END {print count}' data",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "simple", "{code}");
    }
    for code in [
        "awk 'NF {n++}' data",
        "awk 'NF {n++} END {print total}' data",
        "awk 'NF {n++} END {print n} extra' data",
        "awk '{print $2} {print $3}' data",
        "awk '{print $1,$2}' data",
        "awk 'NR> {print $3}' data",
        "awk '{print $}' data",
        "awk '{print $1}' n=3 data",
        "awk '{print $3}' $data",
        "awk 'length > n {max=length} END {print max}' data",
        "awk '{print $1}\n' data",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn awk_field_separator_and_last_field_preserve_order() -> Result<()> {
    let f = Fixture::new()?;
    for (code, args) in [
        (
            "awk -F, 'NR>1 {n+=$2} END {print n}' out/functions.csv",
            json!([{"lit": "-F,"}, {"lit": "NR>1 {n+=$2} END {print n}"},
                   {"lit": "out/functions.csv"}]),
        ),
        (
            "awk -F . '{print $NF}' data",
            json!([{"lit": "-F"}, {"lit": "."}, {"lit": "{print $NF}"},
                   {"lit": "data"}]),
        ),
        (
            "awk -F. '{print $NF}' data",
            json!([{"lit": "-F."}, {"lit": "{print $NF}"}, {"lit": "data"}]),
        ),
    ] {
        let ast = f.ast("sh", code)?;
        assert_eq!(ast["op"], "simple", "{code}");
        assert_eq!(ast["args"], args, "{code}");
    }
    for code in [
        "awk -F,, '{print $1}' data",
        "awk -F ' ' '{print $1}' data",
        "awk -F",
        "awk -F,",
        "awk '{print $1}' -F, data",
        "awk -v x=1 '{print $1}' data",
        "awk -f script data",
        "awk --field-separator=, '{print $1}' data",
        "awk '{print $1,$NF}' data",
        "awk '{print $1} END {print $NF}' data",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn find_predicates_preserve_order_and_refuse_actions() -> Result<()> {
    let f = Fixture::new()?;
    for code in [
        "find .",
        "find . -print",
        "find . -name '*.log'",
        "find . -type f -name '*.log' -print",
        "find src -maxdepth 2 -type f -name '*.rs'",
        "find . -iname '*.txt' -size +1k -mtime -7 -print",
        "find . -delete",
        "find . -type f -delete",
        "find . -name '*.tmp' -delete",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "simple", "{code}");
    }
    for code in [
        "find . -exec rm {} ;",
        "find . -execdir rm {} ;",
        "find . -ok rm {} +",
        "find . -fprintf out %p",
        "find . -fls out",
        "find . -fprint0 out",
        "find . -name",
        "find . -type",
        "find . -unknown",
        "find . -print extra",
        "find",
        "find -name x",
        "find '!' -name keep -delete",
        "find '(' -name keep",
        "find . -name x -o -print",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn analysis_only_reports_stop_before_output_creation() -> Result<()> {
    let f = Fixture::new()?;
    f.peer(&report("PROVED").to_string(), 0)?;
    for code in [
        "git log -1 --format=%h -- src > out/log",
        "git log --first-parent --format='%h %cs %s' > out/log",
        "git rev-list --count d02beb2..HEAD | wc -c > out/log",
        "sed -n '2,4p' data",
        "sed -n '/start/,/end/p' data > out/log",
        "find . -type f -name '*.log' -print > out/log",
        "find . -delete",
        "awk '/start/,/end/' data > out/log",
        "echo sample | sed 's/^ *sample//' > out/log",
        "awk 'NF {count++} END {print count}' data > out/log",
        "awk 'NF {print NF}' data >> out/log",
        "awk 'length > 80 {print FNR, length}' data >> out/log",
        "sed -n '/^#/p' data >> out/log",
        "awk '/^## Results/,/^## References/' data > out/log",
        "git rev-list --count HEAD > out/log",
        "git ls-tree -r --name-only HEAD > out/log",
        "git ls-files 'docs/*.md' | wc -l > out/log",
        "git --version > out/log",
    ] {
        let output = f.cli().args(["run", "-c", code]).output()?;
        assert_eq!(output.status.code(), Some(1));
        assert_eq!(
            String::from_utf8(output.stderr)?.trim(),
            "Error: unsupported native invocation"
        );
        assert!(output.stdout.is_empty());
        assert!(!f.0.path().join("out/log").exists());
    }
    Ok(())
}

#[test]
fn python_text_reports_retain_receiver_effects() -> Result<()> {
    let f = Fixture::new()?;
    let ast = f.ast(
        "py",
        "from pathlib import Path\nprint(Path('data').read_text().splitlines()[0])",
    )?;
    let read = json!({"e":"path_read", "path":{"e":"lit_str", "v":"data"}});
    assert_eq!(
        ast["stmts"][1]["expr"],
        json!({"e":"stdout","val":{"e":"call_pure","args":[
            {"e":"call_pure","args":[read]}, {"e":"lit_other"}
        ]}})
    );
    let ast = f.ast("py", "body = open('data').read()\nprint(len(body.split()))")?;
    assert_eq!(
        ast["stmts"][0]["expr"],
        json!({
            "e":"open","mode":"r","path":{"e":"lit_str","v":"data"}
        })
    );
    assert_eq!(
        ast["stmts"][1]["expr"]["val"],
        json!({"e":"call_pure","args":[
            {"e":"call_pure","args":[{"e":"var","name":"body"}]}
        ]})
    );
    let ast = f.ast("py", "import os\nprint(os.getenv('LABELS').split(','))")?;
    assert_eq!(
        ast["stmts"][1]["expr"]["val"]["args"],
        json!([
            {"e":"env_read","key":{"e":"lit_str","v":"LABELS"}},
            {"e":"lit_str","v":","}
        ])
    );
    Ok(())
}

#[test]
fn python_json_reports_match_embedded_queries() -> Result<()> {
    let f = Fixture::new()?;
    let code = r#"import json; print(json.load(open("data", "rb"))["items"][0]["name"])"#;
    let ast = f.ast("py", code)?;
    assert_eq!(
        f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
        ast
    );
    let input = json!({"e":"open","path":{"e":"lit_str","v":"data"},"mode":"rb"});
    let mut expected = json!({"e":"call_pure","args":[input]});
    for key in [
        json!({"e":"lit_str","v":"items"}),
        json!({"e":"lit_other"}),
        json!({"e":"lit_str","v":"name"}),
    ] {
        expected = json!({"e":"call_pure","args":[expected,key]});
    }
    assert_eq!(
        ast["stmts"][1]["expr"],
        json!({"e":"stdout","val":expected})
    );
    Ok(())
}

#[test]
fn unsupported_python_reports_reject_the_whole_program() -> Result<()> {
    let f = Fixture::new()?;
    for expr in [
        "body.split(',', 1, 2)",
        "body.split(sep=',')",
        "body.splitlines(True, False)",
        "body.splitlines(keepends=True)",
        "unknown().split()",
        "json.load(stream)",
        "json.load(open('data', 'w'))",
        "json.load(open('data', 'a'))",
        "json.load(open('data', encoding=open('enc').read()))",
        "json.load(open('data').read())",
        "json.load(open('data'), hook)",
    ] {
        let tree = f.ast("py", &format!("import json\nprint({expr})"))?;
        let stmts = &tree["stmts"];
        assert_eq!(stmts[0]["op"], "opaque", "{expr}");
        assert_eq!(stmts[0]["line"], 2);
        assert!(stmts.get(1).is_none());
    }
    // A non-slice subscript decides through the generic `call_pure`
    // rule, so a named key, a boolean, a negative index or a tuple
    // key reach the checker instead of going opaque.
    for expr in ["items[key]", "items[True]", "items[-1]", "items[0, 1]"] {
        let tree = f.ast("py", &format!("import json\nprint({expr})"))?;
        assert_ne!(tree["stmts"][0]["op"], "opaque", "{expr}");
    }
    assert_eq!(
        f.ast("sh", "python3 -c 'print(items[key])'")?["embedded_py"]["stmts"][0]["expr"]["e"],
        "stdout"
    );
    Ok(())
}

#[test]
fn python_reports_have_no_native_lowering() -> Result<()> {
    let f = Fixture::new()?;
    f.peer(&report("PROVED").to_string(), 0)?;
    for source in [
        r#"print("first second".split()[0])"#,
        r#"print("label", "literal")"#,
        r#"print(set(row["source"] for row in rows))"#,
        r#"print(sorted(set(open("data"))))"#,
        r#"print(sorted({x.split("/")[0] for x in files}))"#,
        r#"from collections import Counter; print(Counter(x.split("/")[0] for x in open("data")))"#,
        r#"from collections import Counter; print(Counter(open("data").read().lower().split()).most_common(5))"#,
        r#"print(len(set(open("data")) - set(open("reference"))))"#,
        r#"print(open("data","rb").read() == open("reference","rb").read())"#,
        r#"from pathlib import Path; print(Path("data").samefile("reference"))"#,
        r#"import os; print(os.path.getsize("data"))"#,
        r#"import json; from pathlib import Path; print(json.dumps({"key": Path("data").read_text().strip()}))"#,
        r#"import csv; rows = csv.DictReader(open("data")); print(min(rows, key=lambda r: float(r["native"])))"#,
        r#"print(sum("x" in r["source"] for r in rows))"#,
        r#"print(open("data").readline())"#,
        r#"with open("data") as f: print(f.readline())"#,
        r#"with open("out/data","a") as f: f.write("done")"#,
        r#"import json
rows = json.load(open("data"))
with open("out/data","w") as f: json.dump(rows,f,indent=2)"#,
        r#"print(open("data").read().count("~~~") // 2)"#,
        r#"import ast; tree = ast.parse(open("data").read()); print([n.name for n in ast.walk(tree) if isinstance(n, ast.FunctionDef)])"#,
        r#"import statistics; print(statistics.median(samples[settings["warmups"]:]))"#,
        r#"import statistics; print(statistics.median(float(r[0]) for r in rows))"#,
        r#"print("rows", len(open("data").read()), sep=",")"#,
        r#"print(sum(1 for x in open("data")))"#,
        r#"print(all(x.strip() for x in open("data")))"#,
        r#"print("first".splitlines())"#,
        r#"print(open("data").read().splitlines()[:5])"#,
        r#"import statistics; print(statistics.quantiles(counts, n=10))"#,
        r#"import sys; print(sys.version)"#,
        r#"print(sum(map(int, open("data"))))"#,
        r#"print(sorted(open("data"), key=int))"#,
        r#"import tomllib; print(tomllib.load(open("file","rb")))"#,
        r#"import re; print(re.findall("a","data",re.MULTILINE))"#,
        r#"import csv; print(list(csv.reader(open("data"))))"#,
        r#"import json; print([json.loads(x) for x in open("data")])"#,
    ] {
        let shell = format!("python3 -c '{source}' > out/log");
        let py = f.ast("py", source)?;
        let expected = if py["stmts"][0]["expr"]["e"] == "stdout" {
            "Error: expected a literal print argument"
        } else {
            "Error: unsupported native Python statement"
        };
        assert_eq!(f.ast("sh", &shell)?["embedded_py"], py);
        for (kind, code) in [("py", source), ("sh", shell.as_str())] {
            let out = f.cli().args(["run", "--lang", kind, "-c", code]).output()?;
            assert_eq!(out.status.code(), Some(1));
            assert_eq!(String::from_utf8(out.stderr)?.trim(), expected, "{code}");
            assert!(out.stdout.is_empty());
            assert!(!f.0.path().join("out/data").exists());
            assert!(!f.0.path().join("out/log").exists());
        }
    }
    Ok(())
}
