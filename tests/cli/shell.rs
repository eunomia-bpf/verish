use super::{Fixture, Result, Value, fs, json, report};
#[test]
fn backslash_newline_continuations_join_words() -> Result<()> {
    let f = Fixture::new()?;
    // A continuation inside a word joins its halves into one word.
    let tree = f.ast("sh", "echo foo\\\nbar")?;
    assert_eq!(tree["op"], "simple");
    assert_eq!(tree["args"], json!([{"lit": "foobar"}]));
    // Between tokens it separates nothing: the wrapped pipeline is
    // the same tree as the joined source.
    let tree = f.ast("sh", "cat data \\\n| grep needle")?;
    assert_eq!(tree["op"], "pipe");
    assert_eq!(tree["left"]["cmd"], json!({"lit": "cat"}));
    assert_eq!(tree["right"]["cmd"], json!({"lit": "grep"}));
    // Inside double quotes the pair is removed as well.
    let tree = f.ast("sh", "echo \"a\\\nb\"")?;
    assert_eq!(tree["args"], json!([{"lit": "ab"}]));
    // A continuation can split a command name, a keyword boundary,
    // and an assignment value alike.
    let tree = f.ast("sh", "ec\\\nho done")?;
    assert_eq!(tree["cmd"], json!({"lit": "echo"}));
    let tree = f.ast("sh", "if cat data; then echo \\\nyes; fi")?;
    assert_eq!(tree["op"], "if_else");
    assert_eq!(tree["then_branch"]["args"], json!([{"lit": "yes"}]));
    let tree = f.ast("sh", "x=fo\\\no echo $x")?;
    assert_eq!(tree["env_assigns"], json!([["x", {"lit": "foo"}]]));
    // A continuation between `$` and the name is removed too.
    // So is one inside the name: `$f\<newline>o` is `$fo`.
    for code in ["cat $f\\\no", "cat $\\\nf\\\n\\\no\\\n"] {
        let code = format!("for f in a; do for fo in b; do {code}; done; done");
        let tree = f.ast("sh", &code)?;
        assert_eq!(
            tree["body"]["body"]["args"],
            json!([{"split": {"var": "fo"}}]),
            "{code}"
        );
    }
    let tree = f.ast("sh", "echo $\\\nHOME")?;
    assert_eq!(tree["args"], json!([{"split": {"var": "HOME"}}]));
    // Single quotes keep the backslash-newline literal, as in Bash.
    let tree = f.ast("sh", "echo 'a\\\nb'")?;
    assert_eq!(tree["args"], json!([{"lit": "a\\\nb"}]));
    // A trailing backslash with no newline is still a refusal.
    assert_eq!(f.ast("sh", "echo foo\\")?["op"], "opaque");
    assert_eq!(f.ast("sh", "echo foo\\")?["reason"], "unfinished escape");
    Ok(())
}

#[test]
fn comments_terminate_the_line_and_mid_word_hash_is_literal() -> Result<()> {
    let f = Fixture::new()?;
    // A `#` at a word boundary discards the rest of the line, so the
    // AST is exactly the uncommented program's AST.
    let tree = f.ast("sh", "echo hi # comment")?;
    assert_eq!(tree["op"], "simple");
    assert_eq!(tree["cmd"], json!({"lit": "echo"}));
    assert_eq!(tree["args"], json!([{"lit": "hi"}]));
    assert_eq!(
        f.ast("sh", "grep -n foo file.txt # search")?,
        f.ast("sh", "grep -n foo file.txt")?
    );
    // A comment still separates the lines it ends: the command after
    // the newline is a sequence element, not an argument.
    let tree = f.ast("sh", "echo one # first\necho two")?;
    assert_eq!(tree["op"], "seq");
    assert_eq!(tree["right"]["args"], json!([{"lit": "two"}]));
    // Comments after operators and on their own lines behave the same.
    assert_eq!(
        f.ast("sh", "cat data; # between\necho done")?,
        f.ast("sh", "cat data; echo done")?
    );
    assert_eq!(f.ast("sh", "# header\ncat data")?, f.ast("sh", "cat data")?);
    assert_eq!(
        f.ast("sh", "cat data | # pipe\ngrep needle")?,
        f.ast("sh", "cat data | grep needle")?
    );
    assert_eq!(
        f.ast("sh", "echo a && # and\necho b")?,
        f.ast("sh", "echo a && echo b")?
    );
    // A trailing comment with no newline still ends the program.
    assert_eq!(
        f.ast("sh", "cat data # trailing")?,
        f.ast("sh", "cat data")?
    );
    // Comments inside compound commands discard only their own line.
    assert_eq!(
        f.ast("sh", "if cat data; then # check\necho yes; fi")?,
        f.ast("sh", "if cat data; then echo yes; fi")?
    );
    assert_eq!(
        f.ast("sh", "for x in a b; do # items\necho $x; done")?,
        f.ast("sh", "for x in a b; do echo $x; done")?
    );
    // A `#` inside `${...}` stays structural, not a comment.
    assert_eq!(
        f.ast("sh", "echo ${x#pat} # tail")?,
        f.ast("sh", "echo ${x#pat}")?
    );
    // A mid-word `#` is literal text, and a quoted `#` is never a
    // comment. Escaped `\#` stays literal too.
    let tree = f.ast("sh", "echo a#b foo#bar.txt")?;
    assert_eq!(
        tree["args"],
        json!([{"lit": "a#b"}, {"lit": "foo#bar.txt"}])
    );
    let tree = f.ast("sh", "echo '#not comment' \"also#not\"")?;
    assert_eq!(
        tree["args"],
        json!([{"lit": "#not comment"}, {"lit": "also#not"}])
    );
    let tree = f.ast("sh", r"echo a\#b")?;
    assert_eq!(tree["args"], json!([{"lit": "a#b"}]));
    // A comment-only program has no command, as a blank line does.
    for code in ["# only a comment", "# comment\n# another", "#"] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn while_and_until_preserve_condition_and_body() -> Result<()> {
    let f = Fixture::new()?;
    let tree = f.ast("sh", "while grep -q needle data; do cat data; done")?;
    assert_eq!(tree["op"], "while_do");
    assert_eq!(tree["cond"]["op"], "simple");
    assert_eq!(tree["cond"]["cmd"], json!({"lit": "grep"}));
    assert_eq!(tree["body"]["op"], "simple");
    assert_eq!(tree["body"]["cmd"], json!({"lit": "cat"}));
    // `until` negates only the condition's exit status.
    let tree = f.ast("sh", "until grep -q needle data; do cat data; done")?;
    assert_eq!(tree["op"], "while_do");
    assert_eq!(tree["cond"]["op"], "neg");
    assert_eq!(tree["cond"]["child"]["cmd"], json!({"lit": "grep"}));
    assert_eq!(tree["body"]["cmd"], json!({"lit": "cat"}));
    // Loops nest and compose with sequences.
    let tree = f.ast(
        "sh",
        "while grep -q a data; do while grep -q b data; do cat data; done; done; echo done",
    )?;
    assert_eq!(tree["op"], "seq");
    assert_eq!(tree["left"]["op"], "while_do");
    assert_eq!(tree["left"]["body"]["op"], "while_do");
    // A `do` body and a `done` inside a string are ordinary words.
    let tree = f.ast("sh", "while grep -q 'do' data; do echo done; done")?;
    assert_eq!(tree["op"], "while_do");
    for code in [
        "while",
        "while grep -q needle data",
        "while grep -q needle data; do cat data",
        "while grep -q needle data; cat data; done",
        "until grep -q needle data; do",
        "while grep -q needle data; do done",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn break_and_continue_lower_to_inert_true_inside_loops() -> Result<()> {
    let f = Fixture::new()?;
    // Inside a loop, `break` and `continue` only steer the iteration
    // the checker already evaluates once, and name no file, so both
    // lower to the inert `true` command.
    for code in [
        "for f in a b; do break; done",
        "for f in a b; do continue; done",
        "while grep -q needle data; do break; done",
        "until grep -q needle data; do continue; done",
        "for ((i=0;i<3;i++)); do break; done",
        "select f in a b; do continue; done",
        "for f in a; do if test -n \"$f\"; then break; fi; done",
    ] {
        let tree = f.ast("sh", code)?;
        assert_ne!(tree["op"], "opaque", "{code}");
        let body = &tree["body"];
        let leaf = if body["op"] == "simple" {
            body.clone()
        } else {
            body["then_branch"].clone()
        };
        assert_eq!(leaf["op"], "simple", "{code}");
        assert_eq!(leaf["cmd"], json!({"lit": "true"}), "{code}");
        assert_eq!(leaf["args"], json!([]), "{code}");
    }
    // A level steers that many enclosing loops; `1` is the bare form.
    for code in [
        "for f in a; do for g in b; do break 2; done; done",
        "for f in a; do continue 1; done",
    ] {
        let tree = f.ast("sh", code)?;
        assert_ne!(tree["op"], "opaque", "{code}");
    }
    // A redirect on the form keeps its write.
    let tree = f.ast("sh", "for f in a; do break > out/log; done")?;
    assert_eq!(tree["body"]["cmd"], json!({"lit": "true"}));
    assert_eq!(tree["body"]["redirects"][0]["kind"], "out");
    assert_eq!(
        tree["body"]["redirects"][0]["target"],
        json!({"lit": "out/log"})
    );
    // Outside every loop, a bad level, a second word or a dynamic
    // word stays opaque, as does a form in a subshell's own sequence.
    for code in [
        "break",
        "continue",
        "if true; then break; fi",
        "for f in a; do break 0; done",
        "for f in a; do break -1; done",
        "for f in a; do break x; done",
        "for f in a; do break 1 2; done",
        "for f in a; do break $n; done",
        "for f in a; do (break); done",
        // A function body runs where it is called, not in the loop
        // holding its definition, so its `break` has no loop.
        "for f in a; do g() { break; }; done; g",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    // A `break` in a function body is refused wherever the function
    // is called, since the body is parsed outside every loop.
    assert_eq!(
        f.ast("sh", "g() { break; }; for f in a; do g; done")?["op"],
        "opaque"
    );
    // No native lowering for a loop with `break` in it.
    f.peer(&report("PROVED").to_string(), 0)?;
    let out = f
        .cli()
        .args(["run", "-c", "for f in a; do break; done"])
        .output()?;
    assert_eq!(out.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(stderr.contains("unsupported native"), "stderr: {stderr}");
    Ok(())
}

#[test]
fn exit_and_return_lower_to_inert_true() -> Result<()> {
    let f = Fixture::new()?;
    // `exit` and `return` only set the exit status and name no
    // file, so bare and single-decimal-status forms lower to the
    // inert `true` command, wherever they appear.
    for code in ["exit", "return", "exit 1", "return 0", "exit 255"] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
        assert_eq!(tree["cmd"], json!({"lit": "true"}), "{code}");
        assert_eq!(tree["args"], json!([]), "{code}");
    }
    // Effects around an `exit` are preserved on both sides: the
    // sequence still evaluates the command Bash would skip.
    let tree = f.ast("sh", "cat a; exit 1; cat b")?;
    assert_eq!(tree["op"], "seq");
    assert_eq!(tree["left"]["left"]["cmd"], json!({"lit": "cat"}));
    assert_eq!(tree["left"]["right"]["cmd"], json!({"lit": "true"}));
    assert_eq!(tree["right"]["cmd"], json!({"lit": "cat"}));
    // An `exit` in a loop body keeps the body around it.
    let tree = f.ast("sh", "for f in a b; do cat $f; exit; done")?;
    assert_eq!(tree["op"], "for_in");
    assert_eq!(tree["body"]["op"], "seq");
    assert_eq!(tree["body"]["left"]["cmd"], json!({"lit": "cat"}));
    assert_eq!(tree["body"]["right"]["cmd"], json!({"lit": "true"}));
    // A redirect on the form keeps its write.
    let tree = f.ast("sh", "exit 1 > out/log")?;
    assert_eq!(tree["cmd"], json!({"lit": "true"}));
    assert_eq!(tree["redirects"][0]["kind"], "out");
    assert_eq!(tree["redirects"][0]["target"], json!({"lit": "out/log"}));
    // A lookalike name is an ordinary command, not the builtin.
    assert_eq!(f.ast("sh", "exitx")?["op"], "opaque");
    // A second status, a non-decimal, negative or dynamic status,
    // or an assignment before the word stays opaque.
    for code in [
        "exit 1 2",
        "exit -1",
        "exit 1x",
        "exit $n",
        "exit ''",
        "FOO=bar exit",
        "return 1 2",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn select_desugars_to_for_in_with_an_empty_binding() -> Result<()> {
    let f = Fixture::new()?;
    // `select` is a `for` over the listed words, plus one run with
    // the name bound to the empty literal, for a reply that names
    // no word. The body sees the same bindings a `for` body sees.
    let tree = f.ast("sh", "select f in a b; do echo \"$f\"; done")?;
    assert_eq!(tree["op"], "for_in");
    assert_eq!(tree["var"], "f");
    assert_eq!(
        tree["items"],
        json!([{"lit": "a"}, {"lit": "b"}, {"lit": ""}])
    );
    assert_eq!(tree["body"]["op"], "simple");
    assert_eq!(tree["body"]["cmd"], json!({"lit": "echo"}));
    // A quoted word is one literal item, and the body may nest.
    let tree = f.ast(
        "sh",
        "select f in 'x y' z; do if test -n \"$f\"; then echo \"$f\"; fi; done",
    )?;
    assert_eq!(tree["op"], "for_in");
    assert_eq!(
        tree["items"],
        json!([{"lit": "x y"}, {"lit": "z"}, {"lit": ""}])
    );
    assert_eq!(tree["body"]["op"], "if_else");
    // A `select` may be a function body.
    let tree = f.ast("sh", "pick() select f in a; do echo \"$f\"; done; pick")?;
    assert_eq!(tree["right"]["op"], "for_in");
    assert_eq!(tree["right"]["items"], json!([{"lit": "a"}, {"lit": ""}]));
    // A `select` without `in`, or with no words after `in`, lists
    // the shell functions, which are not literal words.
    for code in [
        "select f; do echo \"$f\"; done",
        "select f in; do echo \"$f\"; done",
        "select f in ; do echo \"$f\"; done",
        "select 1 in a; do echo x; done",
        "select f in a",
        "select f in a; do echo \"$f\"",
        "select f in a; echo \"$f\"; done",
        "select f in a b; do cat $f",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn arithmetic_commands_and_c_style_for_loops_lower_to_inert_forms() -> Result<()> {
    let f = Fixture::new()?;
    // A standalone `(( expr ))` updates only shell variables, so it
    // lowers to the inert `true` command.
    let tree = f.ast("sh", "((i++)); cat data")?;
    assert_eq!(tree["op"], "seq");
    assert_eq!(tree["left"]["op"], "simple");
    assert_eq!(tree["left"]["cmd"], json!({"lit": "true"}));
    assert_eq!(tree["left"]["args"], json!([]));
    assert_eq!(tree["right"]["cmd"], json!({"lit": "cat"}));
    // Assignments, comparisons, shifts and ternaries share the one
    // generic arithmetic rule; none of them opens a file.
    for code in [
        "((x = 1 + 2 * 3))",
        "((x += 1 << 2))",
        "((x > 0 ? 1 : 0))",
        "(( 2 ** 3 ))",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "simple", "{code}");
        assert_eq!(f.ast("sh", code)?["cmd"], json!({"lit": "true"}), "{code}");
    }
    // A redirect on an arithmetic command keeps its write.
    let tree = f.ast("sh", "((x)) > out/log")?;
    assert_eq!(tree["cmd"], json!({"lit": "true"}));
    assert_eq!(tree["redirects"][0]["kind"], "out");
    assert_eq!(tree["redirects"][0]["target"], json!({"lit": "out/log"}));
    // `for ((init; cond; incr))` is a `whileDo` with an inert
    // condition, so the body is evaluated once by the checker.
    let tree = f.ast("sh", "for ((i=0;i<3;i++)); do cat data; done")?;
    assert_eq!(tree["op"], "while_do");
    assert_eq!(tree["cond"]["op"], "simple");
    assert_eq!(tree["cond"]["cmd"], json!({"lit": "true"}));
    assert_eq!(tree["body"]["cmd"], json!({"lit": "cat"}));
    // Empty clauses are allowed, and `do` may follow on the same line.
    let tree = f.ast("sh", "for ((i=0;;i++)) do cat data; done")?;
    assert_eq!(tree["op"], "while_do");
    assert_eq!(tree["body"]["cmd"], json!({"lit": "cat"}));
    // A malformed form stays opaque.
    for code in [
        "((x",
        "(( ))",
        "(( 1 + ))",
        "(( \"x\" ))",
        "((x = $y))",
        "((i++)) extra",
        "for ((i=0;i<3)); do cat data; done",
        "for ((i=0;i<3;i++)); cat data; done",
        "for ((i=0;i<3;i++)); do cat data",
        // Arithmetic can change a loop variable, and it evaluates the
        // text of its value, where an index can run a command.
        "for f in data; do ((f=1)); cat $f; done",
        "for f in 'a[$(cat data)]'; do ((f)); done",
        "for f in data; do for ((f=1;f<2;f++)); do true; done; cat $f; done",
        "((f++)); for f in data; do cat $f; done",
        "count() { ((f++)); }; for f in data; do count; cat $f; done",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn if_without_else_and_elif_desugar_to_nested_if_else() -> Result<()> {
    let f = Fixture::new()?;
    // `if C; then T; fi` lowers the omitted `else` to the inert `true`.
    let tree = f.ast("sh", "if cat data; then echo yes; fi")?;
    assert_eq!(tree["op"], "if_else");
    assert_eq!(tree["cond"]["cmd"], json!({"lit": "cat"}));
    assert_eq!(tree["then_branch"]["cmd"], json!({"lit": "echo"}));
    assert_eq!(tree["else_branch"]["op"], "simple");
    assert_eq!(tree["else_branch"]["cmd"], json!({"lit": "true"}));
    assert_eq!(tree["else_branch"]["args"], json!([]));
    // `elif` nests in the else branch; a chain with a final `else`
    // keeps that else at the innermost level.
    let tree = f.ast(
        "sh",
        "if cat a; then echo one; elif cat b; then echo two; else echo three; fi",
    )?;
    assert_eq!(tree["op"], "if_else");
    assert_eq!(tree["else_branch"]["op"], "if_else");
    assert_eq!(tree["else_branch"]["cond"]["cmd"], json!({"lit": "cat"}));
    assert_eq!(
        tree["else_branch"]["then_branch"]["cmd"],
        json!({"lit": "echo"})
    );
    assert_eq!(
        tree["else_branch"]["else_branch"]["cmd"],
        json!({"lit": "echo"})
    );
    // An `elif` chain with no final `else` ends in the inert `true`.
    let tree = f.ast(
        "sh",
        "if cat a; then echo one; elif cat b; then echo two; fi",
    )?;
    assert_eq!(tree["else_branch"]["op"], "if_else");
    assert_eq!(
        tree["else_branch"]["else_branch"]["cmd"],
        json!({"lit": "true"})
    );
    // A multi-command then branch keeps its sequence.
    let tree = f.ast("sh", "if cat a; then echo one; cat b; fi")?;
    assert_eq!(tree["then_branch"]["op"], "seq");
    // Malformed forms stay opaque: missing `fi`, `else` after `fi`,
    // `elif` with no `then`, and a missing condition.
    for code in [
        "if cat a; then echo one",
        "if cat a; then echo one; fi; else echo two; fi",
        "if cat a; then echo one; elif cat b; echo two; fi",
        "if; then echo one; fi",
        "if cat a; then echo one; else",
        "if cat a; then echo one; elif; then echo two; fi",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}
#[test]
fn negation_preserves_the_pipeline_and_refuses_bare_and_argument_forms() -> Result<()> {
    let f = Fixture::new()?;
    let tree = f.ast("sh", "! grep -q needle data")?;
    assert_eq!(tree["op"], "neg");
    assert_eq!(tree["child"]["op"], "simple");
    assert_eq!(tree["child"]["cmd"], json!({"lit": "grep"}));
    assert_eq!(
        tree["child"]["args"],
        json!([{"lit": "-q"}, {"lit": "needle"}, {"lit": "data"}])
    );
    // Negation binds to the whole pipeline that follows it.
    let tree = f.ast("sh", "! cat data | grep needle")?;
    assert_eq!(tree["op"], "neg");
    assert_eq!(tree["child"]["op"], "pipe");
    // Repeated negation nests; `!!` alone is one word, not negation.
    let tree = f.ast("sh", "! ! cat data")?;
    assert_eq!(tree["op"], "neg");
    assert_eq!(tree["child"]["op"], "neg");
    assert_eq!(tree["child"]["child"]["cmd"], json!({"lit": "cat"}));
    // Negation still composes with &&. The checker refuses a negated cd.
    let tree = f.ast("sh", "! cd sub && cat data")?;
    assert_eq!(tree["op"], "and");
    assert_eq!(tree["left"]["op"], "neg");
    assert_eq!(tree["left"]["child"]["cmd"], json!({"lit": "cd"}));
    for code in [
        "!",
        "!; cat data",
        "echo !x",
        "cat [!x]",
        "!! cat data",
        "! $cmd data",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}
#[test]
fn cd_preserves_one_literal_directory_and_refuses_other_shapes() -> Result<()> {
    let f = Fixture::new()?;
    let tree = f.ast("sh", "cd sub; cat data")?;
    assert_eq!(tree["op"], "seq");
    assert_eq!(tree["left"]["cmd"], json!({"lit": "cd"}));
    assert_eq!(tree["left"]["args"], json!([{"lit": "sub"}]));
    assert_eq!(tree["right"]["cmd"], json!({"lit": "cat"}));
    for code in [
        "cd",
        "cd ''",
        "cd a b",
        "cd $dir",
        "cd sub > out/log",
        "cd sub 2>out/err",
        "cd sub 2>&1",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn pushd_threads_like_cd_and_popd_stays_opaque() -> Result<()> {
    let f = Fixture::new()?;
    // `pushd DIR` moves the current directory like `cd DIR`; the
    // stack entry it pushes is never read back, so the next
    // command is decided from the pushed directory.
    let tree = f.ast("sh", "pushd sub && cat data")?;
    assert_eq!(tree["op"], "and");
    assert_eq!(tree["left"]["cmd"], json!({"lit": "pushd"}));
    assert_eq!(tree["left"]["args"], json!([{"lit": "sub"}]));
    assert_eq!(tree["right"]["cmd"], json!({"lit": "cat"}));
    assert_ne!(f.ast("sh", "pushd sub; cat data")?["op"], "opaque");
    for code in [
        // No argument duplicates the stack top, and `+N`/`-N`
        // select a stack entry by depth: neither directory is
        // modeled.
        "pushd",
        "pushd +1",
        "pushd -1",
        "pushd -n sub",
        // A failed `pushd` leaves the directory unchanged, so a
        // plain sequence does not know the directory of the next
        // command.
        "pushd ''",
        "pushd a b",
        "pushd $dir",
        "pushd sub > out/log",
        "pushd sub 2>out/err",
        "pushd sub 2>&1",
        // `popd` pops the stack, whose depth is not modeled.
        "popd",
        "popd 1",
        "popd -n",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn test_operands_accept_parameter_expansions_for_the_checker() -> Result<()> {
    let f = Fixture::new()?;
    // Every expansion shape the checker decides from the bound
    // environment is a single operand: quoted forms keep their
    // bare shape, unquoted forms keep their `Split` wrapper, and
    // the same holds inside `[[ ]]` and a `case` subject, which
    // desugar to `test` conditions. An assign-default of an
    // ordinary name is kept; one writing a loop variable, `IFS`,
    // a special variable or an arithmetic name stays opaque
    // through the existing gate.
    for (code, args) in [
        (
            "test \"${x:-b}\" = a",
            json!([default_word("x", true, true, json!({"lit": "b"})), {"lit": "="}, {"lit": "a"}]),
        ),
        (
            "test -z ${x:-b}",
            json!([{"lit": "-z"}, {"split": default_word("x", true, true, json!({"lit": "b"}))}]),
        ),
        (
            "test -f ${x:-b}",
            json!([{"lit": "-f"}, {"split": default_word("x", true, true, json!({"lit": "b"}))}]),
        ),
        (
            "test ${f:=data} = data",
            json!([{"split": assign_word("f", true, json!({"lit": "data"}))}, {"lit": "="}, {"lit": "data"}]),
        ),
        (
            "test \"${x:?missing}\" = a",
            json!([error_word("x", true, json!({"lit": "missing"})), {"lit": "="}, {"lit": "a"}]),
        ),
        (
            "test ${x#pre} = a",
            json!([{"split": trim_word("x", true, false, "pre")}, {"lit": "="}, {"lit": "a"}]),
        ),
        (
            "test ${x/a/b} = a",
            json!([{"split": subst_word("x", false, "a", json!({"lit": "b"}))}, {"lit": "="}, {"lit": "a"}]),
        ),
        (
            "test ${#x} = 1",
            json!([{"split": {"length": {"name": "x"}}}, {"lit": "="}, {"lit": "1"}]),
        ),
        (
            "test ${x:1:2} = a",
            json!([{"split": sub_word("x", 1, Some(2))}, {"lit": "="}, {"lit": "a"}]),
        ),
        (
            "test ${x^^} = a",
            json!([{"split": case_word("x", true, true)}, {"lit": "="}, {"lit": "a"}]),
        ),
        (
            "test ${!x} = a",
            json!([{"split": {"indirect": {"name": "x"}}}, {"lit": "="}, {"lit": "a"}]),
        ),
        (
            "[[ ${x:-b} == a ]]",
            json!([default_word("x", true, true, json!({"lit": "b"})), {"lit": "=="}, {"lit": "a"}]),
        ),
        (
            "[[ ${x:-b} < a ]]",
            json!([default_word("x", true, true, json!({"lit": "b"})), {"lit": "<"}, {"lit": "a"}]),
        ),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
        assert_eq!(tree["cmd"], json!({"lit": "test"}), "{code}");
        assert_eq!(tree["args"], args, "{code}");
    }
    let tree = f.ast("sh", "case ${x:-c} in a) cat a ;; esac")?;
    assert_eq!(tree["op"], "if_else");
    assert_eq!(
        tree["cond"]["args"],
        json!([
            default_word("x", true, true, json!({"lit": "c"})),
            {"lit": "="},
            {"lit": "a"}
        ])
    );
    let tree = f.ast("sh", "case \"${f:=a}\" in a) cat a ;; esac")?;
    assert_eq!(tree["op"], "if_else");
    assert_eq!(
        tree["cond"]["args"],
        json!([assign_word("f", true, json!({"lit": "a"})), {"lit": "="}, {"lit": "a"}])
    );
    for code in [
        // Integer and `-t` positions keep refusing a masked expansion.
        "test ${x:-1} -eq 1",
        "test -t ${x:-1}",
        "test 1 -eq ${x:-1}",
        // A concatenation or glob is not a single operand.
        "test pre${x:-b} = a",
        "test ${x:-b}post = a",
        "test -f a*",
        // Assign-defaults that write a tracked name stay opaque,
        // in `test` operands and in a `case` subject alike. An
        // ordinary name is not tracked, so `${f:=a}` above is
        // kept even unquoted; the loop form writes the loop's
        // own binding.
        "test ${IFS:=a} = a",
        "test ${PATH:=a} = a",
        "((x = 1)); test ${x:=a} = a",
        "for f in data; do test ${f:=a} = a; done",
        "case ${IFS:=a} in a) cat a ;; esac",
        "for f in data; do case ${f:=a} in a) cat a ;; esac; done",
        "case ${PATH:=a} in a) cat a ;; esac",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn test_and_bracket_preserve_file_primaries_and_refuse_others() -> Result<()> {
    let f = Fixture::new()?;
    for (code, cmd, args) in [
        (
            "test -f data",
            "test",
            json!([{"lit": "-f"}, {"lit": "data"}]),
        ),
        (
            "[ -s out/meta.json ]",
            "[",
            json!([{"lit": "-s"}, {"lit": "out/meta.json"}, {"lit": "]"}]),
        ),
        (
            "test a -nt b",
            "test",
            json!([{"lit": "a"}, {"lit": "-nt"}, {"lit": "b"}]),
        ),
        (
            "test -f a -a -d b -o 1 -eq 1",
            "test",
            json!([
                {"lit": "-f"},
                {"lit": "a"},
                {"lit": "-a"},
                {"lit": "-d"},
                {"lit": "b"},
                {"lit": "-o"},
                {"lit": "1"},
                {"lit": "-eq"},
                {"lit": "1"}
            ]),
        ),
        (
            "test ! -e a -a -t 1",
            "test",
            json!([
                {"lit": "!"},
                {"lit": "-e"},
                {"lit": "a"},
                {"lit": "-a"},
                {"lit": "-t"},
                {"lit": "1"}
            ]),
        ),
        (
            "test -n x -a a = b",
            "test",
            json!([
                {"lit": "-n"},
                {"lit": "x"},
                {"lit": "-a"},
                {"lit": "a"},
                {"lit": "="},
                {"lit": "b"}
            ]),
        ),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
        assert_eq!(tree["cmd"], json!({"lit": cmd}), "{code}");
        assert_eq!(tree["args"], args, "{code}");
    }
    for code in [
        "test",
        "test -f",
        "test -Q a",
        "test 1 -eq x",
        "test -t fd",
        "test -f a -f b",
        "test -f a -a",
        "[ -f a",
        "[ -f a x",
        "[ -f a ] extra",
        "test $file -f",
        "test -f [s]ecret",
        "cat [s]ecret",
        "cat a[0]",
        "cat [!x]",
        "echo !x",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn double_bracket_conditions_desugar_to_test() -> Result<()> {
    let f = Fixture::new()?;
    for (code, args) in [
        ("[[ -f data ]]", json!([{"lit": "-f"}, {"lit": "data"}])),
        (
            "[[ -f data && -d dir || ! -e missing ]]",
            json!([
                {"lit": "-f"},
                {"lit": "data"},
                {"lit": "-a"},
                {"lit": "-d"},
                {"lit": "dir"},
                {"lit": "-o"},
                {"lit": "!"},
                {"lit": "-e"},
                {"lit": "missing"}
            ]),
        ),
        (
            "[[ ! -e data ]]",
            json!([{"lit": "!"}, {"lit": "-e"}, {"lit": "data"}]),
        ),
        (
            "[[ $file = 'x' ]]",
            json!([{"var": "file"}, {"lit": "="}, {"lit": "x"}]),
        ),
        (
            "[[ -n x && 1 -eq 1 ]]",
            json!([{"lit": "-n"}, {"lit": "x"}, {"lit": "-a"}, {"lit": "1"}, {"lit": "-eq"}, {"lit": "1"}]),
        ),
        (
            // Grouping parentheses pass through for the checker.
            "[[ ( -f data && -d dir ) || ! -e missing ]]",
            json!([
                {"lit": "("}, {"lit": "-f"}, {"lit": "data"}, {"lit": "-a"},
                {"lit": "-d"}, {"lit": "dir"}, {"lit": ")"}, {"lit": "-o"},
                {"lit": "!"}, {"lit": "-e"}, {"lit": "missing"}
            ]),
        ),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
        assert_eq!(tree["cmd"], json!({"lit": "test"}), "{code}");
        assert_eq!(tree["args"], args, "{code}");
        assert_eq!(tree["redirects"], json!([]), "{code}");
    }
    // A relational primary on a loop variable passes through too;
    // the checker resolves the binding like `=`.
    let tree = f.ast(
        "sh",
        "for x in a; do if [[ $x < z ]]; then echo ok; fi; done",
    )?;
    assert_eq!(tree["op"], "for_in");
    assert_eq!(
        tree["body"]["cond"]["args"],
        json!([{"var": "x"}, {"lit": "<"}, {"lit": "z"}])
    );
    // The desugar composes with `&&`, `if` and pipelines as a plain
    // `test` command does.
    let tree = f.ast("sh", "[[ -f data ]] && cat data")?;
    assert_eq!(tree["op"], "and", "[[ -f data ]] && cat data");
    assert_eq!(tree["left"]["cmd"], json!({"lit": "test"}));
    assert_eq!(tree["right"]["cmd"], json!({"lit": "cat"}));
    let tree = f.ast(
        "sh",
        "if [[ -s out/meta.json ]]; then cat out/meta.json; fi",
    )?;
    assert_eq!(tree["op"], "if_else");
    assert_eq!(tree["cond"]["cmd"], json!({"lit": "test"}));
    assert_eq!(
        tree["cond"]["args"],
        json!([{"lit": "-s"}, {"lit": "out/meta.json"}])
    );
    for code in [
        "[[",
        "[[ -f data",
        "[[ -f data ]] extra",
        "[[ ]]",
        "[[ && -f data ]]",
        "[[ -f data && ]]",
        "[[ -Q data ]]",
        "[[ 1 -eq x ]]",
        "[[ -f [s]ecret ]]",
        "[[ ( -f data ]]",
        "[[ -f data ) ]]",
        "[[ < z ]]",
        "[[ -f data > ]]",
        "[[ -f data >> out ]]",
        "[[ -f data | cat ]]",
        "[[ -f data",
        "[[ -f data]]",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn double_bracket_regex_match_desugars_to_test() -> Result<()> {
    let f = Fixture::new()?;
    for (code, args) in [
        (
            "[[ $x =~ '^a+$' ]]",
            json!([{"var": "x"}, {"lit": "=~"}, {"lit": "^a+$"}]),
        ),
        (
            "[[ data =~ '^d.*a$' && -n x ]]",
            json!([
                {"lit": "data"},
                {"lit": "=~"},
                {"lit": "^d.*a$"},
                {"lit": "-a"},
                {"lit": "-n"},
                {"lit": "x"}
            ]),
        ),
        (
            "[[ ! $x =~ 'foo|bar' ]]",
            json!([{"lit": "!"}, {"var": "x"}, {"lit": "=~"}, {"lit": "foo|bar"}]),
        ),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
        assert_eq!(tree["cmd"], json!({"lit": "test"}), "{code}");
        assert_eq!(tree["args"], args, "{code}");
        assert_eq!(tree["redirects"], json!([]), "{code}");
    }
    // A `=~` primary on a loop variable passes through like `=`,
    // and composes with `if` as a plain `test` condition does.
    let tree = f.ast(
        "sh",
        "for x in data; do if [[ $x =~ '^d' ]]; then cat data; fi; done",
    )?;
    assert_eq!(tree["op"], "for_in");
    assert_eq!(
        tree["body"]["cond"]["args"],
        json!([{"var": "x"}, {"lit": "=~"}, {"lit": "^d"}])
    );
    // A `=~` without an operand on either side stays opaque.
    for code in [
        "[[ =~ '^a' ]]",
        "[[ $x =~ ]]",
        "[[ $x =~",
        "[[ $x =~ '^a' =~ 'b' ]]",
        "[[ $x =~ * ]]",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn copy_move_remove_and_mkdir_preserve_literal_operands() -> Result<()> {
    let f = Fixture::new()?;
    for (code, cmd, args) in [
        (
            "cp -rv a b",
            "cp",
            json!([{"lit": "-rv"}, {"lit": "a"}, {"lit": "b"}]),
        ),
        (
            "cp -t dest a",
            "cp",
            json!([{"lit": "-t"}, {"lit": "dest"}, {"lit": "a"}]),
        ),
        (
            "mv -v a b",
            "mv",
            json!([{"lit": "-v"}, {"lit": "a"}, {"lit": "b"}]),
        ),
        ("rm -rf dir", "rm", json!([{"lit": "-rf"}, {"lit": "dir"}])),
        (
            "mkdir -p a/b",
            "mkdir",
            json!([{"lit": "-p"}, {"lit": "a/b"}]),
        ),
        (
            "mkdir -m 755 d",
            "mkdir",
            json!([{"lit": "-m"}, {"lit": "755"}, {"lit": "d"}]),
        ),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
        assert_eq!(tree["cmd"], json!({"lit": cmd}), "{code}");
        assert_eq!(tree["args"], args, "{code}");
    }
    for code in ["cp $src b", "mv a $dst", "rm $file", "mkdir $dir"] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn file_report_tools_preserve_literal_operands() -> Result<()> {
    let f = Fixture::new()?;
    for (code, cmd, args) in [
        (
            "du -sh src tests docs",
            "du",
            json!([{"lit": "-sh"}, {"lit": "src"}, {"lit": "tests"}, {"lit": "docs"}]),
        ),
        (
            "du -h out/inventory.md out/inventory.md.gz",
            "du",
            json!([{"lit": "-h"}, {"lit": "out/inventory.md"}, {"lit": "out/inventory.md.gz"}]),
        ),
        (
            "du -d 2 src",
            "du",
            json!([{"lit": "-d"}, {"lit": "2"}, {"lit": "src"}]),
        ),
        (
            "diff -u out/files out/index",
            "diff",
            json!([{"lit": "-u"}, {"lit": "out/files"}, {"lit": "out/index"}]),
        ),
        (
            "diff -u - out/inventory.md",
            "diff",
            json!([{"lit": "-u"}, {"lit": "-"}, {"lit": "out/inventory.md"}]),
        ),
        (
            "diff -I 'pattern' a b",
            "diff",
            json!([{"lit": "-I"}, {"lit": "pattern"}, {"lit": "a"}, {"lit": "b"}]),
        ),
        (
            "cmp -s a b",
            "cmp",
            json!([{"lit": "-s"}, {"lit": "a"}, {"lit": "b"}]),
        ),
        (
            "comm -13 out/packages out/locked",
            "comm",
            json!([{"lit": "-13"}, {"lit": "out/packages"}, {"lit": "out/locked"}]),
        ),
        (
            "sha256sum a b",
            "sha256sum",
            json!([{"lit": "a"}, {"lit": "b"}]),
        ),
        (
            "md5sum -b data",
            "md5sum",
            json!([{"lit": "-b"}, {"lit": "data"}]),
        ),
        (
            "rg -l 'Policy' src",
            "rg",
            json!([{"lit": "-l"}, {"lit": "Policy"}, {"lit": "src"}]),
        ),
        (
            "rg -n 'fn parse' src",
            "rg",
            json!([{"lit": "-n"}, {"lit": "fn parse"}, {"lit": "src"}]),
        ),
        (
            "rg --files src",
            "rg",
            json!([{"lit": "--files"}, {"lit": "src"}]),
        ),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
        assert_eq!(tree["cmd"], json!({"lit": cmd}), "{code}");
        assert_eq!(tree["args"], args, "{code}");
    }
    // Dynamic words stay opaque in the frontend; flag-level refusals
    // (`--output`, `-c`, `--pre`) are the checker's gate.
    for code in [
        "du -sh $dir",
        "diff -u a $b",
        "sha256sum $file",
        "rg $pattern src",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    assert_eq!(
        f.ast("sh", "du --output=out a")?["op"],
        "simple",
        "literal flags reach the checker gate"
    );
    assert_eq!(
        f.ast("sh", "sha256sum -c out/sha256")?["op"],
        "simple",
        "literal flags reach the checker gate"
    );
    Ok(())
}

#[test]
fn tee_and_touch_preserve_literal_operands() -> Result<()> {
    let f = Fixture::new()?;
    for (code, cmd, args) in [
        (
            "tee -a out/log out/extra",
            "tee",
            json!([{"lit": "-a"}, {"lit": "out/log"}, {"lit": "out/extra"}]),
        ),
        ("tee out/log", "tee", json!([{"lit": "out/log"}])),
        (
            "touch -c out/log",
            "touch",
            json!([{"lit": "-c"}, {"lit": "out/log"}]),
        ),
        (
            "touch -m data",
            "touch",
            json!([{"lit": "-m"}, {"lit": "data"}]),
        ),
        ("touch a b", "touch", json!([{"lit": "a"}, {"lit": "b"}])),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
        assert_eq!(tree["cmd"], json!({"lit": cmd}), "{code}");
        assert_eq!(tree["args"], args, "{code}");
    }
    // Dynamic operands stay opaque at the frontend.
    for code in ["tee $out", "touch $file"] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    // Options whose file effects the checker does not model pass the
    // frontend as literal arguments and are refused by the checker's
    // `toolOptionsOk` gate instead (pinned by the Lean #guards):
    // `-r` names a reference file and `-t`/`-d` take values for
    // `touch`; `--append` and `-x` are not `tee` options.
    for code in [
        "touch -r ref out/log",
        "touch -t 202701010101 data",
        "touch -d '2027-01-01' data",
        "tee --append out/log",
        "tee -x out/log",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "simple", "{code}");
    }
    Ok(())
}

#[test]
fn tee_and_touch_have_no_native_lowering() -> Result<()> {
    let f = Fixture::new()?;
    f.peer(&report("PROVED").to_string(), 0)?;
    for code in ["tee out/log", "tee -a out/log", "touch out/log"] {
        let out = f.cli().args(["run", "-c", code]).output()?;
        assert_eq!(out.status.code(), Some(1), "{code}");
        assert!(
            String::from_utf8(out.stderr)?.contains("unsupported native invocation"),
            "{code}"
        );
        assert!(!f.0.path().join("out/log").exists(), "{code}");
    }
    Ok(())
}

#[test]
fn chmod_and_chown_preserve_literal_operands() -> Result<()> {
    let f = Fixture::new()?;
    for (code, cmd, args) in [
        (
            "chmod -v 755 out/log data",
            "chmod",
            json!([{"lit": "-v"}, {"lit": "755"}, {"lit": "out/log"}, {"lit": "data"}]),
        ),
        (
            "chmod u=rw,g=r,o= data",
            "chmod",
            json!([{"lit": "u=rw,g=r,o="}, {"lit": "data"}]),
        ),
        (
            "chown -f alice:staff data",
            "chown",
            json!([{"lit": "-f"}, {"lit": "alice:staff"}, {"lit": "data"}]),
        ),
        (
            "chown :staff data",
            "chown",
            json!([{"lit": ":staff"}, {"lit": "data"}]),
        ),
        (
            "chown alice: data",
            "chown",
            json!([{"lit": "alice:"}, {"lit": "data"}]),
        ),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
        assert_eq!(tree["cmd"], json!({"lit": cmd}), "{code}");
        assert_eq!(tree["args"], args, "{code}");
    }
    // Dynamic modes, owner specifications or operands stay opaque
    // at the frontend.
    for code in ["chmod $mode data", "chmod 755 $file", "chown $user data"] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    // Recursion, reference files, malformed modes or owner
    // specifications and missing operands pass the frontend as
    // literal arguments and are refused by the checker's
    // `toolOptionsOk` gate instead (pinned by the Lean #guards).
    for code in [
        "chmod -R 755 data",
        "chmod --reference ref data",
        "chmod 888 data",
        "chmod 755",
        "chown -R alice data",
        "chown --reference ref data",
        "chown a:b:c data",
        "chown alice",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "simple", "{code}");
    }
    Ok(())
}

#[test]
fn chmod_and_chown_have_no_native_lowering() -> Result<()> {
    let f = Fixture::new()?;
    f.peer(&report("PROVED").to_string(), 0)?;
    for code in ["chmod 755 out/log", "chown alice out/log"] {
        let out = f.cli().args(["run", "-c", code]).output()?;
        assert_eq!(out.status.code(), Some(1), "{code}");
        assert!(
            String::from_utf8(out.stderr)?.contains("unsupported native invocation"),
            "{code}"
        );
        assert!(!f.0.path().join("out/log").exists(), "{code}");
    }
    Ok(())
}

#[test]
fn stdin_filters_preserve_literal_operands() -> Result<()> {
    let f = Fixture::new()?;
    for (code, cmd, args) in [
        (
            "base64 -w 0 data",
            "base64",
            json!([{"lit": "-w"}, {"lit": "0"}, {"lit": "data"}]),
        ),
        (
            "base64 -d data",
            "base64",
            json!([{"lit": "-d"}, {"lit": "data"}]),
        ),
        (
            "od -j 4 -N 8 data",
            "od",
            json!([{"lit": "-j"}, {"lit": "4"}, {"lit": "-N"}, {"lit": "8"}, {"lit": "data"}]),
        ),
        (
            "od -An -tx1 data",
            "od",
            json!([{"lit": "-An"}, {"lit": "-tx1"}, {"lit": "data"}]),
        ),
        (
            "xxd -s 16 -l 32 data",
            "xxd",
            json!([{"lit": "-s"}, {"lit": "16"}, {"lit": "-l"}, {"lit": "32"}, {"lit": "data"}]),
        ),
        (
            "xxd -i data",
            "xxd",
            json!([{"lit": "-i"}, {"lit": "data"}]),
        ),
        (
            "nl -v 5 data",
            "nl",
            json!([{"lit": "-v"}, {"lit": "5"}, {"lit": "data"}]),
        ),
        (
            "nl -ba data",
            "nl",
            json!([{"lit": "-ba"}, {"lit": "data"}]),
        ),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
        assert_eq!(tree["cmd"], json!({"lit": cmd}), "{code}");
        assert_eq!(tree["args"], args, "{code}");
    }
    // Dynamic words stay opaque in the frontend; flag-level refusals
    // (long options, unknown short options) reach the checker gate.
    for code in ["base64 $file", "od $file", "xxd $file", "nl $file"] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    for code in [
        "base64 --decode data",
        "od --address-radix=x data",
        "xxd --seek 4 data",
        "nl --body-numbering=a data",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "simple", "{code}");
    }
    Ok(())
}

#[test]
fn inspection_tools_preserve_literal_operands() -> Result<()> {
    let f = Fixture::new()?;
    for (code, cmd, args) in [
        (
            "basename path/to/file",
            "basename",
            json!([{"lit": "path/to/file"}]),
        ),
        (
            "basename -s .txt file.txt",
            "basename",
            json!([{"lit": "-s"}, {"lit": ".txt"}, {"lit": "file.txt"}]),
        ),
        (
            "dirname path/to/file",
            "dirname",
            json!([{"lit": "path/to/file"}]),
        ),
        (
            "realpath -m missing/path",
            "realpath",
            json!([{"lit": "-m"}, {"lit": "missing/path"}]),
        ),
        (
            "readlink -f link",
            "readlink",
            json!([{"lit": "-f"}, {"lit": "link"}]),
        ),
        (
            "stat -c '%s %n' path",
            "stat",
            json!([{"lit": "-c"}, {"lit": "%s %n"}, {"lit": "path"}]),
        ),
        (
            "file -b path",
            "file",
            json!([{"lit": "-b"}, {"lit": "path"}]),
        ),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
        assert_eq!(tree["cmd"], json!({"lit": cmd}), "{code}");
        assert_eq!(tree["args"], args, "{code}");
    }
    // Dynamic words stay opaque in the frontend; option-level
    // refusals (e.g. `realpath --relative-to`, `file -m`) reach
    // the checker gate.
    for code in [
        "basename $path",
        "dirname $path",
        "stat $path",
        "file $path",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    assert_eq!(
        f.ast("sh", "realpath --relative-to=other a")?["op"],
        "simple",
        "literal flags reach the checker gate"
    );
    Ok(())
}

#[test]
fn inspection_tools_have_no_native_lowering() -> Result<()> {
    let f = Fixture::new()?;
    f.peer(&report("PROVED").to_string(), 0)?;
    for code in [
        "basename path/to/file",
        "dirname path/to/file",
        "realpath path",
        "readlink link",
        "stat path",
        "file path",
    ] {
        let out = f.cli().args(["run", "-c", code]).output()?;
        assert_eq!(out.status.code(), Some(1), "{code}");
        assert!(
            String::from_utf8(out.stderr)?.contains("unsupported native invocation"),
            "{code}"
        );
    }
    Ok(())
}

#[test]
fn stdin_filters_have_no_native_lowering() -> Result<()> {
    let f = Fixture::new()?;
    f.peer(&report("PROVED").to_string(), 0)?;
    for code in ["base64 data", "od data", "xxd data", "nl data"] {
        let out = f.cli().args(["run", "-c", code]).output()?;
        assert_eq!(out.status.code(), Some(1), "{code}");
        assert!(
            String::from_utf8(out.stderr)?.contains("unsupported native invocation"),
            "{code}"
        );
    }
    Ok(())
}

#[test]
fn file_report_tools_have_no_native_lowering() -> Result<()> {
    let f = Fixture::new()?;
    f.peer(&report("PROVED").to_string(), 0)?;
    for code in [
        "du -sh src",
        "diff -u a b",
        "cmp a b",
        "comm a b",
        "sha256sum a",
        "rg pattern src",
    ] {
        let out = f.cli().args(["run", "-c", code]).output()?;
        assert_eq!(out.status.code(), Some(1), "{code}");
        assert!(
            String::from_utf8(out.stderr)?.contains("unsupported native invocation"),
            "{code}"
        );
    }
    Ok(())
}

#[test]
fn find_printf_preserves_roots_and_refuses_named_files() -> Result<()> {
    let f = Fixture::new()?;
    let tree = f.ast(
        "sh",
        r"find src tests -type f -printf '%s %p\n' | sort -nr > out/sizes",
    )?;
    assert_eq!(tree["op"], "pipe");
    assert_eq!(tree["left"]["cmd"], json!({"lit": "find"}));
    assert_eq!(
        tree["left"]["args"],
        json!([{"lit": "src"}, {"lit": "tests"}, {"lit": "-type"}, {"lit": "f"},
            {"lit": "-printf"}, {"lit": "%s %p\\n"}])
    );
    assert_eq!(tree["right"]["redirects"][0]["kind"], "out");
    assert!(!f.0.path().join("out/sizes").exists());
    for code in [
        "find . -printf",
        "find . -printf '%p' -exec rm {} ;",
        "find . -fprintf out '%p'",
        "find . -fls out",
        "find . -fprint0 out",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn find_accepts_stdout_and_traversal_actions_and_value_predicates() -> Result<()> {
    let f = Fixture::new()?;
    for code in [
        "find . -type f -print0",
        "find . -type f -empty",
        "find . -depth -type f -print",
        "find . -type f -quit",
        "find . -regextype posix-extended -regex '.*'",
        "find . -fstype ext4 -type f",
        "find . -newermt 2026-01-01 -print",
        "find . -flag nodump -print",
        "find . -regextype -exec",
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
        assert_eq!(tree["cmd"], json!({"lit": "find"}), "{code}");
    }
    for code in [
        "find . -regextype",
        "find . -fstype",
        "find . -newermt",
        "find . -flag",
        "find . -print0 -exec rm {} ;",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn copy_move_remove_and_mkdir_have_no_native_lowering() -> Result<()> {
    let f = Fixture::new()?;
    f.peer(&report("PROVED").to_string(), 0)?;
    for code in ["cp a b", "mv a b", "rm file", "mkdir d"] {
        let out = f.cli().args(["run", "-c", code]).output()?;
        assert_eq!(out.status.code(), Some(1), "{code}");
        assert!(
            String::from_utf8(out.stderr)?.contains("unsupported native invocation"),
            "{code}"
        );
    }
    Ok(())
}

#[test]
fn cd_has_no_native_lowering() -> Result<()> {
    let f = Fixture::new()?;
    f.peer(&report("PROVED").to_string(), 0)?;
    let out = f.cli().args(["run", "-c", "cd sub; cat data"]).output()?;
    assert_eq!(out.status.code(), Some(1));
    assert!(String::from_utf8(out.stderr)?.contains("unsupported native control flow"));
    let out = f.cli().args(["run", "-c", "cd sub"]).output()?;
    assert_eq!(out.status.code(), Some(1));
    assert!(String::from_utf8(out.stderr)?.contains("unsupported native invocation"));
    Ok(())
}

#[test]
fn json_tool_preserves_the_file_read_and_shell_output() -> Result<()> {
    let f = Fixture::new()?;
    let file = "data/team's report.json";
    let tree = f.ast("sh", &format!(r#"python3 -m json.tool "{file}" > out/log"#))?;
    assert_eq!(
        tree,
        json!({
            "op":"simple", "cmd":{"lit":"python3"},
            "args":[{"lit":"-m"},{"lit":"json.tool"},{"lit":file}],
            "redirects":[{"kind":"out","target":{"lit":"out/log"}}],
            "env_assigns":[],
            "embedded_py":{"stmts":[
                {"op":"import","module":"json.tool","names":[]},
                {"op":"expr","expr":{"e":"stdout","val":{"e":"call_pure","args":[
                    {"e":"open","mode":"r","path":{"e":"lit_str","v":file}}
                ]}}}
            ]}
        })
    );
    let pipe = f.ast("sh", "python3 -m json.tool .env | wc -l >> out/log")?;
    assert_eq!(pipe["op"], "pipe");
    let read = &pipe["left"]["embedded_py"]["stmts"][1]["expr"]["val"]["args"][0];
    assert_eq!(read["path"]["v"], ".env");
    assert_eq!(pipe["right"]["redirects"][0]["kind"], "append");
    assert!(!f.0.path().join("out/log").exists());
    Ok(())
}

#[test]
fn json_tool_requires_one_literal_input_and_no_options() -> Result<()> {
    let f = Fixture::new()?;
    for args in [
        "json.tool",
        "json.tool -",
        "json.tool ''",
        "json.tool --help",
        "json.tool --compact data",
        "json.tool data --indent 2",
        "json.tool data report",
        "json.tool $file",
        "json.tool \"dir/$file\"",
        "json.tool /data",
        "json.tool dir/../data",
        "json.tool dir/",
        "json.tool 'two\nlines'",
        "json data",
        "other.tool data",
    ] {
        let source = format!("python3 -m {args} | wc -l");
        assert_eq!(f.ast("sh", &source)?["op"], "opaque", "{source}");
    }
    assert_eq!(f.ast("py", "import json.tool")?["stmts"][0]["op"], "opaque");
    Ok(())
}

#[test]
fn json_tool_stops_before_native_output_even_after_approval() -> Result<()> {
    let f = Fixture::new()?;
    f.peer(&report("PROVED").to_string(), 0)?;
    fs::write(f.0.path().join("data"), "{}")?;
    for code in [
        "python3 -m json.tool data > out/log",
        "python3 -m json.tool data | wc -l > out/log",
    ] {
        let out = f.cli().args(["run", "-c", code]).output()?;
        assert_eq!(out.status.code(), Some(1));
        assert_eq!(
            String::from_utf8(out.stderr)?.trim(),
            "Error: unsupported native Python statement"
        );
        assert!(out.stdout.is_empty());
        assert!(!f.0.path().join("out/log").exists());
    }
    Ok(())
}

#[test]
fn git_metadata_queries_preserve_filters_and_pipeline() -> Result<()> {
    let f = Fixture::new()?;
    let tree = f.ast(
        "sh",
        "git ls-files -s -- 'docs/*.md' '*.rs' | wc -l > out/log",
    )?;
    assert_eq!(tree["op"], "pipe");
    assert_eq!(tree["left"]["cmd"], json!({"lit":"git"}));
    assert_eq!(
        tree["left"]["args"],
        json!([
            {"lit":"ls-files"}, {"lit":"-s"}, {"lit":"--"},
            {"lit":"docs/*.md"}, {"lit":"*.rs"}
        ])
    );
    assert_eq!(tree["right"]["args"], json!([{"lit":"-l"}]));
    assert_eq!(tree["right"]["redirects"][0]["target"]["lit"], "out/log");
    for code in [
        "git --version",
        "git rev-list --count HEAD",
        "git rev-list --count main..HEAD",
        "git rev-list --count origin/main -- src",
        "git rev-list --count d02beb2..HEAD -- src",
        "git rev-parse --short HEAD",
        "git ls-tree -r --name-only HEAD",
        "git ls-tree -r -l HEAD -- docs",
        "git ls-tree -r --name-only v1.0 -- docs",
        "git ls-files -s",
        "git ls-files --stage src/main.rs",
        "git ls-files 'docs/*.md'",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "simple", "{code}");
    }
    Ok(())
}

#[test]
fn curl_fetch_forms_preserve_urls_and_flags() -> Result<()> {
    let f = Fixture::new()?;
    let tree = f.ast("sh", "curl -sS https://example.invalid/data > out/body")?;
    assert_eq!(tree["op"], "simple");
    assert_eq!(tree["cmd"], json!({"lit": "curl"}));
    assert_eq!(
        tree["args"],
        json!([{"lit": "-sS"}, {"lit": "https://example.invalid/data"}])
    );
    for code in [
        "curl http://example.invalid/a",
        "curl -s https://example.invalid/a https://example.invalid/b",
        "curl -- https://example.invalid/a",
        "curl -4 -i -k https://example.invalid/a",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "simple", "{code}");
    }
    for code in [
        "curl",
        "curl -s",
        "curl -o out https://example.invalid/a",
        "curl -d @data https://example.invalid/a",
        "curl -K rc https://example.invalid/a",
        "curl --output=out https://example.invalid/a",
        "curl localhost:8080/x",
        "curl -L https://example.invalid/a",
        "curl -s https://example.invalid/a extra",
        "curl $url",
        "curl -- https://example.invalid/a -s",
        "curl -- -s",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn unsupported_git_filters_reject_the_whole_report() -> Result<()> {
    let f = Fixture::new()?;
    for args in [
        "--version extra",
        "rev-list --count",
        "rev-list --count --all",
        "rev-list --count HEAD main",
        "rev-list --count main...HEAD",
        "rev-list --count ..HEAD",
        "rev-list --count main..",
        "rev-list --count main..HEAD..other",
        "rev-list --count main..--all",
        "rev-list --count main..HEAD --",
        "rev-parse --short HEAD extra",
        "ls-tree -r -l main..HEAD",
        "ls-tree -r --name-only $rev",
        "ls-tree -r --name-only HEAD -- '*.rs'",
        "ls-files --",
        "ls-files -s --stage",
        "ls-files --others",
        "ls-files $file",
        "ls-files docs/*.md",
        "ls-files '../*.rs'",
        "ls-files '/src/*.rs'",
        "ls-files 'src/**/*.rs'",
        "ls-files 'src/*.'",
        "ls-files '*.rs' --stage",
        "ls-files ':(glob)*.rs'",
    ] {
        let code = format!("git {args} | wc -l > out/log");
        assert_eq!(f.ast("sh", &code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn git_history_reports_keep_filters_ranges_and_output() -> Result<()> {
    let f = Fixture::new()?;
    let log = f.ast(
        "sh",
        "git log --first-parent --format='%h %cs %s' > out/report",
    )?;
    assert_eq!(
        log["args"],
        json!([{"lit":"log"}, {"lit":"--first-parent"}, {"lit":"--format=%h %cs %s"}])
    );
    assert_eq!(
        log["redirects"],
        json!([{"kind":"out","target":{"lit":"out/report"}}])
    );
    let count = f.ast("sh", "git rev-list --count d02beb2..HEAD | wc -c")?;
    assert_eq!(count["left"]["args"][2]["lit"], "d02beb2..HEAD");
    for args in [
        "log --merges --oneline",
        "log --no-merges -2 --format=%s -- docs",
        "log --oneline --follow -- benchmarks/scripts/run_benchmark.py",
        "diff --name-status d02beb2 HEAD",
        "diff --check origin/main...HEAD -- src",
        "diff --dirstat=files,0 d02beb2 HEAD",
        "diff --dirstat=files,0 main..HEAD",
    ] {
        assert_eq!(
            f.ast("sh", &format!("git {args}"))?["op"],
            "simple",
            "{args}"
        );
    }
    for args in [
        "log --merges --no-merges",
        "log --first-parent --format=%x",
        "log --oneline --follow",
        "log --follow -- a b",
        "log --follow -- ../a",
        "log --follow -- $file",
        "diff --dirstat=unknown main HEAD",
        "diff --stat -U3 HEAD",
        "diff --stat HEAD -- 'src/*.rs'",
    ] {
        let code = format!("git {args} | wc -l > out/report");
        assert_eq!(f.ast("sh", &code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn git_plain_report_forms_preserve_arguments() -> Result<()> {
    let f = Fixture::new()?;
    // The checker reports every `git` form as a `.git` read, so these
    // report forms need only literal revisions and path filters here.
    for args in [
        "diff --stat HEAD~1 HEAD",
        "diff --cached --stat",
        "diff --cached",
        "diff --cached --stat -- src",
        "diff main..HEAD -- src",
        "diff HEAD~1^ HEAD",
        "diff main v1 -- src",
        "log --oneline -3",
        "log --oneline -3 HEAD",
        "log --format=%h",
        "log --format=%h -3",
        "log --stat",
        "log --oneline --stat",
        "log HEAD~2",
        "log -1 HEAD~2",
        "show --name-only HEAD",
        "show --name-status HEAD",
        "show --name-only HEAD~1",
        "show HEAD~1",
        "rev-parse --abbrev-ref HEAD",
        "rev-parse --git-dir",
        "rev-parse --show-prefix",
    ] {
        assert_eq!(
            f.ast("sh", &format!("git {args}"))?["op"],
            "simple",
            "{args}"
        );
    }
    for args in [
        "diff --stat -U3 HEAD",
        "diff --stat HEAD -- ../x",
        "diff --stat HEAD -- 'src/*.rs'",
        "diff --cached HEAD",
        // These read the working tree, or may read a name as a file.
        "diff",
        "diff --stat",
        "diff --stat HEAD",
        "diff --check",
        "diff HEAD",
        "diff HEAD -- src",
        "diff HEAD~1",
        "diff HEAD file",
        "diff --check one two",
        "log --stat --name-only",
        "log -1 HEAD HEAD",
        "log --format=%x",
        "log --merges --no-merges",
        "log --merges --merges",
        "log HEAD~",
        "log HEAD~x",
        "show --name-only",
        "show --name-status",
        "show --name-only HEAD extra",
        "rev-parse --abbrev-ref",
        "rev-parse --abbrev-ref main",
        "rev-parse --git-dir extra",
        "diff --stat HEAD~1 HEAD~",
    ] {
        let code = format!("git {args} | wc -l > out/report");
        assert_eq!(f.ast("sh", &code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn line_reports_preserve_patterns_operands_and_redirects() -> Result<()> {
    let f = Fixture::new()?;
    let pattern = r"/^\[dependencies\]/,/^$/p";
    let sed = f.ast("sh", &format!("sed -n '{pattern}' Cargo.toml > out/deps"))?;
    assert_eq!(sed["cmd"], json!({"lit":"sed"}));
    assert_eq!(
        sed["args"],
        json!([{"lit":"-n"}, {"lit":pattern}, {"lit":"Cargo.toml"}])
    );
    assert_eq!(
        sed["redirects"],
        json!([{"kind":"out", "target":{"lit":"out/deps"}}])
    );

    let range = "/pub struct Report/,/^}/";
    let pipe = f.ast(
        "sh",
        &format!("awk '{range}' a 'b c' | sed 's/^ *- run: //'"),
    )?;
    assert_eq!(pipe["op"], "pipe");
    assert_eq!(
        pipe["left"]["args"],
        json!([{"lit":range}, {"lit":"a"}, {"lit":"b c"}])
    );
    assert_eq!(pipe["right"]["args"], json!([{"lit":"s/^ *- run: //"}]));
    for code in [
        "sed -n '2,4p' data",
        "sed -n -e '34p' data",
        "sed -n -e '1,2p' -e '4p' data",
        "sed -e 's/a/b/' -e 's/c/d/' data > out/report",
        "sed -n -e '/^#/p' -e '2,4p' README.md",
        "sed -n '/^enum Action/,/^}/p' src/main.rs",
        "sed -n '/^name = /p' data",
        "sed 's/src/source/g' data",
        "awk '/^version = / {print $3}' Cargo.lock",
        "awk '/end$/ {print}' data",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "simple", "{code}");
    }
    Ok(())
}

#[test]
fn awk_field_reports_keep_complete_programs_and_operands() -> Result<()> {
    let f = Fixture::new()?;
    for program in [
        "{new += $1; old += $2} END {print new,old}",
        "NR>1 {total+=$3; n += $4} END {print total , n}",
        r#"$1 == "A" {print $2}"#,
        "$3==\"in_progress\" {print\t$10}",
    ] {
        let tree = f.ast("sh", &format!("awk '{program}' data 'more data' > out/log"))?;
        assert_eq!(
            tree,
            json!({
                "op":"simple", "cmd":{"lit":"awk"},
                "args":[{"lit":program},{"lit":"data"},{"lit":"more data"}],
                "redirects":[{"kind":"out","target":{"lit":"out/log"}}],
                "env_assigns":[]
            })
        );
    }
    Ok(())
}

#[test]
fn awk_field_reports_require_matching_sums_or_a_literal_filter() -> Result<()> {
    let f = Fixture::new()?;
    for program in [
        "{new += $1; old += $2} END {print old,new}",
        "{new += $1; new += $2} END {print new,new}",
        "{new += $1; old += $2} END {print new}",
        "{new += $1; old += $2} END {print new,old,n}",
        "{new += $1; old += $2; n++} END {print new,old}",
        "{new += $1; old += $NF} END {print old,new}",
        "{new += $1; old++} END {print new,old}",
        "{NF += $1; old += $2} END {print NF,old}",
        r#"$1 == value {print $2}"#,
        r#"$1 == "" {print $2}"#,
        r#"$1 == "A-B" {print $2}"#,
        r#"$1 == "A" "B" {print $2}"#,
        r#"$1 == "A" || NF {print $2}"#,
        r#"$1 == "A" {print $2,$3}"#,
        r#"$1 == "A" {print $2} {print $3}"#,
    ] {
        let code = format!("awk '{program}' data | wc -l");
        assert_eq!(f.ast("sh", &code)?["op"], "opaque", "{program}");
    }
    for code in [
        r#"awk '$1 == "A" {print $2}' n=1 data"#,
        r#"awk '$1 == "A" {print $2}' "$file""#,
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn awk_field_separator_stops_before_native_output() -> Result<()> {
    let f = Fixture::new()?;
    f.peer(&report("PROVED").to_string(), 0)?;
    fs::write(f.0.path().join("data"), "A 1\n")?;
    for code in [
        "awk -F, '{print $NF}' data > out/log",
        "awk -F. '{print $NF}' data >> out/log",
    ] {
        let out = f.cli().args(["run", "-c", code]).output()?;
        assert_eq!(out.status.code(), Some(1));
        assert_eq!(
            String::from_utf8(out.stderr)?.trim(),
            "Error: unsupported native invocation"
        );
        assert!(out.stdout.is_empty());
        assert!(!f.0.path().join("out/log").exists());
    }
    Ok(())
}

#[test]
fn awk_field_reports_stop_before_native_output() -> Result<()> {
    let f = Fixture::new()?;
    f.peer(&report("PROVED").to_string(), 0)?;
    fs::write(f.0.path().join("data"), "A 1\n")?;
    for code in [
        "awk '{new += $1; old += $2} END {print new,old}' data > out/log",
        r#"cat data | awk '$1 == "A" {print $2}' > out/log"#,
    ] {
        let out = f.cli().args(["run", "-c", code]).output()?;
        assert_eq!(out.status.code(), Some(1));
        assert_eq!(
            String::from_utf8(out.stderr)?.trim(),
            "Error: unsupported native invocation"
        );
        assert!(out.stdout.is_empty());
        assert!(!f.0.path().join("out/log").exists());
    }
    Ok(())
}

#[test]
fn stderr_redirections_preserve_kinds_and_refuse_duplicates() -> Result<()> {
    let f = Fixture::new()?;
    let tree = f.ast("sh", "echo hi 2> out/err | wc -l 2>> out/err2 > out/log")?;
    assert_eq!(tree["op"], "pipe");
    assert_eq!(
        tree["left"]["redirects"],
        json!([{"kind": "err_out", "target": {"lit": "out/err"}}])
    );
    assert_eq!(
        tree["right"]["redirects"],
        json!([
            {"kind": "err_append", "target": {"lit": "out/err2"}},
            {"kind": "out", "target": {"lit": "out/log"}}
        ])
    );
    let merged = f.ast("sh", "echo hi 2>&1 > out/log")?;
    assert_eq!(
        merged["redirects"],
        json!([
            {"kind": "err_merge", "target": {"lit": "1"}},
            {"kind": "out", "target": {"lit": "out/log"}}
        ])
    );
    for code in [
        "echo hi 2> out/err 2> out/other",
        "echo hi 2> out/err 2>&1",
        "echo hi 2>&1 2> out/err",
        "echo hi 2>&out",
        "echo hi 2> ",
        "echo hi 2>>",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn descriptor_numbered_redirections_keep_file_events() -> Result<()> {
    let f = Fixture::new()?;
    // `N<` / `N>` / `N>>` on any descriptor open the named file, in
    // either position, exactly as the unnumbered forms do.
    for (code, kind, target) in [
        ("cat 3> out/log data", "fd_out", "out/log"),
        ("cat 3>> out/log data", "fd_append", "out/log"),
        ("cat 3< data", "fd_in", "data"),
        ("cat 3<<< word", "fd_herestring", "word"),
        ("3> out/log cat data", "fd_out", "out/log"),
        ("3< data cat", "fd_in", "data"),
        ("((x)) 3> out/log", "fd_out", "out/log"),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
        assert_eq!(tree["redirects"][0]["kind"], kind, "{code}");
        assert_eq!(
            tree["redirects"][0]["target"],
            json!({"lit": target}),
            "{code}"
        );
    }
    // Descriptors 0 and 1 keep the plain kinds of the default forms.
    for (code, kind) in [
        ("cat 1> out/log data", "out"),
        ("cat 1>> out/log data", "append"),
        ("cat 0< data", "in"),
        ("echo hi 1>&2", "fd_dup_out"),
    ] {
        assert_eq!(f.ast("sh", code)?["redirects"][0]["kind"], kind, "{code}");
    }
    // Dups and closes name a descriptor, never a file. The
    // unnumbered forms name the default descriptor, `1` for
    // output and `0` for input, and share the numbered dup kinds.
    for (code, kind, target) in [
        ("echo hi 3>&1", "fd_dup_out", "1"),
        ("echo hi 3>&2", "fd_dup", "2"),
        ("echo hi 1>&3", "fd_dup_out", "3"),
        ("echo hi 1<&3", "fd_dup_out", "3"),
        ("echo hi 1>&-", "fd_dup", "-"),
        ("echo hi 3>&-", "fd_dup", "-"),
        ("echo hi 0<&-", "fd_dup", "-"),
        ("cat 2>&2 data", "fd_dup", "2"),
        ("echo hi >&2", "fd_dup_out", "2"),
        ("echo hi >&1", "fd_dup_out", "1"),
        ("echo hi >&9", "fd_dup_out", "9"),
        ("echo hi >&-", "fd_dup", "-"),
        ("echo hi <&3", "fd_dup", "3"),
        ("echo hi <&0", "fd_dup", "0"),
        ("echo hi <&1", "fd_dup", "1"),
        ("echo hi <&9", "fd_dup", "9"),
        ("echo hi <&-", "fd_dup", "-"),
        ("cat a >&2 data", "fd_dup_out", "2"),
        ("cat a <&3", "fd_dup", "3"),
        (">&2 cat a", "fd_dup_out", "2"),
        ("<&3 cat a", "fd_dup", "3"),
        ("((x)) >&2", "fd_dup_out", "2"),
        ("((x)) <&3", "fd_dup", "3"),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["redirects"][0]["kind"], kind, "{code}");
        assert_eq!(
            tree["redirects"][0]["target"],
            json!({"lit": target}),
            "{code}"
        );
    }
    // The both-streams forms are the plain output kinds.
    for (code, kind) in [
        ("echo hi &> out/log", "out"),
        ("echo hi &>> out/log", "append"),
    ] {
        assert_eq!(f.ast("sh", code)?["redirects"][0]["kind"], kind, "{code}");
    }
    // A descriptor over 9, a bad dup, a fourth `<`, or a dup after
    // `>>` stays opaque, as does a dup into a name.
    for code in [
        "cat 10> out/log data",
        "echo hi 2>&out",
        "echo hi 3>&",
        "echo hi 3>&x",
        "cat 3<<<< word",
        "echo hi 3>>&1",
        "echo hi >&both",
        "echo hi >&",
        "echo hi >&1x",
        "echo hi >& 2",
        "echo hi >&2x",
        "echo hi >&10",
        "echo hi <&10",
        "echo hi >&-x",
        "echo hi <&x",
        "echo hi <&",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    // Trailing compound redirects take the same dup kinds: the
    // compound runs, then an inert `true` carries the dup.
    for (code, kind, target) in [
        ("{ cat a; } >&2", "fd_dup_out", "2"),
        ("{ cat a; } <&3", "fd_dup", "3"),
        ("{ cat a; } >&-", "fd_dup", "-"),
        ("{ cat a; } 3> out/log", "fd_out", "out/log"),
        ("if cat a; then cat b; fi >&2", "fd_dup_out", "2"),
        ("for f in a; do cat f; done >&2", "fd_dup_out", "2"),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "seq", "{code}");
        assert_eq!(tree["right"]["cmd"], json!({"lit": "true"}), "{code}");
        assert_eq!(tree["right"]["redirects"][0]["kind"], kind, "{code}");
        assert_eq!(
            tree["right"]["redirects"][0]["target"],
            json!({"lit": target}),
            "{code}"
        );
    }
    Ok(())
}

#[test]
fn herestring_preserves_word_and_refuses_other_forms() -> Result<()> {
    let f = Fixture::new()?;
    // `<<<` feeds one word on stdin; it names no file, so it is a
    // herestring redirection, not an input file.
    let tree = f.ast("sh", "grep needle <<< data")?;
    assert_eq!(tree["op"], "simple");
    assert_eq!(tree["cmd"], json!({"lit": "grep"}));
    assert_eq!(tree["args"], json!([{"lit": "needle"}]));
    assert_eq!(
        tree["redirects"],
        json!([{"kind": "herestring", "target": {"lit": "data"}}])
    );
    // A quoted word and a pipeline stage keep their structure.
    let tree = f.ast("sh", "wc -l <<< 'a b' | cat")?;
    assert_eq!(tree["op"], "pipe");
    assert_eq!(
        tree["left"]["redirects"],
        json!([{"kind": "herestring", "target": {"lit": "a b"}}])
    );
    // A herestring composes with output redirections.
    let tree = f.ast("sh", "grep needle <<< data > out/log")?;
    assert_eq!(
        tree["redirects"],
        json!([
            {"kind": "herestring", "target": {"lit": "data"}},
            {"kind": "out", "target": {"lit": "out/log"}}
        ])
    );
    // The word is data, so a missing word, a fourth `<`, or a glob
    // word stays opaque. A dynamic word still emits IR here; the
    // checker refuses it when it cannot evaluate the target.
    for code in [
        "grep needle <<<",
        "grep needle <<<< data",
        "cat <<< [s]ecret",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn heredocs_preserve_bodies_and_refuse_expanding_forms() -> Result<()> {
    let f = Fixture::new()?;
    // `<<EOF` feeds its body lines on stdin; it names no file, so it is
    // a heredoc redirection, not an input file.
    let tree = f.ast("sh", "grep needle <<EOF\ndata\nEOF")?;
    assert_eq!(tree["op"], "simple");
    assert_eq!(tree["cmd"], json!({"lit": "grep"}));
    assert_eq!(
        tree["redirects"],
        json!([{"kind": "heredoc", "target": {"lit": "data"}}])
    );
    // A multi-line body joins with newlines and keeps its text.
    let tree = f.ast("sh", "cat <<EOF\none\ntwo\nEOF")?;
    assert_eq!(tree["redirects"][0]["target"], json!({"lit": "one\ntwo"}));
    // `<<-` strips leading tabs from the body and the delimiter line.
    let tree = f.ast("sh", "cat <<-EOF\n\tone\n\tEOF")?;
    assert_eq!(tree["redirects"][0]["target"], json!({"lit": "one"}));
    // A quoted delimiter keeps `$`, backticks and backslashes literal.
    let tree = f.ast("sh", "cat <<'EOF'\n$HOME `id` \\n\nEOF")?;
    assert_eq!(
        tree["redirects"][0]["target"],
        json!({"lit": "$HOME `id` \\n"})
    );
    let tree = f.ast("sh", "cat <<\"EOF\"\n$HOME\nEOF")?;
    assert_eq!(tree["redirects"][0]["target"], json!({"lit": "$HOME"}));
    // The body follows the command line, so a following command and
    // a pipeline stage parse after the delimiter line.
    let tree = f.ast("sh", "cat <<EOF\none\nEOF\nwc -l")?;
    assert_eq!(tree["op"], "seq");
    assert_eq!(tree["left"]["redirects"][0]["kind"], "heredoc");
    assert_eq!(tree["right"]["cmd"], json!({"lit": "wc"}));
    let tree = f.ast("sh", "cat <<EOF | wc -l\none\nEOF")?;
    assert_eq!(tree["op"], "pipe");
    assert_eq!(
        tree["left"]["redirects"][0]["target"],
        json!({"lit": "one"})
    );
    // Two heredocs on one line collect in order.
    let tree = f.ast("sh", "cat <<A <<B\nfirst\nA\nsecond\nB")?;
    assert_eq!(
        tree["redirects"],
        json!([
            {"kind": "heredoc", "target": {"lit": "first"}},
            {"kind": "heredoc", "target": {"lit": "second"}}
        ])
    );
    // A leading heredoc and a compound command keep the same kind.
    let tree = f.ast("sh", "<<EOF cat\ndata\nEOF")?;
    assert_eq!(
        tree["redirects"],
        json!([{"kind": "heredoc", "target": {"lit": "data"}}])
    );
    // A bare heredoc with no command is an inert statement carrying
    // the redirect, as for a bare `> out`.
    let tree = f.ast("sh", "<<EOF\none\nEOF")?;
    assert_eq!(tree["op"], "simple");
    assert_eq!(tree["cmd"], json!({"lit": "true"}));
    assert_eq!(
        tree["redirects"],
        json!([{"kind": "heredoc", "target": {"lit": "one"}}])
    );
    let tree = f.ast("sh", "if cat data; then echo ok; fi <<EOF\nbody\nEOF")?;
    assert_eq!(tree["op"], "seq");
    assert_eq!(tree["right"]["redirects"][0]["kind"], "heredoc");
    // `python3 -` reads its program from stdin, so the body is
    // embedded Python checked by the Python frontend.
    let tree = f.ast("sh", "python3 - <<'PY'\nprint(\"ready\")\nPY")?;
    assert_eq!(tree["op"], "simple");
    assert_eq!(tree["cmd"], json!({"lit": "python3"}));
    assert_eq!(
        tree["embedded_py"]["stmts"][0]["expr"]["val"],
        json!({"e": "lit_str", "v": "ready"})
    );
    // Refusals: an expanding body, a missing delimiter, an
    // unterminated body, an empty delimiter, a heredoc without a
    // command line, a `python3 -` body that is not Python, and a
    // `python3 -` heredoc with a second stdin source.
    for code in [
        "cat <<EOF\n$HOME\nEOF",
        "cat <<EOF\n`id`\nEOF",
        "cat <<EOF\none",
        "cat <<\none\nEOF",
        "python3 - <<'PY'\nprint(\nPY",
        "python3 - <<'PY'\nimport subprocess\nPY",
        "python3 - < data <<'PY'\nprint(1)\nPY",
        "python3 - <<'A' <<'B'\nprint(1)\nA\nprint(2)\nB",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn stderr_file_runs_through_native_pipeline() -> Result<()> {
    let f = Fixture::new()?;
    f.peer(&report("PROVED").to_string(), 0)?;
    fs::write(f.0.path().join("data"), "one\n")?;
    let read = |name: &str| fs::read_to_string(f.0.path().join("out").join(name));
    // An invalid pattern makes grep write one line to stderr.
    for (redirect, lines) in [("2>", 1), ("2>>", 2), ("2>", 1)] {
        let code = format!("grep '\\(' data {redirect} out/err > out/log");
        let out = f.cli().args(["run", "-c", &code]).output()?;
        assert!(!out.status.success(), "{code}: {out:?}");
        assert_eq!(read("log")?, "", "{code}");
        assert_eq!(read("err")?.lines().count(), lines, "{code}");
    }
    Ok(())
}

#[test]
fn plain_two_is_an_argument() -> Result<()> {
    let f = Fixture::new()?;
    let two = json!([{"lit": "2"}]);
    for code in ["echo 2", "echo 2 > out/log", "echo '2' > out/log"] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["args"], two, "{code}");
        assert!(
            tree["redirects"]
                .as_array()
                .is_none_or(|r| r.iter().all(|r| r["kind"] == "out")),
            "{code}"
        );
    }
    assert_eq!(f.ast("sh", "head -n 2 data")?["op"], "simple");
    for code in ["echo hi 2> &1", "echo hi 2>&1x", "echo hi 2>>&1"] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    f.peer(&report("PROVED").to_string(), 0)?;
    let out = f.cli().args(["run", "-c", "echo 2 > out/log"]).output()?;
    assert!(out.status.success(), "{out:?}");
    assert_eq!(fs::read_to_string(f.0.path().join("out/log"))?, "2\n");
    Ok(())
}

#[test]
fn line_metrics_preserve_programs_files_and_streams() -> Result<()> {
    let f = Fixture::new()?;
    let program = "length > 80 {print FNR, length}";
    let tree = f.ast("sh", &format!("awk '{program}' a 'b c' >> out/wrap"))?;
    assert_eq!(
        tree,
        json!({
            "op":"simple", "cmd":{"lit":"awk"},
            "args":[{"lit":program},{"lit":"a"},{"lit":"b c"}],
            "redirects":[{"kind":"append","target":{"lit":"out/wrap"}}],
            "env_assigns":[]
        })
    );
    let pipe = f.ast("sh", "sed -n '/^#/p' README.md | awk 'NF {print NF}'")?;
    assert_eq!(pipe["op"], "pipe");
    assert_eq!(
        pipe["left"]["args"],
        json!([{"lit":"-n"},{"lit":"/^#/p"},{"lit":"README.md"}])
    );
    assert_eq!(pipe["right"]["args"], json!([{"lit":"NF {print NF}"}]));
    for code in [
        "awk 'length>0 {print NR,length}' data",
        "awk 'NR > 2 {print\tFNR , NF}' data",
        "awk '/^## / {print length}' data",
        "awk '/^## Results/,/^## References/' data",
        "sed -n '/^## Results/,/^## References/p' data",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "simple", "{code}");
    }
    Ok(())
}

#[test]
fn line_metrics_require_complete_operands() -> Result<()> {
    let f = Fixture::new()?;
    for code in [
        "awk 'length > limit {print FNR, length}' data",
        "awk 'length >= 80 {print FNR, length}' data",
        "awk 'length > 80x {print FNR, length}' data",
        "awk 'length > 80 {print FNR,}' data",
        "awk '{print FNR, length}' data",
        "awk 'NF {print FNR length}' data",
        "awk 'NF {print FNR, length, NF}' data",
        "awk 'NF {print FNR, $1}' data",
        "awk 'NF {print NF + 1}' data",
        "awk 'NF {printNF}' data",
        "awk 'NF {print NF} END {print NR}' data",
        "awk 'NF {print NF}' n=1 data",
        "awk '/^## .*/ {print NF}' data",
        "sed -n '/^#/p;2p' data",
        "sed -n '/^##/,/^##/p' -e '3p' data",
        "sed 's/^# /title/' data",
    ] {
        let query = format!("{code} | wc -l > out/report");
        assert_eq!(f.ast("sh", &query)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn sed_multi_e_preserves_each_script_and_refuses_other_shapes() -> Result<()> {
    let f = Fixture::new()?;
    let tree = f.ast("sh", "sed -n -e '1,2p' -e '4p' data")?;
    assert_eq!(tree["op"], "simple");
    assert_eq!(
        tree["args"],
        json!([
            {"lit": "-n"},
            {"lit": "-e"},
            {"lit": "1,2p"},
            {"lit": "-e"},
            {"lit": "4p"},
            {"lit": "data"}
        ])
    );
    // A bare positional script mixed with `-e`, a missing script, an
    // unsupported script, and an option after the files stay opaque.
    for code in [
        "sed -n '1,2p' -e '4p' data",
        "sed -n -e",
        "sed -n -e '1,2p' -e '0,4p' data",
        "sed -n -e '1,2p' -e '2p;6p' data",
        "sed -n -e '1,2p' data -e '4p'",
        "sed -n -e '1,2p' -e data",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn sed_in_place_edits_literal_files_and_refuses_backups() -> Result<()> {
    let f = Fixture::new()?;
    let tree = f.ast("sh", "sed -i 's/a/b/' data")?;
    assert_eq!(tree["op"], "simple");
    assert_eq!(
        tree["args"],
        json!([{"lit": "-i"}, {"lit": "s/a/b/"}, {"lit": "data"}])
    );
    // A separate `-n` and repeated `-e` scripts keep the in-place form; every file operand is kept in order.
    for code in [
        "sed -n -i '1,2p' data",
        "sed -i -e 's/a/b/' -e 's/c/d/' data other",
        "sed -i -n -e '1,2p' data",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "simple", "{code}");
    }
    // A backup suffix, the long form, stdin, a missing file, an
    // option after the files and an unchecked script stay opaque.
    for code in [
        "sed -i.bak 's/a/b/' data",
        // `n` is the suffix of a backup file here.
        "sed -in '1,2p' data",
        "sed -n -inn '1,2p' data",
        "sed --in-place 's/a/b/' data",
        "sed -i 'p' -",
        "sed -i 's/a/b/'",
        "sed -i 's/a/b/' data -n",
        "sed -i 'w out' data",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn line_reports_require_one_complete_program() -> Result<()> {
    let f = Fixture::new()?;
    for code in [
        "sed -n '0,4p' data",
        "sed -n '2,p' data",
        "sed -n '2,4,6p' data",
        "sed -n '2,4p;6p' data",
        "sed -n '/start/,/end/p\n1p' data",
        "sed -n '/a/,/b/p' -e '1p' data",
        "sed -n '/[a-z]/,/b/p' data",
        "sed -n '/x/,//p' data",
        "sed 's/^ *//g' data",
        "sed 's/^ *- run: //g/' data",
        "sed 's/^ *- run: //p' data",
        "awk '/one/,/two/,/three/' data",
        "awk '/one/,/two/ {print}' data",
        "awk '/one/,/two/' key=value",
        "awk '/one/,/two/' $file",
        "awk '/one/ {print $1} {print $2}' data",
        "awk '/one/ {print $1}' -v n=2 data",
    ] {
        let query = format!("echo first | {code} > out/report");
        assert_eq!(f.ast("sh", &query)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn case_desugars_to_nested_if_else_with_test_conditions() -> Result<()> {
    let f = Fixture::new()?;
    // `case x in a) cat a ;; esac` lowers to one `ifElse` whose
    // condition is `test x = a` and whose else branch is inert.
    let tree = f.ast("sh", "case x in a) cat a ;; esac")?;
    assert_eq!(tree["op"], "if_else");
    assert_eq!(tree["cond"]["cmd"], json!({"lit": "test"}));
    assert_eq!(
        tree["cond"]["args"],
        json!([{"lit": "x"}, {"lit": "="}, {"lit": "a"}])
    );
    assert_eq!(tree["then_branch"]["cmd"], json!({"lit": "cat"}));
    assert_eq!(tree["else_branch"]["cmd"], json!({"lit": "true"}));
    // Alternatives join with `-o`; a glob pattern keeps its literal
    // text in the condition, and arms nest in order.
    let tree = f.ast("sh", "case \"$f\" in *.rs) cat a ;; *) echo other ;; esac")?;
    assert_eq!(tree["op"], "if_else");
    assert_eq!(
        tree["cond"]["args"],
        json!([{"var": "f"}, {"lit": "="}, {"lit": "*.rs"}])
    );
    assert_eq!(tree["else_branch"]["op"], "if_else");
    assert_eq!(
        tree["else_branch"]["cond"]["args"],
        json!([{"var": "f"}, {"lit": "="}, {"lit": "*"}])
    );
    assert_eq!(
        tree["else_branch"]["else_branch"]["cmd"],
        json!({"lit": "true"})
    );
    let tree = f.ast("sh", "case x in a|b) cat a ;; esac")?;
    assert_eq!(
        tree["cond"]["args"],
        json!([
            {"lit": "x"}, {"lit": "="}, {"lit": "a"},
            {"lit": "-o"}, {"lit": "x"}, {"lit": "="}, {"lit": "b"}
        ])
    );
    // `;;&` and `;&` fall through to the next arm; both stay modeled
    // by the same nesting.
    for code in [
        "case x in a) cat a ;;& b) cat b ;; esac",
        "case x in a) cat a ;& b) cat b ;; esac",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "if_else", "{code}");
    }
    // A multi-command arm keeps its sequence; a `case` composes with
    // surrounding sequences.
    let tree = f.ast("sh", "case x in a) cat a; cat b ;; esac")?;
    assert_eq!(tree["then_branch"]["op"], "seq");
    let tree = f.ast("sh", "case x in a) cat a ;; esac; echo done")?;
    assert_eq!(tree["op"], "seq");
    // Malformed forms stay opaque: missing `esac`, missing `)`,
    // a dynamic pattern, an empty pattern list, a missing `in`.
    for code in [
        "case x in a) cat a",
        "case x in a cat a ;; esac",
        "case x in $p) cat a ;; esac",
        "case x in ) cat a ;; esac",
        "case x a) cat a ;; esac",
        "case x in a) cat a ;; esac; )",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    // A glob anywhere else is pathname expansion, which the checker does
    // not model.
    for code in [
        "cat *.rs",
        "cat file?",
        "grep -h 'x' docs/*.md",
        "cat < a*",
        "for f in s*; do cat $f; done",
        "for f in a s?cret; do cat $f; done",
        "case a* in a) cat a ;; esac",
        "case x in x) for f in *; do cat $f; done ;; esac",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

fn default_word(name: &str, use_default: bool, colon: bool, replacement: Value) -> Value {
    json!({"default": {"name": name, "use_default": use_default, "colon": colon, "replacement": replacement}})
}

fn assign_word(name: &str, colon: bool, replacement: Value) -> Value {
    json!({"assign": {"name": name, "colon": colon, "replacement": replacement}})
}

fn error_word(name: &str, colon: bool, message: Value) -> Value {
    json!({"error": {"name": name, "colon": colon, "message": message}})
}

fn trim_word(name: &str, prefix: bool, longest: bool, pattern: &str) -> Value {
    json!({"trim": {"name": name, "prefix": prefix, "longest": longest, "pattern": pattern}})
}

fn sub_word(name: &str, offset: i64, length: Option<i64>) -> Value {
    match length {
        Some(l) => json!({"sub": {"name": name, "offset": offset, "length": l}}),
        None => json!({"sub": {"name": name, "offset": offset}}),
    }
}

fn case_word(name: &str, upper: bool, all: bool) -> Value {
    json!({"case": {"name": name, "upper": upper, "all": all}})
}

#[test]
fn parameter_substrings_and_case_stay_in_the_ir_for_the_checker() -> Result<()> {
    let f = Fixture::new()?;
    // Integer-literal substring bounds and case conversions keep
    // their shape in the IR for every name; the checker decides
    // them from the environment it binds, as with the default
    // forms above.
    for (code, arg) in [
        ("cat ${f:1}", sub_word("f", 1, None)),
        ("cat ${f:2:3}", sub_word("f", 2, Some(3))),
        ("cat ${f: -2}", sub_word("f", -2, None)),
        ("cat ${f:1: -1}", sub_word("f", 1, Some(-1))),
        ("cat ${f:0:0}", sub_word("f", 0, Some(0))),
        ("cat ${f^^}", case_word("f", true, true)),
        ("cat ${f^}", case_word("f", true, false)),
        ("cat ${f,,}", case_word("f", false, true)),
        ("cat ${f,}", case_word("f", false, false)),
        ("cat ${f@U}", case_word("f", true, true)),
        ("cat ${f@L}", case_word("f", false, true)),
        (
            "cat pre${f:1:2}post",
            json!({"concat": [
                {"lit": "pre"},
                sub_word("f", 1, Some(2)),
                {"lit": "post"},
            ]}),
        ),
        (
            "for f in data; do cat ${f^^}; done",
            case_word("f", true, true),
        ),
    ] {
        let tree = f.ast("sh", code)?;
        if tree["op"] == "for_in" {
            assert_eq!(tree["body"]["args"][0], json!({"split": arg}), "{code}");
        } else {
            assert_eq!(tree["args"][0], json!({"split": arg}), "{code}");
        }
    }
    // Substring and case words inside a function body pass through
    // positional substitution unchanged: they name a plain variable
    // and literal bounds, so a call's arguments never enter them.
    // The loop-variable guard sees them too, so an argument that
    // names the body's loop variable stays opaque.
    let tree = f.ast("sh", "show() { cat ${f:1:2} ${f^^} ${#f}; }; show x")?;
    for (arg, word) in [
        sub_word("f", 1, Some(2)),
        case_word("f", true, true),
        json!({"length": {"name": "f"}}),
    ]
    .into_iter()
    .enumerate()
    {
        assert_eq!(tree["right"]["args"][arg], json!({"split": word}));
    }
    assert_eq!(
        f.ast("sh", "show() { for f in x; do cat $1; done; }; show ${f^^}")?["op"],
        "opaque"
    );
    // Arithmetic bounds, a missing bound and a case form with a
    // pattern stay opaque. `${f:-2}` is a default form, not a
    // substring, and keeps its default shape.
    assert_eq!(
        f.ast("sh", "cat ${f:-2}")?["args"][0],
        json!({"split": default_word("f", true, true, json!({"lit": "2"}))})
    );
    for code in [
        "cat ${f:1+1}",
        "cat ${f:}",
        "cat ${f:1:}",
        "cat ${f:1",
        "cat ${f^^x}",
        "cat ${f^#}",
        // Other `@` operators are not case conversions, and the
        // `@` forms take exactly one upper- or lower-case letter.
        "cat ${f@Q}",
        "cat ${f@E}",
        "cat ${f@u}",
        "cat ${f@}",
        "cat ${f@UU}",
        "cat ${f@Lx}",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn indirect_expansions_stay_in_the_ir_for_the_checker() -> Result<()> {
    let f = Fixture::new()?;
    // `${!name}` keeps its shape in the IR for every name; the
    // checker decides it from the two bindings it creates, like
    // the default, trim, length, substring and case forms.
    for (code, arg) in [
        ("cat ${!k}", json!({"indirect": {"name": "k"}})),
        (
            "cat pre${!k}post",
            json!({"concat": [
                {"lit": "pre"},
                {"indirect": {"name": "k"}},
                {"lit": "post"},
            ]}),
        ),
        (
            "for k in f; do for f in data; do cat ${!k}; done; done",
            json!({"indirect": {"name": "k"}}),
        ),
    ] {
        let tree = f.ast("sh", code)?;
        if tree["op"] == "for_in" {
            assert_eq!(
                tree["body"]["body"]["args"][0],
                json!({"split": arg}),
                "{code}"
            );
        } else {
            assert_eq!(tree["args"][0], json!({"split": arg}), "{code}");
        }
    }
    // The name-listing forms, a digit name, a missing brace and a
    // compound index stay opaque: none has a single result the
    // checker can decide.
    for code in [
        "cat ${!k*}",
        "cat ${!k@}",
        "cat ${!1}",
        "cat ${!k",
        "cat ${!}",
        "cat ${!k:-data}",
        "cat ${!k#pat}",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn parameter_trims_and_lengths_stay_in_the_ir_for_the_checker() -> Result<()> {
    let f = Fixture::new()?;
    // Literal patterns and lengths keep their shape in the IR for
    // every name; the checker decides them from the environment it
    // binds, as with the default forms above.
    for (code, arg) in [
        ("cat ${f#data}", trim_word("f", true, false, "data")),
        ("cat ${f##data}", trim_word("f", true, true, "data")),
        ("cat ${f%txt}", trim_word("f", false, false, "txt")),
        ("cat ${f%%txt}", trim_word("f", false, true, "txt")),
        ("cat ${#f}", json!({"length": {"name": "f"}})),
        (
            "cat pre${f#data}post",
            json!({"concat": [
                {"lit": "pre"},
                trim_word("f", true, false, "data"),
                {"lit": "post"},
            ]}),
        ),
        (
            "for f in data; do cat ${f%txt}; done",
            trim_word("f", false, false, "txt"),
        ),
    ] {
        let tree = f.ast("sh", code)?;
        if tree["op"] == "for_in" {
            assert_eq!(tree["body"]["args"][0], json!({"split": arg}), "{code}");
        } else {
            assert_eq!(tree["args"][0], json!({"split": arg}), "{code}");
        }
    }
    // Glob patterns have many match lengths, so the shortest and
    // longest forms differ; expansions and empty patterns stay
    // opaque too.
    for code in [
        "cat ${f#*.}",
        "cat ${f##*}",
        "cat ${f%.*}",
        "cat ${f#${g}}",
        "cat ${f#}",
        "cat ${f#data",
        "cat ${#f",
        "cat ${#}",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

fn subst_word(name: &str, all: bool, pattern: &str, replacement: Value) -> Value {
    json!({"subst": {"name": name, "all": all, "pattern": pattern, "replacement": replacement}})
}

#[test]
fn pattern_substitutions_stay_in_the_ir_for_the_checker() -> Result<()> {
    let f = Fixture::new()?;
    // Literal patterns with general replacement words keep their
    // shape in the IR for every name; the checker decides them
    // from the environment it binds, as with the other parameter
    // expansions. The doubled form selects every occurrence, and
    // an omitted replacement deletes the matches.
    for (code, arg) in [
        (
            "cat ${f/data/pre${f:-/x}}",
            subst_word(
                "f",
                false,
                "data",
                json!({"concat": [
                    {"lit": "pre"},
                    default_word("f", true, true, json!({"lit": "/x"})),
                ]}),
            ),
        ),
        (
            "for f in data; do cat ${f//a/b}; done",
            subst_word("f", true, "a", json!({"lit": "b"})),
        ),
        (
            "cat ${f/a}",
            subst_word("f", false, "a", json!({"lit": ""})),
        ),
        (
            "cat ${f//a}",
            subst_word("f", true, "a", json!({"lit": ""})),
        ),
        (
            "for f in data.txt; do cat ${f/.txt/.bak}; done",
            subst_word("f", false, ".txt", json!({"lit": ".bak"})),
        ),
        (
            "cat ${f//a/b/c}",
            subst_word("f", true, "a", json!({"lit": "b/c"})),
        ),
    ] {
        let tree = f.ast("sh", code)?;
        if tree["op"] == "for_in" {
            assert_eq!(tree["body"]["args"][0], json!({"split": arg}), "{code}");
        } else {
            assert_eq!(tree["args"][0], json!({"split": arg}), "{code}");
        }
    }
    // A substitution inside a function body passes through
    // positional substitution with its replacement expanded.
    let tree = f.ast("sh", "show() { cat ${f/a/$1}; }; show b")?;
    assert_eq!(
        tree["right"]["args"][0],
        json!({"split": subst_word("f", false, "a", json!({"lit": "b"}))})
    );
    assert_eq!(
        f.ast(
            "sh",
            "show() { for f in x; do cat ${f/a/$1}; done; }; show ${f/a/b}"
        )?["op"],
        "opaque"
    );
    // Glob patterns, expansion patterns, empty patterns, anchors
    // and unterminated expansions stay opaque.
    for code in [
        "cat ${f/*/b}",
        "cat ${f//*/b}",
        "cat ${f/${p}/b}",
        "cat ${f//}",
        "cat ${f/}",
        "cat ${f//a/b",
        "cat ${f/a/b; done",
        "cat ${f/a/b",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn parameter_defaults_stay_in_the_ir_for_the_checker() -> Result<()> {
    let f = Fixture::new()?;
    // The expansion keeps its shape in the IR for every name; the
    // checker decides it from the environment it binds, so a loop
    // variable and a caller value take the same rule.
    for (code, arg) in [
        (
            "cat ${f:-data}",
            default_word("f", true, true, json!({"lit": "data"})),
        ),
        (
            "cat ${f-data}",
            default_word("f", true, false, json!({"lit": "data"})),
        ),
        (
            "cat ${f:+data}",
            default_word("f", false, true, json!({"lit": "data"})),
        ),
        (
            "cat ${f+data}",
            default_word("f", false, false, json!({"lit": "data"})),
        ),
        (
            "cat ${HOME:-/tmp}",
            default_word("HOME", true, true, json!({"lit": "/tmp"})),
        ),
        (
            "cat pre${f:-/x}",
            json!({"concat": [
                {"lit": "pre"},
                default_word("f", true, true, json!({"lit": "/x"}))
            ]}),
        ),
        (
            "cat ${f:-pre${f:+/x}}",
            default_word(
                "f",
                true,
                true,
                json!({"concat": [
                    {"lit": "pre"},
                    default_word("f", false, true, json!({"lit": "/x"}))
                ]}),
            ),
        ),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["args"][0], json!({"split": arg}), "{code}");
    }
    for (code, arg) in [
        (
            "for f in data; do cat ${f:-other}; done",
            default_word("f", true, true, json!({"lit": "other"})),
        ),
        (
            "for f in data; do cat ${f:+other}; done",
            default_word("f", false, true, json!({"lit": "other"})),
        ),
        (
            "for f in data; do cat ${g:-data}; done",
            default_word("g", true, true, json!({"lit": "data"})),
        ),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "for_in", "{code}");
        assert_eq!(tree["body"]["args"][0], json!({"split": arg}), "{code}");
    }
    // Glob patterns in trims, command-substitution replacements,
    // and unterminated expansions stay opaque.
    for code in [
        "for f in data; do cat ${f#*.}; done",
        "for f in data; do cat ${f%.*}; done",
        "for f in data; do cat ${f:-$(echo x)}; done",
        "for f in data; do cat ${f:-data; done",
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn assign_and_error_expansions_stay_in_the_ir_for_the_checker() -> Result<()> {
    let f = Fixture::new()?;
    // The assign and error forms keep their shape in the IR for
    // every ordinary name; the checker decides them from the
    // environment it binds, as with the default forms above.
    for (code, arg) in [
        (
            "cat ${f:=data}",
            assign_word("f", true, json!({"lit": "data"})),
        ),
        (
            "cat ${f=data}",
            assign_word("f", false, json!({"lit": "data"})),
        ),
        (
            "cat ${f:?missing}",
            error_word("f", true, json!({"lit": "missing"})),
        ),
        (
            "cat ${f?missing}",
            error_word("f", false, json!({"lit": "missing"})),
        ),
        (
            "cat pre${f:=/x}",
            json!({"concat": [
                {"lit": "pre"},
                assign_word("f", true, json!({"lit": "/x"}))
            ]}),
        ),
        (
            "cat ${f:=pre${g:-/x}}",
            assign_word(
                "f",
                true,
                json!({"concat": [
                    {"lit": "pre"},
                    default_word("g", true, true, json!({"lit": "/x"}))
                ]}),
            ),
        ),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["args"][0], json!({"split": arg}), "{code}");
    }
    for (code, arg) in [
        (
            "for g in data; do cat ${f:=other}; done",
            assign_word("f", true, json!({"lit": "other"})),
        ),
        (
            "for g in data; do cat ${f:?missing}; done",
            error_word("f", true, json!({"lit": "missing"})),
        ),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "for_in", "{code}");
        assert_eq!(tree["body"]["args"][0], json!({"split": arg}), "{code}");
    }
    // A `for` list is evaluated before its body, so an
    // assign-default there keeps its shape for an ordinary name,
    // exactly as in a simple command's words.
    for (code, item) in [
        (
            "for y in \"${f:=data}\"; do echo a; done",
            assign_word("f", true, json!({"lit": "data"})),
        ),
        (
            "for y in \"${f:=pre${g:-/x}}\"; do echo a; done",
            assign_word(
                "f",
                true,
                json!({"concat": [
                    {"lit": "pre"},
                    default_word("g", true, true, json!({"lit": "/x"}))
                ]}),
            ),
        ),
        (
            "select y in \"${f:=data}\"; do echo a; done",
            assign_word("f", true, json!({"lit": "data"})),
        ),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "for_in", "{code}");
        assert_eq!(tree["items"][0], item, "{code}");
    }
    // An assign-default that would write a loop variable, `IFS`, a
    // special variable or an arithmetic name stays opaque, as do
    // glob and command-substitution forms. The list of a `for` or
    // `select` is checked the same way: it runs before the body,
    // so writing an enclosing loop variable there would change
    // the binding the tree keeps for the commands after the loop.
    for code in [
        "for f in data; do cat ${f:=other}; done",
        "for f in data; do cat ${IFS:=x}; done",
        "cat ${PATH:=/x}",
        "cat ${HOME:=/x}",
        "cat ${f:=$(echo x)}",
        "cat ${f:=data; done",
        "cat ${f:-${PATH:=/x}}",
        "((x = 1)); cat ${x:=2}",
        "((x = 1)); for y in \"${x:=2}\"; do cat in; done",
        "for x in ''; do for y in \"${x:=/../secret}\"; do echo a; done; cat \"sub$x\"; done",
        "for y in \"${PATH:=/x}\"; do cat in; done",
        "for y in \"${IFS:=x}\"; do cat in; done",
        "for y in \"${f:-${PATH:=/x}}\"; do cat in; done",
        "select y in \"${y:=2}\"; do echo a; done",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    // An error expansion never writes, so it may name any of
    // those variables, and its message is never evaluated. An
    // empty message is legal, as in Bash.
    for (code, arg) in [
        (
            "cat ${PATH:?missing}",
            error_word("PATH", true, json!({"lit": "missing"})),
        ),
        ("cat ${f:?}", error_word("f", true, json!({"lit": ""}))),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["args"][0], json!({"split": arg}), "{code}");
    }
    // A glob inside a replacement stays a `glob` word, as it
    // does for the `:-` form; the checker has no `glob` arm.
    let tree = f.ast("sh", "cat ${f:=d*}")?;
    assert_eq!(
        tree["args"][0],
        json!({"split": assign_word("f", true, json!({"glob": "d*"}))})
    );
    Ok(())
}

#[test]
fn constant_integer_arithmetic_folds_to_a_literal() -> Result<()> {
    let f = Fixture::new()?;
    // Constant arithmetic folds to the decimal literal bash would
    // compute, with `* / %` binding tighter than `+ -` and
    // division truncating toward zero.
    for (code, arg) in [
        ("echo $((1 + 2))", json!({"lit": "3"})),
        ("echo $((1 + 2 * 3))", json!({"lit": "7"})),
        ("echo $((10 - 2 - 3))", json!({"lit": "5"})),
        ("echo $((2 * 3 + 4 * 5))", json!({"lit": "26"})),
        ("echo $(( (1 + 2) * 3 ))", json!({"lit": "9"})),
        ("echo $((-7 / 2))", json!({"lit": "-3"})),
        ("echo $((-7 % 2))", json!({"lit": "-1"})),
        ("echo $((7 % -2))", json!({"lit": "1"})),
        ("echo $((--5))", json!({"lit": "5"})),
        ("echo $((+5))", json!({"lit": "5"})),
        ("head -n $((2 + 1)) data", json!({"lit": "3"})),
        (
            "echo pre$((1 + 1))post",
            json!({"concat": [{"lit": "pre"}, {"lit": "2"}, {"lit": "post"}]}),
        ),
        ("echo \"$((1 + 2))\"", json!({"lit": "3"})),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
        if code.starts_with("head") {
            assert_eq!(tree["args"][1], arg, "{code}");
        } else {
            assert_eq!(tree["args"][0], arg, "{code}");
        }
    }
    // Variables, assignments, `++`/`--`, zero divisors, invalid
    // based literals, negative exponents and unterminated
    // expansions stay opaque: the fold must be exactly the value
    // bash computes.
    for code in [
        "echo $((x + 1))",
        "echo $((x = 1))",
        "echo $((x++))",
        "echo $((1 / 0))",
        "echo $((1 % 0))",
        "echo $((9223372036854775808))",
        // Octal in Bash, or an error.
        "echo $((08))",
        // A bare `0b` prefix is an error in bash, with or without
        // digits, and so is a base outside 2..=64 or written with
        // a leading zero, and a digit outside the base.
        "echo $((0b))",
        "echo $((0b101))",
        "echo $((0B101))",
        "echo $((0#123))",
        "echo $((010#10))",
        "echo $((65#1))",
        "echo $((37#Z))",
        "echo $((36#_))",
        "echo $((10#_))",
        "echo $((1 + 2)",
        "echo $((1 +))",
        "echo $(1 + 2)",
        "echo $((1 + 2)))",
        "echo $((1 + 2) )",
        "echo $((2**-1))",
        "echo $((2#2))",
        "echo $((1#1))",
        "echo $((1e3))",
        "echo $((1?2))",
        "echo $((1,))",
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn constant_arithmetic_folds_every_operator_and_based_literal() -> Result<()> {
    let f = Fixture::new()?;
    // Every operator family folds with Bash precedence, wrapping
    // overflow, and truncating division; `**` is right-associative
    // and unary binds tighter than it.
    for (code, arg) in [
        ("echo $((1 << 3))", json!({"lit": "8"})),
        ("echo $((8 >> 2))", json!({"lit": "2"})),
        ("echo $((1 << 64))", json!({"lit": "1"})),
        ("echo $((-8 >> 1))", json!({"lit": "-4"})),
        ("echo $((1 & 3))", json!({"lit": "1"})),
        ("echo $((1 | 2))", json!({"lit": "3"})),
        ("echo $((5 ^ 3))", json!({"lit": "6"})),
        ("echo $((1 == 1))", json!({"lit": "1"})),
        ("echo $((1 != 1))", json!({"lit": "0"})),
        ("echo $((1 < 2))", json!({"lit": "1"})),
        ("echo $((2 <= 2))", json!({"lit": "1"})),
        ("echo $((1 > 2))", json!({"lit": "0"})),
        ("echo $((1 >= 2))", json!({"lit": "0"})),
        ("echo $((1 && 0))", json!({"lit": "0"})),
        ("echo $((2 && 3))", json!({"lit": "1"})),
        ("echo $((0 || 7))", json!({"lit": "1"})),
        ("echo $((1 | 2 & 3))", json!({"lit": "3"})),
        ("echo $((5 & 3 == 1))", json!({"lit": "0"})),
        ("echo $((1 ? 2 : 3))", json!({"lit": "2"})),
        ("echo $((0 ? 2 : 3))", json!({"lit": "3"})),
        ("echo $((1 ? 2, 3 : 4))", json!({"lit": "3"})),
        ("echo $((1, 2))", json!({"lit": "2"})),
        ("echo $((2 ** 3))", json!({"lit": "8"})),
        ("echo $((2 ** 3 ** 2))", json!({"lit": "512"})),
        ("echo $((-2 ** 2))", json!({"lit": "4"})),
        ("echo $((1 + 2 * 3 ** 2))", json!({"lit": "19"})),
        ("echo $((!0))", json!({"lit": "1"})),
        ("echo $((!5))", json!({"lit": "0"})),
        ("echo $((~5))", json!({"lit": "-6"})),
        ("echo $((5--3))", json!({"lit": "8"})),
        // Overflow wraps in the 64-bit signed word.
        (
            "echo $((9223372036854775807 + 1))",
            json!({"lit": "-9223372036854775808"}),
        ),
        ("echo $((2 ** 63))", json!({"lit": "-9223372036854775808"})),
        // Based literals: octal, hex, binary, and `base#digits`.
        ("echo $((010))", json!({"lit": "8"})),
        ("echo $((0x10))", json!({"lit": "16"})),
        ("echo $((2#101))", json!({"lit": "5"})),
        ("echo $((16#ff))", json!({"lit": "255"})),
        ("echo $((36#z))", json!({"lit": "35"})),
        ("echo $((10#010))", json!({"lit": "10"})),
        // `0x` with no digits is `0` in bash.
        ("echo $((0x))", json!({"lit": "0"})),
        ("echo $((0X))", json!({"lit": "0"})),
        // Bases above 36 use `a-z` for 10..=35, `A-Z` for
        // 36..=61, `@` for 62 and `_` for 63.
        ("echo $((37#A))", json!({"lit": "36"})),
        ("echo $((37#z))", json!({"lit": "35"})),
        ("echo $((64#A))", json!({"lit": "36"})),
        ("echo $((64#Z))", json!({"lit": "61"})),
        ("echo $((64#@))", json!({"lit": "62"})),
        ("echo $((64#_))", json!({"lit": "63"})),
        ("echo $((37#1z))", json!({"lit": "72"})),
        ("echo $((64#zz))", json!({"lit": "2275"})),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
        assert_eq!(tree["args"][0], arg, "{code}");
    }
    Ok(())
}

#[test]
fn let_builtin_evaluates_literal_arithmetic_as_inert_true() -> Result<()> {
    let f = Fixture::new()?;
    // `let` evaluates each argument as arithmetic and only updates
    // shell variables, so it lowers to the inert `true` command,
    // exactly as `(( expr ))` does.
    for code in ["let x=1+2", r#"let "x=1+2" "y=x*3""#, "let x++", "let 1+2"] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
        assert_eq!(tree["cmd"], json!({"lit": "true"}), "{code}");
        assert_eq!(tree["args"], json!([]), "{code}");
    }
    // A redirect on `let` keeps its write.
    let tree = f.ast("sh", "let x=1+2 > out")?;
    assert_eq!(tree["cmd"], json!({"lit": "true"}));
    assert_eq!(tree["redirects"][0]["kind"], "out");
    assert_eq!(tree["redirects"][0]["target"], json!({"lit": "out"}));
    // Dynamic words, malformed expressions and a bare `let` stay
    // opaque, as does a `let` that changes a loop variable or IFS.
    for code in [
        "let",
        "let $x",
        r#"let "x=$y""#,
        "let 1+",
        "for i in 1 2; do let i=1; done",
        "let IFS=x",
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn subshells_keep_a_node_and_brace_groups_are_the_inner_sequence() -> Result<()> {
    let f = Fixture::new()?;
    // `{ …; }` lowers to the inner commands. `( … )` keeps a node.
    let tree = f.ast("sh", "(cat data)")?;
    assert_eq!(tree["op"], "subshell");
    assert_eq!(tree["child"]["cmd"], json!({"lit": "cat"}));
    let tree = f.ast("sh", "(cat a; cat b)")?;
    assert_eq!(tree["child"]["op"], "seq");
    let tree = f.ast("sh", "{ cat data; }")?;
    assert_eq!(tree["op"], "simple");
    let tree = f.ast("sh", "{ cat a; cat b; }")?;
    assert_eq!(tree["op"], "seq");
    // Groups compose with pipelines, `&&` and nesting.
    let tree = f.ast("sh", "(cat data) | grep needle")?;
    assert_eq!(tree["op"], "pipe");
    let tree = f.ast("sh", "{ cat data; } && echo done")?;
    assert_eq!(tree["op"], "and");
    // Adjacent `((` is arithmetic, so a nested subshell needs a space.
    let tree = f.ast("sh", "( (cat data) )")?;
    assert_eq!(tree["child"]["child"]["op"], "simple");
    let tree = f.ast("sh", "(cat data; )")?;
    assert_eq!(tree["child"]["op"], "simple");
    // The checker sees where a `cd` in a subshell ends.
    let tree = f.ast("sh", "(cd sub) && cat data")?;
    assert_eq!(tree["left"]["op"], "subshell");
    // Redirected groups desugar to the group followed by an inert
    // `true` carrying the redirect.
    let tree = f.ast("sh", "(cat data) > out")?;
    assert_eq!(tree["op"], "seq");
    assert_eq!(tree["left"]["op"], "subshell");
    assert_eq!(tree["right"]["redirects"][0]["kind"], "out");
    let tree = f.ast("sh", "{ cat data; } > out")?;
    assert_eq!(tree["op"], "seq");
    assert_eq!(tree["right"]["redirects"][0]["kind"], "out");
    // Unbalanced or empty groups stay opaque.
    for code in [
        "()",
        "(cat data",
        "cat data)",
        "{ cat data",
        "{ cat data; ",
        "{}",
        "cat data; )",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn grep_include_exclude_patterns_are_literal_arguments() -> Result<()> {
    let f = Fixture::new()?;
    // The checker gates `--include`/`--exclude` itself: the frontend
    // only requires literal words, so the pattern passes through
    // unchanged whether attached or separate.
    for (code, args) in [
        (
            "grep --include '*.rs' a data",
            json!([{"lit": "--include"}, {"lit": "*.rs"}, {"lit": "a"}, {"lit": "data"}]),
        ),
        (
            "grep --include='*.rs' a data",
            json!([{"lit": "--include=*.rs"}, {"lit": "a"}, {"lit": "data"}]),
        ),
        (
            "grep -r --include '*.rs' --exclude '*.log' a src",
            json!([
                {"lit": "-r"},
                {"lit": "--include"},
                {"lit": "*.rs"},
                {"lit": "--exclude"},
                {"lit": "*.log"},
                {"lit": "a"},
                {"lit": "src"}
            ]),
        ),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
        assert_eq!(tree["cmd"], json!({"lit": "grep"}), "{code}");
        assert_eq!(tree["args"], args, "{code}");
    }
    // A dynamic pattern is a variable word the checker must decide:
    // no frontend binding names it, so the checker refuses it.
    let tree = f.ast("sh", "grep --include $pat a data")?;
    assert_eq!(tree["op"], "simple");
    assert_eq!(tree["args"][1], json!({"split": {"var": "pat"}}));
    Ok(())
}

#[test]
fn process_substitution_desugars_to_sequenced_programs() -> Result<()> {
    let f = Fixture::new()?;
    // A producer sequences before the enclosing command and a
    // consumer after it, each with the sentinel standing in for
    // the placeholder argument.
    let tree = f.ast("sh", "diff <(cat a) <(cat b)")?;
    assert_eq!(tree["op"], "seq");
    assert_eq!(tree["left"]["cmd"], json!({"lit": "cat"}));
    assert_eq!(tree["right"]["left"]["cmd"], json!({"lit": "cat"}));
    assert_eq!(
        tree["right"]["right"]["args"],
        json!([{"lit": "\0procsubst"}, {"lit": "\0procsubst"}])
    );
    let tree = f.ast("sh", "sort -k 2 -r <(cut -d: -f1 hosts) data")?;
    assert_eq!(tree["left"]["cmd"], json!({"lit": "cut"}));
    assert_eq!(tree["right"]["args"][3], json!({"lit": "\0procsubst"}));
    let tree = f.ast("sh", "cat data | tee >(sort -o out)")?;
    assert_eq!(tree["op"], "pipe");
    assert_eq!(tree["right"]["op"], "seq");
    assert_eq!(tree["right"]["left"]["cmd"], json!({"lit": "tee"}));
    assert_eq!(
        tree["right"]["left"]["args"],
        json!([{"lit": "\0procsubst"}])
    );
    assert_eq!(tree["right"]["right"]["cmd"], json!({"lit": "sort"}));
    // A quoted body stays raw until the parser re-lexes it.
    let tree = f.ast("sh", "diff <(cat 'a b') data")?;
    assert_eq!(tree["left"]["args"][0], json!({"lit": "a b"}));
    // Nested substitution, a pipeline body, an empty body, a
    // substitution as command word or redirect target, a `cd`
    // body, and a `cd` in a consumer body stay opaque.
    for code in [
        "diff <(cat <(cat a)) b",
        "diff <(cat a | sort) b",
        "diff <() b",
        "<(cat a)",
        "cat data > >(sort)",
        "diff <(cd sub) b",
        "diff <(cat a) >(cd sub)",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    // A substitution keeps its argument position for every command,
    // so the words around it keep their roles: a pattern stays a
    // pattern, an output stays an output, an option value stays a
    // value. The checker skips only the placeholder itself.
    for (code, cmd, args) in [
        (
            "grep <(echo x) data",
            "grep",
            json!([{"lit": "\0procsubst"}, {"lit": "data"}]),
        ),
        (
            "grep -f <(echo x) data",
            "grep",
            json!([{"lit": "-f"}, {"lit": "\0procsubst"}, {"lit": "data"}]),
        ),
        (
            "uniq <(cat a) out",
            "uniq",
            json!([{"lit": "\0procsubst"}, {"lit": "out"}]),
        ),
        (
            "xxd <(cat a) out",
            "xxd",
            json!([{"lit": "\0procsubst"}, {"lit": "out"}]),
        ),
        (
            "sort -o <(cat a) out",
            "sort",
            json!([{"lit": "-o"}, {"lit": "\0procsubst"}, {"lit": "out"}]),
        ),
        (
            "head -n <(cat a) data",
            "head",
            json!([{"lit": "-n"}, {"lit": "\0procsubst"}, {"lit": "data"}]),
        ),
        (
            "cut -s -d <(cat a) data",
            "cut",
            json!([{"lit": "-s"}, {"lit": "-d"}, {"lit": "\0procsubst"}, {"lit": "data"}]),
        ),
        (
            "f() { uniq $1 out; }; f <(cat a)",
            "uniq",
            json!([{"lit": "\0procsubst"}, {"lit": "out"}]),
        ),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "seq", "{code}");
        let right = &tree["right"];
        let leaf = if right["op"] == "seq" {
            &right["right"]
        } else {
            right
        };
        assert_eq!(leaf["cmd"], json!({"lit": cmd}), "{code}");
        assert_eq!(leaf["args"], args, "{code}");
    }
    // A substitution in a function body desugars inside the body,
    // so the call keeps the sequenced form.
    let tree = f.ast("sh", "f() { diff <(cat a) b; }; f")?;
    assert_eq!(tree["right"]["op"], "seq");
    // `run` takes no `Seq`, so a desugared program has no native
    // plan even though the checker decides it.
    let out = f.cli().args(["run", "-c", "diff <(cat a) b"]).output()?;
    assert!(!out.status.success());
    Ok(())
}

#[test]
fn background_jobs_desugar_to_subshells() -> Result<()> {
    let f = Fixture::new()?;
    // A trailing `&` backgrounds only the segment since the last
    // separator, desugared to the existing subshell node, so the
    // checker keeps the child's trace and its `cd` ends with it.
    let tree = f.ast("sh", "cat data &")?;
    assert_eq!(tree["op"], "subshell");
    assert_eq!(tree["child"]["cmd"], json!({"lit": "cat"}));
    let tree = f.ast("sh", "cat data & echo done")?;
    assert_eq!(tree["op"], "seq");
    assert_eq!(tree["left"]["op"], "subshell");
    assert_eq!(tree["left"]["child"]["cmd"], json!({"lit": "cat"}));
    assert_eq!(tree["right"]["cmd"], json!({"lit": "echo"}));
    // Every job is kept, and a `;` before the `&` leaves the
    // earlier segment in the parent shell.
    let tree = f.ast("sh", "cat a & cat b &")?;
    assert_eq!(tree["op"], "seq");
    assert_eq!(tree["left"]["op"], "subshell");
    assert_eq!(tree["right"]["op"], "subshell");
    let tree = f.ast("sh", "echo a; cat data & echo b")?;
    assert_eq!(tree["op"], "seq");
    assert_eq!(tree["left"]["right"]["op"], "subshell");
    assert_eq!(tree["left"]["left"]["cmd"], json!({"lit": "echo"}));
    // A compound and a pipeline background as a whole.
    let tree = f.ast("sh", "(cat data) &")?;
    assert_eq!(tree["child"]["op"], "subshell");
    let tree = f.ast("sh", "cat data | grep needle &")?;
    assert_eq!(tree["op"], "subshell");
    assert_eq!(tree["child"]["op"], "pipe");
    // A group runs in one child, so its functions end with it.
    let tree = f.ast("sh", "{ cat a; cat b; } & echo")?;
    assert_eq!(tree["left"]["op"], "subshell");
    assert_eq!(tree["left"]["child"]["op"], "seq");
    let tree = f.ast("sh", "{ cat() { echo; }; true; } & cat data")?;
    assert_eq!(tree["op"], "opaque");
    // The both-streams redirect is not a background separator.
    let tree = f.ast("sh", "cat data &> out")?;
    assert_eq!(tree["op"], "simple");
    assert_eq!(tree["redirects"][0]["kind"], "out");
    // `wait`, `jobs`, `disown`, `fg`, `bg` and `suspend` only touch
    // the job table (or stop the current shell), and `shift` only
    // discards positional parameters.
    for code in [
        "wait",
        "wait 1",
        "jobs",
        "jobs -l",
        "disown -h %1",
        "shift",
        "shift 0",
        "shift 2",
        "fg",
        "fg %1",
        "fg 42",
        "bg %-",
        "suspend",
        "suspend TERM",
        "suspend -9",
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
    }
    // `type` and `hash` only report or forget command-table state:
    // they open no file, so they reach the checker as simple
    // commands. A dynamic word stays opaque, as for the other
    // analysis-only builtins.
    for code in [
        "type cat",
        "type -t cat",
        "type -a -P cat",
        "hash",
        "hash -r",
        "hash cat ls",
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
    }
    // A function call has its arguments in place before `shift` runs, and
    // the parser replaces `break`, `continue`, `exit` and `return`.
    for code in [
        "g() { shift; cat $1; }; g a b",
        "g() { if true; then shift; fi; cat $1; }; g a b",
        "break() { cat a; }; for x in 1; do break; done",
        "continue() { cat a; }",
        "exit() { cat a; }; exit",
        "return() { cat a; }; return",
        "function exit { cat a; }",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    for code in ["type $x", "hash $x"] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    // `umask` only prints or sets the file creation mask, and
    // `ulimit` only prints or sets process limits.
    for code in [
        "umask",
        "umask 022",
        "umask 077",
        "umask 0",
        "ulimit",
        "ulimit -n",
        "ulimit -n 1024",
        "ulimit -H -n unlimited",
        "ulimit -S -u soft",
        "ulimit -h -f",
        "ulimit 1024",
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
    }
    // Non-octal or symbolic masks, unknown resources, bad values,
    // clustered forms, extra operands and dynamic words stay
    // opaque. `fg -n` and `bg %cat` parse as simple commands;
    // the checker's option gates refuse them, as the
    // ToolOptions guards assert.
    for code in [
        "umask 8",
        "umask 0228",
        "umask u=rwx,go=rx",
        "umask 022 077",
        "umask $x",
        "ulimit -z 1",
        "ulimit -n -1",
        "ulimit -n 1x",
        "ulimit -n 1 2",
        "ulimit -HS n",
        "ulimit -n $x",
        "ulimit -n 1 u",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    assert_eq!(f.ast("sh", "fg -n")?["op"], "simple");
    assert_eq!(f.ast("sh", "bg %cat")?["op"], "simple");

    // A dynamic job id, a leading `&` and a missing redirect
    // target stay opaque, as does a dynamic `shift` count.
    // `shift 1 2` parses as a simple command; the checker's
    // `shiftOk` refuses its second argument.
    for code in [
        "wait $x",
        "& echo hi",
        "cat data &>",
        "cat data & &",
        "shift $n",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    assert_eq!(f.ast("sh", "shift 1 2")?["op"], "simple");
    // Report-only shell-state queries open no file.
    for code in [
        "caller",
        "caller 0",
        "caller 12",
        "help",
        "help cd",
        "help if",
        "shopt",
        "shopt -p",
        "shopt -q histappend",
        "shopt -o",
        "shopt -o errexit",
        "enable",
        "enable -p",
        "enable -a",
        "trap -p",
        "trap -p INT",
        "trap -p 2",
        "trap -l",
        "bind",
        "bind -l",
        "bind -p",
        "bind -q",
        "bind -V",
        "bind -v bell-style",
        "fc -l",
        "fc -l 10",
        "fc -l 1 10",
        "logout",
        "logout 0",
        "logout 3",
        "alias",
        "alias -p",
        "alias ll",
        "unalias -a",
        "unalias ll",
        "unalias ll la",
        "history",
        "times",
        "kill -l",
        "kill -L",
        "history 5",
        "history -p echo hi",
        "history -p 'echo $HOME'",
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
    }
    // `dirs` with no argument lists the directory stack, and
    // `-v`/`-l` clusters only change how it is printed.
    for code in ["dirs", "dirs -v", "dirs -l", "dirs -vl", "dirs -v -l"] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
    }
    // Clearing, separator, indexed and dynamic forms stay
    // opaque, and `popd` pops the unmodeled stack, so it stays
    // opaque too. `pushd` with a plain directory threads like
    // `cd`; see `pushd_threads_like_cd_and_popd_stays_opaque`.
    for code in [
        "dirs -c", "dirs -p", "dirs -n", "dirs 0", "dirs +1", "dirs -x", "dirs $x", "popd",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    // Mutating forms, history-file forms, editor forms and dynamic
    // words stay opaque. `kill` forms that send a signal, name one
    // signal for lookup, or use a dynamic word stay opaque too.
    for code in [
        "times 1",
        "times -p",
        "times $x",
        "kill",
        "kill 1",
        "kill -9 1",
        "kill -s TERM 1",
        "kill -l 9",
        "kill -l -L",
        "kill $x",
        "caller -1",
        "caller x",
        "caller 1 2",
        "caller $n",
        "help -x",
        "help cd pwd",
        "help $n",
        "shopt -s histappend",
        "shopt -u histappend",
        "shopt -o -x",
        "shopt -o errexit extra",
        "shopt -q",
        "shopt histappend",
        "shopt -p x",
        "shopt -q $n",
        "enable cd",
        "enable -n cd",
        "enable -f x.sh",
        "enable -p cd",
        "enable -a cd",
        "enable -d cd",
        "trap",
        "trap 'echo hi' INT",
        "trap '' INT",
        "trap -p -x",
        "trap -p INT TERM",
        "trap -l INT",
        "trap -p $n",
        "bind -x",
        "bind -s x",
        "bind -w cd",
        "bind -P prompt",
        "bind -m emacs",
        "bind -f bindings",
        "bind -v",
        "bind -v $n",
        "bind -v a b",
        "fc",
        "fc 3",
        "fc -e vi",
        "fc -l x",
        "fc -l 1 2 3",
        "fc -r hist",
        "fc -w hist",
        "fc -l $n",
        "logout x",
        "logout -1",
        "logout 0 1",
        "logout $n",
        "alias ll=ls -l",
        "alias ll la",
        "alias -x",
        "alias $n",
        "alias ''",
        "unalias",
        "unalias -v ll",
        "unalias -- ll",
        "unalias ll=ls -l",
        "unalias -x",
        "unalias $n",
        "unalias ''",
        "history -c",
        "history -d 1",
        "history -a",
        "history -n",
        "history -r hist",
        "history -w hist",
        "history -s 'echo hi'",
        "history x",
        "history -p",
        "history -p -x",
        "history 1 2",
        "history $n",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn trailing_redirects_on_compound_commands() -> Result<()> {
    let f = Fixture::new()?;
    // A trailing redirection list on a compound command desugars to
    // the compound followed by an inert `true` carrying the list,
    // so the checker's existing redirect rules decide it.
    for (code, kind) in [
        ("while cat data; do echo x; done < file.txt", "in"),
        ("for x in a b; do echo $x; done > out/list", "out"),
        ("if grep -q needle data; then cat data; fi > out/log", "out"),
        ("until cat data; do echo x; done >> out/log", "append"),
        ("{ echo hi; } > out/log", "out"),
        ("(cat data) > out/log", "out"),
        ("case $x in a) echo yes;; esac > out/log", "out"),
        ("while cat data; do echo x; done 2> err", "err_out"),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "seq", "{code}");
        assert_eq!(tree["right"]["cmd"], json!({"lit": "true"}), "{code}");
        assert_eq!(tree["right"]["redirects"][0]["kind"], kind, "{code}");
    }
    // The compound stays in the left branch, unchanged.
    let tree = f.ast("sh", "for x in a b; do echo $x; done > out/list")?;
    assert_eq!(tree["left"]["op"], "for_in");
    let tree = f.ast("sh", "(cat data) > out/log")?;
    assert_eq!(tree["left"]["op"], "subshell");
    // Multiple redirections keep their order.
    let tree = f.ast("sh", "until cat data; do echo x; done >> out/log 2>&1")?;
    assert_eq!(tree["right"]["redirects"].as_array().map(Vec::len), Some(2));
    assert_eq!(tree["right"]["redirects"][1]["kind"], "err_merge");
    // A redirect after a function definition applies at each call.
    let tree = f.ast("sh", "f() { cat data; } > out/log; f")?;
    assert_eq!(tree["right"]["op"], "seq");
    assert_eq!(tree["right"]["right"]["redirects"][0]["kind"], "out");
    // A missing target, a duplicate stderr redirection and a stray
    // token after the list stay opaque.
    for code in [
        "for x in a; do echo $x; done >",
        "while cat data; do echo x; done 2> err 2> err2",
        "while cat data; do echo x; done > out/log extra",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn unset_names_are_analysis_only() -> Result<()> {
    let f = Fixture::new()?;
    for code in [
        "unset FOO",
        "unset FOO BAR",
        "unset -v FOO",
        "unset -v FOO BAR",
        "unset FOO -v BAR",
        "unset x_1 _y",
        "unset FOO; cat data",
    ] {
        let tree = f.ast("sh", code)?;
        assert_ne!(tree["op"], "opaque", "{code}");
    }
    let tree = f.ast("sh", "unset -v FOO")?;
    assert_eq!(tree["op"], "simple");
    assert_eq!(tree["cmd"], json!({"lit": "unset"}));
    assert_eq!(tree["args"], json!([{"lit": "-v"}, {"lit": "FOO"}]));
    // Function and nameref unsets, bad names, flags and dynamic words
    // stay opaque.
    for code in [
        "unset",
        "unset -v",
        "unset -f f",
        "unset -n ref",
        "unset -x",
        "unset 1x",
        "unset FOO=bar",
        "unset $name",
        "unset *.txt",
        "unset FOO -f",
        // The name of a loop variable or a function.
        "for x in a; do unset x; cat ${x:-data}; done",
        "for x in a; do unset -v y x; done",
        "for x in a; do echo $x; done; unset x",
        "f() { unset x; }; for x in a; do f; done",
        "f() { unset $1; }; for x in a; do f x; done",
        "cat() { echo; }; unset cat; cat data",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    // No native lowering.
    f.peer(&report("PROVED").to_string(), 0)?;
    for code in ["unset FOO", "unset FOO; echo done"] {
        let out = f.cli().args(["run", "-c", code]).output()?;
        assert_eq!(out.status.code(), Some(1), "{code}");
        assert!(
            String::from_utf8(out.stderr)?.contains("unsupported native"),
            "{code}"
        );
    }
    Ok(())
}

#[test]
fn set_options_and_colon_are_analysis_only() -> Result<()> {
    let f = Fixture::new()?;
    for code in [
        "set -e",
        "set -e -u -o pipefail",
        "set -eu -x",
        "set +e +u -f",
        "set -o pipefail",
        "set +o pipefail",
        "set -e +o pipefail -u",
        ":",
        ": data other",
        "set -e; : data; echo done",
    ] {
        let tree = f.ast("sh", code)?;
        // `:` keeps a `simple` node, like `true`; `set` is its own.
        assert_ne!(tree["op"], "opaque", "{code}");
        if code.starts_with("set -e;") {
            assert_eq!(tree["op"], "seq", "{code}");
        }
    }
    let tree = f.ast("sh", "set -e -u")?;
    assert_eq!(tree["op"], "simple");
    assert_eq!(tree["cmd"], json!({"lit": "set"}));
    assert_eq!(tree["args"], json!([{"lit": "-e"}, {"lit": "-u"}]));
    let tree = f.ast("sh", ": data")?;
    assert_eq!(tree["cmd"], json!({"lit": ":"}));
    // `set` forms that read or assign state, and dynamic words, stay opaque.
    for code in [
        "set -a",
        "set -o errexit",
        "set +o noglob",
        "set -- arg",
        "set arg",
        "set -",
        "set",
        "set -e $flag",
        "set -o",
        "set -e -z",
        ": $name",
        ": *.txt",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    // Neither form has a native lowering.
    f.peer(&report("PROVED").to_string(), 0)?;
    for code in [": data", "set -e", "set -e; echo done"] {
        let out = f.cli().args(["run", "-c", code]).output()?;
        assert_eq!(out.status.code(), Some(1), "{code}");
        assert!(
            String::from_utf8(out.stderr)?.contains("unsupported native"),
            "{code}"
        );
    }
    Ok(())
}

#[test]
fn coproc_desugars_to_a_subshell_around_its_command() -> Result<()> {
    let f = Fixture::new()?;
    // `coproc` runs its command in a subshell, so the IR is a
    // subshell around the wrapped pipeline, exactly as for a
    // `&` backgrounding.
    for (code, child) in [
        ("coproc cat data", "simple"),
        ("coproc { cat data; }", "simple"),
        ("coproc (cat data)", "subshell"),
        ("coproc myname { cat data; }", "simple"),
        ("coproc myname (cat data)", "subshell"),
        ("coproc myname if cat data; then echo x; fi", "if_else"),
        ("coproc myname [[ -f data ]]", "simple"),
        ("coproc cat data | grep needle", "pipe"),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "subshell", "{code}");
        assert_eq!(tree["child"]["op"], child, "{code}");
    }
    // A simple command's first word is the command itself:
    // `coproc cat data` is the subshell around `cat`, and it is
    // byte-identical to the explicit subshell form.
    assert_eq!(f.ast("sh", "coproc cat data")?, f.ast("sh", "(cat data)")?);
    let tree = f.ast("sh", "coproc cat data > out")?;
    assert_eq!(tree["child"]["cmd"], json!({"lit": "cat"}));
    assert_eq!(tree["child"]["redirects"][0]["kind"], "out");
    // A named coproc still runs in a subshell, and a following
    // command is a sibling, not part of the coproc.
    let tree = f.ast("sh", "coproc cat data; echo after")?;
    assert_eq!(tree["op"], "seq");
    assert_eq!(tree["left"]["op"], "subshell");
    assert_eq!(tree["right"]["cmd"], json!({"lit": "echo"}));
    // A bare `coproc`, a name before a simple command (the name
    // would be the command word, which does not exist), and a
    // dynamic name stay opaque.
    for code in ["coproc", "coproc myname echo hi", "coproc $name { cat; }"] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}
#[test]
fn launch_wrappers_desugar_to_the_wrapped_pipeline() -> Result<()> {
    let f = Fixture::new()?;
    // `time`, `command` and `builtin` only change how the wrapped
    // pipeline is launched or timed, never what it does, so the IR
    // is the wrapped pipeline itself.
    for (code, cmd) in [
        ("time cat data", "cat"),
        ("time -p cat data", "cat"),
        ("time -v cat data", "cat"),
        ("command cat data", "cat"),
        ("builtin echo hi", "echo"),
        ("time time cat data", "cat"),
        ("time command cat data", "cat"),
        ("command builtin echo hi", "echo"),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
        assert_eq!(tree["cmd"], json!({"lit": cmd}), "{code}");
    }
    let tree = f.ast("sh", "time cat data | grep needle")?;
    assert_eq!(tree["op"], "pipe");
    // A wrapper composes with `!` in either order.
    let tree = f.ast("sh", "time ! cat data")?;
    assert_eq!(tree["op"], "neg");
    let tree = f.ast("sh", "! time cat data")?;
    assert_eq!(tree["op"], "neg");
    let tree = f.ast("sh", "time command cat data")?;
    assert_eq!(tree["op"], "simple");
    // Bare wrappers, a `-p` PATH override, an unknown `time` flag,
    // a wrapper after a pipe, and `exec` stay opaque.
    for code in [
        "time",
        "command",
        "builtin",
        "command -p cat data",
        "builtin -p echo hi",
        "time -x cat data",
        "cat a | time cat b",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn command_and_builtin_reports_are_inert() -> Result<()> {
    let f = Fixture::new()?;
    // `command -v` / `command -V` / `builtin -v` only report how a
    // name resolves: they run nothing and open no file, so the IR
    // is the inert `true` command, exactly as for a plain `true`.
    for code in [
        "command -v cat",
        "command -V cat",
        "command -v cat grep",
        "command -p -v cat",
        "command -v -p cat",
        "builtin -v echo",
        "builtin -v -p cat",
    ] {
        assert_eq!(f.ast("sh", code)?, f.ast("sh", "true")?, "{code}");
    }
    // A report composes with `!` and keeps its redirect on the
    // inert command, so a redirect still records its file event.
    let tree = f.ast("sh", "! command -v cat")?;
    assert_eq!(tree["op"], "neg");
    assert_eq!(tree["child"]["cmd"], json!({"lit": "true"}));
    let tree = f.ast("sh", "command -v cat > out/log")?;
    assert_eq!(tree["op"], "seq");
    assert_eq!(tree["right"]["redirects"][0]["kind"], "out");
    // `command -p` without a report stays opaque, as before, and
    // a report of a dynamic name stays opaque.
    for code in [
        "command -v",
        "command -v $name",
        "command -x cat",
        "command -p cat data",
        "builtin -p echo hi",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn read_and_exec_bindings_and_replacement_are_analysis_only() -> Result<()> {
    let f = Fixture::new()?;
    // `read` consumes stdin and binds variables, which the checker
    // does not track; the `<` redirect records the input read.
    let tree = f.ast("sh", "read x < data")?;
    assert_eq!(tree["op"], "simple");
    assert_eq!(tree["cmd"], json!({"lit": "read"}));
    assert_eq!(tree["args"], json!([{"lit": "x"}]));
    assert_eq!(
        tree["redirects"],
        json!([{"kind": "in", "target": {"lit": "data"}}])
    );
    for code in [
        "read -r x",
        "read -s -r x y_1",
        "read x y z < data",
        "read -r x <<< line",
        "read x; echo done",
        "while read -r line < data; do echo \"$line\"; done",
    ] {
        assert_ne!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    // Value-taking flags, unknown flags, bad names and dynamic
    // words stay opaque.
    for code in [
        "read",
        "read -p prompt x",
        "read -a arr",
        "read -d '' x",
        "read -t 5 x",
        "read -n 1 x",
        "read -u 3 x",
        "read -e x",
        "read -z x",
        "read 1x",
        "read $name",
        "read *.txt",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    // `mapfile`/`readarray` consume stdin and bind one array, which
    // the checker does not track; the `<` redirect records the
    // input read. Only the valueless `-r` and `-t` flags and one
    // literal name are accepted.
    let tree = f.ast("sh", "mapfile -t lines < data")?;
    assert_eq!(tree["op"], "simple");
    assert_eq!(tree["cmd"], json!({"lit": "mapfile"}));
    assert_eq!(tree["args"], json!([{"lit": "-t"}, {"lit": "lines"}]));
    assert_eq!(
        tree["redirects"],
        json!([{"kind": "in", "target": {"lit": "data"}}])
    );
    for code in [
        "mapfile lines",
        "mapfile -r -t lines",
        "readarray arr < data",
        "readarray -t arr <<< line",
        "mapfile -t lines < data; echo done",
    ] {
        assert_ne!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    // Value-taking flags, callbacks, bad names, extra names and
    // dynamic words stay opaque.
    for code in [
        "mapfile",
        "mapfile -d ',' lines",
        "mapfile -n 2 lines",
        "mapfile -O 1 lines",
        "mapfile -s 1 lines",
        "mapfile -u 3 lines",
        "mapfile -C callback lines",
        "mapfile -c 1 lines",
        "mapfile a b",
        "mapfile 1x",
        "mapfile $name",
        "for x in a; do mapfile -t x <<< b; cat \"$x\"; done",
        "for x in a; do readarray x < data; done",
        "mapfile -t PATH <<< .; cat data",
        "mapfile IFS < data",
        "mapfile x < data; ((x))",
        "mapfile *.txt",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    // `mapfile` has no native lowering.
    let out = f
        .cli()
        .args(["run", "-c", "mapfile -t lines < data"])
        .output()?;
    assert_eq!(out.status.code(), Some(1));
    assert!(
        String::from_utf8(out.stderr)?.contains("unsupported native"),
        "mapfile -t lines < data"
    );
    // `getopts` binds only its name, `OPTARG` and `OPTIND`, which
    // the checker does not track, and opens no file. The optstring
    // is a literal of option letters and digits with `:`/`?`
    // markers and at least one option.
    for code in [
        "getopts ab:c opt",
        "getopts :ab:c opt",
        "getopts a:b opt",
        "getopts -n prog ab:c opt",
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
    }
    // The usual loop form reaches the checker as a while.
    assert_eq!(
        f.ast("sh", "while getopts ab:c opt; do echo \"$opt\"; done")?["op"],
        "while_do"
    );
    // A bad optstring, a flag-like or dynamic name, a `-n` without
    // a program name, extra operands, and a binding of a loop
    // variable, a function name, a special variable or an
    // arithmetic name stay opaque.
    for code in [
        "getopts",
        "getopts ab:c",
        "getopts '' opt",
        "getopts '::' opt",
        "getopts 'a-b' opt",
        "getopts 'a b' opt",
        "getopts ab:c 1opt",
        "getopts ab:c $opt",
        "getopts ab:c opt extra",
        "getopts -n ab:c opt",
        "getopts -n -x ab:c opt",
        "getopts -n prog ab:c opt extra",
        "for opt in a; do getopts ab:c opt; done",
        "getopts ab:c PATH",
        "getopts ab:c OPTIND",
        "getopts ab:c OPTARG",
        "getopts ab:c opt; ((opt))",
        "getopts ab:c opt; ((opt + 1))",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    // `getopts` has no native lowering.
    let out = f.cli().args(["run", "-c", "getopts ab:c opt"]).output()?;
    assert_eq!(out.status.code(), Some(1));
    assert!(
        String::from_utf8(out.stderr)?.contains("unsupported native"),
        "getopts ab:c opt"
    );
    // `exec` replaces the shell with the wrapped command, so the IR
    // is the wrapped pipeline itself.
    for (code, cmd) in [
        ("exec cat data", "cat"),
        ("exec -a name cat data", "cat"),
        ("exec -c cat data", "cat"),
        ("exec -l cat data", "cat"),
        ("exec -a name -l cat data", "cat"),
        ("exec grep needle data", "grep"),
        ("exec cat -x data", "cat"),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
        assert_eq!(tree["cmd"], json!({"lit": cmd}), "{code}");
    }
    let tree = f.ast("sh", "exec cat data | grep needle")?;
    assert_eq!(tree["op"], "pipe");
    // A bare `exec`, a flag without a command and an unknown flag
    // stay opaque. A flag after the command word belongs to the
    // wrapped command, not to `exec`.
    for code in [
        "exec",
        "exec -c",
        "exec -a",
        "exec -a name",
        "exec -x cat data",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    // `read` has no native lowering.
    f.peer(&report("PROVED").to_string(), 0)?;
    let out = f.cli().args(["run", "-c", "read x < data"]).output()?;
    assert_eq!(out.status.code(), Some(1));
    assert!(
        String::from_utf8(out.stderr)?.contains("unsupported native"),
        "read x < data"
    );
    // `exec cat data` desugars to `cat data`, which the native
    // planner accepts only through a checker decision; a bare
    // `exec` never reaches it.
    Ok(())
}

#[test]
fn function_definitions_expand_calls_with_positional_arguments() -> Result<()> {
    let f = Fixture::new()?;
    // A definition lowers to the inert `true` command, and a call
    // expands to its body with `$1`..`$9` substituted in place.
    let tree = f.ast("sh", "greet() { echo hello $1; }; greet world")?;
    assert_eq!(tree["op"], "seq");
    assert_eq!(tree["left"]["cmd"], json!({"lit": "true"}));
    assert_eq!(tree["right"]["cmd"], json!({"lit": "echo"}));
    assert_eq!(
        tree["right"]["args"],
        json!([{"lit": "hello"}, {"lit": "world"}])
    );
    // The `function` keyword and a spaced `name ()` are the same
    // definition. A subshell body keeps its node.
    for code in [
        "function greet { echo hello $1; }; greet world",
        "function greet() { echo hello $1; }; greet world",
        "greet () { echo hello $1; }; greet world",
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "seq", "{code}");
        assert_eq!(
            tree["right"]["args"],
            json!([{"lit": "hello"}, {"lit": "world"}]),
            "{code}"
        );
    }
    let tree = f.ast("sh", "greet() (cd sub); greet")?;
    assert_eq!(tree["right"]["op"], "subshell");
    // Multi-command bodies, `if`, `while` and `for` bodies, and
    // nested calls expand recursively.
    let tree = f.ast("sh", "greet() { cat $1; echo done; }; greet data")?;
    assert_eq!(tree["right"]["op"], "seq");
    assert_eq!(tree["right"]["left"]["args"], json!([{"lit": "data"}]));
    let tree = f.ast(
        "sh",
        "greet() { if cat $1; then echo yes; fi; }; greet data",
    )?;
    assert_eq!(tree["right"]["op"], "if_else");
    assert_eq!(tree["right"]["cond"]["args"], json!([{"lit": "data"}]));
    let tree = f.ast(
        "sh",
        "greet() { while grep -q $1 data; do cat data; done; }; greet needle",
    )?;
    assert_eq!(tree["right"]["op"], "while_do");
    assert_eq!(tree["right"]["cond"]["args"][1], json!({"lit": "needle"}));
    let tree = f.ast(
        "sh",
        "greet() { for f in $1; do cat $f; done; }; greet data",
    )?;
    assert_eq!(tree["right"]["op"], "for_in");
    assert_eq!(tree["right"]["items"], json!([{"lit": "data"}]));
    let tree = f.ast(
        "sh",
        "helper() { cat $1; }; greet() { helper $1; }; greet data",
    )?;
    assert_eq!(tree["right"]["cmd"], json!({"lit": "cat"}));
    assert_eq!(tree["right"]["args"], json!([{"lit": "data"}]));
    // A call expands in a pipeline, under `&&`, and in a subshell.
    let tree = f.ast("sh", "greet() { cat $1; }; greet data | wc -l")?;
    assert_eq!(tree["right"]["op"], "pipe");
    assert_eq!(tree["right"]["left"]["args"], json!([{"lit": "data"}]));
    let tree = f.ast("sh", "greet() { echo hi; } && greet")?;
    assert_eq!(tree["op"], "and");
    assert_eq!(tree["right"]["cmd"], json!({"lit": "echo"}));
    let tree = f.ast("sh", "greet() { cat $1; }; (greet data)")?;
    assert_eq!(tree["right"]["op"], "subshell");
    assert_eq!(tree["right"]["child"]["args"], json!([{"lit": "data"}]));
    // Substituted words keep their form: a concatenation splices the
    // argument, and a dynamic argument stays a dynamic word for the
    // checker to decide.
    let tree = f.ast("sh", "greet() { echo pre$1; }; greet x")?;
    assert_eq!(
        tree["right"]["args"][0]["concat"],
        json!([{"lit": "pre"}, {"lit": "x"}])
    );
    let tree = f.ast("sh", "greet() { cat $1; }; greet $HOME")?;
    assert_eq!(tree["right"]["args"], json!([{"split": {"var": "HOME"}}]));
    // Extra arguments are ignored, and a definition alone is inert.
    let tree = f.ast("sh", "greet() { echo $1; }; greet a b")?;
    assert_eq!(tree["right"]["args"], json!([{"lit": "a"}]));
    let tree = f.ast("sh", "greet() { echo hello; }")?;
    assert_eq!(tree["op"], "simple");
    assert_eq!(tree["cmd"], json!({"lit": "true"}));
    // Refusals: a call before its definition, recursion, a duplicate
    // definition, a missing argument, `$0`, an unbound positional
    // parameter, a glob argument, a redirect or assignment on the
    // call, and an unknown command all stay opaque.
    for code in [
        "greet data; greet() { cat $1; }",
        "greet() { greet data; }; greet data",
        "greet() { cat data; }; greet() { cat other; }",
        "greet() { echo $1; }; greet",
        "greet() { cat $1; cat $2; }; greet data",
        "greet() { cat $0; }; greet data",
        "greet() { echo $1; }; greet $1",
        "echo $1",
        "greet() { cat $1; }; greet *.rs",
        "greet() { cat $1; }; greet data > out",
        "greet() { cat $1; }; FOO=bar greet data",
        "greet world",
        "greet() echo hello $1; greet world",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    // `$@` splices every argument into the word list in place, and
    // `"$*"` joins them with spaces; both keep argument order, and
    // a dynamic argument stays a dynamic word for the checker.
    let tree = f.ast("sh", "greet() { cat \"$@\"; }; greet data")?;
    assert_eq!(tree["right"]["args"], json!([{"lit": "data"}]));
    let tree = f.ast("sh", "greet() { cat \"$@\"; }; greet a b")?;
    assert_eq!(tree["right"]["args"], json!([{"lit": "a"}, {"lit": "b"}]));
    let tree = f.ast("sh", "greet() { cat \"$@\"; }; greet")?;
    assert_eq!(tree["right"]["args"], json!([]));
    let tree = f.ast("sh", "greet() { cat \"$*\"; }; greet a b")?;
    assert_eq!(
        tree["right"]["args"],
        json!([{"concat": [{"lit": "a"}, {"lit": " "}, {"lit": "b"}]}])
    );
    let tree = f.ast("sh", "greet() { cat \"$*\"; }; greet data")?;
    assert_eq!(tree["right"]["args"], json!([{"lit": "data"}]));
    let tree = f.ast("sh", "greet() { cat \"$*\"; }; greet")?;
    assert_eq!(tree["right"]["args"], json!([{"lit": ""}]));
    // Unquoted `$@` and `$*` splice the same way, and `"$*"` joins
    // inside a concatenation. `${@}` and `${*}` are the same forms.
    let tree = f.ast("sh", "greet() { echo $@; }; greet a b")?;
    assert_eq!(tree["right"]["args"], json!([{"lit": "a"}, {"lit": "b"}]));
    let tree = f.ast("sh", "greet() { echo \"pre$*\"; }; greet a b")?;
    assert_eq!(
        tree["right"]["args"],
        json!([{"concat": [{"lit": "pre"}, {"lit": "a"}, {"lit": " "}, {"lit": "b"}]}])
    );
    let tree = f.ast("sh", "greet() { echo ${@}; }; greet a b")?;
    assert_eq!(tree["right"]["args"], json!([{"lit": "a"}, {"lit": "b"}]));
    let tree = f.ast("sh", "greet() { echo ${*}; }; greet a b")?;
    assert_eq!(tree["right"]["args"], json!([{"lit": "a"}, {"lit": "b"}]));
    // `$@` splices in a loop item list, keeps a dynamic argument, and
    // forwards to a nested call.
    let tree = f.ast(
        "sh",
        "greet() { for f in \"$@\"; do cat $f; done; }; greet data other",
    )?;
    assert_eq!(
        tree["right"]["items"],
        json!([{"lit": "data"}, {"lit": "other"}])
    );
    let tree = f.ast("sh", "greet() { echo \"$@\"; }; greet a $HOME")?;
    assert_eq!(
        tree["right"]["args"],
        json!([{"lit": "a"}, {"split": {"var": "HOME"}}])
    );
    let tree = f.ast(
        "sh",
        "g() { echo \"$@\"; }; greet() { g \"$@\"; }; greet a b",
    )?;
    assert_eq!(tree["right"]["args"], json!([{"lit": "a"}, {"lit": "b"}]));
    // A whole-word `$@` names one redirect target; assignment values
    // never split, so `$@` and `$*` join like a single parameter.
    let tree = f.ast("sh", "greet() { cat > \"$@\"; }; greet log")?;
    assert_eq!(
        tree["right"]["redirects"],
        json!([{"kind": "out", "target": {"lit": "log"}}])
    );
    let tree = f.ast("sh", "greet() { FOO=$@ cat data; }; greet a b")?;
    assert_eq!(
        tree["right"]["env_assigns"],
        json!([["FOO", {"concat": [{"lit": "a"}, {"lit": " "}, {"lit": "b"}]}]])
    );
    let tree = f.ast("sh", "greet() { FOO=$1 cat data; }; greet data")?;
    assert_eq!(
        tree["right"]["env_assigns"],
        json!([["FOO", {"lit": "data"}]])
    );
    let tree = f.ast("sh", "greet() { FOO=pre$1 cat data; }; greet data")?;
    assert_eq!(
        tree["right"]["env_assigns"],
        json!([["FOO", {"concat": [{"lit": "pre"}, {"lit": "data"}]}]])
    );
    let tree = f.ast("sh", "FOO=$HOME cat data")?;
    assert_eq!(tree["env_assigns"], json!([["FOO", {"var": "HOME"}]]));
    // Refusals: `$@` outside a function, inside a concatenation, as
    // a spliced command or redirect target, or with two arguments
    // for a redirect target.
    for code in [
        "echo \"$@\"",
        "echo $*",
        "greet() { echo x$@; }; greet a b",
        "greet() { echo x$*; }; greet a b",
        // `IFS` decides how words are split and joined.
        "IFS=,; greet() { cat \"$*\"; }; greet a b",
        "IFS=x; for f in axb; do cat $f; done",
        "for IFS in x; do for f in axb; do cat $f; done; done",
        "select IFS in x; do cat axb; done",
        // `select` stores the line that it reads in `REPLY`.
        "for REPLY in a; do select x in b; do cat $REPLY; done; done",
        // A regex match stores its text in `BASH_REMATCH`.
        "for BASH_REMATCH in a; do [[ b =~ b ]]; cat $BASH_REMATCH; done",
        // `read` stores its input in a variable.
        "for x in a; do read x <<< data; cat $x; done",
        "for x in a; do read -r y x <<< data; cat $x; done",
        "f() { read $1 <<< data; }; for x in a; do f x; cat $x; done",
        "read IFS <<< x; f() { cat $1; }; f axb",
        "((IFS=1)); cat data",
        "unset IFS; cat data",
        "greet() { echo \"$@\"x; }; greet a b",
        "greet() { \"$@\" data; }; greet a b",
        "greet() { cat > \"$@\"; }; greet a b",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    // A definition that Bash may skip, or that it makes in a
    // subshell, must not replace a later command.
    for code in [
        "if false; then cat() { true; }; fi; cat data",
        "false && cat() { true; }; cat data",
        "true || cat() { true; }; cat data",
        "case x in y) cat() { true; };; esac; cat data",
        "for i in a; do cat() { true; }; done; cat data",
        "(cat() { true; }); cat data",
        "cat() { true; } | true; cat data",
        "greet() if true; then true; fi | cat data",
        // `command` and `builtin` skip functions.
        "cat() { true; }; command cat data",
        "cat() { true; }; exec cat data",
        "exec() { cat data; }; exec true",
        "let() { cat data; }; let 1",
        "greet() { true; }; command greet",
        "builtin() { cat data; }; builtin true",
        // `case` lowers to `test`, which Bash does not call.
        "test() { cd sub; }; case x in x) true;; esac; cat data",
        // The function runs here, not the command that it hides.
        "cat() { rm data; }; cat < other",
        "cat() { rm data; }; A=1 cat other",
        // `$1` has its value from before the inner loop.
        "greet() { for f in a; do cat $1; done; }; for f in data; do greet $f; done",
        "greet() { for f in a; do cat $1; done; }; for f in data; do greet ${f%x}; done",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn leading_redirections_join_the_command_redirects() -> Result<()> {
    let f = Fixture::new()?;
    // A redirection before the command word names the same file as
    // the trailing form, in the same redirect list.
    for (code, kind, target) in [
        ("> out/log cat data", "out", "out/log"),
        ("< data cat", "in", "data"),
        (">> out/log cat data", "append", "out/log"),
        ("2> err.log cat data", "err_out", "err.log"),
        ("2>> err.log cat data", "err_append", "err.log"),
        ("2>&1 cat data", "err_merge", "1"),
        ("<<< hi cat data", "herestring", "hi"),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
        assert_eq!(tree["cmd"], json!({"lit": "cat"}), "{code}");
        assert!(
            tree["redirects"].as_array().is_some_and(|r| r.len() == 1),
            "{code}"
        );
        assert_eq!(tree["redirects"][0]["kind"], kind, "{code}");
        assert_eq!(
            tree["redirects"][0]["target"],
            json!({"lit": target}),
            "{code}"
        );
    }
    // Leading and trailing redirections keep source order.
    let tree = f.ast("sh", "> out/log 2> err.log cat data")?;
    assert_eq!(tree["redirects"][0]["kind"], "out");
    assert_eq!(tree["redirects"][1]["kind"], "err_out");
    let tree = f.ast("sh", "cat data > out/log 2> err.log")?;
    assert_eq!(tree["redirects"][0]["kind"], "out");
    assert_eq!(tree["redirects"][1]["kind"], "err_out");
    // Assignments interleave with leading redirections.
    let tree = f.ast("sh", "FOO=bar > out/log cat data")?;
    assert_eq!(tree["cmd"], json!({"lit": "cat"}));
    assert_eq!(tree["redirects"][0]["kind"], "out");
    assert_eq!(tree["env_assigns"], json!([["FOO", {"lit": "bar"}]]));
    let tree = f.ast("sh", "> out/log FOO=bar cat data")?;
    assert_eq!(tree["cmd"], json!({"lit": "cat"}));
    assert_eq!(tree["redirects"][0]["kind"], "out");
    assert_eq!(tree["env_assigns"], json!([["FOO", {"lit": "bar"}]]));
    // A statement of only redirections or assignments lowers to the
    // inert `true` carrying them, exactly as a bare assignment does.
    let tree = f.ast("sh", "> out/log")?;
    assert_eq!(tree["cmd"], json!({"lit": "true"}));
    assert_eq!(tree["redirects"][0]["kind"], "out");
    let tree = f.ast("sh", "FOO=bar > out/log")?;
    assert_eq!(tree["cmd"], json!({"lit": "true"}));
    assert_eq!(tree["redirects"][0]["kind"], "out");
    assert_eq!(tree["env_assigns"], json!([["FOO", {"lit": "bar"}]]));
    // Duplicate stderr, a missing target, and a redirected `cd`
    // stay opaque.
    for code in [
        "2> a cat data 2> b",
        "2> a 2> b cat data",
        ">",
        "> out/log cat data 2> a 2> b",
        "> out/log cd sub",
        "FOO=bar > out/log cd sub",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    // An assignment without a command changes the loop variable.
    for code in [
        "for x in a; do x=data; cat $x; done",
        "for x in a; do x=data > out/log; cat $x; done",
        "for x in a; do > out/log x=data; cat $x; done",
        "f() { x=data; }; for x in a; do f; cat $x; done",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    let tree = f.ast("sh", "for x in a; do x=data cat $x; done")?;
    assert_ne!(tree["op"], "opaque");
    Ok(())
}

#[test]
fn tilde_expands_to_the_home_variable() -> Result<()> {
    let f = Fixture::new()?;
    // A leading `~` is `$HOME`, so the word is the variable itself or a
    // concatenation headed by it, exactly as for `${HOME}/data`. The
    // checker decides `HOME` from the environment it binds, so an
    // unbound `HOME` stays opaque there, never a guessed path.
    for (code, arg) in [
        ("cat ~", json!({"var": "HOME"})),
        (
            "cat ~/data",
            json!({"concat": [{"var": "HOME"}, {"lit": "/data"}]}),
        ),
        (
            "cat ~/data/sub",
            json!({"concat": [{"var": "HOME"}, {"lit": "/data/sub"}]}),
        ),
        ("cat ~/", json!({"concat": [{"var": "HOME"}, {"lit": "/"}]})),
        (
            "cat ~/data > out/log",
            json!({"concat": [{"var": "HOME"}, {"lit": "/data"}]}),
        ),
        (
            "ls ~/bin",
            json!({"concat": [{"var": "HOME"}, {"lit": "/bin"}]}),
        ),
        ("echo ~", json!({"var": "HOME"})),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "simple", "{code}");
        assert_eq!(tree["args"][0], arg, "{code}");
    }
    // The same expansion applies after `=` or `:` inside a word, so
    // assignment values and `PATH`-style lists carry the variable.
    let tree = f.ast("sh", "FOO=~/x cat data")?;
    assert_eq!(
        tree["env_assigns"],
        json!([["FOO", {"concat": [{"var": "HOME"}, {"lit": "/x"}]}]])
    );
    let tree = f.ast("sh", "DIRS=~/bin:/usr/bin cat data")?;
    assert_eq!(
        tree["env_assigns"],
        json!([["DIRS", {"concat": [{"var": "HOME"}, {"lit": "/bin:/usr/bin"}]}]])
    );
    // `for` items expand the same way, so the loop body decides the
    // bound item exactly as for a literal item.
    let tree = f.ast("sh", "for f in ~/a ~/b; do cat $f; done")?;
    assert_eq!(tree["op"], "for_in");
    assert_eq!(
        tree["items"],
        json!([
            {"concat": [{"var": "HOME"}, {"lit": "/a"}]},
            {"concat": [{"var": "HOME"}, {"lit": "/b"}]}
        ])
    );
    // A function body carries the expansion through call expansion.
    let tree = f.ast("sh", "g() { cat ~/data; }; g")?;
    assert_eq!(
        tree["right"]["args"],
        json!([{"concat": [{"var": "HOME"}, {"lit": "/data"}]}])
    );
    // `test` operands take the same word, after the primary.
    let tree = f.ast("sh", "test -f ~")?;
    assert_eq!(tree["args"][1], json!({"var": "HOME"}));
    // A `~` after any other character is literal, and quoted or
    // escaped `~` is literal text.
    for (code, arg) in [
        ("cat HEAD~1", json!({"lit": "HEAD~1"})),
        ("cat \"~\"", json!({"lit": "~"})),
        ("cat '~'", json!({"lit": "~"})),
    ] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["args"][0], arg, "{code}");
    }
    // A named user's home, a `~` glued to another name or expansion,
    // a glob under `~`, and a `cd` to `~` stay opaque: no binding
    // names the home, and `cd` takes a literal argument.
    for code in [
        "cat ~user",
        // Bash keeps these, because of the quotes or because the word
        // does not look like an assignment.
        "echo hi > ''~",
        "echo hi > \"\"~/log",
        "echo hi > out:~/log",
        "echo hi > --log=~/log",
        "echo hi > a==~/log",
        "echo hi > \"a\"=~/log",
        "echo hi > \"${x:-~/log}\"",
        // Bash expands both.
        "echo a=~/x:~/y",
        "cat ~1",
        "cat ~user/data",
        "cat ~$x",
        "cat ~/*.rs",
        "cat ~/data/*.rs",
        "cd ~",
        "test -f ~/data",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn select_desugars_to_for_in_over_its_literal_words() -> Result<()> {
    let f = Fixture::new()?;
    // A `select` over literal words is the `for` node: the body runs
    // for each word, with the variable bound to that word.
    let tree = f.ast("sh", "select f in a b; do cat $f; done")?;
    assert_eq!(tree["op"], "for_in");
    assert_eq!(tree["var"], "f");
    // The trailing empty item is the run where a reply names no word
    // and leaves `f` empty, so the body is decided for that run too.
    assert_eq!(
        tree["items"],
        json!([{"lit": "a"}, {"lit": "b"}, {"lit": ""}])
    );
    assert_eq!(tree["body"]["cmd"], json!({"lit": "cat"}));
    assert_eq!(tree["body"]["args"][0], json!({"split": {"var": "f"}}));
    // Loop-variable defaults resolve inside a `select` body, as in
    // a `for` body, and a `select` composes with a sequence.
    let tree = f.ast("sh", "select f in data; do cat ${f:-other}; done")?;
    assert_eq!(
        tree["body"]["args"][0],
        json!({"split": {"default": {"colon": true, "name": "f",
            "replacement": {"lit": "other"}, "use_default": true}}})
    );
    // The empty-binding run decides the default: an empty `f` falls
    // through to `other`, so a policy allowing only `data` refuses.
    assert_eq!(tree["items"], json!([{"lit": "data"}, {"lit": ""}]));
    let tree = f.ast("sh", "select f in a; do cat $f; done; echo done")?;
    assert_eq!(tree["op"], "seq");
    assert_eq!(tree["left"]["op"], "for_in");
    assert_eq!(tree["right"]["cmd"], json!({"lit": "echo"}));
    // A list taken from stdin, an empty list, and missing
    // `do`/`done` stay opaque. A dynamic word parses like a `for`
    // item and is left for the checker to refuse.
    for code in [
        "select f; do cat $f; done",
        "select f in; do cat $f; done",
        "select f in a; cat $f; done",
        "select f in a; do cat $f",
        "select f in a",
        "select in a; do cat $f; done",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    let tree = f.ast("sh", "select f in $x; do cat $f; done")?;
    assert_eq!(tree["items"], json!([{"split": {"var": "x"}}, {"lit": ""}]));
    Ok(())
}

#[test]
fn changes_of_special_variables_stay_opaque() -> Result<()> {
    let f = Fixture::new()?;
    for code in [
        // These select the programs, libraries or hosts that later
        // commands use.
        "PATH=sub cat data",
        "PATH=sub; cat data",
        "LD_PRELOAD=./x cat data",
        "PYTHONPATH=sub python3 -c 'import json'",
        "http_proxy=host cat data",
        // These name a file that the command reads.
        "MAGIC=data file data",
        "export MAGIC=data; file data",
        "RIPGREP_CONFIG_PATH=data rg a data",
        "export RIPGREP_CONFIG_PATH=data; rg a data",
        // These select the certificate database a TLS client
        // trusts, as `SSL_CERT_FILE` and `CURL_CA_BUNDLE` do.
        "NSS_CONFIG_DIR=/x curl https://x",
        "NSS_CERT_DB_DIR=/x curl https://x",
        "NSS_CERT_DB_NAME=/x curl https://x",
        "NSS_DB_CLASS=/x curl https://x",
        "NSSDIR=/x curl https://x",
        "export NSS_CONFIG_DIR=/x; curl https://x",
        "unset NSS_CONFIG_DIR; curl https://x",
        "for NSS_CONFIG_DIR in /x; do curl https://x; done",
        "read NSS_CONFIG_DIR; curl https://x",
        "((NSS_CONFIG_DIR = 1)); curl https://x",
        // These pass flags to a runtime, which can preload a file.
        "NODE_OPTIONS=--require=./x node -e '1'",
        "export NODE_OPTIONS=--require=./x; node -e '1'",
        "PERL5OPT=-Mlib=./x perl -e '1'",
        "RUBYOPT=-r./x ruby -e '1'",
        "JAVA_TOOL_OPTIONS=-javaagent:./x.jar java -version",
        "unset NODE_OPTIONS; node -e '1'",
        // These name a search path or a credential file that a
        // runtime or tool reads.
        "NODE_PATH=secret node -e '1'",
        "export PERL5LIB=secret; perl -e '1'",
        "RUBYLIB=secret ruby -e '1'",
        "CLASSPATH=secret java -version",
        "GNUPGHOME=secret gpg --list-keys",
        "KUBECONFIG=secret kubectl get pods",
        "AWS_PROFILE=secret aws sts get-caller-identity",
        "export DOCKER_CONFIG=secret; docker ps",
        "unset KUBECONFIG; kubectl get pods",
        "for NODE_PATH in secret; do node -e '1'; done",
        "read GNUPGHOME; gpg --list-keys",
        "((CLASSPATH = 1)); java -version",
        // These select the index, registry, configuration
        // directory or plugin search path a later command reads.
        "GOCACHE=/x go build .",
        "GOCACHE=/x echo hi",
        "GOPROXY=http://x echo hi",
        "GOFLAGS=-mod=vendor echo hi",
        "GOROOT=/x echo hi",
        "export GOCACHE=/x; echo hi",
        "unset GOCACHE; echo hi",
        "for GOCACHE in /x; do echo hi; done",
        "read GOCACHE; echo hi",
        "((GOCACHE = 1)); echo hi",
        "PIP_INDEX_URL=http://x echo hi",
        "export PIP_INDEX_URL=http://x; echo hi",
        "NPM_CONFIG_PREFIX=/x echo hi",
        "UV_INDEX_URL=http://x echo hi",
        "GH_CONFIG_DIR=/x echo hi",
        "PYENV_ROOT=/x echo hi",
        "CONDA_PREFIX=/x echo hi",
        "AZURE_CONFIG_DIR=/x echo hi",
        "KRB5_CONFIG=/x echo hi",
        "SUDO_ASKPASS=/x echo hi",
        "QT_PLUGIN_PATH=/x echo hi",
        "CARGO_TARGET_DIR=/x echo hi",
        "RUSTUP_TOOLCHAIN=x echo hi",
        // These select an endpoint, trust anchor, flag string,
        // install root or home directory a later command reads.
        "DOCKER_HOST=tcp://x echo hi",
        "DOCKER_TLS_CERTDIR=/x echo hi",
        "export DOCKER_HOST=tcp://x; docker ps",
        "unset DOCKER_HOST; docker ps",
        "for DOCKER_HOST in tcp://x; do docker ps; done",
        "read DOCKER_HOST; docker ps",
        "((DOCKER_HOST = 1)); docker ps",
        "REQUESTS_CA_BUNDLE=/x python3 -c 'import requests'",
        "export REQUESTS_CA_BUNDLE=/x; python3 -c 'import requests'",
        "MAVEN_ARGS=-DskipTests echo hi",
        "MAVEN_CONFIG=/x mvn -version",
        "GRADLE_USER_HOME=/x gradle --version",
        "export GRADLE_USER_HOME=/x; gradle --version",
        "HOMEBREW_PREFIX=/x brew --version",
        "HOMEBREW_API_DOMAIN=https://x brew --version",
        "ANDROID_HOME=/x adb devices",
        "ANDROID_SDK_ROOT=/x adb devices",
        "unset ANDROID_HOME; adb devices",
        // These select the shell, interpreter or build-tool
        // environment a later command uses.
        "INPUTRC=/x echo hi",
        "PS1=x echo hi",
        "PS2=x echo hi",
        "PS3=x echo hi",
        "PS4=x echo hi",
        "export PS1=x; echo hi",
        "unset PS1; echo hi",
        "for PS1 in x; do echo hi; done",
        "read PS1; echo hi",
        "DISPLAY=:99 echo hi",
        "VIRTUAL_ENV=/x echo hi",
        "NVM_DIR=/x echo hi",
        "CC=gccx echo hi",
        "CXX=g++x echo hi",
        "CFLAGS=-I/x echo hi",
        "LDFLAGS=-L/x echo hi",
        "MAKEFLAGS=-j8 echo hi",
        "CPATH=/x echo hi",
        "LIBRARY_PATH=/x echo hi",
        "PYTHONSTARTUP=/x echo hi",
        "BASH_ENV=/x echo hi",
        "GO=1 cat data",
        "GOFLAGS2=1 cat data",
        "for PATH in sub; do cat data; done",
        "unset PATH; cat data",
        "read PATH; cat data",
        "((PATH = 1)); cat data",
        "let PATH=1; cat data",
        // Bash sets this variable itself.
        "for RANDOM in data; do cat $RANDOM; done",
        // The inner loop changes the value of the outer one.
        "for f in data; do for f in other; do echo; done; cat $f; done",
        "g() { for f in other; do echo; done; }; for f in data; do g; cat $f; done",
        // Arithmetic evaluates the value, which can run a command.
        "x='a[$(id)]'; ((x))",
        "x='a[$(id)]'; let y=x",
        "x='a[$(id)]'; for ((i = x; i < 1; i++)); do echo; done",
        "read x; ((x))",
        "printf -v 'a[$(id)]' 1",
        "for f in -v; do printf \"$f\" 'a[$(id)]' 1; done",
        // `printf -v` stores its output in the named variable, so
        // a loop variable, a special variable or an arithmetic
        // name is refused, in both spellings.
        "for x in a; do printf -v x '%s' y; done",
        "for x in a; do printf -vx '%s' y; done",
        "for x in ''; do printf -v x '/../secret'; cat \"sub$x\"; done",
        "printf -v IFS '%s' x",
        "printf -vIFS '%s' x",
        "printf -v CC '%s' x",
        "printf -v RANDOM '%s' x",
        "((x = 1)); printf -v x '%s' y",
        "printf -v 'x[0]' '%s' y",
        "printf -v 'x[$(id)]' '%s' y",
        "printf -v \"$x\" '%s' y",
        // `-v` reached through a variable sets the named variable,
        // bypassing the gate on every other assignment form.
        "f='-vPATH'; printf \"$f\" x",
        "f='-vPATH'; printf \"$f\" '%s' x",
        "f='-vIFS'; printf \"$f\" x",
        "f='-vPATH'; printf \"$f\" '%s' x; cat data",
        "printf -v PATH '%s' x",
        "printf -vPATH x",
        "printf '-v' '%s' x",
        // Bash splits an argument where the body has no quotes.
        "g() { cat $1; }; g 'data other'",
        "g() { cat $@; }; g 'data other'",
        "g() { cat $1; }; g 'dat?'",
        "g() { cp $1 a b; }; g ''",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    for code in [
        "LC_ALL=C FOO=bar cat data",
        "NODE=1 cat data",
        // Plain names that only share a prefix head with a
        // selector family stay ordinary variables.
        "DOCKER=1 cat data",
        "MAVEN=1 cat data",
        "ANDROID=1 cat data",
        "REQUESTS=1 cat data",
        "HOMEBREW=1 cat data",
        "GRADLE=1 cat data",
        "PS=1 cat data",
        "PIP=1 cat data",
        "NPM=1 cat data",
        "GH=1 cat data",
        "DISPLAYS=1 cat data",
        "CC1=1 cat data",
        "CFLAGSX=1 cat data",
        "NSS=1 cat data",
        "NSSDIR2=1 cat data",
        "PS1x=1 cat data",
        "VIRTUAL_ENVS=1 cat data",
        "x=5; ((x++))",
        "for _ in a b; do cat data; done",
        "for _ in a; do for _ in b; do cat data; done; done",
        "g() { cat \"$1\"; }; g 'data other'",
        "for f in a; do cat $f; done; for f in b; do cat $f; done",
        "printf '%s' a",
        // `printf -v` of an ordinary name binds a variable the
        // tree does not track, but changes no path the checker
        // decides, so it stays accepted.
        "printf -v out '%s' data",
        "printf -vout '%s' data",
        // `--` ends the option list, so a dash-leading format is
        // printed, not taken as `-v`.
        "printf -- '-vPATH'",
        "printf -- '%s' a",
    ] {
        assert_ne!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    // `$_` is the last argument of the command before.
    let tree = f.ast("sh", "for _ in data; do cat \"$_\"; done")?;
    assert_eq!(tree["var"], "");
    // Bash does not split a word in these places.
    for code in [
        "for f in 'a b'; do [[ $f == a ]]; done",
        "for f in 'a b'; do cat <<< $f; done",
        "for f in 'a b'; do x=$f; done",
    ] {
        let tree = f.ast("sh", code)?;
        assert_ne!(tree["op"], "opaque", "{code}");
        assert!(!tree.to_string().contains("split"), "{code}");
    }
    Ok(())
}

#[test]
fn brace_expansions_fan_out_to_literal_words() -> Result<()> {
    let f = Fixture::new()?;
    // Comma lists, nested groups, prefixes and suffixes: each
    // alternative becomes one plain literal word, in bash order.
    let tree = f.ast("sh", "echo {a,b}")?;
    assert_eq!(tree["args"], json!([{"lit": "a"}, {"lit": "b"}]));
    let tree = f.ast("sh", "echo pre{a,b}post")?;
    assert_eq!(
        tree["args"],
        json!([{"lit": "preapost"}, {"lit": "prebpost"}])
    );
    let tree = f.ast("sh", "echo {a,b}{c,d}")?;
    assert_eq!(
        tree["args"],
        json!([{"lit": "ac"}, {"lit": "ad"}, {"lit": "bc"}, {"lit": "bd"}])
    );
    let tree = f.ast("sh", "echo {a{b,c}d}")?;
    assert_eq!(tree["args"], json!([{"lit": "{abd}"}, {"lit": "{acd}"}]));
    let tree = f.ast("sh", "echo {a,}")?;
    assert_eq!(tree["args"], json!([{"lit": "a"}, {"lit": ""}]));
    // Integer ranges: ascending, descending, stepped, zero-padded,
    // and negative bounds keep the padding of the widest bound.
    let tree = f.ast("sh", "echo {1..3}")?;
    assert_eq!(
        tree["args"],
        json!([{"lit": "1"}, {"lit": "2"}, {"lit": "3"}])
    );
    let tree = f.ast("sh", "echo {3..1}")?;
    assert_eq!(
        tree["args"],
        json!([{"lit": "3"}, {"lit": "2"}, {"lit": "1"}])
    );
    let tree = f.ast("sh", "echo {1..5..2}")?;
    assert_eq!(
        tree["args"],
        json!([{"lit": "1"}, {"lit": "3"}, {"lit": "5"}])
    );
    let tree = f.ast("sh", "echo {01..3}")?;
    assert_eq!(
        tree["args"],
        json!([{"lit": "01"}, {"lit": "02"}, {"lit": "03"}])
    );
    let tree = f.ast("sh", "echo {-03..-01}")?;
    assert_eq!(
        tree["args"],
        json!([{"lit": "-03"}, {"lit": "-02"}, {"lit": "-01"}])
    );
    // Groups that are not expansions stay literal text, including
    // a single alternative and an unterminated group.
    for (code, lit) in [
        ("echo {a}", "{a}"),
        ("echo {1..}", "{1..}"),
        ("echo {a,b", "{a,b"),
        ("echo {1..5..x}", "{1..5..x}"),
    ] {
        assert_eq!(f.ast("sh", code)?["args"], json!([{"lit": lit}]), "{code}");
    }
    // A comma makes a list, also if the text has `..`.
    let tree = f.ast("sh", "cat {a,../b}")?;
    assert_eq!(tree["args"], json!([{"lit": "a"}, {"lit": "../b"}]));
    // The length of the longer bound, with its sign, sets the padding.
    for (code, first) in [("echo {01..100..50}", "001"), ("echo {-01..1}", "-01")] {
        assert_eq!(f.ast("sh", code)?["args"][0]["lit"], first, "{code}");
    }
    let tree = f.ast("sh", "echo {-01..1}")?;
    assert_eq!(tree["args"][1]["lit"], "000");
    // A quoted group is literal, never expanded.
    let tree = f.ast("sh", "echo \"{a,b}\"")?;
    assert_eq!(tree["args"], json!([{"lit": "{a,b}"}]));
    // A zero step, a step away from the bound, an expansion or a
    // glob next to a group, or a fan-out past the bound stays
    // opaque.
    for code in [
        "echo {1..5..0}",
        "echo {5..1..2}",
        "echo {1..5..-1}",
        "echo {1..65}",
        "echo {a..c}",
        "echo {{1..3}",
        "echo {a},b}",
        "echo {{a,b}../c}",
        "echo {a}../b{,}}",
        "echo {\",\"a}",
        "echo \"\"{a,b}",
        "echo $x{a,b}",
        "echo \"\"{1..3}",
        "echo {[a]b,c}",
        "x={a,b}",
        "{x=a,b}",
        "echo {x}> out",
        "echo {a,$x}",
        "echo {a,b}$HOME",
        "echo {a,b}*.txt",
        "echo {a,b}{c,d}{e,f}{g,h}{i,j}{k,l}{m,n}{o,p}",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn declaration_builtins_bind_shell_variables_only() -> Result<()> {
    let f = Fixture::new()?;
    // The declaration family binds shell variables only, which the
    // checker does not track: no file effect. One generic rule
    // covers all five builtins, flags before operands.
    let tree = f.ast("sh", "declare -i count=3")?;
    assert_eq!(tree["op"], "simple");
    assert_eq!(tree["cmd"], json!({"lit": "declare"}));
    assert_eq!(tree["args"], json!([{"lit": "-i"}, {"lit": "count=3"}]));
    for code in [
        "export MY_FLAG=vi",
        "export MY_FLAG",
        "declare count",
        "declare -i -r count",
        "declare +i count",
        "declare -a items",
        "readonly LIMIT=3",
        "readonly -r FLAG",
        "typeset -x name=value",
        "typeset -g name",
        "declare -i count=3; echo done",
        "f() { local -a items; echo done; }; f",
        "f() { local x; }; f",
        "export -x MY_FLAG=vi; echo done",
        // Listing forms only print in-memory declarations or
        // function definitions: no file, no tracked state.
        "declare -p",
        "declare -P",
        "declare -f",
        "declare -F",
        "export -p",
        "export -f",
        "readonly -p",
        "typeset -p",
        "declare -p PATH",
        "declare -p count other",
        "declare -F f g",
        "declare -ip count",
        "declare -pf",
        "f() { local -p; }; f",
        "f() { local -p x; }; f",
    ] {
        assert_ne!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    // Value-taking flags, listing assignments, subscripts, bad
    // names, dynamic words, loop and special variables, function
    // names, `local` outside a function and bare invocations stay
    // opaque.
    for code in [
        "export",
        "declare",
        "declare -p count=3",
        "declare -p 1x",
        "declare -p arr[0]",
        "declare -pu count",
        "declare -p -u count",
        "declare -p $name",
        "declare -p count -i",
        "declare -u other count",
        "declare -L 5 count",
        "declare -R 5 count",
        "declare -z count",
        "declare count -i",
        "declare -i count extra -r",
        "declare arr[0]=1",
        "declare 1x",
        "declare $name",
        "declare count=$value",
        "declare count=$(cat data)",
        "export PATH=/usr/bin",
        "export IFS=x",
        "declare -i HOME=3",
        "for x in a; do declare x=1; done",
        "for x in a; do export x=1; done",
        "local x",
        "local -a items",
        "f() { local f=1; }; f",
        "export -r",
        "declare -- count",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    // Declarations have no native lowering.
    let out = f.cli().args(["run", "-c", "declare -i count=3"]).output()?;
    assert_eq!(out.status.code(), Some(1));
    assert!(
        String::from_utf8(out.stderr)?.contains("unsupported native"),
        "declare -i count=3"
    );
    Ok(())
}

#[test]
fn command_substitution_decides_only_in_assignment_values() -> Result<()> {
    let f = Fixture::new()?;
    // `x=$(...)` desugars to the inner program as a subshell, then the
    // assignment as an inert command whose value is a sentinel: the
    // substituted text is unknown, so only the discarded value is
    // decidable. Backticks desugar the same way.
    for code in ["x=$(cat data)", "x=`cat data`"] {
        let tree = f.ast("sh", code)?;
        assert_eq!(tree["op"], "seq", "{code}");
        assert_eq!(tree["left"]["op"], "subshell", "{code}");
        assert_eq!(
            tree["left"]["child"]["cmd"],
            json!({"lit": "cat"}),
            "{code}"
        );
        assert_eq!(
            tree["left"]["child"]["args"],
            json!([{"lit": "data"}]),
            "{code}"
        );
        assert_eq!(tree["right"]["cmd"], json!({"lit": "true"}), "{code}");
        assert_eq!(
            tree["right"]["env_assigns"],
            json!([["x", {"lit": "\u{0}cmdsubst"}]]),
            "{code}"
        );
    }
    // The inner program goes through the same pipeline: a pipeline
    // inside stays a pipeline.
    let tree = f.ast("sh", "x=$(cat data | grep needle)")?;
    assert_eq!(tree["left"]["child"]["op"], "pipe");
    assert_eq!(
        tree["left"]["child"]["right"]["cmd"],
        json!({"lit": "grep"})
    );
    // Nested substitutions recurse: the inner one becomes its own
    // subshell sequence inside the outer body.
    let tree = f.ast("sh", "x=$(y=$(cat data); cat other)")?;
    assert_eq!(tree["left"]["child"]["op"], "seq");
    assert_eq!(tree["left"]["child"]["left"]["op"], "seq");
    assert_eq!(
        tree["left"]["child"]["left"]["right"]["env_assigns"],
        json!([["y", {"lit": "\u{0}cmdsubst"}]])
    );
    assert_eq!(tree["left"]["child"]["right"]["cmd"], json!({"lit": "cat"}));
    // A prefix assignment before a command keeps its place, and a
    // substitution inside a larger word keeps its neighbours.
    let tree = f.ast("sh", "x=$(cat data) echo hi")?;
    assert_eq!(tree["right"]["cmd"], json!({"lit": "echo"}));
    assert_eq!(
        tree["right"]["env_assigns"],
        json!([["x", {"lit": "\u{0}cmdsubst"}]])
    );
    let tree = f.ast("sh", "x=pre$(cat data)post echo hi")?;
    assert_eq!(
        tree["right"]["env_assigns"],
        json!([["x", {"concat": [
            {"lit": "pre"},
            {"lit": "\u{0}cmdsubst"},
            {"lit": "post"}
        ]}]])
    );
    // A redirect on the enclosing command stays on it, and a
    // substitution in a loop body desugars inside the body.
    let tree = f.ast("sh", "x=$(cat data) > out")?;
    assert_eq!(tree["right"]["redirects"][0]["kind"], "out");
    let tree = f.ast("sh", "for f in a; do x=$(cat $f); done")?;
    assert_eq!(tree["op"], "for_in");
    assert_eq!(tree["body"]["op"], "seq");
    assert_eq!(
        tree["body"]["left"]["child"]["args"],
        json!([{"split": {"var": "f"}}])
    );
    // Every other position is opaque: the substituted text could name
    // a file or a command, so nothing about it is decidable.
    for code in [
        "echo $(cat data)",
        "$(cat data)",
        "cat $(cat data) > out",
        "for f in $(cat data); do echo hi; done",
        "x=${y:-$(cat data)}",
        "x=$(cat data",
        "x=$()",
        "x=$(f() { cat data; }; f)",
    ] {
        assert_eq!(f.ast("sh", code)?["op"], "opaque", "{code}");
    }
    Ok(())
}
