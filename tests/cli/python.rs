use super::{Fixture, Result, Value, json};

#[test]
fn python_data_reductions_preserve_reads_through_assignments() -> Result<()> {
    let f = Fixture::new()?;
    let file = json!({"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}});
    let pure = |input: Value| json!({"e":"call_pure","args":[input]});
    let rows = json!({"e":"var","name":"rows"});
    for (source, module, assigned, printed) in [
        (
            r#"import json; rows = map(json.loads, open("data")); print(sum(map(len, rows)))"#,
            "json",
            pure(file.clone()),
            pure(pure(rows.clone())),
        ),
        (
            r#"import statistics; rows = list(map(int, open("data", "r"))); print(statistics.median(rows))"#,
            "statistics",
            pure(pure(file.clone())),
            pure(rows.clone()),
        ),
    ] {
        let tree = f.ast("py", source)?;
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{source}'"))?["embedded_py"]
        );
        assert_eq!(
            tree["stmts"],
            json!([
                {"op":"import","module":module,"names":[]},
                {"op":"assign","var":"rows","expr":assigned},
                {"op":"expr","expr":{"e":"stdout","val":printed}}
            ])
        );
    }
    let tree = f.ast(
        "py",
        "import statistics; print(statistics.stdev(map(int,open('data'))))",
    )?;
    assert_eq!(tree["stmts"][1]["expr"]["val"], pure(pure(file)));
    Ok(())
}

#[test]
fn python_keyword_only_values_decide_through_call_pure() -> Result<()> {
    let f = Fixture::new()?;
    let file = json!({"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}});
    let rows = json!({"e":"var","name":"rows"});
    let lit_other = json!({"e":"lit_other"});
    // Each keyword value is an ordinary value expression: it decides
    // through the one generic `call_pure` rule alongside the
    // positional arguments, so a read in either reaches the checker.
    // `sorted` with a single positional lowers the input directly;
    // a non-literal `reverse` reaches the checker too.
    for (code, expected) in [
        (
            r#"print(sorted(open("data").read(), reverse=True))"#,
            json!({"e":"call_pure","args":[file.clone(), lit_other.clone()]}),
        ),
        (
            r#"print(sorted(rows, reverse=open("data").read()))"#,
            json!({"e":"call_pure","args":[rows.clone(), file.clone()]}),
        ),
        (
            r#"print(sum(open("data").read(), start=0))"#,
            json!({"e":"call_pure","args":[file.clone(), lit_other.clone()]}),
        ),
        (
            r#"print(enumerate(rows, start=open("data").read()))"#,
            json!({"e":"call_pure","args":[rows.clone(), file.clone()]}),
        ),
        (
            r#"print(zip(rows, strict=open("data").read()))"#,
            json!({"e":"call_pure","args":[rows.clone(), file.clone()]}),
        ),
        (
            r#"print(zip(strict=True))"#,
            json!({"e":"call_pure","args":[lit_other.clone()]}),
        ),
        (
            r#"print(round(open("data").read(), ndigits=2))"#,
            json!({"e":"call_pure","args":[file.clone(), lit_other.clone()]}),
        ),
        (
            r#"print(int(open("data").read(), base=open("base").read()))"#,
            json!({"e":"call_pure","args":[file.clone(), {"e":"open","mode":"r","path":{"e":"lit_str","v":"base"}}]}),
        ),
        (
            r#"print(str(open("data").read(), encoding=open("enc").read()))"#,
            json!({"e":"call_pure","args":[file.clone(), {"e":"open","mode":"r","path":{"e":"lit_str","v":"enc"}}]}),
        ),
        (
            r#"print(str(open("data").read(), errors="strict", encoding="utf-8"))"#,
            json!({"e":"call_pure","args":[file.clone(), {"e":"lit_str","v":"strict"}, {"e":"lit_str","v":"utf-8"}]}),
        ),
        (
            r#"print(bytes(open("data").read(), encoding="utf-8"))"#,
            json!({"e":"call_pure","args":[file.clone(), {"e":"lit_str","v":"utf-8"}]}),
        ),
        (
            r#"print(bytearray(encoding=open("enc").read()))"#,
            json!({"e":"call_pure","args":[{"e":"open","mode":"r","path":{"e":"lit_str","v":"enc"}}]}),
        ),
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["expr"]["val"], expected, "{code}");
    }
    // Refusals: a keyword of another builtin, a `key` combined with
    // `reverse`, two keywords, a `set(...)` iterable under
    // `sorted`, a keyword without a positional, and a `**` unpacking.
    for code in [
        "print(min(rows, reverse=True))",
        "print(sorted(rows, key=len, reverse=True))",
        "print(sorted(rows, reverse=True, reverse=False))",
        "print(sorted(set(rows), reverse=True))",
        "print(sorted(reverse=True))",
        "print(sum(start=0))",
        "print(round(ndigits=2))",
        "print(zip(rows, **options))",
        "print(sorted(rows, start=0))",
        "print(round(rows, base=10))",
        "print(int(rows, base=10, errors='strict'))",
        "print(int(base=10))",
        "print(str(encoding='utf-8'))",
        "print(str(rows, errors='strict'))",
        "print(str(rows, encoding='utf-8', errors='strict', sep=' '))",
        "print(bytes(rows, errors='strict'))",
        "print(bytes(rows, encoding='utf-8', errors='strict', 1))",
        "print(float(rows, encoding='utf-8'))",
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn python_float_complex_literals_and_keyword_defaults_decide_through_call_pure() -> Result<()> {
    let f = Fixture::new()?;
    let file = json!({"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}});
    let rows = json!({"e":"var","name":"rows"});
    let lit_other = json!({"e":"lit_other"});
    // A float or complex constant is fixed by the source, so it
    // lowers to `lit_other` like an int, bool or None; reads in
    // the surrounding call still reach the checker.
    for (code, expected) in [
        ("print(3.5)", lit_other.clone()),
        (
            "print(-2.5)",
            json!({"e":"call_pure","args":[lit_other.clone()]}),
        ),
        ("print(1.5j)", lit_other.clone()),
        (
            "print(round(2.675, 2))",
            json!({"e":"call_pure","args":[lit_other.clone(), lit_other.clone()]}),
        ),
        (
            "print(2 + 3j)",
            json!({"e":"binop","left":lit_other.clone(),"right":lit_other.clone()}),
        ),
        (
            "print(3.5 + 1)",
            json!({"e":"binop","left":lit_other.clone(),"right":lit_other.clone()}),
        ),
        (
            "print(round(open(\"data\").read(), ndigits=2))",
            json!({"e":"call_pure","args":[file.clone(), lit_other.clone()]}),
        ),
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["expr"]["val"], expected, "{code}");
    }
    let tree = f.ast("py", "x = 2.5")?;
    assert_eq!(tree["stmts"][0]["expr"], lit_other);
    // `pow` names `mod` and `min`/`max` name `default` over one
    // positional iterable; every value decides through `call_pure`.
    for (code, expected) in [
        (
            "print(pow(2, 3, mod=5))",
            json!({"e":"call_pure","args":[lit_other.clone(), lit_other.clone(), lit_other.clone()]}),
        ),
        (
            "print(pow(int(open(\"data\").read()), 2, mod=open(\"m\").read()))",
            json!({"e":"call_pure","args":[
                {"e":"call_pure","args":[file.clone()]},
                lit_other.clone(),
                {"e":"open","mode":"r","path":{"e":"lit_str","v":"m"}}
            ]}),
        ),
        (
            "print(min(rows, default=0))",
            json!({"e":"call_pure","args":[rows.clone(), lit_other.clone()]}),
        ),
        (
            "print(max(rows, default=open(\"data\").read()))",
            json!({"e":"call_pure","args":[rows.clone(), file.clone()]}),
        ),
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["expr"]["val"], expected, "{code}");
    }
    // Refusals: `mod` without two positionals or with a third
    // positional, `default` over multiple positionals, `default`
    // on another builtin, and a `**` unpacking.
    for code in [
        "print(pow(2, mod=5))",
        "print(pow(2, 3, 5, mod=6))",
        "print(pow(2, 3, mod=5, base=2))",
        "print(min(1, 2, default=0))",
        "print(max(default=0))",
        "print(min(rows, default=0, key=len))",
        "print(sum(rows, default=0))",
        "print(next(iter(rows), default=0))",
        "print(pow(2, 3, **opts))",
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn python_data_reductions_keep_keyed_inputs() -> Result<()> {
    let f = Fixture::new()?;
    for op in ["min", "max", "sorted"] {
        for key in ["len", "int"] {
            let source = format!("import os; print({op}(open(os.getenv('INPUT')), key={key}))");
            let tree = f.ast("py", &source)?;
            assert_eq!(
                tree["stmts"][1]["expr"]["val"],
                json!({
                    "e":"call_pure","args":[{"e":"open","mode":"r","path":{
                        "e":"env_read","key":{"e":"lit_str","v":"INPUT"}
                    }}]
                })
            );
        }
    }
    Ok(())
}

#[test]
fn keyed_reductions_decide_lambda_keys_through_call_pure() -> Result<()> {
    let f = Fixture::new()?;
    let file = json!({"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}});
    // The input and the key body both reach the checker through the
    // one generic `call_pure` rule, for every keyed reduction.
    for op in ["min", "max", "sorted"] {
        let tree = f.ast(
            "py",
            &format!("print({op}(open('data').read().splitlines(), key=lambda s: len(s)))"),
        )?;
        assert_eq!(
            tree["stmts"][0]["expr"]["val"],
            json!({"e":"call_pure","args":[
                {"e":"call_pure","args":[file.clone()]},
                {"e":"call_pure","args":[{"e":"var","name":"s"}]}
            ]}),
            "{op}"
        );
    }
    // A field, a conversion and a pure string method on the parameter
    // decide the same way, and a read in the body is kept.
    let tree = f.ast("py", "print(sorted(rows, key=lambda r: int(r['n'])))")?;
    assert_eq!(
        tree["stmts"][0]["expr"]["val"],
        json!({"e":"call_pure","args":[
            {"e":"var","name":"rows"},
            {"e":"call_pure","args":[
                {"e":"call_pure","args":[{"e":"var","name":"r"},{"e":"lit_str","v":"n"}]}
            ]}
        ]})
    );
    // A zero-argument case method on the parameter decides the
    // same way: the body lowers through the generic `call_pure`
    // rule over the parameter, as in the Lean source frontend.
    let tree = f.ast("py", "print(sorted(rows, key=lambda r: r.upper()))")?;
    assert_eq!(
        tree["stmts"][0]["expr"]["val"],
        json!({"e":"call_pure","args":[
            {"e":"var","name":"rows"},
            {"e":"call_pure","args":[{"e":"var","name":"r"}]}
        ]})
    );
    let tree = f.ast("py", "print(sorted(rows, key=lambda r: open('x').read()))")?;
    assert_eq!(
        tree["stmts"][0]["expr"]["val"],
        json!({"e":"call_pure","args":[
            {"e":"var","name":"rows"},
            {"e":"open","mode":"r","path":{"e":"lit_str","v":"x"}}
        ]})
    );
    // Refusals: a free name, a reserved parameter, a default, a
    // variadic parameter, a keyword-only parameter, a nested lambda
    // and a walrus in the body.
    for code in [
        "print(sorted(rows, key=lambda r: other))",
        "print(sorted(rows, key=lambda int: int['n']))",
        "print(sorted(rows, key=lambda r=other: len(r)))",
        "print(sorted(rows, key=lambda r, *args: len(r)))",
        "print(sorted(rows, key=lambda r, *, x=other: len(r)))",
        "print(sorted(rows, key=lambda r: (lambda q: q)(r)))",
        "print(sorted(rows, key=lambda r: (x := r)))",
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
        assert_eq!(tree["stmts"][0]["line"], 1, "{code}");
    }
    Ok(())
}

// `sorted(iterable, reverse=<bool literal>)` and a named-argument
// `dict(name=value, ...)` carry no effect of their own: the
// iterable or each value decides through the one generic
// `call_pure` rule, so a read reaches the checker. A non-literal
// flag, a `key=`, a positional argument, a `**` unpacking or a
// duplicate name stays opaque.
#[test]
fn sorted_reverse_and_named_dict_decide_through_call_pure() -> Result<()> {
    let f = Fixture::new()?;
    let file = json!({"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}});
    let lit_other = json!({"e":"lit_other"});
    for (code, expected) in [
        (
            r#"print(sorted(open("data").read(), reverse=True))"#,
            json!({"e":"call_pure","args":[file.clone(), lit_other.clone()]}),
        ),
        (
            r#"print(sorted(open("data").read(), reverse=False))"#,
            json!({"e":"call_pure","args":[file.clone(), lit_other.clone()]}),
        ),
        (
            r#"print(sorted(rows, reverse=True))"#,
            json!({"e":"call_pure","args":[{"e":"var","name":"rows"}, lit_other.clone()]}),
        ),
        (
            r#"print(dict(a=open("data").read(), b=1))"#,
            json!({"e":"call_pure","args":[file.clone(), lit_other.clone()]}),
        ),
        (
            r#"print(dict(name="x", count=2))"#,
            json!({"e":"call_pure","args":[{"e":"lit_str","v":"x"}, lit_other.clone()]}),
        ),
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e":"stdout","val":expected}),
            "{code}"
        );
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            "{code}"
        );
    }
    // A non-literal `reverse` value is an ordinary value expression,
    // so it decides through the same rule as a bool literal.
    for (code, expected) in [
        (
            r#"print(sorted(open("data").read(), reverse=flag))"#,
            json!({"e":"call_pure","args":[file.clone(), {"e":"var","name":"flag"}]}),
        ),
        (
            r#"print(sorted(open("data").read(), reverse=1))"#,
            json!({"e":"call_pure","args":[file.clone(), lit_other.clone()]}),
        ),
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e":"stdout","val":expected}),
            "{code}"
        );
    }
    for code in [
        r#"print(sorted(open("data").read(), reverse=True, key=len))"#,
        r#"print(min(open("data").read(), reverse=True))"#,
        r#"print(max(open("data").read(), reverse=True))"#,
        r#"print(sorted(set(open("data").read()), reverse=True))"#,
        r#"print(dict(a=1, a=2))"#,
        r#"print(dict(a=1, **rows))"#,
        r#"print(dict(open("data").read(), a=1))"#,
        r#"print(dict(fromkeys=[]))"#,
        r#"print(dict(a=1, fromkeys=[]))"#,
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
        assert_eq!(tree["stmts"][0]["line"], 1, "{code}");
    }
    Ok(())
}

// Case methods and `expandtabs` are value-only string methods:
// the receiver and each argument decide through the one generic
// `call_pure` rule, so a read reaches the checker through them.
// Wrong arities and keywords stay opaque.
#[test]
fn case_methods_and_expandtabs_decide_through_call_pure() -> Result<()> {
    let f = Fixture::new()?;
    let file = json!({"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}});
    let pure = |input: Value| json!({"e":"call_pure","args":[input]});
    for (source, expected) in [
        (r#"print(open("data").read().lower())"#, pure(file.clone())),
        (r#"print(open("data").read().upper())"#, pure(file.clone())),
        (
            r#"print(open("data").read().lower().expandtabs())"#,
            pure(pure(file.clone())),
        ),
        (
            r#"print(open("data").read().expandtabs(4))"#,
            json!({"e":"call_pure","args":[file.clone(), {"e":"lit_other"}]}),
        ),
    ] {
        let tree = f.ast("py", source)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e":"stdout","val":expected}),
            "{source}"
        );
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{source}'"))?["embedded_py"],
            "{source}"
        );
    }
    for source in [
        r#"print(open("data").read().lower(x))"#,
        r#"print(open("data").read().expandtabs(1, 2))"#,
        r#"print(open("data").read().expandtabs(tabsize=4))"#,
    ] {
        let tree = f.ast("py", source)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{source}");
    }
    Ok(())
}

#[test]
fn sorted_distinct_lines_keep_the_read_or_named_input() -> Result<()> {
    let f = Fixture::new()?;
    let file = json!({"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}});
    let pure = |input: Value| json!({"e":"call_pure","args":[input]});
    for (input, dependency) in [
        (r#"open("data")"#, file.clone()),
        (r#"open("data", "r")"#, file.clone()),
        ("lines", json!({"e":"var","name":"lines"})),
        (r#"r["id"] for r in rows"#, json!({"e":"var","name":"rows"})),
    ] {
        let source = format!("print(sorted(set({input})))");
        let tree = f.ast("py", &source)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e":"stdout","val":pure(pure(dependency))})
        );
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{source}'"))?["embedded_py"]
        );
    }
    Ok(())
}

// An assignment expression decides its value through the generic
// `call_pure` rule and binds nothing: a read nested in the value
// reaches the checker. Another use of the target is opaque, because
// the tree does not have the assignment. A walrus in a condition,
// iterable, match subject or pattern stays opaque, where the
// rebinding would be dropped.
#[test]
fn python_assignment_expressions_decide_the_value_without_binding() -> Result<()> {
    let f = Fixture::new()?;
    let file = json!({"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}});
    let pure = |input: Value| json!({"e":"call_pure","args":[input]});
    let tree = f.ast("py", "(x := open('data'))")?;
    assert_eq!(tree["stmts"][0]["expr"], pure(file.clone()));
    assert_eq!(
        tree,
        f.ast("sh", "python3 -c \"(x := open('data'))\"")?["embedded_py"]
    );
    let tree = f.ast("py", "(x := 1)\nprint(2)")?;
    assert_eq!(tree["stmts"][0]["expr"], pure(json!({"e":"lit_other"})));
    // No binding is recorded, so any other use of the name is opaque.
    for code in [
        "(x := 1)\nprint(x)",
        "p = open('a')\n(p := 'b')\nprint(p.read())",
        "p = 'a'\n(p := 'b')\nprint(open(p).read())",
        "(x := open('a').read())\nprint(f'{x}')",
        "print([(x := 'b'), x])",
        "for i in [1]:\n    print(x)\n    (x := open('a').read())",
        "(x := 1)\n(x := 2)",
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    // The value's read reaches the checker inside a larger expression.
    let tree = f.ast("py", "print([(x := open('data'))])")?;
    assert_eq!(tree["stmts"][0]["expr"]["val"], pure(pure(file)));
    // A walrus in a gate position is opaque: the rebinding would be
    // dropped while the value would still be decided.
    for code in [
        "if (x := True):\n    pass",
        "while (x := True):\n    break",
        "for x in (y := 'ab'):\n    pass",
        "if len((x := 'ab')):\n    pass",
        "match (x := 1):\n    case 1:\n        pass",
        "match 1:\n    case (x := 1):\n        pass",
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn python_filter_keeps_reads_through_fixed_callbacks() -> Result<()> {
    let f = Fixture::new()?;
    let file = json!({"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}});
    let pure = |input: Value| json!({"e":"call_pure","args":[input]});
    let rows = json!({"e":"var","name":"rows"});
    // A `filter` with a fixed callback over a data source lowers
    // exactly as `map` does: the source alone decides through the
    // generic `call_pure` rule, so the read reaches the checker.
    for (source, assigned, printed) in [
        (
            r#"import json; rows = filter(json.loads, open("data")); print(sum(map(len, rows)))"#,
            pure(file.clone()),
            pure(pure(rows.clone())),
        ),
        (
            r#"import json; rows = filter(len, open("data", "r")); print(rows)"#,
            pure(file.clone()),
            rows.clone(),
        ),
        (
            r#"rows = filter(int, map(int, open("data"))); print(rows)"#,
            pure(pure(file.clone())),
            rows.clone(),
        ),
        (
            r#"rows = list(filter(int, open("data"))); print(rows)"#,
            pure(pure(file.clone())),
            rows.clone(),
        ),
    ] {
        let tree = f.ast("py", source)?;
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{source}'"))?["embedded_py"],
            "{source}"
        );
        // An import statement precedes the assignment when present.
        let base = if source.starts_with("import") { 1 } else { 0 };
        assert_eq!(
            tree["stmts"][base],
            json!({"op":"assign","var":"rows","expr":assigned}),
            "{source}"
        );
        assert_eq!(
            tree["stmts"][base + 1],
            json!({"op":"expr","expr":{"e":"stdout","val":printed}}),
            "{source}"
        );
    }
    // An arbitrary callback, a write-mode or binary `open`, an extra
    // argument or keyword, and a non-source iterable stay opaque,
    // exactly as for `map`.
    for code in [
        "filter(convert, rows)",
        "filter(other.loads, rows)",
        "filter(json.load, rows)",
        "filter(int, rows, extra)",
        "filter(int, rows, strict=True)",
        "filter(len, open('data', 'w'))",
        "filter(int, open('data', 'rb'))",
        "filter(int, open('data').read())",
        "filter(int, unknown())",
        "filter(int, rows, key=int)",
    ] {
        let tree = f.ast("py", &format!("import json\n{code}"))?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
        assert_eq!(tree["stmts"][0]["line"], 2, "{code}");
    }
    let tree = f.ast("py", "filter = other")?;
    assert_eq!(tree["stmts"][0]["op"], "opaque");
    Ok(())
}

#[test]
fn python_data_reductions_reject_extra_dependencies() -> Result<()> {
    let f = Fixture::new()?;
    for code in [
        "map(convert, rows)",
        "map(other.loads, rows)",
        "map(json.load, rows)",
        "map(int, rows, extra)",
        "map(int, rows, strict=True)",
        "map(len, open('data', 'w'))",
        "list(map(int, open('data', 'rb')))",
        "sum(map(int, open('data').read()))",
        "min(rows, key=other)",
        "min(rows, key=len, default=other)",
        "max(rows, key=other)",
        "max(rows, key=len, default=other)",
        "sorted(rows, key=lambda x: len(x), reverse=True)",
        "sorted(rows, **options)",
        "sorted(rows, other=int)",
        "unknown(rows, key=int)",
        "statistics.stdev(rows, other)",
        "statistics.median(rows, extra=True)",
        "statistics.median(unknown())",
        "import statistics as stats",
    ] {
        let tree = f.ast("py", &format!("import statistics; import json\n{code}"))?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
        assert_eq!(tree["stmts"][0]["line"], 2, "{code}");
        assert!(tree["stmts"].get(1).is_none());
    }
    for symbol in [
        "map",
        "int",
        "len",
        "list",
        "sum",
        "max",
        "min",
        "sorted",
        "statistics",
        "json",
    ] {
        let tree = f.ast("py", &format!("{symbol} = other"))?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{symbol}");
    }
    assert_eq!(
        f.ast("sh", "python3 -c 'print(sum(map(f, rows)))'")?["op"],
        "opaque"
    );
    Ok(())
}

#[test]
fn python_manifest_queries_preserve_the_source_and_mode() -> Result<()> {
    let f = Fixture::new()?;
    let code =
        r#"import tomllib; print(sorted(tomllib.load(open("Cargo.toml","rb"))["dependencies"]))"#;
    let ast = f.ast("py", code)?;
    assert_eq!(
        ast,
        f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"]
    );
    let file = json!({"e":"open","mode":"rb","path":{"e":"lit_str","v":"Cargo.toml"}});
    let load = json!({"e":"call_pure","args":[file]});
    let index = json!({"e":"call_pure","args":[load,{"e":"lit_str","v":"dependencies"}]});
    assert_eq!(
        ast["stmts"],
        json!([
            {"op":"import","module":"tomllib","names":[]},
            {"op":"expr","expr":{"e":"stdout","val":{"e":"call_pure","args":[index]}}}
        ])
    );

    let tree = f.ast(
        "py",
        "import tomllib\ndata = tomllib.loads(open('manifest').read())\nprint(data['package'])",
    )?;
    assert_eq!(
        tree["stmts"][1],
        json!({
            "op":"assign","var":"data","expr":{"e":"call_pure","args":[
                {"e":"open","mode":"r","path":{"e":"lit_str","v":"manifest"}}
            ]}
        })
    );
    assert_eq!(
        tree["stmts"][2]["expr"]["val"]["args"][0],
        json!({"e":"var","name":"data"})
    );
    Ok(())
}

#[test]
fn python_search_queries_retain_text_dependencies() -> Result<()> {
    let f = Fixture::new()?;
    let code = r#"import re; print(re.findall(r"^fn (\w+)", open("src","r").read(), re.M))"#;
    let ast = f.ast("py", code)?;
    assert_eq!(
        ast,
        f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"]
    );
    assert_eq!(
        ast["stmts"][0],
        json!({"op":"import","module":"re","names":[]})
    );
    assert_eq!(
        ast["stmts"][1]["expr"]["val"],
        json!({"e":"call_pure","args":[
            {"e":"lit_str","v":r"^fn (\w+)"},
            {"e":"open","mode":"r","path":{"e":"lit_str","v":"src"}},
            {"e":"lit_other"}
        ]})
    );
    for (source, input) in [
        ("'sample'", json!({"e":"lit_str","v":"sample"})),
        ("body", json!({"e":"var","name":"body"})),
        (
            "Path('data').read_text()",
            json!({"e":"path_read","path":{"e":"lit_str","v":"data"}}),
        ),
        (
            "os.getenv('LABELS')",
            json!({"e":"env_read","key":{"e":"lit_str","v":"LABELS"}}),
        ),
    ] {
        let query = format!(
            "import re; import os; from pathlib import Path; print(re.findall('a', {source}))"
        );
        let tree = f.ast("py", &query)?;
        assert_eq!(
            tree["stmts"][3]["expr"]["val"]["args"],
            json!([{"e":"lit_str","v":"a"},input])
        );
    }
    Ok(())
}

/// A loop without the assignments to its targets.
fn without_targets(stmt: &Value) -> Value {
    match stmt["stmts"].as_array() {
        Some(parts) => parts.last().cloned().unwrap_or_default(),
        None => stmt.clone(),
    }
}

/// `+=` changes a list in place, so each name of the list gets the new value.
#[test]
fn python_update_in_place_reaches_each_name_of_the_object() -> Result<()> {
    let f = Fixture::new()?;
    let update = |name: &str, from: &str| {
        json!({"op":"assign","var":name,"expr":{"e":"call_pure","args":[
            {"e":"var","name":name},{"e":"var","name":from}]}})
    };
    for (code, name, from) in [
        ("l = [1]\nm = l\nm += x\nprint(l)", "l", "m"),
        ("l = [1]\np = [l]\nl += x\nprint(p)", "p", "l"),
        ("l = [1]\np = {'a': l}\nl += x\nprint(p)", "p", "l"),
        ("l = [[1]]\nm = l[0]\nm += x\nprint(l)", "l", "m"),
        ("l = [1]\nm = l if flag else 2\nm += x\nprint(l)", "l", "m"),
        ("l = [1]\nm = max(l, [0])\nm += x\nprint(l)", "l", "m"),
        (
            "def f(a): return a\nl = [1]\nm = f(l)\nm += x\nprint(l)",
            "l",
            "m",
        ),
        (
            "l = [[1]]\nfor y in l:\n    pass\ny += x\nprint(l)",
            "l",
            "y",
        ),
        ("l = [1]\nm = l\nn = m\nn += x\nprint(l)", "l", "n"),
        ("l = {1: 1}\nm = l.keys()\nl |= x\nprint(m)", "m", "l"),
        (
            "l = [1]\nd = {'a': l}\nm = d.get('a')\nm += x\nprint(l)",
            "l",
            "m",
        ),
        ("l = [1]\nd = {'a': l}\nm = d\nm |= x\nprint(d)", "d", "m"),
        ("l = 'a b'.split()\nm = l\nm += x\nprint(l)", "l", "m"),
        ("l = [[1]]\nm = l.copy()[0]\nm += x\nprint(l)", "l", "m"),
        (
            "s = {1}\nl = s.union({2})\nm = l\nm |= x\nprint(l)",
            "l",
            "m",
        ),
        ("l = {1}\nm = 'a'\nm = l\nm |= x\nprint(l)", "l", "m"),
        ("l = [1]\nm = l\nm.append(x)\nprint(l)", "l", "m"),
        ("l = [1]\nm = l\nm.insert(0, x)\nprint(l)", "l", "m"),
        ("d = {}\nm = d\nm.setdefault(1, x)\nprint(d)", "d", "m"),
        // `d[k] = v` makes `d` hold `k` and `v`, so a later update
        // of either reaches every other name of `d`.
        (
            "x = open('a').read()\nd = {}\nm = d\nm['a'] = x\nprint(d)",
            "d",
            "m",
        ),
        (
            "x = open('a').read()\nd = {}\nm = d\nm[x] = 1\nprint(d)",
            "d",
            "m",
        ),
        (
            "x = open('a').read()\nl = [1]\nd = {}\nd['a'] = l\nl.append(x)\nprint(d)",
            "d",
            "l",
        ),
        (
            "x = open('a').read()\nl = [1]\nd = {}\nd['a'] = l\nl += [x]\nprint(d)",
            "d",
            "l",
        ),
        (
            "x = open('a').read()\nl = [1]\nd = {}\nd['a'] = l\nl[0] = x\nprint(d)",
            "d",
            "l",
        ),
        (
            "x = open('a').read()\nl = [1]\nd = {}\nd['a'] = l\nm = d['a']\nm.append(x)\nprint(l)",
            "l",
            "m",
        ),
        (
            "x = open('a').read()\nl = [1]\nd = {}\nd['a'] = l\nl[0] += x\nprint(d)",
            "d",
            "l",
        ),
        // `p` has `l`.
        (
            "l = [1]\np = []\np.append(l)\nl.append(x)\nprint(p)",
            "p",
            "l",
        ),
        ("l = [1]\np = []\np.append(l)\nl += x\nprint(p)", "p", "l"),
        (
            "l = [1]\np = []\np.insert(0, l)\nm = p[0]\nm += x\nprint(l)",
            "l",
            "m",
        ),
        (
            "l = [1]\nd = {}\nd.update({1: l})\nl.append(x)\nprint(d)",
            "d",
            "l",
        ),
    ] {
        let stmts = f.ast("py", code)?["stmts"].clone();
        let found = stmts
            .as_array()
            .is_some_and(|stmts| stmts.contains(&update(name, from)));
        assert!(found, "{code}: {stmts}");
    }
    // These make a new object, or add only a constant.
    for (code, count) in [
        ("x = open('b').read()\nl = 'a'\nm = l\nm += x\nprint(l)", 5),
        (
            "x = open('b').read()\nl = 1\nm = l + 2\nm += x\nprint(l)",
            5,
        ),
        (
            "x = open('b').read()\nl = [1]\nn = len(l)\nl += x\nprint(n)",
            5,
        ),
        (
            "x = open('b').read()\nl = [1]\nm = l\nm += [2]\nprint(l)",
            5,
        ),
        (
            "x = open('b').read()\nl = open('a').read()\nm = l\nm += x\nprint(l)",
            5,
        ),
        ("l = x.split()\nm = 'a'\nm += str(l)\nprint(l)", 4),
    ] {
        let stmts = f.ast("py", code)?["stmts"].clone();
        assert_eq!(
            stmts.as_array().map(Vec::len),
            Some(count),
            "{code}: {stmts}"
        );
    }
    Ok(())
}

/// A loop variable holds a part of the iterable, or its old value.
#[test]
fn python_loop_variable_holds_the_iterable() -> Result<()> {
    let f = Fixture::new()?;
    let item = |name: &str| {
        json!({"op":"assign","var":name,"expr":{"e":"call_pure","args":[
            {"e":"var","name":name},{"e":"var","name":"rows"}]}})
    };
    let show =
        |name: &str| json!([{"op":"expr","expr":{"e":"stdout","val":{"e":"var","name":name}}}]);
    assert_eq!(
        f.ast("py", "for x in rows:\n    print(x)")?["stmts"],
        json!([{"op":"seq","stmts":[item("x"), {"op":"loop","body":show("x")}]}])
    );
    assert_eq!(
        f.ast("py", "for a, b in rows:\n    print(b)")?["stmts"],
        json!([{"op":"seq","stmts":[item("a"), item("b"), {"op":"loop","body":show("b")}]}])
    );
    // The checker would not see these values.
    for code in [
        "if flag:\n    for x in rows:\n        pass\nprint(x)",
        "if flag:\n    for x in rows:\n        pass\nprint(f'{x}')",
        "if flag:\n    for x in rows:\n        pass\nfor x in '':\n    pass\nelse:\n    print(x)",
        "for a in 'ab':\n    if a == 'b':\n        print(x)\n    for x in rows:\n        pass",
    ] {
        assert_eq!(f.ast("py", code)?["stmts"][0]["op"], "opaque", "{code}");
    }
    // Each use is in a loop that gives the name a new value.
    for code in [
        "for x in rows:\n    pass\nprint(x)",
        "if flag:\n    for x in rows:\n        print(x)\nelse:\n    for x in 'ab':\n        print(x)",
        "for a in rows:\n    for x in a:\n        print(x)",
    ] {
        assert_ne!(f.ast("py", code)?["stmts"][0]["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn python_loops_decide_guards_iterables_and_bodies_generically() -> Result<()> {
    let f = Fixture::new()?;
    let file = |path: &str| json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": path}});
    let pure = |args: Vec<Value>| json!({"e": "call_pure", "args": args});
    let read = |file: &str| json!({"e":"open","mode":"r","path":{"e":"lit_str","v":file}});
    let print_read = |file: &str| json!({"e":"stdout","val":read(file)});
    // Comparison guards, collection-literal iterables and `range`
    // bounds all lower through the generic `call_pure` rule, so the
    // loop node decides the body exactly as a `while flag:` loop does.
    let expr_stmt = |file: &str| json!({"op":"expr","expr":print_read(file)});
    for source in [
        "while n < 3:\n    print(open(\"a\").read())",
        "while 1 <= n < 3:\n    print(open(\"a\").read())",
        "for item in [\"a\", \"b\"]:\n    print(open(\"a\").read())",
        "for item in (\"a\", \"b\"):\n    print(open(\"a\").read())",
        "for i in range(3):\n    print(open(\"a\").read())",
        "for i in range(0, 10, 2):\n    print(open(\"a\").read())",
        // Tuple and list targets unpack into plain names decided
        // against the outer scope, exactly as a single name is.
        "for k, v in pairs:\n    print(open(\"a\").read())",
        "for [k, v] in pairs:\n    print(open(\"a\").read())",
        "for (k, (v, w)) in pairs:\n    print(open(\"a\").read())",
    ] {
        let body = json!([expr_stmt("a")]);
        let tree = f.ast("py", source)?;
        assert_eq!(
            without_targets(&tree["stmts"][0]),
            json!({"op":"loop","body":body}),
            "{source}"
        );
        assert_eq!(
            f.ast("sh", &format!("python3 -c '{source}'"))?["embedded_py"],
            tree,
            "{source}"
        );
    }
    // A guard or iterable carrying a read is still refused by the
    // purity gate, and `range` keywords or excess bounds stay opaque.
    for source in [
        "while open(\"a\").read():\n    print(\"x\")",
        "while n < len(open(\"a\").read()):\n    print(\"x\")",
        "for x in [open(\"a\").read()]:\n    print(\"x\")",
        "for i in range(len(open(\"a\").read())):\n    print(i)",
        "for i in range(start=1):\n    print(i)",
        "for i in range(1, 2, 3, 4):\n    print(i)",
    ] {
        assert_eq!(f.ast("py", source)?["stmts"][0]["op"], "opaque", "{source}");
    }
    // `range` bounds decide through the same generic `call_pure`
    // rule, so a read in any bound reaches the checker, and a
    // keyword, zero or excess bounds, or a rebinding stay opaque.
    // The shell-embedded form lowers identically.
    for (args, code) in [
        (vec![json!({"e": "lit_other"})], r#"print(range(3))"#),
        (
            vec![
                json!({"e": "lit_other"}),
                json!({"e": "lit_other"}),
                json!({"e": "lit_other"}),
            ],
            r#"print(range(0, 10, 2))"#,
        ),
        (vec![file("a")], r#"print(range(open("a").read()))"#),
        (
            vec![json!({"e": "lit_other"}), file("a")],
            r#"print(range(0, open("a").read()))"#,
        ),
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e": "stdout", "val": pure(args)}),
            "{code}"
        );
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            "{code}"
        );
    }
    for code in [
        r#"print(range())"#,
        r#"print(range(1, 2, 3, 4))"#,
        r#"print(range(start=1))"#,
        r#"print(range(3, step=1))"#,
        "range = 1",
    ] {
        assert_eq!(f.ast("py", code)?["stmts"][0]["op"], "opaque", "{code}");
    }
    // The `else` folds into the one decided iteration, body first.
    assert_eq!(
        without_targets(
            &f.ast(
                "py",
                "for k, v in pairs:\n    pass\nelse:\n    print(open(\"a\").read())"
            )?["stmts"][0]
        ),
        json!({"op":"loop","body":[
            {"op":"expr","expr":{"e":"lit_other"}},
            expr_stmt("a"),
        ]})
    );
    // A starred, repeated or non-name unpacked target, and a
    // tuple target reusing a bound name, stay opaque. Using an
    // unpacked name as a path is decided like a single-name loop:
    // it stays a variable, and the checker refuses a non-constant
    // path, so it is not asserted opaque here.
    for source in [
        "for k, *rest in pairs:\n    pass",
        "for k, k in pairs:\n    pass",
        "for k, obj.attr in pairs:\n    pass",
        "k = 'a'\nfor k, v in pairs:\n    print(open('a').read())",
        "for k, v in open('a').read():\n    pass",
        "for k, v in (pair := pairs):\n    pass",
    ] {
        assert_eq!(f.ast("py", source)?["stmts"][0]["op"], "opaque", "{source}");
    }
    Ok(())
}

#[test]
fn python_control_flow_decides_both_branches_and_one_loop_iteration() -> Result<()> {
    let f = Fixture::new()?;
    let read = |file: &str| json!({"e":"open","mode":"r","path":{"e":"lit_str","v":file}});
    let print_read = |file: &str| json!({"e":"stdout","val":read(file)});
    let source = "if flag:\n    print(open(\"a\").read())\nelse:\n    print(open(\"b\").read())";
    let tree = f.ast("py", source)?;
    assert_eq!(
        tree["stmts"],
        json!([{"op":"if","then_body":[{"op":"expr","expr":print_read("a")}],
            "else_body":[{"op":"expr","expr":print_read("b")}]}])
    );
    assert_eq!(
        f.ast("sh", &format!("python3 -c '{source}'"))?["embedded_py"],
        tree
    );
    for (source, body) in [
        (
            "for x in 'ab':\n    print(open('a').read())",
            vec![json!({"op":"expr","expr":print_read("a")})],
        ),
        (
            "while flag:\n    print(open('a').read())\nelse:\n    print(open('b').read())",
            vec![
                json!({"op":"expr","expr":print_read("a")}),
                json!({"op":"expr","expr":print_read("b")}),
            ],
        ),
    ] {
        assert_eq!(
            without_targets(&f.ast("py", source)?["stmts"][0]),
            json!({"op":"loop","body":body})
        );
    }
    // An effect in the condition or iterable, or an assignment inside a
    // branch, makes the whole script opaque.
    for source in [
        "if open('a').read():\n    pass",
        "for x in open('a').read():\n    pass",
        "if flag:\n    p = 'secret'\nprint(p)",
        "for x in 'ab':\n    p = 'secret'",
    ] {
        assert_eq!(f.ast("py", source)?["stmts"][0]["op"], "opaque", "{source}");
    }
    // `pass` is inert at top level and in a branch; `break` and
    // `continue` steer only the one decided loop iteration, so the
    // surrounding reads stay decided in order.
    let inert = json!({"op":"expr","expr":{"e":"lit_other"}});
    assert_eq!(f.ast("py", "pass")?["stmts"], json!([inert.clone()]));
    assert_eq!(
        without_targets(&f.ast("py", "for x in 'ab':\n    pass")?["stmts"][0]),
        json!({"op":"loop","body":[inert.clone()]})
    );
    assert_eq!(
        f.ast("py", "while flag:\n    print(open('a').read())\n    break")?["stmts"],
        json!([{"op":"loop","body":[json!({"op":"expr","expr":print_read("a")}), inert.clone()]}])
    );
    assert_eq!(
        without_targets(
            &f.ast(
                "py",
                "for x in 'ab':\n    if flag:\n        continue\n    print(open('a').read())"
            )?["stmts"][0]
        ),
        json!({"op":"loop","body":[{"op":"if","then_body":[inert.clone()],"else_body":[]},
            json!({"op":"expr","expr":print_read("a")})]})
    );
    // A module-level `global` declaration binds nothing and carries no
    // effect, so it lowers like `pass` and a binding before or after
    // it is untouched. A `nonlocal` has no enclosing function scope
    // at module level, so it stays opaque.
    assert_eq!(
        f.ast("py", "global x, y\nprint(open('a').read())")?["stmts"],
        json!([inert.clone(), {"op":"expr","expr":print_read("a")}])
    );
    assert_eq!(
        f.ast("py", "x = open('a')\nglobal x\nprint(x.read())")?["stmts"],
        json!([{"op":"assign","var":"x","expr":read("a")}, inert.clone(),
            {"op":"expr","expr":{"e":"stdout","val":{"e":"path_read","path":{"e":"lit_str","v":"a"}}}}])
    );
    for source in ["nonlocal x", "nonlocal x\nprint(open('a').read())"] {
        assert_eq!(f.ast("py", source)?["stmts"][0]["op"], "opaque", "{source}");
    }
    // A `break`/`continue` outside a loop body, including in a loop
    // `else`, is a syntax error and stays opaque.
    for source in [
        "break",
        "continue",
        "if flag:\n    break",
        "while flag:\n    pass\nelse:\n    break",
        "for x in 'ab':\n    pass\nelse:\n    continue",
        "match kind:\n    case 'a':\n        break",
    ] {
        assert_eq!(f.ast("py", source)?["stmts"][0]["op"], "opaque", "{source}");
    }
    // A loop must not change a name that an earlier statement assigned.
    for source in [
        "p = 'a'\nfor p in 'b':\n    print(open(p).read())",
        "p = 'a'\nfor p in 'b':\n    print('x')\nprint(open(p).read())",
        "p = Path('a')\nfor p in 'b':\n    print('x')",
        "p = open('a')\nfor p in 'b':\n    print('x')",
        "d = 'a'\np = Path(d)\nd = 'c'\nfor p in 'b':\n    print('x')",
        "p = 'a'\nfor i in 'xy':\n    print(open(p).read())\n    for p in 'b':\n        print('x')",
    ] {
        let tree = f.ast("py", source)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{source}");
    }
    Ok(())
}

#[test]
fn python_match_decides_every_case_like_an_if() -> Result<()> {
    let f = Fixture::new()?;
    let read = |file: &str| json!({"e":"open","mode":"r","path":{"e":"lit_str","v":file}});
    let print_read = |file: &str| json!({"e":"stdout","val":read(file)});
    let stmt = |file: &str| json!({"op":"expr","expr":print_read(file)});
    let source = "match kind:\n    case \"a\":\n        print(open(\"a\").read())\n    case \"b\":\n        print(open(\"b\").read())\n    case _:\n        print(open(\"c\").read())";
    let tree = f.ast("py", source)?;
    // Each case nests as the else arm of the previous one; the trailing
    // wildcard contributes its own body, and no case matches a
    // leftover subject.
    assert_eq!(
        tree["stmts"],
        json!([{"op":"if","then_body":[stmt("a")],"else_body":[
            {"op":"if","then_body":[stmt("b")],"else_body":[
                {"op":"if","then_body":[stmt("c")],"else_body":[]}]}]}])
    );
    assert_eq!(
        f.ast("sh", &format!("python3 -c '{source}'"))?["embedded_py"],
        tree
    );
    // A single case decides its body with no else arm.
    assert_eq!(
        f.ast(
            "py",
            "match kind:\n    case 1:\n        print(open('a').read())"
        )?["stmts"],
        json!([{"op":"if","then_body":[stmt("a")],"else_body":[]}])
    );
    // Structural patterns decide the same way when nothing binds.
    assert_eq!(
        f.ast(
            "py",
            "match value:\n    case [1, _]:\n        print(open('a').read())"
        )?["stmts"],
        json!([{"op":"if","then_body":[stmt("a")],"else_body":[]}])
    );
    assert_eq!(
        f.ast(
            "py",
            "match value:\n    case Point(x=1, y=2):\n        print(open('a').read())"
        )?["stmts"],
        json!([{"op":"if","then_body":[stmt("a")],"else_body":[]}])
    );
    // Effects in the subject or pattern, guards, captures and
    // assignments inside a case make the whole script opaque.
    for source in [
        "match open('a').read():\n    case 'x':\n        print('y')",
        "match kind:\n    case open('a').read():\n        print('y')",
        "match kind:\n    case 'a' if flag:\n        print('y')",
        "match kind:\n    case name:\n        print('y')",
        "match kind:\n    case [x, _]:\n        print('y')",
        "match kind:\n    case {'k': v}:\n        print('y')",
        "match kind:\n    case Point(x=1, y=name):\n        print('y')",
        "match kind:\n    case 'a':\n        p = 'secret'",
    ] {
        assert_eq!(f.ast("py", source)?["stmts"][0]["op"], "opaque", "{source}");
    }
    Ok(())
}

#[test]
fn python_report_limits_reject_the_whole_script() -> Result<()> {
    let f = Fixture::new()?;
    for code in [
        "import tomllib as config",
        "from re import other",
        "from os import getcwd",
        "tomllib = data",
        "re = data",
        "sorted = data",
        "tomllib.load(stream)",
        "tomllib.load(open('file'))",
        "tomllib.load(open('file', 'wb'))",
        "tomllib.load(open('file', 'rb'), parse_float=convert)",
        "tomllib.loads(open('file'))",
        "tomllib.loads(open('file', 'rb').read())",
        "tomllib.loads(open('file', 'w').read())",
        "tomllib.loads(Path('file').read_bytes())",
        "sorted(data, key=str)",
        "sorted(data, other)",
        "re.findall(pattern, body)",
        "re.findall('a', unknown())",
        "re.findall('a', body, flags=re.M)",
        "re.findall('a', body, flags)",
        "re.findall('a', body, other.M)",
        "re.findall('a', body, re.I)",
        "re.findall('a', body, re.M, re.M)",
        "print(re.M)",
    ] {
        let tree = f.ast("py", &format!("import re; import tomllib\n{code}"))?;
        let stmts = &tree["stmts"];
        assert_eq!(stmts[0]["op"], "opaque", "{code}");
        assert_eq!(stmts[0]["line"], 2);
        assert!(stmts.get(1).is_none());
    }
    Ok(())
}

#[test]
fn python_function_definitions_inline_single_returns() -> Result<()> {
    let f = Fixture::new()?;
    let file = |path: &str| json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": path}});
    // A single-return definition is inlined at its call site, so the
    // emitted tree is exactly the tree the body would have produced
    // with the argument written in place.
    let tree = f.ast(
        "py",
        "def read(p): return open(p).read()\nprint(read(\"data\"))",
    )?;
    assert_eq!(
        tree["stmts"],
        json!([{"op": "expr", "expr": {"e": "stdout", "val": file("data")}}])
    );
    // Chained definitions expand in order, and a parameter used in a
    // join or a call to an earlier definition keeps its argument.
    let tree = f.ast(
        "py",
        "def read(p): return open(p).read()\ndef both(p): return read(p) + read(p)\nprint(both(\"data\"))",
    )?;
    assert_eq!(
        tree["stmts"][0]["expr"]["val"],
        json!({"e": "binop", "left": file("data"), "right": file("data")})
    );
    let tree = f.ast(
        "py",
        "def read_text(path): return open(path, \"r\").read()\nprint(read_text(\"data\"))",
    )?;
    assert_eq!(tree["stmts"][0]["expr"]["val"], file("data"));
    // A definition with no parameters inlines its constant return.
    let tree = f.ast(
        "py",
        "def answer(): return open(\"data\").read()\nprint(answer())",
    )?;
    assert_eq!(tree["stmts"][0]["expr"]["val"], file("data"));
    // The same expansion reaches the shell embedding.
    let shell = f.ast(
        "sh",
        "python3 -c 'def read(p): return open(p).read()\nprint(read(\"data\"))'",
    )?;
    assert_eq!(
        shell["embedded_py"]["stmts"][0]["expr"]["val"],
        file("data")
    );
    Ok(())
}

#[test]
fn python_function_definitions_refuse_non_single_return_shapes() -> Result<()> {
    let f = Fixture::new()?;
    for code in [
        // Call before the definition.
        "print(read(\"data\"))\ndef read(p): return open(p).read()",
        // Wrong arity and keyword calls.
        "def read(p): return open(p).read()\nprint(read())",
        "def read(p, q): return open(p).read()\nprint(read(\"data\", q=\"x\"))",
        // Bodies that do more than return one value.
        "def read(p):\n    x = open(p).read()\n    return x\nprint(read(\"data\"))",
        "def read(p): return\nprint(read(\"data\"))",
        "def read(p): pass\nprint(read(\"data\"))",
        // Defaults, varargs, keyword-only parameters, decorators.
        "def read(p=p): return open(p).read()\nprint(read(\"data\"))",
        "def read(*paths): return open(paths).read()\nprint(read(\"data\"))",
        "def read(p, *, mode): return open(p).read()\nprint(read(\"data\", mode=\"r\"))",
        // Recursion and duplicate definitions.
        "def read(p): return read(p)\nprint(read(\"data\"))",
        "def read(p): return open(p).read()\ndef read(p): return open(p).read()\nprint(read(\"data\"))",
        // Async definitions and reserved names.
        "async def read(p): return open(p).read()\nprint(read(\"data\"))",
        "def len(p): return open(p).read()\nprint(len(\"data\"))",
        // Python evaluates an argument that the body does not use.
        "def one(p): return 1\none(print(open(\"data\").read()))",
        "def one(p): return 1\nprint(one(open(\"data\", \"w\").write(\"x\")))",
        "def one(p): return 1\none(one(open(\"data\", \"w\").write(\"x\")))",
        "def one(p): return [open(p).read() for p in [\"a\"]]\none(print(open(\"data\").read()))",
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    // A later statement gives the function name a new value.
    for code in [
        "def one(p): return 1\none = print\none(open(\"data\").read())",
        "def one(p): return 1\nfor one in [\"a\"]:\n    print(one)",
        "def one(p): return 1\nwith open(\"data\") as one:\n    print(one.read())",
        "def one(p): return 1\nmatch 1:\n    case 1:\n        for one in [\"a\"]:\n            print(one)",
        // An import binds its local name, including under an alias
        // and inside a branch, and can replace a function.
        "def remove(a): return a\nfrom os import remove\nremove('data')",
        "def rm(a): return a\nfrom os import remove as rm\nrm('data')",
        "def one(p): return 1\nif True:\n    from json import loads as one\nprint(one('data'))",
    ] {
        let reason = f.ast("py", code)?["stmts"][0]["reason"].clone();
        assert!(
            reason
                .to_string()
                .contains("rebinding a Python function name"),
            "{code}: {reason}"
        );
    }
    // An unused constant has no effect.
    let tree = f.ast("py", "def one(p): return 1\nprint(one(\"data\"))")?;
    assert_eq!(tree["stmts"][0]["op"], "expr");
    Ok(())
}

#[test]
fn csv_reports_keep_the_file_and_row_dependencies() -> Result<()> {
    let f = Fixture::new()?;
    let file = json!({"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}});
    let import = json!({"op":"import","module":"csv","names":[]});
    for reduction in [
        r#"sum(int(r["n"]) for r in rows)"#,
        r#"max(rows, key=lambda row: int(row["n"]))"#,
    ] {
        let source = format!(
            r#"import csv; rows = csv.DictReader(open("data", "r"), delimiter="\t"); print({reduction})"#
        );
        let py = f.ast("py", &source)?;
        assert_eq!(
            py["stmts"],
            json!([
                import,
                {"op":"assign","var":"rows","expr":{"e":"call_pure","args":[
                    file, {"e":"lit_str","v":"\t"}
                ]}},
                {"op":"expr","expr":{"e":"stdout","val":{
                    "e":"call_pure","args":[{"e":"var","name":"rows"}]
                }}}
            ])
        );
        let sh = f.ast("sh", &format!("python3 -c '{source}' > out/log"))?;
        assert_eq!(sh["embedded_py"], py);
        assert_eq!(sh["redirects"][0]["target"], json!({"lit":"out/log"}));
    }
    for reader in ["reader", "DictReader"] {
        let source = format!("import csv; print(list(csv.{reader}(open('data')))[0])");
        let py = f.ast("py", &source)?;
        let read = json!({"e":"call_pure","args":[file]});
        let list = json!({"e":"call_pure","args":[read]});
        assert_eq!(
            py["stmts"][1]["expr"]["val"],
            json!({"e":"call_pure","args":[list,{"e":"lit_other"}]})
        );
    }
    Ok(())
}

#[test]
fn csv_reports_reject_other_inputs_and_callbacks() -> Result<()> {
    let f = Fixture::new()?;
    for expr in [
        "import csv as tables",
        "import csv, json",
        "csv.reader(source)",
        "csv.reader(open('data').read())",
        "csv.reader(open('data','rb'))",
        "csv.DictReader(open('data','w'))",
        "csv.DictReader(open('data'), fields)",
        "csv.reader(open('data'), delimiter=sep)",
        "csv.reader(open('data'), delimiter='')",
        "csv.reader(open('data'), delimiter='::')",
        "csv.reader(open('data'), **options)",
        "csv.reader(open('data'), delimiter=',', strict=True)",
        "list(csv.reader(open('data')), extra)",
        "sum(int(r['n']) for r in rows if flag)",
        "sum(int(r['n']) for r in rows for s in items)",
        "sum(int(other['n']) for r in rows)",
        "sum(int(r[key]) for r in rows)",
        "sum(int(r['n'], base) for r in rows)",
        "sum(int(int['n']) for int in rows)",
        "max(rows, key=lambda r: int(other['n']))",
        "max(rows, key=lambda r: int(r[key]))",
        "max(rows, key=lambda r: convert(r['n']))",
        "max(rows, key=lambda int: int(int['n']))",
        "max(rows, key=lambda r=other: int(r['n']))",
        "max(rows, key=lambda r, *args: int(r['n']))",
        "max(rows, key=lambda r, *, x=other: int(r['n']))",
        "max(rows, key=lambda r: int(r['n']), default=other)",
        "csv = other",
        "list = other",
        "int = other",
        "sum = other",
        "max = other",
    ] {
        let py = f.ast("py", &format!("import csv\n{expr}"))?;
        assert_eq!(py["stmts"][0]["op"], "opaque", "{expr}");
        assert_eq!(py["stmts"][0]["line"], 2, "{expr}");
        assert!(py["stmts"].get(1).is_none());
    }
    let sh = f.ast(
        "sh",
        "python3 -c 'import csv; csv.reader(source)' > out/log",
    )?;
    assert_eq!(sh["op"], "opaque");
    Ok(())
}

#[test]
fn json_projections_keep_input_dependencies() -> Result<()> {
    let f = Fixture::new()?;
    let file = json!({"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}});
    let pure = |input: Value| json!({"e":"call_pure","args":[input]});
    let rows = json!({"e":"var","name":"rows"});
    let targets = json!({"e":"call_pure","args":[rows,{"e":"lit_str","v":"targets"}]});
    for (expr, expected) in [
        (r#"[t["name"] for t in rows["targets"]]"#, pure(targets)),
        (
            r#"[json.loads(line) for line in open("data")]"#,
            pure(file.clone()),
        ),
        ("rows.keys()", pure(rows.clone())),
        ("rows.values()", pure(rows.clone())),
        ("rows.items()", pure(rows.clone())),
        (
            r#"rows.get("name")"#,
            json!({"e":"call_pure","args":[rows.clone(),{"e":"lit_str","v":"name"}]}),
        ),
        (
            r#"rows.get("name", "fallback")"#,
            json!({"e":"call_pure","args":[rows.clone(),{"e":"lit_str","v":"name"},{"e":"lit_str","v":"fallback"}]}),
        ),
        (
            r#"json.load(open("data")).keys()"#,
            pure(pure(file.clone())),
        ),
        (
            r#"json.load(open("data")).values()"#,
            pure(pure(file.clone())),
        ),
        (
            r#"json.load(open("data")).get("name")"#,
            json!({"e":"call_pure","args":[pure(file.clone()),{"e":"lit_str","v":"name"}]}),
        ),
        (
            "json.dumps(rows, indent=2)",
            json!({"e":"call_pure","args":[rows,{"e":"lit_other"}]}),
        ),
    ] {
        let code = format!(r#"import json; rows = json.load(open("data")); print({expr})"#);
        let ast = f.ast("py", &code)?;
        assert_eq!(
            ast["stmts"][1],
            json!({"op":"assign","var":"rows","expr":pure(file.clone())})
        );
        assert_eq!(
            ast["stmts"][2]["expr"],
            json!({"e":"stdout","val":expected}),
            "{expr}"
        );
        assert_eq!(
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            ast
        );
    }
    Ok(())
}

#[test]
fn python_mapping_projections_decide_every_input() -> Result<()> {
    let f = Fixture::new()?;
    let pure = |args: Vec<Value>| json!({"e": "call_pure", "args": args});
    let file = |name: &str| json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": name}});
    // `keys`/`values`/`items` with no arguments and `get` with one
    // or two arguments lower the receiver and every argument through
    // the one generic `call_pure` rule, so a read in any input
    // reaches the checker, in both frontends.
    for (code, expected) in [
        (
            r#"print(json.load(open("data")).values())"#,
            pure(vec![pure(vec![file("data")])]),
        ),
        (
            r#"print(json.load(open("data")).items())"#,
            pure(vec![pure(vec![file("data")])]),
        ),
        (
            r#"print(json.load(open("data")).get(open("b").read()))"#,
            pure(vec![pure(vec![file("data")]), file("b")]),
        ),
        (
            r#"print(rows.get("name", open("b").read()))"#,
            pure(vec![
                json!({"e": "var", "name": "rows"}),
                json!({"e": "lit_str", "v": "name"}),
                file("b"),
            ]),
        ),
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e": "stdout", "val": expected}),
            "{code}"
        );
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            "{code}"
        );
    }
    // A pure projection in a guard stays decidable.
    for code in [
        "if rows.values():\n    print(1)",
        "if rows.get('name'):\n    print(1)",
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "if", "{code}");
    }
    Ok(())
}

#[test]
fn json_projections_reject_unaccounted_dependencies() -> Result<()> {
    let f = Fixture::new()?;
    for expr in [
        "[other['name'] for t in rows]",
        "[t[key] for t in rows]",
        "[t['name'] for t in rows if enabled]",
        "[t['name'] for t in rows for u in more]",
        "[t['name'] async for t in rows]",
        "[t['name'] for t, u in rows]",
        "[t['name'] for t in unknown()]",
        "[json.loads(other) for line in rows]",
        "[json.loads(json) for json in rows]",
        "[json.loads(line, strict=False) for line in rows]",
        "[json.loads(line) for line in open('data', 'w')]",
        "[parser.loads(line) for line in rows]",
        "[print(line) for line in rows]",
        "rows.keys('name')",
        "rows.values('name')",
        "rows.items('name')",
        "rows.get()",
        "rows.get('a', 'b', 'c')",
        "rows.get('a', default=1)",
        "rows.setdefault('a', 1)",
        "rows.pop('a')",
        "rows.update('a')",
        "unknown().keys()",
        "unknown().values()",
        "open('data').values()",
        "json.dumps(rows, indent=level)",
        "json.dumps(rows, indent=True)",
        "json.dumps(rows, indent=2, sort_keys=True)",
        "json.dumps(rows, more, indent=2)",
        "json.dumps(rows, **options)",
        "other.dumps(rows, indent=2)",
    ] {
        let ast = f.ast("py", &format!("import json\nprint({expr})"))?;
        let stmts = &ast["stmts"];
        assert_eq!(stmts[0]["op"], "opaque", "{expr}");
        assert_eq!(stmts[0]["line"], 2);
        assert!(stmts.get(1).is_none());
    }
    Ok(())
}

#[test]
fn python_comprehensions_decide_every_part_through_call_pure() -> Result<()> {
    let f = Fixture::new()?;
    let file = |path: &str| json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": path}});
    let pure = |args: Vec<Value>| json!({"e": "call_pure", "args": args});
    let var = |name: &str| json!({"e": "var", "name": name});
    // Every generator iterable, filter and output part decides
    // through the one generic `call_pure` rule, so a read in any
    // part reaches the checker, in both frontends. The specialised
    // projection, prefix and line-reduction gates keep their own
    // narrower shapes where they apply.
    for (code, expected) in [
        (
            r#"print([x for x in open("a") if open("b")])"#,
            pure(vec![file("a"), file("b"), var("x")]),
        ),
        (
            r#"print([b for a in open("a") for b in a])"#,
            pure(vec![file("a"), var("a"), var("b")]),
        ),
        (
            r#"print({k: v for k, v in open("a")})"#,
            pure(vec![file("a"), var("k"), var("v")]),
        ),
        (
            r#"print({x for x in open("a")})"#,
            pure(vec![file("a"), var("x")]),
        ),
        (
            r#"print(x for x in open("a"))"#,
            pure(vec![file("a"), var("x")]),
        ),
        (
            r#"print(sum(x for x in open("a")))"#,
            pure(vec![file("a"), var("x")]),
        ),
        (
            r#"print([x for x in open("a", "r")])"#,
            pure(vec![file("a"), var("x")]),
        ),
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e": "stdout", "val": expected}),
            "{code}"
        );
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            "{code}"
        );
    }
    // A comprehension over a plain name in a guard stays decidable,
    // but a read in a guard or iterable stays opaque, as does a
    // free name or a non-read open anywhere in the comprehension.
    let tree = f.ast("py", "print([x for x in open('a', 'r')])")?;
    assert_ne!(tree["stmts"][0]["op"], "opaque");
    // A read-only `mode` keyword or an effect-free option does not
    // change the mode, so those forms decide as the positional one.
    for code in [
        "print([x for x in open('a', 'rb')])",
        "print([x for x in open('a', mode='r')])",
        "print([x for x in open('a', mode='rb', encoding='utf-8')])",
    ] {
        assert_ne!(f.ast("py", code)?["stmts"][0]["op"], "opaque", "{code}");
    }
    for code in [
        "if [x for x in open('a', 'r')]:\n    print(1)",
        "for y in [x for x in open('a', 'r')]:\n    print(y)",
        "if [x for x in open('a').read()]:\n    print(1)",
        "for y in [x for x in open('a').read()]:\n    print(y)",
        "print([x async for x in rows])",
        "print([x for x in rows])",
        "print([x for x in open('a', 'w')])",
        "print([x for x in open('a', mode='w')])",
        "print([x for x in open('a', mode='r+')])",
        "print([other for x in open('a')])",
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn python_line_counts_preserve_the_iterable_and_its_binding() -> Result<()> {
    let f = Fixture::new()?;
    let code =
        r#"lines = open("data").read().splitlines(); print(sum(bool(x.strip()) for x in lines))"#;
    let ast = f.ast("py", code)?;
    assert_eq!(
        ast,
        f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"]
    );
    let file = json!({"e":"open","path":{"e":"lit_str","v":"data"},"mode":"r"});
    assert_eq!(
        ast["stmts"],
        json!([
            {"op":"assign","var":"lines","expr":{"e":"call_pure","args":[file]}},
            {"op":"expr","expr":{"e":"stdout","val":{
                "e":"call_pure","args":[{"e":"var","name":"lines"}]
            }}}
        ])
    );
    for expr in [
        "sum(1 for row in open('data'))",
        "sum(1 for row in open('data', 'r') if '*' in row)",
        "sum(1 for row in open('data') if row.strip())",
        "sum(bool('ok' in row) for row in open('data'))",
        "all(row.strip() for row in open('data'))",
        "any('ok' in row for row in open('data'))",
    ] {
        let tree = f.ast("py", expr)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e":"call_pure","args":[file]}),
            "{expr}"
        );
    }
    let env = f.ast(
        "py",
        "import os\nprint(any(x.strip() for x in os.getenv('LABELS').splitlines()))",
    )?;
    assert_eq!(
        env["stmts"][1]["expr"]["val"],
        json!({"e":"call_pure","args":[{"e":"call_pure","args":[
            {"e":"env_read","key":{"e":"lit_str","v":"LABELS"}}
        ]}]})
    );
    Ok(())
}

#[test]
fn python_line_counts_reject_unrepresented_dependencies() -> Result<()> {
    let f = Fixture::new()?;
    for expr in [
        "sum(1 for x in lines if key in x)",
        "sum(1 for x in lines if 'ok' in x in lines)",
        "sum(1 for x in lines if x.strip() if x.strip())",
        "sum(1 for x in lines if print(x))",
        "sum(1 for x in lines for y in other)",
        "sum(1 async for x in lines)",
        "sum(1 for x, y in lines)",
        "sum(2 for x in lines)",
        "sum((1 for x in lines), 1)",
        "sum(bool(x.strip()) for x in lines if x.strip())",
        "sum(bool(x.strip(), y) for x in lines)",
        "sum(bool(y.strip()) for x in lines)",
        "sum(bool(bool.strip()) for bool in lines)",
        "any(x.strip(y) for x in lines)",
        "all(x.strip(chars=y) for x in lines)",
        "all(x.strip() for x in unknown())",
        "all(x.strip() for x in data.splitlines(keepends=True))",
        "any(x.strip() for x in open('data', 'a'))",
        "any(x.strip() for x in open('data').read())",
        "any(x.strip() for x in open('data', mode='r+'))",
        "any(x.strip() for x in open('data', mode='w'))",
        "any(x.strip() for x in open('data', encoding=open('enc').read()))",
    ] {
        let ast = f.ast("py", &format!("lines = 'a'.splitlines()\nprint({expr})"))?;
        let stmts = &ast["stmts"];
        assert_eq!(stmts[0]["op"], "opaque", "{expr}");
        assert_eq!(stmts[0]["line"], 2, "{expr}");
        assert!(stmts.get(1).is_none());
    }
    for name in ["sum", "all", "any", "bool"] {
        let ast = f.ast("py", &format!("{name} = len"))?;
        assert_eq!(ast["stmts"][0]["op"], "opaque", "{name}");
    }
    assert_eq!(
        f.ast(
            "sh",
            "python3 -c 'print(sum(1 for x in lines if y.strip()))'"
        )?["op"],
        "opaque"
    );
    Ok(())
}

#[test]
fn python_string_methods_with_values_decide_through_call_pure() -> Result<()> {
    let f = Fixture::new()?;
    let open = json!({"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}});
    // `open(...).read()` lowers to the open itself.
    let read = open.clone();
    let cases: &[(&str, Value)] = &[
        (
            r#"print(open("data").read().strip("x"))"#,
            json!({"e":"call_pure","args":[read.clone(), {"e":"lit_str","v":"x"}]}),
        ),
        (
            r#"print(open("data").read().replace("a", "b"))"#,
            json!({"e":"call_pure","args":[read.clone(), {"e":"lit_str","v":"a"}, {"e":"lit_str","v":"b"}]}),
        ),
        (
            r#"print(open("data").read().startswith("x"))"#,
            json!({"e":"call_pure","args":[read.clone(), {"e":"lit_str","v":"x"}]}),
        ),
        (
            r#"print(open("data").read().ljust(4))"#,
            json!({"e":"call_pure","args":[read.clone(), {"e":"lit_other"}]}),
        ),
        (
            r#"print(open("data").read().ljust(4, "-"))"#,
            json!({"e":"call_pure","args":[read.clone(), {"e":"lit_other"}, {"e":"lit_str","v":"-"}]}),
        ),
        (
            r#"print(open("data").read().isdigit())"#,
            json!({"e":"call_pure","args":[read.clone()]}),
        ),
        (
            r#"print(open("data").read().title())"#,
            json!({"e":"call_pure","args":[read.clone()]}),
        ),
    ];
    for (code, expected) in cases {
        let tree = f.ast("py", code)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e":"stdout","val":expected}),
            "{code}"
        );
        assert_eq!(
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            tree,
            "{code}"
        );
    }
    for code in [
        r#"print(open("data").read().replace("a"))"#,
        r#"print(open("data").read().startswith())"#,
        r#"print(open("data").read().startswith("x", 0))"#,
        r#"print(open("data").read().ljust())"#,
        r#"print(open("data").read().isdigit(1))"#,
        r#"print(open("data").read().replace(a="x", b="y"))"#,
        r#"print(open("data").read().split(",", 1, 2))"#,
        r#"print(open("data").read().splitlines(True, False))"#,
        r#"print(open("data").read().splitlines(keepends=True))"#,
        r#"print(open("data").read().split(sep=","))"#,
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
        assert_eq!(tree["stmts"].get(1), None, "{code}");
    }
    Ok(())
}

#[test]
fn combined_reports_retain_inputs_across_keyword_calls() -> Result<()> {
    let f = Fixture::new()?;
    let source = r#"import csv; import json
rows = list(csv.DictReader(open("data"), delimiter="|"))
counts = [row["count"] for row in rows]
print(json.dumps(sorted(counts, key=int), indent=2))"#;
    let tree = f.ast("py", source)?;
    let stmts = &tree["stmts"];
    assert_eq!(
        stmts[2],
        json!({"op":"assign","var":"rows","expr":{
            "e":"call_pure","args":[{"e":"call_pure","args":[
                {"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}},
                {"e":"lit_str","v":"|"}
            ]}]
        }})
    );
    assert_eq!(
        stmts[3],
        json!({"op":"assign","var":"counts","expr":{
            "e":"call_pure","args":[{"e":"var","name":"rows"}]
        }})
    );
    assert_eq!(
        stmts[4]["expr"],
        json!({"e":"stdout","val":{"e":"call_pure","args":[
            {"e":"call_pure","args":[{"e":"var","name":"counts"}]},
            {"e":"lit_other"}
        ]}})
    );
    assert_eq!(
        f.ast("sh", &format!("python3 -c '{source}'"))?["embedded_py"],
        tree
    );
    Ok(())
}

#[test]
fn keywords_and_bindings_stay_local_to_supported_forms() -> Result<()> {
    let f = Fixture::new()?;
    for expr in [
        "list(csv.reader(open('data'), indent=2))",
        "json.dumps(rows, delimiter=',')",
        "sorted(rows, indent=2)",
        "max(rows, key=lambda json: int(json['n']))",
        "[csv['n'] for csv in rows]",
        "sum(1 for statistics in rows)",
        "sum(int(re['n']) for re in rows)",
        "max(rows, key=lambda open: int(open['n']))",
        "statistics.median(csv.reader(open('data')))",
        "sum(map(int, rows), key=len)",
    ] {
        let source =
            format!("import csv; import json; import statistics; import re\nprint({expr})");
        let tree = f.ast("py", &source)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{expr}");
        assert_eq!(tree["stmts"][0]["line"], 2);
        assert!(tree["stmts"].get(1).is_none());
    }
    Ok(())
}

#[test]
fn substring_counts_preserve_text_dependencies_through_floor_division() -> Result<()> {
    let f = Fixture::new()?;
    for (text, receiver) in [
        (
            r#"open("data").read()"#,
            json!({"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}}),
        ),
        (
            r#"Path("data").read_text()"#,
            json!({"e":"path_read","path":{"e":"lit_str","v":"data"}}),
        ),
        (
            r#"os.getenv("LABEL")"#,
            json!({"e":"env_read","key":{"e":"lit_str","v":"LABEL"}}),
        ),
        ("body", json!({"e":"var","name":"body"})),
        (r#""~~~""#, json!({"e":"lit_str","v":"~~~"})),
    ] {
        let count = json!({"e":"call_pure","args":[receiver,{"e":"lit_str","v":"~~~"}]});
        let pairs = json!({"e":"call_pure","args":[count,{"e":"lit_other"}]});
        for (suffix, expected) in [("", count), (" // 2", pairs)] {
            let source = format!(r#"print({text}.count("~~~"){suffix})"#);
            let py = f.ast("py", &source)?;
            assert_eq!(py["stmts"][0]["expr"], json!({"e":"stdout","val":expected}));
            let shell = f.ast("sh", &format!("python3 -c '{source}' >> out/report"))?;
            assert_eq!(shell["embedded_py"], py);
            assert_eq!(
                shell["redirects"],
                json!([{"kind":"append","target":{"lit":"out/report"}}])
            );
        }
    }
    Ok(())
}

#[test]
fn count_decides_receiver_and_bounds_through_the_generic_rule() -> Result<()> {
    let f = Fixture::new()?;
    let receiver = json!({"e":"var","name":"body"});
    for (source, args) in [
        (
            r#"body.count("")"#,
            json!([receiver, {"e":"lit_str","v":""}]),
        ),
        (
            "body.count(needle)",
            json!([receiver, {"e":"var","name":"needle"}]),
        ),
        (
            r#"body.count("x", 1)"#,
            json!([receiver, {"e":"lit_str","v":"x"}, {"e":"lit_other"}]),
        ),
        (
            r#"body.count("x", 1, 5)"#,
            json!([receiver, {"e":"lit_str","v":"x"}, {"e":"lit_other"}, {"e":"lit_other"}]),
        ),
        (
            r#"open("data").read().count("x")"#,
            json!([
                {"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}},
                {"e":"lit_str","v":"x"}
            ]),
        ),
        (
            r#"open("data", "rb").read().count("x")"#,
            json!([
                {"e":"open","mode":"rb","path":{"e":"lit_str","v":"data"}},
                {"e":"lit_str","v":"x"}
            ]),
        ),
        (
            r#"open("data", "w").read().count("x")"#,
            json!([
                {"e":"open","mode":"w","path":{"e":"lit_str","v":"data"}},
                {"e":"lit_str","v":"x"}
            ]),
        ),
        (
            r#"Path("data").read_bytes().count("x")"#,
            json!([
                {"e":"path_read","path":{"e":"lit_str","v":"data"}},
                {"e":"lit_str","v":"x"}
            ]),
        ),
    ] {
        let py = f.ast("py", &format!("print({source})"))?;
        assert_eq!(
            py["stmts"][0]["expr"],
            json!({"e":"stdout","val":{"e":"call_pure","args":args}}),
            "{source}"
        );
    }
    // A read in the receiver or a bound reaches the checker, and the
    // `pure` gate keeps a read in a guard opaque.
    let py = f.ast(
        "py",
        r#"print(open("data").read().count(open("needle").read()))"#,
    )?;
    assert_eq!(
        py["stmts"][0]["expr"],
        json!({"e":"stdout","val":{"e":"call_pure","args":[
            {"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}},
            {"e":"open","mode":"r","path":{"e":"lit_str","v":"needle"}}
        ]}})
    );
    let py = f.ast("py", r#"if body.count(open("needle").read()): pass"#)?;
    assert_eq!(py["stmts"][0]["op"], "opaque");
    Ok(())
}

#[test]
fn unsupported_substring_counts_reject_the_whole_report() -> Result<()> {
    let f = Fixture::new()?;
    for expr in [
        r#"body.count()"#,
        r#"body.count("x", 1, 2, 3)"#,
        r#"body.count(sub="x")"#,
        r#"body.count("x") // 0"#,
        r#"body.count("x") // -2"#,
        r#"body.count("x") // True"#,
        r#"body.count("x") // n"#,
        r#"body.count("x") // len(body)"#,
        r#"body.count("x") / 2"#,
        "len(body) // 2",
    ] {
        let source = format!("body = open(\"data\").read()\nprint({expr})");
        let py = f.ast("py", &source)?;
        assert_eq!(py["stmts"][0]["op"], "opaque", "{expr}");
        assert_eq!(py["stmts"][0]["line"], 2);
        assert!(py["stmts"].get(1).is_none());
        let shell = f.ast("sh", &format!("python3 -c '{source}' >> out/report"))?;
        assert_eq!(shell["op"], "opaque", "{expr}");
    }
    Ok(())
}

#[test]
fn set_algebra_and_value_copies_decide_through_the_generic_rule() -> Result<()> {
    let f = Fixture::new()?;
    let file = json!({"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}});
    let file_b = json!({"e":"open","mode":"r","path":{"e":"lit_str","v":"b"}});
    let rb = json!({"e":"open","mode":"rb","path":{"e":"lit_str","v":"data"}});
    let splitlines = |inner| json!({"e":"call_pure","args":[inner]});
    let read_set = |inner| json!({"e":"call_pure","args":[inner]});
    let cases = [
        (
            "print(set(open('data').read().splitlines()).union({1}))",
            json!({"e":"call_pure","args":[read_set(splitlines(file.clone())), json!({"e":"call_pure","args":[{"e":"lit_other"}]})]}),
        ),
        (
            "print(set().intersection(open('data').read().splitlines()))",
            json!({"e":"call_pure","args":[json!({"e":"call_pure","args":[]}), splitlines(file.clone())]}),
        ),
        (
            "print(set(open('data').read().splitlines()).issubset(open('b').read().splitlines()))",
            json!({"e":"call_pure","args":[read_set(splitlines(file.clone())), splitlines(file_b)]}),
        ),
        (
            "print(open('data', 'rb').read().hex())",
            json!({"e":"call_pure","args":[rb]}),
        ),
        (
            "print(open('data').read().copy())",
            json!({"e":"call_pure","args":[file.clone()]}),
        ),
    ];
    for (source, expected) in cases {
        let py = f.ast("py", source)?;
        assert_eq!(
            py["stmts"][0]["expr"],
            json!({"e":"stdout","val":expected}),
            "{source}"
        );
    }
    for source in [
        "print(set().union())",
        "print(set().union({1}, other={2}))",
        "print(open('data').read().hex(sep='-'))",
        "import os; print(os.path.union('data'))",
    ] {
        let py = f.ast("py", source)?;
        assert_eq!(py["stmts"][0]["op"], "opaque", "{source}");
    }
    Ok(())
}

#[test]
fn labelled_print_retains_each_column_before_the_separator() -> Result<()> {
    let f = Fixture::new()?;
    let source = r#"import os; n = len(open("data").read()); print("row", n, os.getenv("LABEL"), open("notes").read(), sep=",")"#;
    let py = f.ast("py", source)?;
    assert_eq!(
        py["stmts"][2]["expr"],
        json!({"e":"stdout","val":{"e":"call_pure","args":[
            {"e":"lit_str","v":"row"},
            {"e":"var","name":"n"},
            {"e":"env_read","key":{"e":"lit_str","v":"LABEL"}},
            {"e":"open","mode":"r","path":{"e":"lit_str","v":"notes"}},
            {"e":"lit_str","v":","}
        ]}})
    );
    let shell = f.ast("sh", &format!("python3 -c '{source}' >> out/table"))?;
    assert_eq!(shell["embedded_py"], py);
    assert_eq!(
        shell["redirects"],
        json!([{"kind":"append","target":{"lit":"out/table"}}])
    );
    let count = f.ast("py", r#"print("bytes", len(open("data", "rb").read()))"#)?;
    assert_eq!(
        count["stmts"][0]["expr"],
        json!({"e":"stdout","val":{"e":"call_pure","args":[
            {"e":"lit_str","v":"bytes"},
            {"e":"call_pure","args":[{"e":"open","mode":"rb","path":{"e":"lit_str","v":"data"}}]}
        ]}})
    );
    Ok(())
}

#[test]
fn print_decides_every_column_and_literal_join_keywords() -> Result<()> {
    let f = Fixture::new()?;
    let file = |path: &str| json!({"e":"open","mode":"r","path":{"e":"lit_str","v":path}});
    let tree = f.ast("py", r#"print(open("a").read(), open("b").read())"#)?;
    assert_eq!(
        tree["stmts"][0]["expr"],
        json!({"e":"stdout","val":{"e":"call_pure","args":[file("a"), file("b")]}})
    );
    let tree = f.ast("py", r#"x = print(1, 2)"#)?;
    assert_eq!(
        tree["stmts"][0]["expr"],
        json!({"e":"stdout","val":{"e":"call_pure","args":[
            {"e":"lit_other"}, {"e":"lit_other"}
        ]}})
    );
    let tree = f.ast(
        "py",
        r#"print(open("a").read(), sep="-", end="!", flush=True)"#,
    )?;
    assert_eq!(
        tree["stmts"][0]["expr"],
        json!({"e":"stdout","val":{"e":"call_pure","args":[
            file("a"), {"e":"lit_str","v":"-"}, {"e":"lit_str","v":"!"}
        ]}})
    );
    let tree = f.ast("py", r#"print("a", end="")"#)?;
    assert_eq!(
        tree["stmts"][0]["expr"],
        json!({"e":"stdout","val":{"e":"call_pure","args":[
            {"e":"lit_str","v":"a"}, {"e":"lit_str","v":""}
        ]}})
    );
    let shell = f.ast(
        "sh",
        "python3 -c 'print(open(\"a\").read(), sep=\"-\")' >> out/table",
    )?;
    assert_eq!(
        shell["embedded_py"]["stmts"][0]["expr"],
        json!({"e":"stdout","val":{"e":"call_pure","args":[
            file("a"), {"e":"lit_str","v":"-"}
        ]}})
    );
    Ok(())
}

#[test]
fn unsupported_print_columns_or_keywords_reject_the_entire_script() -> Result<()> {
    let f = Fixture::new()?;
    for arguments in [
        // A starred column unpacks like any other column, so it
        // decides through the generic rule instead of refusing.
        r#""rows", n, unknown()"#,
        r#""rows", n, sep=label"#,
        r#""rows", n, sep=None"#,
        r#""rows", n, end=label"#,
        r#""rows", n, end=1"#,
        r#""rows", n, flush=1"#,
        r#""rows", n, flush=label"#,
        r#""rows", n, file=stream"#,
        r#""rows", n, **options"#,
    ] {
        let code = format!("n = 1\nprint({arguments})");
        let py = f.ast("py", &code)?;
        assert_eq!(py["stmts"][0]["op"], "opaque", "{code}");
        assert_eq!(py["stmts"][0]["line"], 2);
        assert!(py["stmts"].get(1).is_none());
        let shell = f.ast("sh", &format!("python3 -c '{code}' >> out/table"))?;
        assert_eq!(shell["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn bare_print_writes_only_a_newline() -> Result<()> {
    let f = Fixture::new()?;
    // Bare `print()` carries no value, so it lowers to an empty
    // `call_pure` under `stdout`, the same shape as `print()` in
    // the Lean frontend's `effect` arm.
    let py = f.ast("py", "print()")?;
    assert_eq!(
        py["stmts"][0]["expr"],
        json!({"e":"stdout","val":{"e":"call_pure","args":[]}})
    );
    assert_eq!(py, f.ast("sh", "python3 -c 'print()'")?["embedded_py"]);
    // A bare separator or terminator with no column still decides:
    // the literal joins nothing, but it lowers as a column.
    for (code, v) in [("print(end='')", ""), ("print(sep=',')", ",")] {
        let py = f.ast("py", code)?;
        assert_eq!(
            py["stmts"][0]["expr"],
            json!({"e":"stdout","val":{"e":"call_pure","args":[{"e":"lit_str","v":v}]}})
        );
    }
    Ok(())
}

#[test]
fn statistics_keep_the_sample_and_offset_dependencies_separate() -> Result<()> {
    let f = Fixture::new()?;
    let source = r#"import json; import statistics
samples = json.load(open("times"))
settings = json.load(open("data"))
print(statistics.median(samples[settings["latency"]["warmups"]:]))"#;
    let py = f.ast("py", source)?;
    assert_eq!(
        py,
        f.ast("sh", &format!("python3 -c '{source}'"))?["embedded_py"]
    );
    for (i, var, path) in [(2, "samples", "times"), (3, "settings", "data")] {
        assert_eq!(
            py["stmts"][i],
            json!({"op":"assign","var":var,"expr":{
                "e":"call_pure","args":[{"e":"open","mode":"r","path":{"e":"lit_str","v":path}}]
            }})
        );
    }
    let latency = json!({"e":"call_pure","args":[
        {"e":"var","name":"settings"}, {"e":"lit_str","v":"latency"}
    ]});
    let offset = json!({"e":"call_pure","args":[latency,{"e":"lit_str","v":"warmups"}]});
    let statistic = |start: Value| {
        json!({"e":"stdout","val":{"e":"call_pure","args":[
            {"e":"call_pure","args":[{"e":"var","name":"samples"},start]}
        ]}})
    };
    assert_eq!(py["stmts"][4]["expr"], statistic(offset));
    for (start, arg) in [
        ("2", json!({"e":"lit_other"})),
        ("n", json!({"e":"var","name":"n"})),
    ] {
        let code = format!("import statistics; print(statistics.stdev(samples[{start}:]))");
        assert_eq!(f.ast("py", &code)?["stmts"][1]["expr"], statistic(arg));
    }
    Ok(())
}

#[test]
fn numeric_table_reports_depend_only_on_the_named_rows() -> Result<()> {
    let f = Fixture::new()?;
    for reduction in [
        r#"statistics.median(float(r["native"]) for r in rows)"#,
        "statistics.stdev(int(r[0]) for r in rows)",
        "sum(int(r[1]) for r in rows)",
        r#"min(rows, key=lambda r: float(r["native"]))"#,
        r#"max(rows, key=lambda r: len(r["source"]))"#,
        "max(rows, key=lambda r: float(r[0]))",
    ] {
        let code = format!(
            r#"import json; import statistics; rows = json.load(open("data")); print({reduction})"#
        );
        let py = f.ast("py", &code)?;
        assert_eq!(
            py,
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"]
        );
        assert_eq!(
            py["stmts"][3]["expr"],
            json!({"e":"stdout","val":{
                "e":"call_pure","args":[{"e":"var","name":"rows"}]
            }}),
            "{reduction}"
        );
    }
    Ok(())
}

#[test]
fn unsupported_sample_ranges_and_field_operations_are_opaque() -> Result<()> {
    let f = Fixture::new()?;
    for expr in [
        "statistics.median(xs[:])",
        "statistics.median(xs[:n])",
        "statistics.median(xs[n:m])",
        "statistics.median(xs[n::stride])",
        "statistics.median(xs[offset():])",
        "statistics.median(xs[config()[0]:])",
        "statistics.median(xs[True:])",
        "statistics.median(xs[-1:])",
        "statistics.stdev(load()[1:])",
        "statistics.median(float(other[0]) for r in rows)",
        "statistics.median(float(r[key]) for r in rows)",
        "statistics.median(float(r[0]) for r in rows if flag)",
        "statistics.stdev(float(r[0]) for r in rows for s in extra)",
        "statistics.stdev(float(r[0], extra) for r in rows)",
        "statistics.median(float(r[0]) for r in source())",
        "statistics.median(float(float[0]) for float in rows)",
        "min(rows, key=lambda r: float(other[0]))",
        "min(rows, key=lambda r: float(r[key]))",
        "min(rows, key=lambda min: float(min[0]))",
        "min(rows, key=lambda r=other: float(r[0]))",
        "max(rows, key=lambda float: float(float[0]))",
        "sum(int(r[-1]) for r in rows)",
        "float = other",
    ] {
        let source = format!("import statistics\n{expr}");
        let py = f.ast("py", &source)?;
        assert_eq!(py["stmts"][0]["op"], "opaque", "{expr}");
        assert_eq!(py["stmts"][0]["line"], 2, "{expr}");
        assert!(py["stmts"].get(1).is_none());
        let shell = f.ast("sh", &format!("python3 -c '{source}' > out/log"))?;
        assert_eq!(shell["op"], "opaque", "{expr}");
    }
    Ok(())
}

#[test]
fn json_field_reductions_preserve_the_assigned_input() -> Result<()> {
    let f = Fixture::new()?;
    let rows = json!({"e":"call_pure","args":[{"e":"var","name":"rows"}]});
    for (query, expected) in [
        (
            r#"len(set(r["source"] for r in rows))"#,
            json!({"e":"call_pure","args":[rows]}),
        ),
        (r#"sum("\n" in row["source"] for row in rows)"#, rows),
    ] {
        let source =
            format!(r#"import json; rows = map(json.loads, open("data")); print({query})"#);
        let tree = f.ast("py", &source)?;
        assert_eq!(
            tree["stmts"][1],
            json!({"op":"assign","var":"rows","expr":{
                "e":"call_pure","args":[{"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}}]
            }})
        );
        assert_eq!(
            tree["stmts"][2]["expr"],
            json!({"e":"stdout","val":expected})
        );
        let shell = f.ast("sh", &format!("python3 -c '{source}' >> out/log"))?;
        assert_eq!(shell["embedded_py"], tree);
        assert_eq!(
            shell["redirects"],
            json!([{"kind":"append","target":{"lit":"out/log"}}])
        );
    }
    Ok(())
}

#[test]
fn first_record_decoding_retains_the_file_read() -> Result<()> {
    let f = Fixture::new()?;
    for file in [r#"open("data")"#, r#"open("data", "r")"#] {
        let source = format!(r#"import json; print(json.loads({file}.readline())["source"])"#);
        let tree = f.ast("py", &source)?;
        assert_eq!(
            tree["stmts"][1]["expr"],
            json!({"e":"stdout","val":{"e":"call_pure","args":[
                {"e":"call_pure","args":[{"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}}]},
                {"e":"lit_str","v":"source"}
            ]}})
        );
        assert_eq!(
            f.ast("sh", &format!("python3 -c '{source}' > out/log"))?["embedded_py"],
            tree
        );
    }
    Ok(())
}

#[test]
fn unsupported_record_queries_reject_the_entire_report() -> Result<()> {
    let f = Fixture::new()?;
    for expr in [
        "set = rows",
        "sorted(set(rows, other))",
        "sorted(set(rows, key=other))",
        "sorted(set(rows), reverse=True)",
        "sorted(set(load()))",
        r#"sorted(set(open("data", "w")))"#,
        r#"sorted(set(open("data", "rb")))"#,
        r#"sorted(set(open("data").read()))"#,
        "set(row[key] for row in rows)",
        "set(row[0] for row in rows)",
        r#"set(other["x"] for row in rows)"#,
        r#"set(row["x"] for row in rows if flag)"#,
        r#"set(row["x"] for row in rows for key in keys)"#,
        r#"set(set["x"] for set in rows)"#,
        r#"set(row["x"] for row in load())"#,
        r#"sum(key in row["x"] for row in rows)"#,
        r#"sum("a" in other["x"] for row in rows)"#,
        r#"sum("a" in row[key] for row in rows)"#,
        r#"sum("a" in row["x"] in more for row in rows)"#,
        r#"sum("a" not in row["x"] for row in rows)"#,
        r#"sum("a" in row["x"] for row in rows if flag)"#,
        r#"open("data", "rb").readline()"#,
        r#"open("data", "w").readline()"#,
        r#"open("data").readline(1)"#,
        r#"open("data").readline(size=1)"#,
        "stream.readline()",
    ] {
        let source = format!("rows = open(\"data\")\n{expr}");
        let tree = f.ast("py", &source)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{expr}");
        assert_eq!(tree["stmts"][0]["line"], 2);
        assert!(tree["stmts"].get(1).is_none());
        assert_eq!(
            f.ast("sh", &format!("python3 -c '{source}' > out/log"))?["op"],
            "opaque",
            "{expr}"
        );
    }
    Ok(())
}

#[test]
fn function_name_reports_retain_source_and_tree_dependencies() -> Result<()> {
    let f = Fixture::new()?;
    for (input, dependency) in [
        (
            r#"open("data").read()"#,
            json!({"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}}),
        ),
        ("source", json!({"e":"var","name":"source"})),
    ] {
        let code = format!(
            "import ast\nmodule = ast.parse({input})\nprint([n.name for n in ast.walk(module) if isinstance(n, ast.FunctionDef)])"
        );
        let tree = f.ast("py", &code)?;
        assert_eq!(
            tree,
            json!({"stmts":[
                {"op":"import","module":"ast","names":[]},
                {"op":"assign","var":"module","expr":{"e":"call_pure","args":[dependency]}},
                {"op":"expr","expr":{"e":"stdout","val":{
                    "e":"call_pure","args":[{"e":"var","name":"module"}]
                }}}
            ]})
        );
        let shell = f.ast("sh", &format!("python3 -c '{code}' > out/names"))?;
        assert_eq!(shell["embedded_py"], tree);
        assert_eq!(
            shell["redirects"],
            json!([{"kind":"out","target":{"lit":"out/names"}}])
        );
    }
    Ok(())
}

#[test]
fn function_name_reports_require_a_closed_local_projection() -> Result<()> {
    let f = Fixture::new()?;
    for expr in [
        "ast = other",
        "isinstance = other",
        "ast.parse(text, mode=mode)",
        "ast.parse(text, filename)",
        r#"ast.parse(open("data", "rb").read())"#,
        "ast.walk(tree)",
        "node.name",
        "[n.name for n in ast.walk(t)]",
        "[n.name for n in ast.walk(t) if isinstance(n, ast.FunctionDef) if flag]",
        "[n.name for n in ast.walk(t) if isinstance(n, ast.FunctionDef) for x in other]",
        "[n.name for n in ast.walk(t) if isinstance(n, ast.FunctionDef, extra)]",
        "[n.name for n in ast.walk(t) if isinstance(n, ast.FunctionDef, x=arg)]",
        "[n.name for n in ast.walk(t) if isinstance(n, other.FunctionDef)]",
        "[n.name for n in ast.walk(t) if isinstance(n, ast.ClassDef)]",
        "[n.name for n in ast.walk(t) if isinstance(other, ast.FunctionDef)]",
        "[other.name for n in ast.walk(t) if isinstance(n, ast.FunctionDef)]",
        "[n.body for n in ast.walk(t) if isinstance(n, ast.FunctionDef)]",
        "[n.name for n in other.walk(t) if isinstance(n, ast.FunctionDef)]",
        "[n.name for n in ast.walk(t, extra) if isinstance(n, ast.FunctionDef)]",
        "[n.name for n in ast.walk(t, x=arg) if isinstance(n, ast.FunctionDef)]",
        "[n.name for n in ast.walk(load()) if isinstance(n, ast.FunctionDef)]",
        "[ast.name for ast in ast.walk(t) if isinstance(ast, ast.FunctionDef)]",
    ] {
        let source = format!("import ast\n{expr}");
        let py = f.ast("py", &source)?;
        assert_eq!(py["stmts"][0]["op"], "opaque", "{expr}");
        assert_eq!(py["stmts"][0]["line"], 2, "{expr}");
        assert!(py["stmts"].get(1).is_none());
        let shell = f.ast("sh", &format!("python3 -c '{source}' > out/log"))?;
        assert_eq!(shell["op"], "opaque", "{expr}");
    }
    Ok(())
}

#[test]
fn file_comparisons_keep_both_operands_in_order() -> Result<()> {
    let f = Fixture::new()?;
    let read =
        |path: &str, mode: &str| json!({"e":"open","path":{"e":"lit_str","v":path},"mode":mode});
    let pure = |v: Value| json!({"e":"call_pure","args":[v]});
    for (expr, left, right) in [
        (
            r#"open("data","rb").read() == open("reference","rb").read()"#,
            read("data", "rb"),
            read("reference", "rb"),
        ),
        (
            r#"set(open("data")) - set(open("reference","r"))"#,
            pure(read("data", "r")),
            pure(read("reference", "r")),
        ),
        (
            r#"set(rows) - set(open("data"))"#,
            pure(json!({"e":"var","name":"rows"})),
            pure(read("data", "r")),
        ),
    ] {
        let code = format!("print({expr})");
        let tree = f.ast("py", &code)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({
                "e":"stdout","val":{"e":"call_pure","args":[left,right]}
            })
        );
        assert_eq!(
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            tree
        );
    }
    Ok(())
}

#[test]
fn python_collection_literals_and_starred_unpacking_decide_through_call_pure() -> Result<()> {
    let f = Fixture::new()?;
    let file = |path: &str| json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": path}});
    let pure = |args: Vec<Value>| json!({"e": "call_pure", "args": args});
    // A collection literal is data: every element, key and value
    // decides through the one generic `call_pure` rule, so a read in
    // any of them reaches the checker. A starred element decides only
    // the unpacked value, and a `**` unpacking only its value. The
    // shell-embedded form lowers identically.
    for (args, code) in [
        (
            vec![file("a"), json!({"e": "lit_str", "v": "x"})],
            r#"print([open("a").read(), "x"])"#,
        ),
        (
            vec![file("a"), json!({"e": "lit_other"})],
            r#"print((open("a").read(), 1))"#,
        ),
        (vec![file("a")], r#"print({open("a").read()})"#),
        (
            vec![json!({"e": "lit_str", "v": "k"}), file("a")],
            r#"print({"k": open("a").read()})"#,
        ),
        (
            vec![file("a"), json!({"e": "lit_other"})],
            r#"print({open("a").read(): 1})"#,
        ),
        (
            vec![
                json!({"e": "lit_str", "v": "k"}),
                json!({"e": "var", "name": "extra"}),
                file("a"),
            ],
            r#"print({**extra, "k": open("a").read()})"#,
        ),
        (vec![pure(vec![file("a")])], r#"print([*open("a").read()])"#),
        (
            vec![
                pure(vec![json!({"e": "var", "name": "rows"})]),
                json!({"e": "lit_other"}),
            ],
            r#"print((*rows, 1))"#,
        ),
        (
            vec![pure(vec![json!({"e": "var", "name": "rows"})]), file("a")],
            r#"print([*rows, open("a").read()])"#,
        ),
        (
            vec![pure(vec![json!({"e": "var", "name": "rows"})])],
            r#"print([*rows])"#,
        ),
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e": "stdout", "val": pure(args)}),
            "{code}"
        );
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            "{code}"
        );
    }
    // A report dictionary keeps its exact text-read shape.
    let tree = f.ast(
        "py",
        r#"from pathlib import Path
print({"part": Path("a").read_text()})"#,
    )?;
    let read = json!({"e": "path_read", "path": {"e": "lit_str", "v": "a"}});
    assert_eq!(
        tree["stmts"][1]["expr"],
        json!({"e": "stdout", "val": pure(vec![json!({"e": "lit_str", "v": "part"}), read])})
    );
    // A read in a guard or iterable through a literal or a starred
    // value still refuses, as the `pure` gate drops no effect behind
    // a `call_pure`.
    for code in [
        "if [open('a').read()]:\n    print(1)",
        "if (*open('a').read(),):\n    print(1)",
        "for x in [*open('a').read()]:\n    print(x)",
        "for x in {'k': open('a').read()}:\n    print(x)",
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn dictionary_reports_retain_reads_even_for_repeated_keys() -> Result<()> {
    let f = Fixture::new()?;
    let code = r#"import json
from pathlib import Path
report = {"part": Path("a").read_text().strip(), "part": Path("b").read_text()}
Path("out/report").write_text(json.dumps(report, indent=2))"#;
    let tree = f.ast("py", code)?;
    assert_eq!(
        f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
        tree
    );
    let read = |path: &str| json!({"e":"path_read","path":{"e":"lit_str","v":path}});
    let key = json!({"e":"lit_str","v":"part"});
    assert_eq!(
        tree["stmts"][2],
        json!({"op":"assign","var":"report","expr":{
            "e":"call_pure","args":[key,{"e":"call_pure","args":[read("a")]},key,read("b")]
        }})
    );
    assert_eq!(
        tree["stmts"][3]["expr"],
        json!({
            "e":"path_write","path":{"e":"lit_str","v":"out/report"},
            "val":{"e":"call_pure","args":[{"e":"var","name":"report"},{"e":"lit_other"}]}
        })
    );
    Ok(())
}

#[test]
fn prefix_sets_keep_the_sequence_as_the_only_dependency() -> Result<()> {
    let f = Fixture::new()?;
    let source = r#"print(sorted({x.split("/")[0] for x in files}))"#;
    let tree = f.ast("py", source)?;
    assert_eq!(
        tree["stmts"][0]["expr"],
        json!({"e":"stdout","val":{
            "e":"call_pure","args":[{"e":"call_pure","args":[{"e":"var","name":"files"}]}]
        }})
    );
    assert_eq!(
        f.ast("sh", &format!("python3 -c '{source}'"))?["embedded_py"],
        tree
    );
    Ok(())
}

#[test]
fn unsupported_file_report_operands_reject_the_whole_program() -> Result<()> {
    let f = Fixture::new()?;
    for expr in [
        r#"open("a","rb").read() == open("b","rb").read(1)"#,
        r#"open("a","rb").read() == other()"#,
        r#"set(open("a")) - set(open("b","w"))"#,
        r#"set(open("a")) - set(open("b").read())"#,
        r#"set(rows) - set(rows, key=k)"#,
        r#"set(rows) - set(rows, extra)"#,
        // Dictionary literals decide their keys and values through
        // the generic `call_pure` rule now, including a `**`
        // unpacking and non-text values; see
        // `python_collection_literals_and_starred_unpacking_decide_through_call_pure`.
        r#"{other.split("/")[0] for x in files}"#,
        r#"{x.split(sep)[0] for x in files}"#,
        r#"{x.split("")[0] for x in files}"#,
        r#"{x.split("/", maxsplit=n)[0] for x in files}"#,
        r#"{x.split("/")[n] for x in files}"#,
        r#"{x.split("/")[0] for x in files if x}"#,
        r#"{x.split("/")[0] for x in files for y in more}"#,
        r#"{x.split("/")[0] for x in load()}"#,
    ] {
        let code = format!("import json\nprint({expr})");
        let tree = f.ast("py", &code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{expr}");
        assert_eq!(tree["stmts"][0]["line"], 2);
        assert!(tree["stmts"].get(1).is_none());
        assert_eq!(
            f.ast("sh", &format!("python3 -c '{code}' > out/log"))?["op"],
            "opaque",
            "{expr}"
        );
    }
    Ok(())
}

#[test]
fn counter_reports_preserve_file_and_sequence_dependencies() -> Result<()> {
    let f = Fixture::new()?;
    let file = json!({"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}});
    let pure = |arg: Value| json!({"e":"call_pure","args":[arg]});
    let counts = pure(pure(pure(file.clone())));
    for (expr, expected) in [
        (
            r#"Counter(x.split("/")[0] for x in open("data"))"#,
            pure(file),
        ),
        (
            r#"Counter(row.split(":")[0] for row in rows)"#,
            pure(json!({"e":"var","name":"rows"})),
        ),
        (
            r#"Counter(open("data","r").read().lower().split()).most_common(5)"#,
            json!({"e":"call_pure","args":[counts,{"e":"lit_other"}]}),
        ),
    ] {
        let code = format!("from collections import Counter\nprint({expr})");
        let tree = f.ast("py", &code)?;
        assert_eq!(
            tree,
            json!({"stmts":[
                {"op":"import","module":"collections","names":["Counter"]},
                {"op":"expr","expr":{"e":"stdout","val":expected}}
            ]})
        );
        assert_eq!(
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            tree
        );
    }
    Ok(())
}

#[test]
fn counter_reports_reject_other_bindings_inputs_and_arguments() -> Result<()> {
    let f = Fixture::new()?;
    for statement in [
        "from collections import Counter as C",
        "from collections import Counter, deque",
        "from .collections import Counter",
        "from pathlib import Counter",
        "from collections import Path",
        "Counter = rows",
        "Counter()",
        "Counter(rows)",
        r#"Counter(Counter.split("/")[0] for Counter in rows)"#,
        r#"Counter(other.split("/")[0] for x in rows)"#,
        r#"Counter(x.split(sep)[0] for x in rows)"#,
        r#"Counter(x.split("/")[0] for x in rows if keep)"#,
        r#"Counter(x.split("/")[0] for x in open("data","w"))"#,
        r#"Counter(open("data","rb").read().lower().split())"#,
        r#"Counter(open("data").read(n).lower().split())"#,
        r#"Counter(open("data").read().lower(x).split())"#,
        r#"Counter(open("data").read().lower().split(maxsplit=n))"#,
        r#"Counter(open("data").read().lower().split(), extra=rows)"#,
        r#"Counter(open("data").read().lower().split()).most_common(n)"#,
        r#"Counter(open("data").read().lower().split()).most_common(0)"#,
        "rows.most_common(5)",
    ] {
        let code = format!("from collections import Counter\n{statement}");
        let tree = f.ast("py", &code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{statement}");
        assert_eq!(tree["stmts"][0]["line"], 2);
        assert!(tree["stmts"].get(1).is_none());
        assert_eq!(
            f.ast("sh", &format!("python3 -c '{code}'"))?["op"],
            "opaque",
            "{statement}"
        );
    }
    Ok(())
}

#[test]
fn python_open_named_arguments_decide_through_the_open_gate() -> Result<()> {
    let f = Fixture::new()?;
    let path = json!({"e":"lit_str","v":"data"});
    let open = |mode: &str| json!({"e":"open","mode":mode,"path":path.clone()});
    let read = json!({"e":"path_read","path":path.clone()});
    // `file` and `mode` in keyword form take the same slots as the
    // positional spellings, and the effect-free options decide
    // nothing: each form lowers to the same `open` node, so a read
    // through a bound handle or an inline `.read()` reaches the
    // checker exactly as the positional form does.
    for code in [
        r#"print(open(file="data").read())"#,
        r#"print(open("data", mode="r").read())"#,
        r#"print(open("data", encoding="utf-8").read())"#,
        r#"print(open("data", errors="strict").read())"#,
        r#"print(open("data", newline="").read())"#,
        r#"print(open("data", buffering=1).read())"#,
        r#"print(open("data", buffering=-1).read())"#,
        r#"print(open("data", closefd=True).read())"#,
        r#"print(open("data", "r", encoding="utf-8").read())"#,
        r#"print(open("data", mode="r", encoding="utf-8", errors="replace").read())"#,
        r#"print(open(file="data", mode="rb", buffering=0, encoding="utf-8", errors="strict", newline="", closefd=False).read())"#,
    ] {
        let mode = if code.contains("mode=\"rb\"") {
            "rb"
        } else {
            "r"
        };
        assert_eq!(
            f.ast("py", code)?["stmts"][0],
            json!({"op":"expr","expr":{"e":"stdout","val":open(mode)}}),
            "{code}"
        );
    }
    let tree = f.ast(
        "py",
        r#"f = open("data", encoding="utf-8"); print(f.read())"#,
    )?;
    assert_eq!(
        tree["stmts"][1],
        json!({"op":"expr","expr":{"e":"stdout","val":read}})
    );
    let tree = f.ast(
        "py",
        r#"print(open("data", mode="w", encoding="utf-8").write("x"))"#,
    )?;
    assert_eq!(
        tree["stmts"][0],
        json!({"op":"expr","expr":{"e":"stdout","val":{
            "e":"path_write","path":path,"val":{"e":"lit_str","v":"x"}
        }}})
    );
    // An option value carrying a read, a non-literal mode, an
    // unknown or duplicated slot, a positional option past the
    // mode, or a `**` unpacking stays opaque.
    for code in [
        r#"print(open("data", unknown=1).read())"#,
        r#"print(open("data", encoding=1).read())"#,
        r#"print(open("data", encoding=open("enc").read()).read())"#,
        r#"print(open("data", buffering=open("enc").read()).read())"#,
        r#"print(open("data", "r", mode="r").read())"#,
        r#"print(open("data", "r", 0).read())"#,
        r#"print(open("data", mode=m).read())"#,
        r#"print(open("data", closefd="yes").read())"#,
        r#"print(open("data", **kw).read())"#,
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn with_open_decides_opening_and_body_in_order() -> Result<()> {
    let f = Fixture::new()?;
    let path = json!({"e":"lit_str","v":"data"});
    let open = |mode: &str| json!({"e":"open","mode":mode,"path":path.clone()});
    let read = json!({"e":"path_read","path":path.clone()});
    let write = |val: Value| json!({"e":"path_write","path":path.clone(),"val":val});
    let rows = json!({"e":"var","name":"rows"});
    // The opening and the body are decided in order through the
    // generic rules: an `open` read, then the body against the bound
    // handle. `f.read()` and `f.readline()` both read the opened path.
    // Modes normalise to the effect class before lowering: `a`,
    // `wb`, `ab` and `x` spellings open for writing, and `rt`
    // spells a text read.
    let tree = f.ast(
        "py",
        r#"with open("data", "ab") as f: f.write("x")
with open("data", "xb") as g: g.write("y")
with open("data", "rt") as h: print(h.read())"#,
    )?;
    assert_eq!(
        tree["stmts"][0],
        json!({"op":"seq","stmts":[
            {"op":"assign","var":"f","expr":open("w")},
            {"op":"expr","expr":write(json!({"e":"lit_str","v":"x"}))}
        ]})
    );
    assert_eq!(
        tree["stmts"][1],
        json!({"op":"seq","stmts":[
            {"op":"assign","var":"g","expr":open("w")},
            {"op":"expr","expr":write(json!({"e":"lit_str","v":"y"}))}
        ]})
    );
    assert_eq!(
        tree["stmts"][2],
        json!({"op":"seq","stmts":[
            {"op":"assign","var":"h","expr":open("r")},
            {"op":"expr","expr":{"e":"stdout","val":read.clone()}}
        ]})
    );
    // Every `+` spelling normalises to the one read-write class
    // `rw`, in either spelling order and with either text or
    // binary suffix, and a `rw` handle both reads and writes.
    for mode in [
        "r+", "rb+", "r+b", "w+", "wb+", "w+b", "a+", "ab+", "a+b", "x+", "xb+", "x+b",
    ] {
        let code = format!(r#"with open("data", "{mode}") as f: print(f.read())"#);
        assert_eq!(
            f.ast("py", &code)?["stmts"][0],
            json!({"op":"seq","stmts":[
                {"op":"assign","var":"f","expr":open("rw")},
                {"op":"expr","expr":{"e":"stdout","val":read.clone()}}
            ]}),
            "{mode}"
        );
        let code = format!(r#"with open("data", "{mode}") as f: f.write("x")"#);
        assert_eq!(
            f.ast("py", &code)?["stmts"][0],
            json!({"op":"seq","stmts":[
                {"op":"assign","var":"f","expr":open("rw")},
                {"op":"expr","expr":write(json!({"e":"lit_str","v":"x"}))}
            ]}),
            "{mode}"
        );
    }
    for mode in ["rw", "r++", "rr", "r+b+", ""] {
        let code = format!(r#"with open("data", "{mode}") as f: print(f.read())"#);
        assert_eq!(f.ast("py", &code)?["stmts"][0]["op"], "opaque", "{mode}");
    }
    for (context, expected) in [
        (
            r#"open("data") as f: print(f.readline())"#,
            json!({"op":"seq","stmts":[
                {"op":"assign","var":"f","expr":open("r")},
                {"op":"expr","expr":{"e":"stdout","val":read.clone()}}
            ]}),
        ),
        (
            r#"open("data") as f: print(f.read())"#,
            json!({"op":"seq","stmts":[
                {"op":"assign","var":"f","expr":open("r")},
                {"op":"expr","expr":{"e":"stdout","val":read.clone()}}
            ]}),
        ),
        (
            r#"open("data","a") as log: log.write("done\n")"#,
            json!({"op":"seq","stmts":[
                {"op":"assign","var":"log","expr":open("w")},
                {"op":"expr","expr":write(json!({"e":"lit_str","v":"done\n"}))}
            ]}),
        ),
        (
            r#"open("data","w") as out: out.write(rows)"#,
            json!({"op":"seq","stmts":[
                {"op":"assign","var":"out","expr":open("w")},
                {"op":"expr","expr":write(rows.clone())}
            ]}),
        ),
        // A read nested in a write payload reaches the checker,
        // through the same `open` rule as a bare statement.
        (
            r#"open("data","a") as f: f.write(open("other").read())"#,
            json!({"op":"seq","stmts":[
                {"op":"assign","var":"f","expr":open("w")},
                {"op":"expr","expr":{"e":"path_write","path":path.clone(),"val":{"e":"open","mode":"r","path":{"e":"lit_str","v":"other"}}}}
            ]}),
        ),
        // A body can hold several statements, each decided in order.
        (
            r#"open("data","w") as out:
    out.write(rows)
    out.write("end\n")"#,
            json!({"op":"seq","stmts":[
                {"op":"assign","var":"out","expr":open("w")},
                {"op":"expr","expr":write(rows.clone())},
                {"op":"expr","expr":write(json!({"e":"lit_str","v":"end\n"}))}
            ]}),
        ),
    ] {
        let code = format!("import json\nrows = open(\"input\").read()\nwith {context}");
        let tree = f.ast("py", &code)?;
        assert_eq!(
            tree,
            json!({"stmts":[
                {"op":"import","module":"json","names":[]},
                {"op":"assign","var":"rows","expr":{"e":"open","mode":"r","path":{"e":"lit_str","v":"input"}}},
                expected
            ]}),
            "{context}"
        );
        assert_eq!(
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            tree
        );
    }
    // A `json.dump` into the handle is decided by the generic method
    // rules, not by a context-manager special case.
    let tree = f.ast(
        "py",
        "import json\nrows = open(\"input\").read()\nwith open(\"data\",\"w\") as out: json.dump(rows,out,indent=2)",
    )?;
    assert_eq!(
        tree["stmts"][2],
        json!({"op":"seq","stmts":[
            {"op":"assign","var":"out","expr":open("w")},
            {"op":"expr","expr":{"e":"path_write","path":path,"val":{"e":"call_pure","args":[rows,{"e":"lit_other"}]}}}
        ]})
    );
    Ok(())
}

/// `os.replace` renames a file. It is not the string method.
#[test]
fn a_module_is_not_a_string_receiver() -> Result<()> {
    let f = Fixture::new()?;
    for code in [
        "import os\nos.replace(\"data\", \"../out\")",
        "import os\nprint(os.replace(\"data\", \"../out\"))",
        "import os\nx = os.replace(\"data\", \"../out\")",
        "import os\nr = os\nr.replace(\"data\", \"../out\")",
        "import os\nprint([os][0].replace(\"data\", \"../out\"))",
    ] {
        assert_eq!(f.ast("py", code)?["stmts"][0]["op"], "opaque", "{code}");
    }
    let tree = f.ast("py", "print(\"data\".replace(\"d\", \"e\"))")?;
    assert_eq!(tree["stmts"][0]["op"], "expr");
    Ok(())
}

/// `list(f)` and a `key=` lambda read the file without a method call. The
/// checker sees the contents only if the target is assigned.
#[test]
fn with_open_target_holds_the_contents() -> Result<()> {
    let f = Fixture::new()?;
    for use_ in [
        "list(f)",
        "sorted(f)",
        "min(f, key=len)",
        "max(f, key=lambda c: c)",
    ] {
        let tree = f.ast("py", &format!("with open(\"data\") as f: print({use_})"))?;
        let stmts = &tree["stmts"][0]["stmts"];
        assert_eq!(stmts[0]["op"], "assign", "{use_}");
        assert_eq!(stmts[0]["var"], "f", "{use_}");
        assert_eq!(stmts[0]["expr"]["e"], "open", "{use_}");
        assert!(
            stmts[1].to_string().contains(r#"{"e":"var","name":"f"}"#),
            "{use_}"
        );
    }
    Ok(())
}

#[test]
fn with_open_keeps_handles_closed_after_the_block() -> Result<()> {
    let f = Fixture::new()?;
    let path = json!({"e":"lit_str","v":"data"});
    // A with block followed by more statements keeps its effect, and
    // the statements after it lower normally.
    let read = f.ast(
        "py",
        r#"with open("data") as f: print(f.readline())
print("done")"#,
    )?;
    assert_eq!(
        read,
        json!({"stmts":[
            {"op":"seq","stmts":[
                {"op":"assign","var":"f","expr":{"e":"open","mode":"r","path":path.clone()}},
                {"op":"expr","expr":{"e":"stdout","val":{"e":"path_read","path":path}}}
            ]},
            {"op":"expr","expr":{"e":"stdout","val":{"e":"lit_str","v":"done"}}}
        ]})
    );
    let write = f.ast(
        "py",
        r#"with open("data","w") as f: f.write("x")
print("done")"#,
    )?;
    assert_eq!(
        write["stmts"][0],
        json!({"op":"seq","stmts":[
            {"op":"assign","var":"f","expr":{"e":"open","mode":"w","path":{"e":"lit_str","v":"data"}}},
            {"op":"expr","expr":{"e":"path_write","path":{"e":"lit_str","v":"data"},"val":{"e":"lit_str","v":"x"}}}
        ]})
    );
    assert_eq!(write["stmts"][1]["op"], "expr");
    // A method call or a bare use of the closed handle stays opaque.
    for code in [
        r#"with open("data") as f: print(f.readline())
print(f.read())"#,
        r#"with open("data") as f: print(f.readline())
print(f)"#,
        r#"with open("data") as f: print(f.readline())
f.write("x")"#,
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
        assert!(tree["stmts"].get(1).is_none(), "{code}");
    }
    Ok(())
}

#[test]
fn with_open_rejects_unrepresented_bindings_and_operations() -> Result<()> {
    let f = Fixture::new()?;
    for context in [
        // A context expression that does not lower stays opaque, as
        // does one that names no handle the body can use.
        r#"open("data", **options) as f: print(f.readline())"#,
        r#"open("data"): print(f.read())"#,
        r#"open("data") as print: print(print.readline())"#,
        r#"open("data") as f: print(g.readline())"#,
        r#"open("data") as f: print(f.readline(1))"#,
        r#"open("data") as f: print(f.readline(),file=other)"#,
        r#"open("data","w") as f: print(f.readline())"#,
        r#"open("data","r") as f: f.write(text)"#,
        r#"open("data","a") as f: g.write(text)"#,
        r#"open("data","w") as f: json.dump(f,f)"#,
        r#"open("data","w") as f: json.dump(rows,g)"#,
        r#"open("data","w") as f: other.dump(rows,f)"#,
        r#"open("data","w") as f: json.dump(rows,f,indent=n)"#,
        r#"open("data","w") as f: json.dump(rows,f,default=fmt)"#,
        // An assignment inside the body is not decided by a branch.
        r#"open("data","w") as f:
    f.write("x")
    out = f"#,
    ] {
        let code = format!("import json\nwith {context}");
        let tree = f.ast("py", &code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{context}");
        assert_eq!(tree["stmts"][0]["line"], 2, "{context}");
        assert!(tree["stmts"].get(1).is_none());
        assert_eq!(
            f.ast("sh", &format!("python3 -c '{code}'"))?["op"],
            "opaque",
            "{context}"
        );
    }
    // Two openings share one body; each handle decides against its
    // own path, and a second opening may use the first handle.
    let tree = f.ast(
        "py",
        r#"with open("data") as f, open("other","w") as g:
    print(f.readline())
    g.write("x")"#,
    )?;
    assert_eq!(
        tree,
        json!({"stmts":[{"op":"seq","stmts":[
            {"op":"assign","var":"f","expr":{"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}}},
            {"op":"assign","var":"g","expr":{"e":"open","mode":"w","path":{"e":"lit_str","v":"other"}}},
            {"op":"expr","expr":{"e":"stdout","val":{"e":"path_read","path":{"e":"lit_str","v":"data"}}}},
            {"op":"expr","expr":{"e":"path_write","path":{"e":"lit_str","v":"other"},"val":{"e":"lit_str","v":"x"}}}
        ]}]})
    );
    Ok(())
}

#[test]
fn file_metadata_reports_retain_each_read_in_order() -> Result<()> {
    let f = Fixture::new()?;
    let read = |path: &str| json!({"e":"path_read","path":{"e":"lit_str","v":path}});
    for (expr, expected) in [
        (r#"os.path.getsize("data")"#, read("data")),
        (r#"os.path.exists("data")"#, read("data")),
        (r#"os.path.isfile("data")"#, read("data")),
        (r#"os.path.isdir("d")"#, read("d")),
        (r#"os.path.lexists("data")"#, read("data")),
        (r#"os.path.islink("data")"#, read("data")),
        (r#"Path("data").exists()"#, read("data")),
        (r#"Path("data").is_file()"#, read("data")),
        (r#"Path("d").is_dir()"#, read("d")),
        (r#"Path("data").is_symlink()"#, read("data")),
        (
            r#"Path("reference").samefile("data")"#,
            json!({"e":"call_pure","args":[read("reference"),read("data")]}),
        ),
        (
            r#"Path("data").samefile("data")"#,
            json!({"e":"call_pure","args":[read("data"),read("data")]}),
        ),
    ] {
        let code = format!("import os\nfrom pathlib import Path\nresult = {expr}\nprint(result)");
        let tree = f.ast("py", &code)?;
        assert_eq!(
            tree["stmts"][2],
            json!({"op":"assign","var":"result","expr":expected})
        );
        assert_eq!(
            tree["stmts"][3]["expr"],
            json!({"e":"stdout","val":{"e":"var","name":"result"}})
        );
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"]
        );
    }
    Ok(())
}

#[test]
fn file_metadata_reports_require_fixed_receivers_and_literal_paths() -> Result<()> {
    let f = Fixture::new()?;
    for expr in [
        r#"other.path.getsize("data")"#,
        r#"os.other.getsize("data")"#,
        r#"os.path.getsize(filename="data")"#,
        r#"os.path.getsize("data", "other")"#,
        "os.path.getsize(3)",
        "os.path.getsize(path)",
        r#"os.path.getsize("")"#,
        r#"os.path.getsize("data\x00")"#,
        r#"Path(path).samefile("data")"#,
        r#"Path("data").samefile(other)"#,
        r#"Path("data").samefile(other_path="other")"#,
        r#"Path("data").samefile("other", "extra")"#,
        r#"Path("data", options=True).samefile("other")"#,
        r#"other("data").samefile("other")"#,
        r#"Path("data").resolve()"#,
        r#"other.path.exists("data")"#,
        r#"os.other.exists("data")"#,
        r#"os.path.exists(filename="data")"#,
        r#"os.path.exists("data", "other")"#,
        r#"os.path.exists(3)"#,
        "os.path.exists(path)",
        r#"os.path.exists("")"#,
        r#"os.path.exists("data\x00")"#,
        r#"Path("data").exists("extra")"#,
        r#"Path("data").is_file(force=True)"#,
        r#"other("data").exists()"#,
    ] {
        let code = format!("import os\nfrom pathlib import Path\nprint({expr})");
        let tree = f.ast("py", &code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{expr}");
        assert_eq!(tree["stmts"][0]["line"], 3, "{expr}");
        assert!(tree["stmts"].get(1).is_none());
        assert_eq!(
            f.ast("sh", &format!("python3 -c '{code}'"))?["op"],
            "opaque",
            "{expr}"
        );
    }
    Ok(())
}

#[test]
fn python_report_summaries_preserve_data_before_literal_limits() -> Result<()> {
    let f = Fixture::new()?;
    let read = json!({"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}});
    let pure = |arg: Value| json!({"e":"call_pure","args":[arg]});
    for (expr, data) in [
        (
            r#"open("data").read().splitlines()[:5]"#,
            json!({"e":"call_pure","args":[
                pure(read.clone()),
                {"e":"lit_other"}
            ]}),
        ),
        (
            r#"Path("data").read_text().splitlines()[:1]"#,
            json!({"e":"call_pure","args":[
                pure(json!({"e":"path_read","path":{"e":"lit_str","v":"data"}})),
                {"e":"lit_other"}
            ]}),
        ),
        (
            "text.splitlines()[:2]",
            json!({"e":"call_pure","args":[
                pure(json!({"e":"var","name":"text"})),
                {"e":"lit_other"}
            ]}),
        ),
        (
            "statistics.quantiles(counts, n=10)",
            json!({"e":"call_pure","args":[
                {"e":"var","name":"counts"},
                {"e":"lit_other"}
            ]}),
        ),
        (
            r#"statistics.quantiles(list(map(int, open("data"))), n=4)"#,
            json!({"e":"call_pure","args":[
                pure(pure(read)),
                {"e":"lit_other"}
            ]}),
        ),
    ] {
        let code = format!("import statistics\nfrom pathlib import Path\nprint({expr})");
        let tree = f.ast("py", &code)?;
        assert_eq!(
            tree["stmts"][2]["expr"],
            json!({"e":"stdout","val":data}),
            "{expr}"
        );
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"]
        );
    }
    Ok(())
}

#[test]
fn python_sys_stdin_reads_emit_stdin_read() -> Result<()> {
    let f = Fixture::new()?;
    for stmt in [
        "print(sys.stdin.read())",
        "print(sys.stdin.readline())",
        "print(sys.stdin.readlines())",
    ] {
        let code = format!("import sys\n{stmt}");
        let tree = f.ast("py", &code)?;
        assert_eq!(
            tree["stmts"],
            json!([
                {"op": "import", "module": "sys", "names": []},
                {"op": "expr", "expr": {"e": "stdout", "val": {"e": "stdin_read"}}}
            ]),
            "{stmt}"
        );
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            "{stmt}"
        );
    }
    // A sized read, a bare stream, a read on another stream and a
    // read through a bound name stay opaque.
    for stmt in [
        "print(sys.stdin.read(10))",
        "print(sys.stdin)",
        "print(sys.stdout.read())",
        "s = sys.stdin\nprint(s.read())",
    ] {
        let code = format!("import sys\n{stmt}");
        let tree = f.ast("py", &code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{stmt}");
    }
    Ok(())
}

#[test]
fn python_version_reports_have_no_file_or_stream_input() -> Result<()> {
    let f = Fixture::new()?;
    for attr in ["version", "version_info"] {
        let code = format!("import sys; print(sys.{attr})");
        let tree = f.ast("py", &code)?;
        assert_eq!(
            tree["stmts"],
            json!([
                {"op":"import","module":"sys","names":[]},
                {"op":"expr","expr":{"e":"stdout","val":{"e":"call_pure","args":[]}}}
            ])
        );
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"]
        );
    }
    Ok(())
}

#[test]
fn python_report_summaries_reject_other_receivers_bounds_and_streams() -> Result<()> {
    let f = Fixture::new()?;
    for stmt in [
        "print(text.splitlines(keepends=True)[:5])",
        "print(statistics.quantiles(counts))",
        "print(statistics.quantiles(counts, 10))",
        "print(statistics.quantiles(counts, n=-1))",
        "print(statistics.quantiles(counts, n=0))",
        "print(statistics.quantiles(counts, n=True))",
        "print(statistics.quantiles(counts, n=limit))",
        "print(statistics.quantiles(counts, n=4, method=choice))",
        r#"print(statistics.quantiles(open("data", "w"), n=4))"#,
        "print(other.quantiles(counts, n=10))",
        "print(other.version)",
        "print(sys.version_info[0])",
        "print(sys.version, file=dest)",
        "print(sys.stdin.read(10))",
        "print(sys.stdin)",
        "print(sys.stdout.read())",
        "print(sys.argv)",
        "print(sys.path)",
        "sys = other",
        "import sys as runtime",
    ] {
        let code = format!("import sys\nimport statistics\n{stmt}");
        let tree = f.ast("py", &code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{stmt}");
        assert_eq!(tree["stmts"][0]["line"], 3, "{stmt}");
        assert!(tree["stmts"].get(1).is_none());
        assert_eq!(
            f.ast("sh", &format!("python3 -c '{code}'"))?["op"],
            "opaque",
            "{stmt}"
        );
    }
    Ok(())
}

#[test]
fn python_from_imports_lower_as_their_qualified_forms() -> Result<()> {
    let f = Fixture::new()?;
    let file = |path: &str| json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": path}});
    let read = json!({"e": "path_read", "path": {"e": "lit_str", "v": "data"}});
    let joined = |parts: Vec<Value>| json!({"e": "join_path", "parts": parts});
    let lit = |v: &str| json!({"e": "lit_str", "v": v});
    let pure = |args: Vec<Value>| json!({"e": "call_pure", "args": args});
    // A `from` import binds the modeled function or class to the same
    // lowering as the qualified form, under the imported name or an
    // alias: the statement records the canonical module and name.
    for (code, expected) in [
        (
            r#"from os import getenv; print(getenv("LABELS"))"#,
            json!({"e": "env_read", "key": lit("LABELS")}),
        ),
        (
            r#"from os import getenv as ge; print(ge("LABELS"))"#,
            json!({"e": "env_read", "key": lit("LABELS")}),
        ),
        (
            r#"from os import path; print(path.join("d", "f"))"#,
            joined(vec![lit("d"), lit("f")]),
        ),
        (
            r#"from os import path as p; print(p.basename(open("data").read()))"#,
            pure(vec![file("data")]),
        ),
        (
            r#"from pathlib import Path as P; print(P("data").read_text())"#,
            read.clone(),
        ),
        (
            r#"from json import loads; print(loads(open("data").read()))"#,
            pure(vec![file("data")]),
        ),
        (
            r#"from json import dumps; print(dumps({"k": 1}))"#,
            pure(vec![pure(vec![lit("k"), json!({"e": "lit_other"})])]),
        ),
        (
            r#"from re import findall; print(findall("a", open("data").read()))"#,
            pure(vec![lit("a"), file("data")]),
        ),
        (
            r#"from csv import reader; print(reader(open("data")))"#,
            pure(vec![file("data")]),
        ),
        (
            r#"from os import listdir; print(listdir())"#,
            json!({"e": "path_read", "path": lit(".")}),
        ),
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][1]["expr"]["val"], expected, "{code}");
        assert_eq!(
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            tree,
            "{code}"
        );
    }
    // The import statement records the canonical module and name.
    let tree = f.ast("py", r#"from os import getenv as ge"#)?;
    assert_eq!(
        tree["stmts"][0],
        json!({"op": "import", "module": "os", "names": ["getenv"]})
    );
    // A qualified `os.remove` / `os.unlink` / `os.replace` lowers
    // exactly as the bare-name form, and a rebound `os` stays opaque.
    for (code, expected) in [
        (
            r#"import os; os.remove("a")"#,
            json!({"e": "path_delete", "path": lit("a")}),
        ),
        (
            r#"import os; os.unlink("a")"#,
            json!({"e": "path_delete", "path": lit("a")}),
        ),
        (
            r#"import os; os.replace("a", "b")"#,
            pure(vec![
                json!({"e": "path_read", "path": lit("a")}),
                json!({"e": "path_read", "path": lit("b")}),
            ]),
        ),
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][1]["expr"], expected, "{code}");
    }
    // A rebound imported name, a module used as a value, a wrong
    // arity, a keyword, or a name the module does not model stays
    // opaque, exactly as for the qualified form.
    for code in [
        r#"import os; os = 1; os.remove("a")"#,
        r#"from os import getenv; getenv = 1; print(getenv("X"))"#,
        r#"from os import path; print(path)"#,
        r#"from os import path; print(path.join())"#,
        r#"from os import path; print(path.basename("a", "b"))"#,
        r#"from os import path; print(path.getsize("a", "b"))"#,
        r#"from os import path; print(path.split("a"))"#,
        r#"from json import loads; print(loads())"#,
        r#"from json import loads; print(loads("a", "b"))"#,
        r#"from json import loads; print(loads(x="a"))"#,
        r#"from os import getcwd; print(getcwd())"#,
        r#"from os import environ; print(environ["X"])"#,
        r#"from os import os; print(os)"#,
        r#"from pathlib import Path as Path; print(Path("a").read_text())"#,
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn python_path_joins_emit_join_path_and_refuse_dynamic_parts() -> Result<()> {
    let f = Fixture::new()?;
    let joined = |parts: Vec<Value>| json!({"e": "join_path", "parts": parts});
    let lit = |v: &str| json!({"e": "lit_str", "v": v});
    // `os.path.join` and `Path(...) / ...` lower to the same `join_path`
    // the checker folds, so both reach the checker instead of going opaque.
    for (source, parts) in [
        (
            "import os; print(open(os.path.join('data', 'f.txt')))",
            vec![lit("data"), lit("f.txt")],
        ),
        (
            "import os; print(open(os.path.join('a', 'b', 'c')))",
            vec![lit("a"), lit("b"), lit("c")],
        ),
    ] {
        let tree = f.ast("py", source)?;
        assert_eq!(
            tree["stmts"][1]["expr"]["val"]["path"],
            joined(parts),
            "{source}"
        );
    }
    let tree = f.ast("py", "from pathlib import Path; print(Path('d') / 'f')")?;
    assert_eq!(
        tree["stmts"][1]["expr"]["val"],
        joined(vec![lit("d"), lit("f")])
    );
    let tree = f.ast(
        "py",
        "from pathlib import Path; print(Path('d') / 'sub' / 'f')",
    )?;
    assert_eq!(
        tree["stmts"][1]["expr"]["val"],
        joined(vec![lit("d"), lit("sub"), lit("f")])
    );
    // `(Path('d') / 'f')` is not a `Path(...)` call receiver, so the
    // existing `read_text` lowering still refuses it.
    let tree = f.ast(
        "py",
        "from pathlib import Path; (Path('d') / 'f').read_text()",
    )?;
    assert_eq!(tree["stmts"][0]["op"], "opaque");
    // Structurally malformed joins stay opaque at the frontend. The
    // checker refuses an absolute later part, so the frontend keeps
    // the shape and the checker decides.
    for code in [
        "import os; print(open(os.path.join()))",
        "import os; print(open(os.path.join('a', sep='/')))",
        "print('d' / 'f')",
        "print(base / 'f')",
        "print(Path('d', 'e') / 'f')",
        "print(name / 'f')",
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    // An undetermined part is still emitted as `join_path`; the
    // checker refuses it because `joinStrs` has no determined value,
    // the same as `open(name)`.
    let tree = f.ast("py", "import os; print(open(os.path.join('a', name)))")?;
    assert_eq!(
        tree["stmts"][1]["expr"]["val"]["path"],
        joined(vec![lit("a"), json!({"e": "var", "name": "name"})])
    );
    let tree = f.ast("py", "from pathlib import Path; print(Path('d') / name)")?;
    assert_eq!(
        tree["stmts"][1]["expr"]["val"],
        joined(vec![lit("d"), json!({"e": "var", "name": "name"})])
    );
    // A non-string part is likewise emitted and refused by the checker.
    let tree = f.ast("py", "from pathlib import Path; print(Path('d') / 2)")?;
    assert_eq!(
        tree["stmts"][1]["expr"]["val"],
        joined(vec![lit("d"), json!({"e": "lit_other"})])
    );
    // An absolute later part is still emitted as `join_path`; the
    // checker refuses it (see `runPy_join_read_absolute`), not the
    // frontend.
    let tree = f.ast(
        "py",
        "import os; print(open(os.path.join('a', '/etc/passwd')))",
    )?;
    assert_eq!(
        tree["stmts"][1]["expr"]["val"]["path"],
        joined(vec![lit("a"), lit("/etc/passwd")])
    );
    Ok(())
}

#[test]
fn python_f_strings_keep_each_parts_reads() -> Result<()> {
    let f = Fixture::new()?;
    let open = |path: &str| json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": path}});
    let pure = |args: Vec<Value>| json!({"e": "call_pure", "args": args});
    // A plain f-string lowers to a `call_pure` over its parts, so the
    // read inside the interpolation reaches the checker.
    let tree = f.ast("py", r#"print(f"{open('a.txt').read()}")"#)?;
    assert_eq!(
        tree["stmts"][0]["expr"],
        json!({"e": "stdout", "val": pure(vec![open("a.txt")])})
    );
    // The same lowering applies to embedded Python.
    let embedded = f.ast("sh", r#"python3 -c 'print(f"hi")'"#)?;
    assert_eq!(
        embedded["embedded_py"]["stmts"][0]["expr"],
        json!({"e": "stdout", "val": pure(vec![json!({"e": "lit_str", "v": "hi"})])})
    );
    // Literal pieces stay literal; the interpolated read keeps its order.
    let tree = f.ast("py", r#"x = f"hi {open('a.txt').read()}!""#)?;
    assert_eq!(
        tree["stmts"][0]["expr"],
        pure(vec![
            json!({"e": "lit_str", "v": "hi "}),
            open("a.txt"),
            json!({"e": "lit_str", "v": "!"}),
        ])
    );
    // A conversion flag is plain stringification; only the value matters.
    let tree = f.ast("py", r#"print(f"{open('a.txt').read()!r}")"#)?;
    assert_eq!(
        tree["stmts"][0]["expr"],
        json!({"e": "stdout", "val": pure(vec![open("a.txt")])})
    );
    // A format spec is an evaluated expression, so the value and the
    // spec both decide through the generic `call_pure` rule: a read in
    // the value or in a nested interpolation of the spec reaches the
    // checker, and a plain literal spec stays literal.
    let tree = f.ast("py", r#"print(f"{open('a.txt').read():>10}")"#)?;
    assert_eq!(
        tree["stmts"][0]["expr"],
        json!({"e": "stdout", "val": pure(vec![pure(vec![open("a.txt"), pure(vec![json!({"e": "lit_str", "v": ">10"})])])])})
    );
    let tree = f.ast("py", r#"print(f"{name:>{w}}")"#)?;
    assert_eq!(
        tree["stmts"][0]["expr"],
        json!({"e": "stdout", "val": pure(vec![pure(vec![json!({"e": "var", "name": "name"}), pure(vec![json!({"e": "lit_str", "v": ">"}), json!({"e": "var", "name": "w"})])])])})
    );
    let tree = f.ast("py", r#"print(f"{name:.2f}")"#)?;
    assert_eq!(
        tree["stmts"][0]["expr"],
        json!({"e": "stdout", "val": pure(vec![pure(vec![json!({"e": "var", "name": "name"}), pure(vec![json!({"e": "lit_str", "v": ".2f"})])])])})
    );
    // A read inside a format spec is decided too.
    let tree = f.ast("py", r#"print(f"{name:>{open('b.txt').read()}}")"#)?;
    assert_eq!(
        tree["stmts"][0]["expr"],
        json!({"e": "stdout", "val": pure(vec![pure(vec![json!({"e": "var", "name": "name"}), pure(vec![json!({"e": "lit_str", "v": ">"}), open("b.txt")])])])})
    );
    // The shell form reaches the same lowering through the embedded parser.
    let tree = f.ast("sh", r#"python3 -c 'print(f"{name:.2f}")'"#)?;
    assert_eq!(
        tree["embedded_py"]["stmts"][0]["expr"],
        json!({"e": "stdout", "val": pure(vec![pure(vec![json!({"e": "var", "name": "name"}), pure(vec![json!({"e": "lit_str", "v": ".2f"})])])])})
    );
    Ok(())
}

#[test]
fn python_f_strings_bound_their_expressions() -> Result<()> {
    let f = Fixture::new()?;
    // Text outside the braces is data. Long expressions would overflow the
    // stack, also when a quoted brace seems to end the interpolation.
    let text = "+1".repeat(5000);
    let tree = f.ast("py", &format!("print(f'{text}{{x}}{text}')"))?;
    assert_eq!(tree["stmts"][0]["expr"]["e"], "stdout");
    for code in [
        format!("print(f'{{x{text}}}')"),
        format!("print(f'''{{\"}}\"{text}}}''')"),
        format!("print(f'{{{}x}}')", "not ".repeat(5000)),
    ] {
        let tree = f.ast("py", &code)?;
        assert_eq!(tree["stmts"][0]["reason"], "formatted string too long");
    }
    Ok(())
}

#[test]
fn python_bound_handles_and_paths_reach_the_checker() -> Result<()> {
    let f = Fixture::new()?;
    let lit = |v: &str| json!({"e": "lit_str", "v": v});
    let read = |path: Value| json!({"e": "path_read", "path": path});
    let joined = |parts: Vec<Value>| json!({"e": "join_path", "parts": parts});
    // A bound handle reads through the path it was opened on, in both
    // `read` and `readline` form, exactly as a direct call would.
    for source in [
        "f = open('in.txt'); print(f.read())",
        "f = open('in.txt', 'r'); print(f.readline())",
    ] {
        let tree = f.ast("py", source)?;
        assert_eq!(
            tree["stmts"][1]["expr"]["val"],
            read(lit("in.txt")),
            "{source}"
        );
    }
    // A bound `Path` value reads, writes and deletes through its join.
    let tree = f.ast(
        "py",
        "from pathlib import Path; p = Path('a') / 'b'; print(p.read_text())",
    )?;
    assert_eq!(
        tree["stmts"][2]["expr"]["val"],
        read(joined(vec![lit("a"), lit("b")]))
    );
    let tree = f.ast(
        "py",
        "from pathlib import Path; p = Path('a'); print(p.read_text())",
    )?;
    assert_eq!(tree["stmts"][2]["expr"]["val"], read(lit("a")));
    let tree = f.ast(
        "py",
        "from pathlib import Path; p = Path('a') / 'b'; p.write_text('done')",
    )?;
    assert_eq!(
        tree["stmts"][2]["expr"],
        json!({"e": "path_write", "path": joined(vec![lit("a"), lit("b")]), "val": lit("done")})
    );
    let tree = f.ast(
        "py",
        "from pathlib import Path; p = Path('a') / 'b'; p.unlink()",
    )?;
    assert_eq!(
        tree["stmts"][2]["expr"],
        json!({"e": "path_delete", "path": joined(vec![lit("a"), lit("b")])})
    );
    // A writable handle writes with its payload kept, so taint flows
    // through it as in a direct call.
    let tree = f.ast("py", "f = open('out.txt', 'w'); f.write('done')")?;
    assert_eq!(
        tree["stmts"][1]["expr"],
        json!({"e": "path_write", "path": lit("out.txt"), "val": lit("done")})
    );
    // Rebinding replaces the binding; a read handle never becomes a write.
    let tree = f.ast(
        "py",
        "f = open('in.txt'); f = open('other.txt'); print(f.read())",
    )?;
    assert_eq!(tree["stmts"][2]["expr"]["val"], read(lit("other.txt")));
    for code in [
        "f = open('in.txt'); f.write('x')",
        "f = open('in.txt'); f = 1; print(f.read())",
        "from pathlib import Path; p = Path('a'); p.write_text()",
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn python_directory_enumeration_reports_a_directory_read() -> Result<()> {
    let f = Fixture::new()?;
    let lit = |v: &str| json!({"e": "lit_str", "v": v});
    let read = |path: Value| json!({"e": "path_read", "path": path});
    // `os.listdir` and `os.scandir` read the named directory, and no
    // argument reads the current directory.
    for (source, path) in [
        ("import os; print(os.listdir('docs'))", lit("docs")),
        ("import os; print(os.scandir('src'))", lit("src")),
        ("import os; print(os.listdir())", lit(".")),
        ("import os; print(os.scandir())", lit(".")),
    ] {
        let tree = f.ast("py", source)?;
        assert_eq!(tree["stmts"][1]["expr"]["val"], read(path), "{source}");
    }
    // `iterdir`, `glob` and `rglob` read the directory they enumerate,
    // whether the `Path` is direct or bound. `sorted` keeps the read
    // as its `call_pure` argument.
    for (source, index) in [
        ("from pathlib import Path; print(Path('src').iterdir())", 1),
        (
            "from pathlib import Path; print(Path('src').glob('*.rs'))",
            1,
        ),
        (
            "from pathlib import Path; d = Path('src'); print(d.iterdir())",
            2,
        ),
        (
            "from pathlib import Path; d = Path('src'); print(d.glob('sub/*.rs'))",
            2,
        ),
        (
            "from pathlib import Path; d = Path('src'); print(d.rglob('**/*.rs'))",
            2,
        ),
    ] {
        let tree = f.ast("py", source)?;
        assert_eq!(
            tree["stmts"][index]["expr"]["val"],
            read(lit("src")),
            "{source}"
        );
    }
    let tree = f.ast(
        "py",
        "from pathlib import Path; print(sorted(Path('tests').rglob('*.rs')))",
    )?;
    assert_eq!(
        tree["stmts"][1]["expr"]["val"],
        json!({"e": "call_pure", "args": [read(lit("tests"))]})
    );
    // A bound `Path` join enumerates through the joined path.
    let tree = f.ast(
        "py",
        "from pathlib import Path; p = Path('a') / 'b'; print(p.iterdir())",
    )?;
    assert_eq!(
        tree["stmts"][2]["expr"]["val"],
        read(json!({"e": "join_path", "parts": [lit("a"), lit("b")]}))
    );
    // The shell-embedded form lowers identically.
    let code = r#"from pathlib import Path
print(sorted(Path("tests").rglob("*.rs")))"#;
    assert_eq!(
        f.ast("py", code)?,
        f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"]
    );
    // Dynamic paths, keywords, extra arguments, escaping patterns and
    // symlink resolution stay opaque.
    for code in [
        "import os; print(os.listdir(dir))",
        "import os; print(os.listdir('docs', 'extra'))",
        "import os; print(os.listdir(path='docs'))",
        "import os; print(os.listdir(''))",
        "import os; print(os.listdir('d/../x'))",
        "import os; print(os.cpu_count())",
        "from pathlib import Path; print(Path('src').iterdir('extra'))",
        "from pathlib import Path; print(Path('src').glob())",
        "from pathlib import Path; print(Path('src').glob(pattern))",
        "from pathlib import Path; print(Path('src').glob('..'))",
        "from pathlib import Path; print(Path('src').glob('../x'))",
        "from pathlib import Path; print(Path('src').glob('/abs'))",
        "from pathlib import Path; print(Path('src').glob(''))",
        "from pathlib import Path; print(Path('src').glob(pattern='*.rs'))",
        "from pathlib import Path; print(Path('src').resolve())",
        "from pathlib import Path; print(Path('src').stat())",
        "import os; print(os.stat('data'))",
        "from pathlib import Path; d = Path('src'); print(d.glob('..'))",
        "from pathlib import Path; print(Path('src').rglob('a/../../b'))",
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
        assert_eq!(tree["stmts"].get(1), None, "{code}");
    }
    Ok(())
}

#[test]
fn assert_annotated_augmented_and_delete_decide_generic_shapes() -> Result<()> {
    let f = Fixture::new()?;
    let file = json!({"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}});
    let pure = |args: Value| json!({"e":"call_pure","args":args});
    // assert decides the test, and the message too. A direct
    // `open(...).read()` lowers to the open itself.
    let tree = f.ast("py", r#"assert open("data").read()"#)?;
    assert_eq!(tree["stmts"][0]["expr"], pure(json!([file.clone()])));
    let tree = f.ast("py", r#"assert True, open("data").read()"#)?;
    assert_eq!(
        tree["stmts"][0]["expr"],
        pure(json!([
            json!({"e":"lit_other"}),
            json!({"e":"stdout","val":file.clone()})
        ]))
    );
    // An annotated assignment with a value is an ordinary assignment;
    // a bare annotation binds nothing.
    let tree = f.ast("py", r#"x: str = open("data")"#)?;
    assert_eq!(
        tree["stmts"][0],
        json!({"op":"assign","var":"x","expr":file.clone()})
    );
    assert_eq!(f.ast("py", "x: str")?["stmts"][0]["op"], "opaque");
    for annotation in [
        "typing.Any",
        "dict[str, int] | None",
        "'Path'",
        "Callable[[int], str]",
    ] {
        let tree = f.ast("py", &format!("x: {annotation} = open('data')"))?;
        assert_eq!(tree["stmts"][0]["op"], "assign", "{annotation}");
    }
    // Python runs the annotation, so it may not contain a call.
    for annotation in [
        "print(open('secret').read())",
        "list[open('out', 'w')]",
        "int | open('secret').read()",
        "open('secret').read",
        "[print(y) for y in open('secret')]",
        "f'{print(1)}'",
    ] {
        let tree = f.ast("py", &format!("x: {annotation} = 1"))?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{annotation}");
    }
    // An augmented assignment decides the old value and the RHS through
    // the one generic rule, for every operator.
    for op in [
        "+=", "-=", "*=", "//=", "%=", "**=", "|=", "&=", "^=", "<<=", ">>=",
    ] {
        let tree = f.ast("py", &format!("n {op} open(\"data\")"))?;
        assert_eq!(
            tree["stmts"][0],
            json!({"op":"assign","var":"n","expr":pure(json!([
                {"e":"var","name":"n"}, file.clone()
            ]))}),
            "{op}"
        );
    }
    // del drops the binding: a later use of the name no longer resolves
    // to the stale file handle, so the whole program goes opaque.
    let tree = f.ast("py", r#"f = open("data"); del f; print(f.read())"#)?;
    assert_eq!(tree["stmts"][0]["op"], "opaque");
    assert_eq!(tree["stmts"].as_array().map(Vec::len), Some(1));
    let tree = f.ast("py", r#"f = open("data"); del f"#)?;
    assert_eq!(tree["stmts"][1]["op"], "expr");
    // `del name[key]` on a plain data container lowers as an
    // assignment of the one generic `call_pure` rule over the old
    // value and the key, so the key's label reaches a later use of
    // the container and `update_shared` gives it to every other
    // name of the object.
    let tree = f.ast("py", r#"d = {}; del d[open("data").read()]; print(d)"#)?;
    assert_eq!(
        tree["stmts"][1],
        json!({"op":"assign","var":"d","expr":pure(json!([
            {"e":"var","name":"d"}, file.clone()
        ]))})
    );
    assert_eq!(
        tree["stmts"][2]["expr"],
        json!({"e":"stdout","val":{"e":"var","name":"d"}})
    );
    let tree = f.ast("py", "l = [0, 1, 2]\nm = l\ndel l[int(x)]\nprint(m)")?;
    assert!(
        tree["stmts"].as_array().is_some_and(|stmts| stmts
            .contains(&json!({"op":"assign","var":"m","expr":pure(json!([
            {"e":"var","name":"m"}, {"e":"var","name":"l"}]))}))),
        "{tree}"
    );
    // Refusals: tuple targets, bare annotations, non-name targets,
    // assignments inside control flow, and deletes through a file
    // handle, a `Path`, a module, a nested receiver or a slice key.
    for code in [
        "x, y: str = open(\"data\")",
        "x: str",
        "if True:\n    x: str = open(\"data\")",
        "if True:\n    n += 1",
        "if True:\n    del f",
        "f = open(\"data\"); del f['k']",
        "from pathlib import Path; p = Path('d'); del p['k']",
        "import os; del os['k']",
        "d = {}; del d['a']['b']",
        "d = {}; del d[1:2]",
        "del x, y",
        "d = {}\nif True:\n    del d['k']",
        "d = {}\nfor i in [1]:\n    del d['k']",
        "d = {}\nif True:\n    del d",
    ] {
        let tree = f.ast("py", code)?;
        assert!(
            tree["stmts"]
                .as_array()
                .is_some_and(|stmts| stmts.iter().any(|s| s["op"] == "opaque")),
            "{code}"
        );
    }
    Ok(())
}

#[test]
fn python_item_assignment_decides_container_key_and_value_through_call_pure() -> Result<()> {
    let f = Fixture::new()?;
    let file = json!({"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}});
    let pure = |args: Value| json!({"e":"call_pure","args":args});
    // An item assignment decides the container, the key and the
    // value through the one generic `call_pure` rule, and keeps
    // the container binding, so a later use still resolves to it.
    // The key and the value are one inner `call_pure`, so
    // `update_shared` fires on a later update of either.
    let tree = f.ast("py", r#"d = {}; d["k"] = 1; print(d)"#)?;
    assert_eq!(
        tree["stmts"][1],
        json!({"op":"assign","var":"d","expr":pure(json!([
            {"e":"var","name":"d"},
            pure(json!([
                {"e":"lit_str","v":"k"},
                {"e":"lit_other"}
            ]))
        ]))})
    );
    assert_eq!(
        tree["stmts"][2]["expr"],
        json!({"e":"stdout","val":{"e":"var","name":"d"}})
    );
    // A read in the key or the value reaches the checker.
    let tree = f.ast(
        "py",
        r#"d = {}; d[open("data").read()] = open("data").read(); print(d)"#,
    )?;
    assert_eq!(
        tree["stmts"][1],
        json!({"op":"assign","var":"d","expr":pure(json!([
            {"e":"var","name":"d"},
            pure(json!([file.clone(), file.clone()]))
        ]))})
    );
    // An augmented item assignment decides the same three parts.
    let tree = f.ast("py", r#"l = [1]; l[0] += open("data").read(); print(l)"#)?;
    assert_eq!(
        tree["stmts"][1],
        json!({"op":"assign","var":"l","expr":pure(json!([
            {"e":"var","name":"l"},
            pure(json!([{"e":"lit_other"}, file.clone()]))
        ]))})
    );
    // The shell-embedded frontend lowers the same statements.
    let code = r#"d = {}; d["k"] = 1; print(d)"#;
    assert_eq!(
        f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
        f.ast("py", code)?
    );
    // Refusals: a slice key, a file handle, a `Path`, a module, a
    // nested receiver, an unbound name and an assignment inside
    // control flow.
    for code in [
        r#"d = {}; d[1:2] = 1"#,
        r#"f = open("data"); f[0] = 1"#,
        "from pathlib import Path; p = Path('d'); p[0] = 1",
        "import os; os[0] = 1",
        r#"d = {}; d["a"]["b"] = 1"#,
        "d[0] = 1",
        "if True:\n    d = {}\n    d[0] = 1",
        r#"l = [1]; l[0:1] += [2]"#,
    ] {
        let tree = f.ast("py", code)?;
        assert!(
            tree["stmts"]
                .as_array()
                .is_some_and(|stmts| stmts.iter().any(|s| s["op"] == "opaque")),
            "{code}"
        );
    }
    Ok(())
}

#[test]
fn python_try_decides_every_part_against_entry_bindings() -> Result<()> {
    let f = Fixture::new()?;
    let read = |file: &str| json!({"e":"open","mode":"r","path":{"e":"lit_str","v":file}});
    let expr_stmt = |file: &str| json!({"op":"expr","expr":{"e":"stdout","val":read(file)}});
    // Body, handler, else and finally are all decided, in that order,
    // through the one loop over-approximation.
    let tree = f.ast(
        "py",
        "try:\n    print(open(\"a\").read())\nexcept ValueError:\n    print(open(\"b\").read())\nelse:\n    print(open(\"c\").read())\nfinally:\n    print(open(\"d\").read())",
    )?;
    assert_eq!(
        tree["stmts"],
        json!([{"op":"loop","body":[expr_stmt("a"), expr_stmt("b"), expr_stmt("c"), expr_stmt("d")]}])
    );
    assert_eq!(
        f.ast(
            "sh",
            "python3 -c 'try:\n    print(open(\"a\").read())\nexcept ValueError:\n    print(open(\"b\").read())\nelse:\n    print(open(\"c\").read())\nfinally:\n    print(open(\"d\").read())'"
        )?["embedded_py"],
        tree
    );
    // A finally-only try decides the finally body.
    let tree = f.ast(
        "py",
        "try:\n    pass\nfinally:\n    print(open(\"a\").read())",
    )?;
    assert_eq!(
        tree["stmts"],
        json!([{"op":"loop","body":[{"op":"expr","expr":{"e":"lit_other"}}, expr_stmt("a")]}])
    );
    // A bare except and a tuple handler type also decide.
    let tree = f.ast(
        "py",
        "try:\n    print(open(\"a\").read())\nexcept (ValueError, TypeError):\n    print(open(\"b\").read())\nexcept:\n    print(open(\"c\").read())",
    )?;
    assert_eq!(
        tree["stmts"],
        json!([{"op":"loop","body":[expr_stmt("a"), expr_stmt("b"), expr_stmt("c")]}])
    );
    // A `break` inside a try inside a loop steers that loop, but a
    // `break` in a try outside any loop stays opaque.
    let tree = f.ast(
        "py",
        "while True:\n    try:\n        break\n    except ValueError:\n        pass",
    )?;
    assert_eq!(tree["stmts"][0]["op"], "loop");
    assert_eq!(
        f.ast("py", "try:\n    break\nexcept ValueError:\n    pass")?["stmts"][0]["op"],
        "opaque"
    );
    // Refusals: a binding handler name, an effectful handler type, an
    // assignment in any part, except*, and a bare try with no handler
    // or finally.
    for code in [
        "try:\n    pass\nexcept Exception as e:\n    pass",
        "try:\n    pass\nexcept open(\"a\"):\n    pass",
        "try:\n    p = 'x'\nexcept ValueError:\n    pass",
        "try:\n    pass\nexcept ValueError:\n    p = 'x'",
        "try:\n    pass\nexcept ValueError:\n    pass\nelse:\n    p = 'x'",
        "try:\n    pass\nexcept ValueError:\n    pass\nfinally:\n    p = 'x'",
        "try:\n    pass\nexcept* ValueError:\n    pass",
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
        assert_eq!(tree["stmts"].as_array().map(Vec::len), Some(1), "{code}");
    }
    Ok(())
}

#[test]
fn python_raise_decides_exception_and_cause_expressions() -> Result<()> {
    let f = Fixture::new()?;
    let read = |file: &str| json!({"e":"open","mode":"r","path":{"e":"lit_str","v":file}});
    let pure = |args: Value| json!({"e":"call_pure","args":args});
    // Python prints an exception that nothing catches.
    let raised = |args: Value| json!({"e":"stdout","val":pure(args)});
    // The exception and cause are evaluated in order, each through
    // the generic rule: a constructor's arguments are decided, and a
    // direct read in the exception reaches the checker.
    let tree = f.ast("py", r#"raise ValueError(open("data").read())"#)?;
    assert_eq!(
        tree["stmts"],
        json!([{"op":"expr","expr":raised(json!([pure(json!([read("data")]))]))}])
    );
    let tree = f.ast("py", r#"raise ValueError("bad") from open("data").read()"#)?;
    assert_eq!(
        tree["stmts"],
        json!([{"op":"expr","expr":raised(json!([
            pure(json!([json!({"e":"lit_str","v":"bad"})])),
            read("data")
        ]))}])
    );
    let tree = f.ast("py", r#"raise open("data").read()"#)?;
    assert_eq!(
        tree["stmts"],
        json!([{"op":"expr","expr":raised(json!([read("data")]))}])
    );
    // A modeled call as the exception keeps its full semantics.
    let tree = f.ast("py", r#"raise open("data")"#)?;
    assert_eq!(
        tree["stmts"],
        json!([{"op":"expr","expr":raised(json!([read("data")]))}])
    );
    let tree = f.ast("py", r#"raise ValueError()"#)?;
    assert_eq!(
        tree["stmts"],
        json!([{"op":"expr","expr":raised(json!([pure(json!([]))]))}])
    );
    // A bare raise re-raises and decides nothing.
    let tree = f.ast("py", "raise")?;
    assert_eq!(tree["stmts"], json!([{"op":"expr","expr":pure(json!([]))}]));
    // The embedded `python3 -c` path shares the same lowering.
    assert_eq!(
        f.ast("sh", "python3 -c 'raise ValueError(open(\"data\").read())'")?["embedded_py"],
        f.ast("py", r#"raise ValueError(open("data").read())"#)?
    );
    // Refusals: attribute constructors, keyword arguments, and a bare
    // raise with a cause (a syntax error).
    assert_eq!(
        f.ast("py", "ValueError = 1\nraise ValueError(1)")?["stmts"][0]["op"],
        "opaque"
    );
    for code in [
        "raise errors.ValueError(open(\"data\"))",
        "raise ValueError(msg=open(\"data\"))",
        "raise from open(\"data\")",
        // Not exception constructors: these can run any code.
        "raise exec(\"print(1)\")",
        "raise eval(\"print(1)\")",
        "raise __import__(\"os\")",
        "raise unknown(1)",
    ] {
        assert_eq!(f.ast("py", code)?["stmts"][0]["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn python_binary_operations_decide_both_operands() -> Result<()> {
    let f = Fixture::new()?;
    let file = |path: &str| json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": path}});
    let pure = |args: Vec<Value>| json!({"e": "call_pure", "args": args});
    // Every binary operation other than `+` and `/` decides both
    // operands through the one generic `call_pure` rule, so a read in
    // either operand reaches the checker.
    for (left, right, code) in [
        (
            file("a"),
            json!({"e": "lit_other"}),
            r#"print(open("a").read() * 2)"#,
        ),
        (
            json!({"e": "lit_other"}),
            file("a"),
            r#"print(2 * open("a").read())"#,
        ),
        (
            file("a"),
            json!({"e": "lit_other"}),
            r#"print(open("a").read() % 2)"#,
        ),
        (
            json!({"e": "lit_other"}),
            file("a"),
            r#"print(2 ** open("a").read())"#,
        ),
        (
            file("a"),
            json!({"e": "lit_other"}),
            r#"print(open("a").read() & 2)"#,
        ),
        (
            file("a"),
            json!({"e": "lit_other"}),
            r#"print(open("a").read() | 2)"#,
        ),
        (
            file("a"),
            json!({"e": "lit_other"}),
            r#"print(open("a").read() ^ 2)"#,
        ),
        (
            file("a"),
            json!({"e": "lit_other"}),
            r#"print(open("a").read() << 2)"#,
        ),
        (
            file("a"),
            json!({"e": "lit_other"}),
            r#"print(open("a").read() >> 2)"#,
        ),
        (
            file("a"),
            json!({"e": "lit_other"}),
            r#"print(open("a").read() - 2)"#,
        ),
        (
            file("a"),
            file("b"),
            r#"print(open("a").read() - open("b").read())"#,
        ),
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e": "stdout", "val": pure(vec![left, right])}),
            "{code}"
        );
    }
    // The set-difference report keeps its own lowering.
    let tree = f.ast("py", r#"print(set(open("a")) - set(open("b")))"#)?;
    assert_eq!(
        tree["stmts"][0]["expr"],
        json!({"e": "stdout", "val": pure(vec![
            pure(vec![file("a")]),
            pure(vec![file("b")]),
        ])})
    );
    // Floor division other than the `count` report stays opaque.
    for code in [r#"print(open("a").read() // 2)"#, r#"print(len("x") // 2)"#] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    // A read in a guard or iterable still refuses, as the `pure` gate
    // drops no effect behind a `call_pure`.
    for code in [
        "if open('a').read() * 2:\n    print(1)",
        "for x in open('a').read() * 2:\n    print(x)",
        "x = open('a').read() * eval('1')",
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn python_bool_ternary_and_unary_decide_every_operand() -> Result<()> {
    let f = Fixture::new()?;
    let file = |path: &str| json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": path}});
    let pure = |args: Vec<Value>| json!({"e": "call_pure", "args": args});
    // `and`/`or` and a conditional expression decide every operand,
    // whichever branch the runtime would take.
    for (args, code) in [
        (
            vec![file("a"), file("b")],
            r#"print(open("a") or open("b"))"#,
        ),
        (
            vec![file("a"), file("b")],
            r#"print(open("a") and open("b"))"#,
        ),
        (
            vec![file("a"), file("b"), json!({"e": "var", "name": "flag"})],
            r#"print(open("a") if flag else open("b"))"#,
        ),
        (
            vec![file("a"), file("b"), file("c")],
            r#"print(open("a") or open("b") or open("c"))"#,
        ),
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e": "stdout", "val": pure(args)}),
            "{code}"
        );
        // The shell-embedded form lowers identically.
        let shell = code.replace('\'', "\\'");
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{shell}'"))?["embedded_py"],
            "{code}"
        );
    }
    // Unary operators carry exactly their operand's effects.
    for code in [r#"print(not open("data"))"#, r#"print(-open("data"))"#] {
        let tree = f.ast("py", code)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e": "stdout", "val": pure(vec![file("data")])}),
            "{code}"
        );
    }
    // A nested choice keeps the read under every layer.
    let tree = f.ast("py", r#"print((open("a") or flag) and open("b"))"#)?;
    assert_eq!(
        tree["stmts"][0]["expr"],
        json!({"e": "stdout", "val": pure(vec![
            pure(vec![file("a"), json!({"e": "var", "name": "flag"})]),
            file("b"),
        ])}),
    );
    // A write nested in a choice is decided too, and a dynamic
    // operand stays opaque.
    let tree = f.ast("py", r#"print(open("out", "w") or "x")"#)?;
    assert_eq!(
        tree["stmts"][0]["expr"],
        json!({"e": "stdout", "val": pure(vec![
            json!({"e": "open", "mode": "w", "path": {"e": "lit_str", "v": "out"}}),
            json!({"e": "lit_str", "v": "x"}),
        ])}),
    );
    let tree = f.ast("py", r#"print(open("a") or eval("x"))"#)?;
    assert_eq!(tree["stmts"][0]["op"], "opaque");
    // A read in a guard or iterable still refuses, as the `pure` gate
    // drops no effect behind a `call_pure`.
    for code in [
        "if open('a') or flag:\n    print(1)",
        "for x in open('a') if flag else []:\n    print(x)",
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn python_abs_float_bool_conversions_decide_the_operand() -> Result<()> {
    let f = Fixture::new()?;
    let file = |path: &str| json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": path}});
    let pure = |args: Vec<Value>| json!({"e": "call_pure", "args": args});
    // `abs`, `float` and `bool` with one argument carry no effect of
    // their own: only the operand's read reaches the checker, exactly
    // as for `len`, `str` and `int`. The shell-embedded form lowers
    // identically.
    for (op, code) in [
        ("abs", r#"print(abs(open("data").read()))"#),
        ("float", r#"print(float(open("data").read()))"#),
        ("bool", r#"print(bool(open("data").read()))"#),
        ("abs", r#"print(abs(-1))"#),
    ] {
        let tree = f.ast("py", code)?;
        let expected = if op == "abs" && code.contains("-1") {
            // The unary operand lowers to its own `call_pure` first.
            pure(vec![pure(vec![json!({"e": "lit_other"})])])
        } else {
            pure(vec![file("data")])
        };
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e": "stdout", "val": expected}),
            "{code}"
        );
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            "{code}"
        );
    }
    // A second argument beyond a builtin's arity and a rebinding of
    // a conversion name stay opaque. A second argument inside the
    // arity is decided by the multi-argument rule.
    for code in [
        r#"print(bool(open("data"), True, 1))"#,
        r#"abs = 1"#,
        r#"float = 1"#,
        r#"bool = 1"#,
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    // A read in a guard through a conversion still refuses, as the
    // pure gate drops no effect behind a `call_pure`.
    for code in [
        "if abs(open('a').read()):\n    print(1)",
        "if bool(open('a').read()):\n    print(1)",
        "for x in float(open('a').read()):\n    print(x)",
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn python_single_argument_value_conversions_decide_the_operand() -> Result<()> {
    let f = Fixture::new()?;
    let file = |path: &str| json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": path}});
    let pure = |args: Vec<Value>| json!({"e": "call_pure", "args": args});
    // Every single-argument, value-only builtin carries no effect of
    // its own: only the operand's read reaches the checker, through
    // the one generic `call_pure` rule. `int` and `repr` were
    // already decided in the Lean frontend; the rest join the same
    // gate here. The shell-embedded form lowers identically.
    for op in [
        "int", "repr", "round", "chr", "ord", "hex", "oct", "bin", "type", "len", "str", "hash",
        "callable", "id",
    ] {
        let code = format!(r#"print({op}(open("data").read()))"#);
        let tree = f.ast("py", &code)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e": "stdout", "val": pure(vec![file("data")])}),
            "{code}"
        );
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            "{code}"
        );
    }
    // Container and numeric conversions decide the same way: a
    // read through the operand reaches the checker through the
    // one generic `call_pure` rule, in the embedded Python
    // lowering as in the direct one.
    for op in [
        "list",
        "tuple",
        "set",
        "frozenset",
        "bytes",
        "bytearray",
        "dict",
        "complex",
    ] {
        let code = format!(r#"print({op}(open("data").read().splitlines()))"#);
        let tree = f.ast("py", &code)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e": "stdout", "val": pure(vec![pure(vec![file("data")])])}),
            "{code}"
        );
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            "{code}"
        );
    }
    // A second argument beyond a builtin's arity, a keyword, and a
    // rebinding of a gated name stay opaque. A second argument
    // inside the arity is decided by the multi-argument rule below.
    for code in [
        r#"print(bytes(open("data"), 1, 2))"#,
        r#"print(dict(**rows))"#,
        r#"print(dict(open("data"), 1, 2))"#,
        r#"print(complex(1, 2, 3))"#,
        r#"print(tuple(rows, other))"#,
        r#"print(list(rows, extra))"#,
        r#"print(set(rows, key=other))"#,
        r#"print(set(rows, extra))"#,
        r#"print(type(open("data"), int))"#,
        r#"print(hash(open("data"), 2))"#,
        r#"print(hash(open("data"), value=1))"#,
        r#"print(callable(open("data"), 1))"#,
        r#"print(id(open("data"), 1))"#,
        r#"hash = 1"#,
        r#"callable = 1"#,
        r#"id = 1"#,
        r#"int = 1"#,
        r#"repr = 1"#,
        r#"round = 1"#,
        r#"list = rows"#,
        r#"tuple = rows"#,
        r#"set = rows"#,
        r#"frozenset = rows"#,
        r#"bytes = rows"#,
        r#"bytearray = rows"#,
        r#"dict = rows"#,
        r#"complex = rows"#,
        r#"chr = 1"#,
        r#"ord = 1"#,
        r#"hex = 1"#,
        r#"oct = 1"#,
        r#"bin = 1"#,
        r#"type = 1"#,
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    // A read in a guard through a conversion still refuses, as the
    // pure gate drops no effect behind a `call_pure`.
    for code in [
        "if round(open('a').read()):\n    print(1)",
        "if type(open('a').read()):\n    print(1)",
        "if hash(open('a').read()):\n    print(1)",
        "if callable(open('a').read()):\n    print(1)",
        "if id(open('a').read()):\n    print(1)",
        "for x in chr(open('a').read()):\n    print(x)",
        "for x in hex(open('a').read()):\n    print(x)",
        "for x in hash(open('a').read()):\n    print(x)",
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn python_multi_argument_value_only_builtins_decide_every_argument() -> Result<()> {
    let f = Fixture::new()?;
    let file = |path: &str| json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": path}});
    let pure = |args: Vec<Value>| json!({"e": "call_pure", "args": args});
    let lit = |v: &str| json!({"e": "lit_str", "v": v});
    // Multi-argument, value-only builtins carry no effect of their
    // own: every argument decides through the one generic
    // `call_pure` rule, exactly as the single-argument forms do, so
    // a read in any argument reaches the checker. The shell-embedded
    // form lowers identically.
    for (code, expected) in [
        (
            r#"print(pow(open("a").read(), 2))"#,
            pure(vec![file("a"), json!({"e": "lit_other"})]),
        ),
        (
            r#"print(pow(open("a").read(), 2, open("b").read()))"#,
            pure(vec![file("a"), json!({"e": "lit_other"}), file("b")]),
        ),
        (
            r#"print(divmod(open("a").read(), open("b").read()))"#,
            pure(vec![file("a"), file("b")]),
        ),
        (
            r#"print(round(open("a").read(), 2))"#,
            pure(vec![file("a"), json!({"e": "lit_other"})]),
        ),
        (
            r#"print(int(open("a").read(), 2))"#,
            pure(vec![file("a"), json!({"e": "lit_other"})]),
        ),
        (
            r#"print(float(open("a").read(), 2))"#,
            pure(vec![file("a"), json!({"e": "lit_other"})]),
        ),
        (
            r#"print(str(open("a").read(), "utf-8"))"#,
            pure(vec![file("a"), lit("utf-8")]),
        ),
        (
            r#"print(min(open("a").read(), open("b").read()))"#,
            pure(vec![file("a"), file("b")]),
        ),
        (
            r#"print(max(open("a").read(), open("b").read(), open("c").read()))"#,
            pure(vec![file("a"), file("b"), file("c")]),
        ),
        (
            r#"print(zip(open("a").read(), open("b").read()))"#,
            pure(vec![file("a"), file("b")]),
        ),
        (
            r#"print(enumerate(open("a").read()))"#,
            pure(vec![file("a")]),
        ),
        (
            r#"print(enumerate(open("a").read(), open("b").read()))"#,
            pure(vec![file("a"), file("b")]),
        ),
        (
            r#"print(reversed(open("a").read()))"#,
            pure(vec![file("a")]),
        ),
        (r#"print(tuple(open("a").read()))"#, pure(vec![file("a")])),
        (r#"print(tuple())"#, pure(vec![])),
        (r#"print(ascii(open("a").read()))"#, pure(vec![file("a")])),
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e": "stdout", "val": expected}),
            "{code}"
        );
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            "{code}"
        );
    }
    // A pure multi-argument call in a guard stays decidable, but a
    // read through one in a guard or iterable, a count outside the
    // arity, a keyword, and a rebinding of a gated name stay opaque.
    let tree = f.ast("py", "if pow(2, 3):\n    print(1)")?;
    assert_eq!(tree["stmts"][0]["op"], "if");
    for code in [
        "if pow(open('a').read(), 2):\n    print(1)",
        "if divmod(open('a').read(), 2):\n    print(1)",
        "if zip(open('a').read(), open('b').read()):\n    print(1)",
        "for x in enumerate(open('a').read()):\n    print(x)",
        "for x in reversed(open('a').read()):\n    print(x)",
        r#"print(pow(open("a").read()))"#,
        r#"print(pow(open("a").read(), 2, 3, 4))"#,
        r#"print(divmod(open("a").read()))"#,
        r#"print(divmod(open("a").read(), 2, 7))"#,
        r#"print(round(open("a").read(), 2, 3))"#,
        r#"print(enumerate())"#,
        r#"print(enumerate(open("a").read(), 1, 2))"#,
        r#"print(reversed(open("a").read(), 1))"#,
        r#"print(tuple(open("a").read(), 1))"#,
        r#"print(min(open("a").read(), key=other))"#,
        r#"print(ascii())"#,
        r#"print(ascii(open("a").read(), 1))"#,
        r#"print(ascii(open("a").read(), encoding="utf-8"))"#,
        r#"ascii = 1"#,
        r#"pow = 1"#,
        r#"divmod = 1"#,
        r#"zip = 1"#,
        r#"enumerate = 1"#,
        r#"reversed = 1"#,
        r#"tuple = 1"#,
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn python_single_argument_conversions_decide_through_call_pure() -> Result<()> {
    let f = Fixture::new()?;
    let file = |path: &str| json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": path}});
    let pure = |args: Vec<Value>| json!({"e": "call_pure", "args": args});
    // `chr`, `ord`, `hex`, `oct` and `bin` take exactly one
    // argument, and `round` one or two: each carries no effect of
    // its own, so every argument decides through the one generic
    // `call_pure` rule and a read in any argument reaches the
    // checker. The shell-embedded form lowers identically.
    for (code, expected) in [
        (r#"print(chr(open("a").read()))"#, pure(vec![file("a")])),
        (r#"print(ord(open("a").read()))"#, pure(vec![file("a")])),
        (r#"print(hex(open("a").read()))"#, pure(vec![file("a")])),
        (r#"print(oct(open("a").read()))"#, pure(vec![file("a")])),
        (r#"print(bin(open("a").read()))"#, pure(vec![file("a")])),
        (r#"print(round(open("a").read()))"#, pure(vec![file("a")])),
        (
            r#"print(round(open("a").read(), 2))"#,
            pure(vec![file("a"), json!({"e": "lit_other"})]),
        ),
        (
            r#"print(round(x, open("b").read()))"#,
            pure(vec![json!({"e": "var", "name": "x"}), file("b")]),
        ),
        (
            r#"print(pow(open("a").read(), 2))"#,
            pure(vec![file("a"), json!({"e": "lit_other"})]),
        ),
        (
            r#"print(divmod(open("a").read(), open("b").read()))"#,
            pure(vec![file("a"), file("b")]),
        ),
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e": "stdout", "val": expected}),
            "{code}"
        );
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            "{code}"
        );
    }
    // A count outside the arity, a keyword form and a rebinding of
    // a conversion name stay opaque.
    for code in [
        r#"print(chr())"#,
        r#"print(chr(1, 2))"#,
        r#"print(ord())"#,
        r#"print(ord(open("a").read(), 2))"#,
        r#"print(hex(open("a").read(), 2))"#,
        r#"print(oct())"#,
        r#"print(bin(1, 2))"#,
        r#"print(round())"#,
        r#"print(round(open("a").read(), 2, 3))"#,
        r#"print(ord(x=1))"#,
        r#"print(hex(value=open("a").read()))"#,
        "chr = 1",
        "ord = 1",
        "hex = 1",
        "oct = 1",
        "bin = 1",
        "round = 1",
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn python_value_only_type_and_iterable_builtins_decide_every_argument() -> Result<()> {
    let f = Fixture::new()?;
    let file = |path: &str| json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": path}});
    let pure = |args: Vec<Value>| json!({"e": "call_pure", "args": args});
    // `isinstance`, `sum` with a start, `next` with a default and the
    // single-argument `any`/`all`/`iter` over plain inputs carry no
    // effect of their own: every argument decides through the one
    // generic `call_pure` rule, exactly as the multi-argument forms
    // do, so a read in any argument reaches the checker. The
    // shell-embedded form lowers identically.
    for (code, expected) in [
        (
            r#"print(isinstance(open("data").read(), str))"#,
            pure(vec![file("data"), json!({"e": "lit_other"})]),
        ),
        (
            r#"print(isinstance(open("data").read(), (int, str)))"#,
            pure(vec![file("data"), json!({"e": "lit_other"})]),
        ),
        (
            r#"print(isinstance(open("data").read(), int | str))"#,
            pure(vec![file("data"), json!({"e": "lit_other"})]),
        ),
        (
            r#"print(issubclass(open("data").read(), str))"#,
            pure(vec![file("data"), json!({"e": "lit_other"})]),
        ),
        (
            r#"print(issubclass(open("data").read(), (int, str)))"#,
            pure(vec![file("data"), json!({"e": "lit_other"})]),
        ),
        (
            r#"print(hasattr(open("data").read(), "read"))"#,
            pure(vec![file("data"), json!({"e": "lit_str", "v": "read"})]),
        ),
        (
            r#"print(hasattr(open("data").read(), open("b").read()))"#,
            pure(vec![file("data"), file("b")]),
        ),
        (
            r#"print(getattr(open("data").read(), "read"))"#,
            pure(vec![file("data"), json!({"e": "lit_str", "v": "read"})]),
        ),
        (
            r#"print(getattr(open("data").read(), "read", open("b").read()))"#,
            pure(vec![
                file("data"),
                json!({"e": "lit_str", "v": "read"}),
                file("b"),
            ]),
        ),
        (
            r#"print(sum(open("data").read(), open("b").read()))"#,
            pure(vec![file("data"), file("b")]),
        ),
        (
            r#"print(next(open("data").read(), open("b").read()))"#,
            pure(vec![file("data"), file("b")]),
        ),
        (
            r#"print(next(open("data").read()))"#,
            pure(vec![file("data")]),
        ),
        (
            r#"print(any(open("data").read().splitlines()))"#,
            pure(vec![pure(vec![file("data")])]),
        ),
        (
            r#"print(all(open("data").read().splitlines()))"#,
            pure(vec![pure(vec![file("data")])]),
        ),
        (
            r#"print(iter(open("data").read().splitlines()))"#,
            pure(vec![pure(vec![file("data")])]),
        ),
        (
            r#"print(sum(map(int, rows), other))"#,
            pure(vec![
                pure(vec![json!({"e": "var", "name": "rows"})]),
                json!({"e": "var", "name": "other"}),
            ]),
        ),
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e": "stdout", "val": expected}),
            "{code}"
        );
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            "{code}"
        );
    }
    // A pure `isinstance`/`next` in a guard stays decidable, but a
    // read through one in a guard or iterable, a non-type class
    // argument, a count outside the arity, a keyword, and a
    // rebinding of a gated name stay opaque.
    for code in [
        "if isinstance(1, str):\n    print(1)",
        "if next(x, 0):\n    print(1)",
        "if getattr(x, 'read'):\n    print(1)",
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "if", "{code}");
    }
    for code in [
        "if isinstance(open('a').read(), str):\n    print(1)",
        "if sum(open('a').read(), 0):\n    print(1)",
        "for x in iter(open('a').read()):\n    print(x)",
        "for x in next(open('a').read()):\n    print(x)",
        r#"print(isinstance(open("a").read(), open("b").read()))"#,
        r#"print(isinstance(open("a").read(), str, open("b").read()))"#,
        r#"print(isinstance(open("a").read(), str, len()))"#,
        r#"print(issubclass(open("a").read(), open("b").read()))"#,
        r#"print(issubclass(open("a").read(), str, open("b").read()))"#,
        r#"print(issubclass(open("a").read()))"#,
        r#"print(hasattr(open("a").read()))"#,
        r#"print(hasattr(open("a").read(), "x", "y"))"#,
        r#"print(hasattr(open("a").read(), name="x"))"#,
        r#"hasattr = 1"#,
        r#"print(getattr(open("a").read()))"#,
        // `f.__globals__` has the value of each global variable.
        "print(getattr(f, '__globals__'))",
        "print(getattr(f, name))",
        "print(getattr(f, '__glo' + 'bals__'))",
        "print(getattr(f, f'__globals__'))",
        r#"print(getattr(open("a").read(), open("b").read()))"#,
        r#"print(getattr(open("a").read(), "x", "y", "z"))"#,
        r#"print(getattr(open("a").read(), name="x"))"#,
        r#"print(getattr(open("a").read(), "x", default="y"))"#,
        r#"getattr = 1"#,
        r#"print(setattr(open("a").read(), "x", "y"))"#,
        r#"issubclass = 1"#,
        r#"print(isinstance(open("a").read(), str, open("b").read().splitlines()))"#,
        r#"print(isinstance(open("a").read()))"#,
        r#"print(sum(open("a").read(), 0, 1))"#,
        r#"print(next(open("a").read(), 0, 1))"#,
        r#"print(any(open("a").read(), open("b").read()))"#,
        r#"print(all())"#,
        r#"print(iter())"#,
        r#"print(any(open("a").read(), start=0))"#,
        r#"print(isinstance = 1)"#,
        r#"isinstance = 1"#,
        r#"sum = 1"#,
        r#"any = 1"#,
        r#"all = 1"#,
        r#"iter = 1"#,
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn python_zero_argument_int_float_str_zip_list_set_frozenset_decide_through_call_pure() -> Result<()>
{
    let f = Fixture::new()?;
    let pure = |args: Vec<Value>| json!({"e": "call_pure", "args": args});
    // The zero-argument forms of `int`, `float`, `str`, `zip`,
    // `list`, `set` and `frozenset` are valid calls carrying no
    // effect of their own: they decide through the one generic
    // `call_pure` rule as an empty argument list, exactly as their
    // one-argument forms do. The shell-embedded form lowers
    // identically.
    for code in [
        r#"print(int())"#,
        r#"print(float())"#,
        r#"print(str())"#,
        r#"print(zip())"#,
        r#"print(list())"#,
        r#"print(set())"#,
        r#"print(frozenset())"#,
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e": "stdout", "val": pure(vec![])}),
            "{code}"
        );
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            "{code}"
        );
    }
    // `sorted` wraps the empty `set()` through the same rule.
    let code = r#"print(sorted(set()))"#;
    let tree = f.ast("py", code)?;
    assert_eq!(
        tree["stmts"][0]["expr"],
        json!({"e": "stdout", "val": pure(vec![pure(vec![])])}),
        "{code}"
    );
    assert_eq!(
        tree,
        f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
        "{code}"
    );
    // Pure zero-argument forms in a guard stay decidable, but a
    // count outside the arity, a keyword, and a rebinding of a
    // gated name stay opaque. `sum`, `next` and `round` raise
    // with no argument and stay refused.
    for code in [
        "if int():\n    print(1)",
        "if zip():\n    print(1)",
        "if set():\n    print(1)",
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "if", "{code}");
    }
    for code in [
        r#"print(int(1, 2, 3))"#,
        r#"print(float(1, 2, 3))"#,
        r#"print(str(1, 2, 3))"#,
        r#"print(zip(1, x=2))"#,
        r#"print(list(1, 2))"#,
        r#"print(set(1, 2))"#,
        r#"print(frozenset(1, 2))"#,
        r#"print(sum())"#,
        r#"print(next())"#,
        r#"print(round())"#,
        r#"int = 1"#,
        r#"float = 1"#,
        r#"str = 1"#,
        r#"zip = 1"#,
        r#"list = 1"#,
        r#"set = 1"#,
        r#"frozenset = 1"#,
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn python_bool_complex_bytes_bytearray_dict_zero_and_two_arg_decide_every_argument() -> Result<()> {
    let f = Fixture::new()?;
    let file = |path: &str| json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": path}});
    let pure = |args: Vec<Value>| json!({"e": "call_pure", "args": args});
    // `bool()` and the zero- and two-argument forms of `complex`,
    // `bytes`, `bytearray` and `dict` carry no effect of their own:
    // every argument decides through the one generic `call_pure`
    // rule, exactly as the single-argument forms do, so a read in
    // any argument reaches the checker. The shell-embedded form
    // lowers identically.
    for (code, expected) in [
        (r#"print(bool())"#, pure(vec![])),
        (
            r#"print(complex(open("a").read(), open("b").read()))"#,
            pure(vec![file("a"), file("b")]),
        ),
        (
            r#"print(bytes(open("a").read(), open("b").read()))"#,
            pure(vec![file("a"), file("b")]),
        ),
        (
            r#"print(bytearray(open("a").read(), open("b").read()))"#,
            pure(vec![file("a"), file("b")]),
        ),
        (
            r#"print(dict(open("a").read(), open("b").read()))"#,
            pure(vec![file("a"), file("b")]),
        ),
        (r#"print(complex())"#, pure(vec![])),
        (r#"print(bytes())"#, pure(vec![])),
        (r#"print(bytearray())"#, pure(vec![])),
        (r#"print(dict())"#, pure(vec![])),
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e": "stdout", "val": expected}),
            "{code}"
        );
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            "{code}"
        );
    }
    // Pure zero-argument forms in a guard stay decidable, but a
    // read through one in a guard or iterable, a count outside the
    // arity, a keyword, and a rebinding of a gated name stay opaque.
    for code in ["if bool():\n    print(1)", "if dict():\n    print(1)"] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "if", "{code}");
    }
    for code in [
        "if bool(open('a').read()):\n    print(1)",
        "if dict(open('a').read()):\n    print(1)",
        "for x in bytes(open('a').read()):\n    print(x)",
        "for x in complex(open('a').read()):\n    print(x)",
        r#"print(bool(open("a").read(), True, 1))"#,
        r#"print(complex(1, 2, 3))"#,
        r#"print(bytearray(open("a").read(), 1, 2))"#,
        r#"print(dict(open("a").read(), fromkeys=[]))"#,
        r#"print(dict(**rows))"#,
        r#"bool = 1"#,
        r#"complex = 1"#,
        r#"bytes = 1"#,
        r#"bytearray = 1"#,
        r#"dict = 1"#,
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn python_slice_memoryview_dir_vars_decide_every_argument() -> Result<()> {
    let f = Fixture::new()?;
    let file = |path: &str| json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": path}});
    let pure = |args: Vec<Value>| json!({"e": "call_pure", "args": args});
    // `slice`, `memoryview`, `dir` and `vars` carry no effect of
    // their own: every argument decides through the one generic
    // `call_pure` rule, exactly as the multi-argument forms do, so
    // a read in any argument reaches the checker. The shell-embedded
    // form lowers identically.
    for (code, expected) in [
        (
            r#"print(slice(open("a").read(), 2))"#,
            pure(vec![file("a"), json!({"e": "lit_other"})]),
        ),
        (
            r#"print(slice(1, open("a").read(), open("b").read()))"#,
            pure(vec![json!({"e": "lit_other"}), file("a"), file("b")]),
        ),
        (r#"print(slice(open("a").read()))"#, pure(vec![file("a")])),
        (
            r#"print(memoryview(open("a").read()))"#,
            pure(vec![file("a")]),
        ),
        (r#"print(dir())"#, pure(vec![])),
        (r#"print(dir(open("a").read()))"#, pure(vec![file("a")])),
        (r#"print(vars(open("a").read()))"#, pure(vec![file("a")])),
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e": "stdout", "val": expected}),
            "{code}"
        );
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            "{code}"
        );
    }
    // A pure `slice`/`dir` in a guard stays decidable, but a read
    // through one in a guard or iterable, a count outside the
    // arity, a keyword, and a rebinding of a gated name stay opaque.
    for code in ["if slice(1, 2):\n    print(1)", "if dir():\n    print(1)"] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "if", "{code}");
    }
    for code in [
        "if slice(open('a').read(), 2):\n    print(1)",
        "if dir(open('a').read()):\n    print(1)",
        "for x in dir(open('a').read()):\n    print(x)",
        "for x in vars(open('a').read()):\n    print(x)",
        r#"print(slice())"#,
        r#"print(slice(open("a").read(), 2, 3, 4))"#,
        r#"print(slice(open("a").read(), stop=2))"#,
        r#"print(memoryview())"#,
        r#"print(memoryview(open("a").read(), 1))"#,
        r#"print(memoryview(open("a").read(), format='x'))"#,
        r#"print(dir(open("a").read(), 1))"#,
        r#"print(dir(obj=open("a").read()))"#,
        // This prints the value of each variable, but names none.
        r#"print(vars())"#,
        r#"print(vars()["x"])"#,
        "v = vars()",
        r#"print(vars(open("a").read(), 1))"#,
        r#"print(vars(obj=open("a").read()))"#,
        r#"slice = 1"#,
        r#"memoryview = 1"#,
        r#"dir = 1"#,
        r#"vars = 1"#,
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn python_input_prints_its_prompt() -> Result<()> {
    let f = Fixture::new()?;
    let file = |path: &str| json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": path}});
    let pure = |args: Vec<Value>| json!({"e": "call_pure", "args": args});
    // `input` reads one line from stdin, which names no file, so it
    // reports no event of its own. It prints its prompt, which a
    // literal needs no node for. The shell-embedded form lowers
    // identically.
    for (code, expected) in [
        (r#"print(input())"#, pure(vec![])),
        (
            r#"print(input("name:"))"#,
            pure(vec![json!({"e": "lit_str", "v": "name:"})]),
        ),
        (
            r#"print(input(open("a").read()))"#,
            pure(vec![json!({"e": "stdout", "val": file("a")})]),
        ),
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e": "stdout", "val": expected}),
            "{code}"
        );
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            "{code}"
        );
    }
    // A pure prompt in a guard stays decidable, but a read through
    // one in a guard or iterable, a count outside the arity, a
    // keyword, and a rebinding of the name stay opaque.
    for code in [
        "if input():\n    print(1)",
        "if input('name:'):\n    print(1)",
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "if", "{code}");
    }
    for code in [
        "if input(open('a').read()):\n    print(1)",
        "x = open('a').read()\nif input(x):\n    print(1)",
        "for x in input(open('a').read()):\n    print(x)",
        r#"print(input('a', 'b'))"#,
        r#"print(input(prompt='a'))"#,
        r#"input = 1"#,
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn python_string_assembly_decides_receiver_and_arguments() -> Result<()> {
    let f = Fixture::new()?;
    let file = |path: &str| json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": path}});
    let pure = |args: Vec<Value>| json!({"e": "call_pure", "args": args});
    let lit = |v: &str| json!({"e": "lit_str", "v": v});
    // `sep.join`, `str.format`, `str.format_map` and the builtin
    // `format(value, spec)` only assemble values: the receiver and
    // every argument reach the checker through the generic
    // `call_pure` rule, as for an f-string. The shell-embedded
    // form lowers identically.
    for (code, expected) in [
        (
            r#"print(",".join(open("data").read().splitlines()))"#,
            pure(vec![lit(","), pure(vec![file("data")])]),
        ),
        (
            r#"print(open("data").read().format("x"))"#,
            pure(vec![file("data"), lit("x")]),
        ),
        (
            r#"print("name={0}".format(open("data").read()))"#,
            pure(vec![lit("name={0}"), file("data")]),
        ),
        (
            r#"print("{k}".format_map(open("data").read()))"#,
            pure(vec![lit("{k}"), file("data")]),
        ),
        (
            r#"print(format(open("data").read(), ">8"))"#,
            pure(vec![file("data"), lit(">8")]),
        ),
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e": "stdout", "val": expected}),
            "{code}"
        );
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            "{code}"
        );
    }
    // A pure template in a guard stays decidable, but a read through
    // an assembly in a guard, a keyword, a wrong arity, a rebinding
    // and the `os.path.join` path join (which keeps its own lowering)
    // stay out of the assembly rule.
    let tree = f.ast("py", "x = \",\"\nif x.join(['a']):\n    pass")?;
    assert_eq!(tree["stmts"][1]["op"], "if");
    for code in [
        "if open('a').read().format('x'):\n    pass",
        r#"print(",".join(open("data").read().splitlines(), other))"#,
        r#"print(",".join())"#,
        r#"print("{k}".format_map())"#,
        r#"print(format(open("data").read()))"#,
        r#"print(format(open("data").read(), ">8", "extra"))"#,
        r#"print("x".format(open("data").read(), y=1))"#,
        r#"print("x".format())"#,
        r#"format = 1"#,
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn python_subscripts_decide_container_and_key_through_call_pure() -> Result<()> {
    let f = Fixture::new()?;
    let file = json!({"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}});
    let pure = |args: Vec<Value>| json!({"e":"call_pure","args":args});
    let rows = json!({"e":"var","name":"rows"});
    let lit = |v: &str| json!({"e":"lit_str","v":v});
    for (code, expected) in [
        (
            r#"print(rows[open("data").read()])"#,
            pure(vec![rows.clone(), file.clone()]),
        ),
        (
            r#"print(open("data").read()[open("data").read()])"#,
            pure(vec![file.clone(), file.clone()]),
        ),
        (
            r#"print(rows["targets"])"#,
            pure(vec![rows.clone(), lit("targets")]),
        ),
        (
            r#"print(rows[0])"#,
            pure(vec![rows.clone(), json!({"e":"lit_other"})]),
        ),
        (
            r#"print(rows[-1])"#,
            pure(vec![rows.clone(), pure(vec![json!({"e":"lit_other"})])]),
        ),
        (
            r#"print(rows[open("data").read() + "x"])"#,
            pure(vec![
                rows.clone(),
                json!({"e":"binop","left":file.clone(),"right":lit("x")}),
            ]),
        ),
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e":"stdout","val":expected}),
            "{code}"
        );
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            "{code}"
        );
    }
    // A subscript in a guard decides its container only when pure:
    // the `pure` gate rejects a read in the container or the key.
    let tree = f.ast("py", "if rows['targets']:\n    pass")?;
    assert_eq!(tree["stmts"][0]["op"], "if");
    for code in [
        "if open('a').read()['x']:\n    pass",
        "if rows[open('a').read()]:\n    pass",
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    // `os.environ[key]` reads one environment entry, exactly as
    // `os.getenv(key)` does: a constant name decides as `env_read`
    // and a key it cannot determine stays opaque.
    for (code, expected) in [
        (
            r#"import os; print(os.environ["TOKEN"])"#,
            json!({"e":"env_read","key":{"e":"lit_str","v":"TOKEN"}}),
        ),
        (
            r#"import os; print(os.environ["TO" + "KEN"])"#,
            json!({"e":"env_read","key":{"e":"lit_str","v":"TOKEN"}}),
        ),
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(
            tree["stmts"][1]["expr"],
            json!({"e":"stdout","val":expected}),
            "{code}"
        );
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            "{code}"
        );
    }
    for code in [
        "import os; print(os.environ[k])",
        "import os; print(os.environ[open('a').read()])",
        "import os; print(os.environ[1])",
    ] {
        // A refusal collapses the whole program to one opaque
        // statement, as for any other unsupported expression.
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
    }
    Ok(())
}

#[test]
fn python_search_split_and_codec_methods_decide_through_call_pure() -> Result<()> {
    let f = Fixture::new()?;
    let read = json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": "data"}});
    let lit = |v: &str| json!({"e": "lit_str", "v": v});
    // Search, reverse-split, codec and translation methods change
    // only the value: the receiver and every argument decide
    // through the one generic `call_pure` rule, exactly as the
    // other value-argument string methods do, so a read in any
    // input reaches the checker. The shell-embedded form lowers
    // identically.
    let cases: &[(&str, Value)] = &[
        (
            r#"print(open("data").read().find("x"))"#,
            json!({"e": "call_pure", "args": [read.clone(), lit("x")]}),
        ),
        (
            r#"print(open("data").read().find("x", 0, 1))"#,
            json!({"e": "call_pure", "args": [read.clone(), lit("x"), json!({"e": "lit_other"}), json!({"e": "lit_other"})]}),
        ),
        (
            r#"print(open("data").read().index(open("b").read()))"#,
            json!({"e": "call_pure", "args": [read.clone(), json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": "b"}})]}),
        ),
        (
            r#"print(open("data").read().rfind("x"))"#,
            json!({"e": "call_pure", "args": [read.clone(), lit("x")]}),
        ),
        (
            r#"print(open("data").read().rindex("x", 1))"#,
            json!({"e": "call_pure", "args": [read.clone(), lit("x"), json!({"e": "lit_other"})]}),
        ),
        (
            r#"print(open("data").read().rsplit())"#,
            json!({"e": "call_pure", "args": [read.clone()]}),
        ),
        (
            r#"print(open("data").read().rsplit(",", 1))"#,
            json!({"e": "call_pure", "args": [read.clone(), lit(","), json!({"e": "lit_other"})]}),
        ),
        (
            r#"print(open("data").read().encode())"#,
            json!({"e": "call_pure", "args": [read.clone()]}),
        ),
        (
            r#"print(open("data").read().encode("utf-8", "strict"))"#,
            json!({"e": "call_pure", "args": [read.clone(), lit("utf-8"), lit("strict")]}),
        ),
        (
            r#"print(open("data").read().decode())"#,
            json!({"e": "call_pure", "args": [read.clone()]}),
        ),
        (
            r#"print(open("data").read().translate({}))"#,
            json!({"e": "call_pure", "args": [read.clone(), json!({"e": "call_pure", "args": []})]}),
        ),
    ];
    for (code, expected) in cases {
        let tree = f.ast("py", code)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e": "stdout", "val": expected}),
            "{code}"
        );
        assert_eq!(
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            tree,
            "{code}"
        );
    }
    // A pure search in a guard stays decidable, but a read through
    // one in a guard or iterable, a count outside the arity, a
    // keyword, or a call on an attribute receiver stays opaque.
    let tree = f.ast("py", "if 'abc'.find('b') >= 0:\n    print(1)")?;
    assert_eq!(tree["stmts"][0]["op"], "if");
    for code in [
        "if open('data').read().find('x') >= 0:\n    print(1)",
        "for x in open('data').read().rsplit():\n    print(x)",
        r#"print(open("data").read().find())"#,
        r#"print(open("data").read().find("x", 0, 1, 2))"#,
        r#"print(open("data").read().rsplit(",", 1, 2))"#,
        r#"print(open("data").read().encode("utf-8", "strict", 1))"#,
        r#"print(open("data").read().translate())"#,
        r#"print(open("data").read().translate({}, {}))"#,
        r#"print(open("data").read().find("x", start=0))"#,
        r#"print(os.path.find("x"))"#,
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
        assert_eq!(tree["stmts"].get(1), None, "{code}");
    }
    Ok(())
}

#[test]
fn python_os_path_value_functions_decide_through_call_pure() -> Result<()> {
    let f = Fixture::new()?;
    let read = json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": "data"}});
    let read_b = json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": "b"}});
    let lit = |v: &str| json!({"e": "lit_str", "v": v});
    // A pure `os.path` value function touches no file: every argument
    // decides through the one generic `call_pure` rule, so a read in
    // any argument reaches the checker, unlike the metadata gates
    // that read the path they name. The shell-embedded form lowers
    // identically.
    let cases: &[(&str, Value)] = &[
        (
            r#"import os; print(os.path.basename(open("data").read()))"#,
            json!({"e": "call_pure", "args": [read.clone()]}),
        ),
        (
            r#"import os; print(os.path.dirname(open("data").read()))"#,
            json!({"e": "call_pure", "args": [read.clone()]}),
        ),
        (
            r#"import os; print(os.path.normpath(open("data").read()))"#,
            json!({"e": "call_pure", "args": [read.clone()]}),
        ),
        (
            r#"import os; print(os.path.splitext(open("data").read()))"#,
            json!({"e": "call_pure", "args": [read.clone()]}),
        ),
        (
            r#"import os; print(os.path.basename("a/b.txt"))"#,
            json!({"e": "call_pure", "args": [lit("a/b.txt")]}),
        ),
        (
            r#"import os; print(os.path.relpath(open("a").read(), open("b").read()))"#,
            json!({"e": "call_pure", "args": [json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": "a"}}), read_b.clone()]}),
        ),
        (
            r#"import os; print(os.path.relpath(open("data").read()))"#,
            json!({"e": "call_pure", "args": [read.clone()]}),
        ),
        (
            r#"import os; print(os.path.commonpath(open("a").read().splitlines()))"#,
            json!({"e": "call_pure", "args": [json!({"e": "call_pure", "args": [json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": "a"}})]})]}),
        ),
    ];
    for (code, expected) in cases {
        let tree = f.ast("py", code)?;
        assert_eq!(
            tree["stmts"][1]["expr"],
            json!({"e": "stdout", "val": expected}),
            "{code}"
        );
        assert_eq!(
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            tree,
            "{code}"
        );
    }
    // A pure call in a guard stays decidable, but a read through one
    // in a guard, a wrong arity, a keyword, a non-`os` or non-`path`
    // receiver, or a rebound `os` stays opaque.
    let tree = f.ast("py", "import os\nif os.path.basename('a/b'):\n    print(1)")?;
    assert_eq!(tree["stmts"][1]["op"], "if");
    for code in [
        "import os\nif os.path.basename(open('data').read()):\n    print(1)",
        "import os\nfor line in os.path.commonpath(open('data').read().splitlines()):\n    print(line)",
        "import os\nprint(os.path.basename())",
        "import os\nprint(os.path.basename('a', 'b'))",
        "import os\nprint(os.path.relpath())",
        "import os\nprint(os.path.commonpath())",
        "import os\nprint(os.path.basename(path='a'))",
        "import os\nprint(os.path.dirname('a', start='b'))",
        "import os\nprint(os.path.commonpath('a', start='b'))",
        "import os\nprint(other.path.basename('a'))",
        "import os\nprint(os.other.basename('a'))",
        "import os\nprint(os.path.split('a'))",
        "import os\nprint(os.path.getsize('a', 'b'))",
        "os = 1\nprint(os.path.basename('a'))",
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
        assert!(tree["stmts"].get(1).is_none(), "{code}");
    }
    Ok(())
}

#[test]
fn python_split_and_class_constructors_decide_through_call_pure() -> Result<()> {
    let f = Fixture::new()?;
    let read = json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": "data"}});
    let read_b = json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": "b"}});
    let lit = |v: &str| json!({"e": "lit_str", "v": v});
    let other = json!({"e": "lit_other"});
    // A split or splitlines changes only the value: the receiver
    // and every argument decide through the one generic `call_pure`
    // rule, so a variable separator, a split count or a keepends
    // flag is a value like any other, and a read in any input
    // reaches the checker. The shell-embedded form lowers
    // identically.
    let cases: &[(&str, Value)] = &[
        (
            r#"print(open("data").read().split())"#,
            json!({"e": "call_pure", "args": [read.clone()]}),
        ),
        (
            r#"print(open("data").read().split(","))"#,
            json!({"e": "call_pure", "args": [read.clone(), lit(",")]}),
        ),
        (
            r#"print(open("data").read().split(sep))"#,
            json!({"e": "call_pure", "args": [read.clone(), {"e": "var", "name": "sep"}]}),
        ),
        (
            r#"print(open("data").read().split(",", 1))"#,
            json!({"e": "call_pure", "args": [read.clone(), lit(","), other.clone()]}),
        ),
        (
            r#"print(open("data").read().split("", 2))"#,
            json!({"e": "call_pure", "args": [read.clone(), lit(""), other.clone()]}),
        ),
        (
            r#"print(open("data").read().splitlines())"#,
            json!({"e": "call_pure", "args": [read.clone()]}),
        ),
        (
            r#"print(open("data").read().splitlines(True))"#,
            json!({"e": "call_pure", "args": [read.clone(), other.clone()]}),
        ),
        (
            r#"print(open("data").read().splitlines(open("b").read()))"#,
            json!({"e": "call_pure", "args": [read.clone(), read_b.clone()]}),
        ),
        // The value-only class constructors lower the same way:
        // every argument decides through the generic rule, so a
        // read in the hex text, the table source or the key
        // iterable reaches the checker.
        (
            r#"print(bytes.fromhex(open("data").read()))"#,
            json!({"e": "call_pure", "args": [read.clone()]}),
        ),
        (
            r#"print(bytes.fromhex("ff"))"#,
            json!({"e": "call_pure", "args": [lit("ff")]}),
        ),
        (
            r#"print(str.maketrans("a", "b"))"#,
            json!({"e": "call_pure", "args": [lit("a"), lit("b")]}),
        ),
        (
            r#"print(str.maketrans(open("data").read(), "b", "c"))"#,
            json!({"e": "call_pure", "args": [read.clone(), lit("b"), lit("c")]}),
        ),
        (
            r#"print(dict.fromkeys(open("data").read().splitlines()))"#,
            json!({"e": "call_pure", "args": [json!({"e": "call_pure", "args": [read.clone()]})]}),
        ),
        (
            r#"print(dict.fromkeys(keys, open("b").read()))"#,
            json!({"e": "call_pure", "args": [{"e": "var", "name": "keys"}, read_b.clone()]}),
        ),
    ];
    for (code, expected) in cases {
        let tree = f.ast("py", code)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e": "stdout", "val": expected}),
            "{code}"
        );
        assert_eq!(
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            tree,
            "{code}"
        );
    }
    // A pure split in a guard stays decidable, but a read through
    // one in a guard, a wrong arity, a keyword, an attribute
    // receiver, the wrong class, or a rebound class stays opaque.
    let tree = f.ast("py", "if 'a b'.split():\n    print(1)")?;
    assert_eq!(tree["stmts"][0]["op"], "if");
    for code in [
        "if open('data').read().split():\n    print(1)",
        "for line in open('data').read().splitlines(True):\n    print(line)",
        r#"print(open("data").read().split(",", 1, 2))"#,
        r#"print(open("data").read().splitlines(True, False))"#,
        r#"print(open("data").read().split(sep=","))"#,
        r#"print(open("data").read().splitlines(keepends=True))"#,
        r#"print(os.path.split("x"))"#,
        r#"print(bytes.fromhex())"#,
        r#"print(bytes.fromhex("ff", "00"))"#,
        r#"print(bytes.fromhex(hex="ff"))"#,
        r#"print(str.maketrans())"#,
        r#"print(str.maketrans("a", "b", "c", "d"))"#,
        r#"print(dict.fromkeys())"#,
        r#"print(dict.fromkeys(keys, 0, 1))"#,
        r#"print(list.fromkeys(keys))"#,
        r#"print(str.fromhex("ff"))"#,
        r#"print(bytes.maketrans("a", "b"))"#,
        r#"print(dict.maketrans("a"))"#,
        "bytes = 'ff'\nprint(bytes.fromhex('ff'))",
        "str = 'a'\nprint(str.maketrans('a', 'b'))",
        "dict = 1\nprint(dict.fromkeys(keys))",
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
        assert!(tree["stmts"].get(1).is_none(), "{code}");
    }
    Ok(())
}

#[test]
fn python_subscripts_decide_slices_through_the_generic_rule() -> Result<()> {
    let f = Fixture::new()?;
    // A slice decides the container and each present bound through
    // the generic `call_pure` rule, in order; an absent bound
    // contributes nothing.
    for (code, expected) in [
        (
            r#"print(rows[1:3])"#,
            json!({"e":"call_pure","args":[
                {"e":"var","name":"rows"},
                {"e":"lit_other"},
                {"e":"lit_other"}
            ]}),
        ),
        (
            r#"print(rows[:])"#,
            json!({"e":"call_pure","args":[{"e":"var","name":"rows"}]}),
        ),
        (
            r#"print(text[1:])"#,
            json!({"e":"call_pure","args":[
                {"e":"var","name":"text"},
                {"e":"lit_other"}
            ]}),
        ),
        (
            r#"print(open("data").read()[:open("limit").read()])"#,
            json!({"e":"call_pure","args":[
                {"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}},
                {"e":"open","mode":"r","path":{"e":"lit_str","v":"limit"}}
            ]}),
        ),
        (
            r#"print(rows[open("a").read():open("b").read():open("c").read()])"#,
            json!({"e":"call_pure","args":[
                {"e":"var","name":"rows"},
                {"e":"open","mode":"r","path":{"e":"lit_str","v":"a"}},
                {"e":"open","mode":"r","path":{"e":"lit_str","v":"b"}},
                {"e":"open","mode":"r","path":{"e":"lit_str","v":"c"}}
            ]}),
        ),
        // A tuple key is a single key value, not a slice: it decides
        // through the generic rule like any other key.
        (
            r#"print(rows[1, 2])"#,
            json!({"e":"call_pure","args":[
                {"e":"var","name":"rows"},
                {"e":"call_pure","args":[{"e":"lit_other"},{"e":"lit_other"}]}
            ]}),
        ),
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(
            tree["stmts"][0]["expr"],
            json!({"e":"stdout","val":expected}),
            "{code}"
        );
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            "{code}"
        );
    }
    // A slice on `os.environ` keeps the constant-key gate, and a
    // read in a slice bound of a guard stays opaque.
    for code in [
        r#"import os; print(os.environ[:2])"#,
        r#"if rows[1:open("a").read()]: pass"#,
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
        assert!(tree["stmts"].get(1).is_none(), "{code}");
    }
    Ok(())
}

#[test]
fn python_bare_in_place_mutators_decide_through_call_pure() -> Result<()> {
    let f = Fixture::new()?;
    let file = json!({"e":"open","mode":"r","path":{"e":"lit_str","v":"data"}});
    let rows = json!({"e":"var","name":"rows"});
    let lit_other = json!({"e":"lit_other"});
    // A bare mutator on a plain name lowers as an assignment of the
    // one generic `call_pure` rule over the old value and every
    // argument, exactly as an augmented assignment does, so a read
    // in either reaches the checker.
    for (code, expected) in [
        (
            r#"rows = []; rows.append(open("data").read())"#,
            json!({"e":"call_pure","args":[rows.clone(), file.clone()]}),
        ),
        (
            r#"rows = []; rows.extend(open("data").read())"#,
            json!({"e":"call_pure","args":[rows.clone(), file.clone()]}),
        ),
        (
            r#"rows = []; rows.insert(0, open("data").read())"#,
            json!({"e":"call_pure","args":[rows.clone(), {"e":"call_pure","args":[lit_other.clone(), file.clone()]}]}),
        ),
        (
            r#"tags = set(); tags.add(open("data").read())"#,
            json!({"e":"call_pure","args":[{"e":"var","name":"tags"}, file.clone()]}),
        ),
        (
            r#"d = {}; d.update(open("data").read())"#,
            json!({"e":"call_pure","args":[{"e":"var","name":"d"}, file.clone()]}),
        ),
        (
            r#"d = {}; d.setdefault("k", open("data").read())"#,
            json!({"e":"call_pure","args":[{"e":"var","name":"d"}, {"e":"call_pure","args":[{"e":"lit_str","v":"k"}, file.clone()]}]}),
        ),
        (
            r#"rows = []; rows.pop(0)"#,
            json!({"e":"call_pure","args":[rows.clone(), lit_other.clone()]}),
        ),
        (
            r#"rows = []; rows.clear()"#,
            json!({"e":"call_pure","args":[rows.clone()]}),
        ),
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][1]["op"], "assign", "{code}");
        assert_eq!(tree["stmts"][1]["expr"], expected, "{code}");
        assert_eq!(
            tree,
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            "{code}"
        );
    }
    // A mutator in value position, a keyword form, a wrong arity, a
    // method on an attribute chain, and a mutator inside a branch
    // stay opaque.
    for code in [
        r#"rows = []; print(rows.append(1))"#,
        r#"rows = []; rows.append(1, 2)"#,
        r#"rows = []; rows.clear(1)"#,
        r#"d = {}; d.update(k=1)"#,
        r#"import os; os.path.append("x")"#,
        r#"rows.append(1)"#,
        r#"rows = []; rows.append(x=open("data").read())"#,
        r#"if True:
    rows.append(1)"#,
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
        assert!(tree["stmts"].get(1).is_none(), "{code}");
    }
    Ok(())
}

#[test]
fn python_numeric_value_methods_decide_through_call_pure() -> Result<()> {
    let f = Fixture::new()?;
    let read = json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": "data"}});
    let read_b = json!({"e": "open", "mode": "r", "path": {"e": "lit_str", "v": "b"}});
    let lit = |v: &str| json!({"e": "lit_str", "v": v});
    let other = json!({"e": "lit_other"});
    let n = json!({"e": "var", "name": "n"});
    let x = json!({"e": "var", "name": "x"});
    // A numeric value method reads only the receiver value and its
    // arguments, so every input decides through the one generic
    // `call_pure` rule, exactly as a string method does. The
    // shell-embedded form lowers identically.
    let cases: &[(&str, Value)] = &[
        (
            r#"n = int(open("data").read()); print(n.bit_length())"#,
            json!({"e": "call_pure", "args": [n.clone()]}),
        ),
        (
            r#"n = int(open("data").read()); print(n.to_bytes(2, "big"))"#,
            json!({"e": "call_pure", "args": [n.clone(), other.clone(), lit("big")]}),
        ),
        (
            r#"n = int(open("data").read()); print(n.to_bytes(open("b").read(), "little", True))"#,
            json!({"e": "call_pure", "args": [n.clone(), read_b.clone(), lit("little"), other.clone()]}),
        ),
        (
            r#"x = float(open("data").read()); print(x.hex())"#,
            json!({"e": "call_pure", "args": [x.clone()]}),
        ),
        (
            r#"x = float(open("data").read()); print(x.is_integer())"#,
            json!({"e": "call_pure", "args": [x.clone()]}),
        ),
        (
            r#"x = float(open("data").read()); print(x.as_integer_ratio())"#,
            json!({"e": "call_pure", "args": [x.clone()]}),
        ),
        (
            r#"print(int.from_bytes(open("data").read(), "big"))"#,
            json!({"e": "call_pure", "args": [read.clone(), lit("big")]}),
        ),
        (
            r#"print(int.from_bytes(open("data").read(), "little", True))"#,
            json!({"e": "call_pure", "args": [read.clone(), lit("little"), other.clone()]}),
        ),
    ];
    for (code, expected) in cases {
        let tree = f.ast("py", code)?;
        // Two-statement forms print from the second statement; the
        // bare `int.from_bytes` forms print from the first.
        let index = if code.starts_with("print(") { 0 } else { 1 };
        assert_eq!(
            tree["stmts"][index]["expr"],
            json!({"e": "stdout", "val": expected}),
            "{code}"
        );
        assert_eq!(
            f.ast("sh", &format!("python3 -c '{code}'"))?["embedded_py"],
            tree,
            "{code}"
        );
    }
    // A wrong arity, a keyword, an attribute receiver, a wrong
    // class, or a rebound class stays opaque.
    let tree = f.ast("py", "if (255).bit_length():\n    print(1)")?;
    assert_eq!(tree["stmts"][0]["op"], "if");
    for code in [
        r#"n = int(open("data").read()); print(n.bit_length(1))"#,
        r#"n = int(open("data").read()); print(n.to_bytes(2))"#,
        r#"n = int(open("data").read()); print(n.to_bytes(2, "big", True, 1))"#,
        r#"n = int(open("data").read()); print(n.to_bytes(2, byteorder="big"))"#,
        r#"x = float(open("data").read()); print(x.is_integer(1))"#,
        r#"x = float(open("data").read()); print(x.as_integer_ratio(1))"#,
        r#"print(int.from_bytes(open("data").read()))"#,
        r#"print(int.from_bytes(open("data").read(), "big", True, 1))"#,
        r#"print(int.from_bytes(b=open("data").read(), byteorder="big"))"#,
        r#"print(float.from_bytes(open("data").read()))"#,
        r#"int = 1; print(int.from_bytes(open("data").read(), "big"))"#,
        r#"import os; print(os.path.to_bytes(2, "big"))"#,
    ] {
        let tree = f.ast("py", code)?;
        assert_eq!(tree["stmts"][0]["op"], "opaque", "{code}");
        assert!(tree["stmts"].get(1).is_none(), "{code}");
    }
    Ok(())
}
