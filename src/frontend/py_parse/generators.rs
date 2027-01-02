use super::{
    Bindings, Value, collect_loop_targets, csv, empty_bindings, has_walrus, identifier, name,
    read_open, value,
};
use anyhow::{Result, bail, ensure};
use rustpython_parser::ast::{self, Constant, Expr};

// The generator body and filter must depend only on the local item and
// constants. Only then can one call_pure represent the whole reduction.
pub(super) fn reduction(op: &str, generator: &ast::ExprGeneratorExp) -> Result<Value> {
    let [clause] = generator.generators.as_slice() else {
        bail!("expected one generator clause")
    };
    ensure!(!clause.is_async, "async generator");
    let item = name(&clause.target)?;
    let elt = generator.elt.as_ref();
    let supported = match (op, elt, clause.ifs.as_slice()) {
        ("set", field, []) => return field_reduction(field, item, &clause.iter),
        ("sum", Expr::Compare(cmp), []) => {
            let Some(field) = membership_target(cmp) else {
                bail!("expected literal field membership")
            };
            return field_reduction(field, item, &clause.iter);
        }
        ("all" | "any", test, []) => predicate(test, item),
        ("sum", Expr::Call(call), []) if name(&call.func)? == "bool" => {
            call.keywords.is_empty()
                && matches!(call.args.as_slice(), [test] if predicate(test, item))
        }
        ("sum" | "median" | "stdev", Expr::Call(_), []) => {
            return csv::numeric_field(elt, item, &clause.iter);
        }
        ("sum", Expr::Constant(c), filters) => {
            matches!(&c.value, Constant::Int(n) if *n == 1.into())
                && (filters.is_empty() || matches!(filters, [test] if predicate(test, item)))
        }
        _ => false,
    };
    ensure!(supported, "unsupported line reduction");

    Ok(Value::CallPure {
        args: vec![lines(&clause.iter)?],
    })
}

fn field_reduction(field: &Expr, item: &str, rows: &Expr) -> Result<Value> {
    ensure!(
        name(string_field_owner(field)?)? == item,
        "expected a literal string field of the local row"
    );
    Ok(Value::CallPure {
        args: vec![Value::Var {
            name: name(rows)?.to_owned(),
        }],
    })
}

fn string_field_owner(expr: &Expr) -> Result<&Expr> {
    match expr {
        Expr::Subscript(field)
            if let Expr::Constant(key) = field.slice.as_ref()
                && matches!(key.value, Constant::Str(_)) =>
        {
            Ok(&field.value)
        }
        _ => bail!("unsupported projection body"),
    }
}

fn membership_target(cmp: &ast::ExprCompare) -> Option<&Expr> {
    match cmp.comparators.as_slice() {
        [target]
            if cmp.ops == [ast::CmpOp::In]
                && matches!(cmp.left.as_ref(), Expr::Constant(c) if matches!(c.value, Constant::Str(_))) =>
        {
            Some(target)
        }
        _ => None,
    }
}

fn lines(expr: &Expr) -> Result<Value> {
    match expr {
        Expr::Name(_) => value(&empty_bindings(), expr),
        Expr::Call(call) => match call.func.as_ref() {
            Expr::Attribute(attr) if attr.attr.as_str() == "splitlines" => {
                value(&empty_bindings(), expr)
            }
            Expr::Name(_) => read_open(&empty_bindings(), expr, &["r"]),
            _ => bail!("unsupported line source"),
        },
        _ => bail!("unsupported line source"),
    }
}

fn predicate(expr: &Expr, item: &str) -> bool {
    match expr {
        Expr::Call(call) => {
            call.args.is_empty()
                && call.keywords.is_empty()
                && matches!(call.func.as_ref(), Expr::Attribute(attr)
                    if attr.attr.as_str() == "strip" && name(&attr.value).ok() == Some(item))
        }
        Expr::Compare(cmp) => {
            membership_target(cmp).and_then(|target| name(target).ok()) == Some(item)
        }
        _ => false,
    }
}

// A comprehension builds a value from its sources only: every
// iterable, filter and body part decides through the one generic
// `call_pure` rule, in order. Each clause's targets shadow the outer
// bindings for the parts that follow them, so a target never reads a
// bound handle or path of the same name. A part that opens, writes,
// deletes or prints is refused, since the result keeps only the
// decided inputs, and a walrus or an async clause stays opaque.
pub(super) fn comprehension(
    parts: &[&Expr],
    clauses: &[ast::Comprehension],
    bindings: &Bindings,
) -> Result<Value> {
    let mut scope = bindings.clone();
    let mut inputs = Vec::new();
    for clause in clauses {
        ensure!(!clause.is_async, "async comprehension");
        inputs.push(pure_part(&scope, &clause.iter)?);
        let mut targets = Vec::new();
        collect_loop_targets(&clause.target, &mut targets)?;
        ensure!(!targets.is_empty(), "empty comprehension target");
        for target in &targets {
            identifier(target, true)?;
        }
        // A target may shadow an outer binding, but only as plain
        // data: a bound handle or path of the same name must not be
        // read as the iterated item, and a reserved name stays a
        // builtin, not a local.
        let mut sorted = targets.clone();
        sorted.sort_unstable();
        ensure!(
            sorted.windows(2).all(|pair| pair[0] != pair[1]),
            "repeated comprehension target"
        );
        scope.retain(|(name, _)| !targets.contains(&name.as_str()));
        for cond in &clause.ifs {
            inputs.push(pure_part(&scope, cond)?);
        }
    }
    for part in parts {
        inputs.push(pure_part(&scope, part)?);
    }
    Ok(Value::CallPure { args: inputs })
}

fn pure_part(bindings: &Bindings, expr: &Expr) -> Result<Value> {
    ensure!(!has_walrus(expr), "assignment expression in comprehension");
    // A part may carry an effect, but it stays in the `call_pure`
    // argument list, so the checker decides it; only a walrus,
    // whose rebinding the tree drops, stays opaque.
    value(bindings, expr)
}

fn attribute(expr: &Expr, owner: &str, field: &str) -> bool {
    matches!(expr, Expr::Attribute(attr)
        if attr.attr.as_str() == field && name(&attr.value).ok() == Some(owner))
}

// A fixed prefix projection depends on the sequence alone. The separator
// and index must be literals and the receiver must be the local item.
pub(super) fn prefix_source<'a>(
    body: &Expr,
    clauses: &'a [ast::Comprehension],
) -> Result<&'a Expr> {
    let [clause] = clauses else {
        bail!("expected one prefix projection clause")
    };
    ensure!(
        !clause.is_async && clause.ifs.is_empty(),
        "unsupported prefix projection clause"
    );
    let item = name(&clause.target)?;
    let Expr::Subscript(field) = body else {
        bail!("expected a prefix field")
    };
    let Expr::Call(split) = field.value.as_ref() else {
        bail!("expected a split")
    };
    let [Expr::Constant(separator)] = split.args.as_slice() else {
        bail!("expected one literal separator")
    };
    ensure!(
        attribute(&split.func, item, "split")
            && split.keywords.is_empty()
            && matches!(&separator.value, Constant::Str(s) if !s.is_empty())
            && matches!(field.slice.as_ref(), Expr::Constant(c)
                if matches!(&c.value, Constant::Int(n) if *n == 0.into())),
        "expected the first field of the local item"
    );
    Ok(&clause.iter)
}
