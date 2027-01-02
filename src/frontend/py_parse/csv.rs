use super::{Expr, Value, ast, empty_bindings, identifier, name, read_open, value};
use anyhow::{Result, bail, ensure};

pub(super) fn is_reader(func: &Expr) -> bool {
    matches!(func, Expr::Attribute(attr)
        if matches!(attr.attr.as_str(), "reader" | "DictReader")
            && name(&attr.value).ok() == Some("csv"))
}

pub(super) fn is_reader_bound(func: &Expr, bindings: &super::Bindings) -> bool {
    // `from csv import reader` binds the same reader under a bare
    // name; the qualified form keeps its literal gate above.
    match func {
        Expr::Name(n) => matches!(
            super::lookup(bindings, &n.id),
            Some(super::Binding::ModuleFn { module: "csv", .. })
        ),
        _ => false,
    }
}

pub(super) fn reader(input: &Expr, keywords: &[ast::Keyword]) -> Result<Value> {
    let file = read_open(&empty_bindings(), input, &["r"])?;
    let mut args = vec![file];
    match keywords {
        [] => (),
        [kw] if kw.arg.as_deref() == Some("delimiter") => {
            let sep = value(&empty_bindings(), &kw.value)?;
            ensure!(
                matches!(&sep, Value::LitStr { v } if v.chars().count() == 1),
                "expected one literal delimiter character"
            );
            args.push(sep);
        }
        _ => bail!("unsupported CSV reader option"),
    }
    Ok(Value::CallPure { args })
}

// These fixed operations on a literal field depend only on the local row.
pub(super) fn numeric_field(body: &Expr, row: &str, rows: &Expr) -> Result<Value> {
    if let Expr::Call(convert) = body
        && matches!(name(&convert.func)?, "int" | "float" | "len")
        && convert.keywords.is_empty()
        && let [Expr::Subscript(field)] = convert.args.as_slice()
        && name(&field.value)? == row
        && let Expr::Constant(key) = field.slice.as_ref()
        && matches!(key.value, ast::Constant::Str(_) | ast::Constant::Int(_))
    {
        let input = Value::Var {
            name: name(rows)?.to_owned(),
        };
        return Ok(Value::CallPure { args: vec![input] });
    }
    bail!("expected a numeric field of the local row")
}

pub(super) fn extremum(rows: &Expr, key: &ast::ExprLambda) -> Result<Value> {
    let args = &key.args;
    let [param] = args.args.as_slice() else {
        bail!("expected a single row parameter")
    };
    ensure!(
        args.posonlyargs.is_empty()
            && args.kwonlyargs.is_empty()
            && args.vararg.is_none()
            && args.kwarg.is_none()
            && param.default.is_none(),
        "unsupported row parameter"
    );
    numeric_field(&key.body, identifier(param.def.arg.as_str(), true)?, rows)
}
