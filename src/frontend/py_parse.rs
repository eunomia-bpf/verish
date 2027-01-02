use std::cell::{Cell, RefCell};

use anyhow::{Result, bail, ensure};
use rustpython_parser::{
    Mode, Parse, Tok,
    ast::{self, Constant, Expr, Ranged, Stmt},
    lexer,
};
use serde::Serialize;

mod csv;
mod generators;
mod reductions;
mod reports;

#[derive(Clone, Serialize)]
pub struct Python {
    pub stmts: Vec<Statement>,
}

#[derive(Clone, Serialize)]
#[serde(tag = "op", rename_all = "snake_case")]
pub enum Statement {
    Assign {
        var: String,
        expr: Value,
    },
    Expr {
        expr: Value,
    },
    Import {
        module: String,
        names: Vec<String>,
    },
    If {
        then_body: Vec<Statement>,
        else_body: Vec<Statement>,
    },
    Loop {
        body: Vec<Statement>,
    },
    Seq {
        stmts: Vec<Statement>,
    },
    Opaque {
        line: usize,
        reason: String,
    },
}

#[derive(Clone, Serialize)]
#[serde(tag = "e", rename_all = "snake_case")]
pub enum Value {
    LitStr { v: String },
    LitOther,
    Var { name: String },
    JoinPath { parts: Vec<Value> },
    Binop { left: Box<Value>, right: Box<Value> },
    Open { path: Box<Value>, mode: String },
    PathRead { path: Box<Value> },
    PathWrite { path: Box<Value>, val: Box<Value> },
    PathDelete { path: Box<Value> },
    EnvRead { key: Box<Value> },
    StdinRead,
    Stdout { val: Box<Value> },
    CallPure { args: Vec<Value> },
}

impl Python {
    // Represent the standard library formatter directly. The file name is
    // a string operand, never Python source or a module to load.
    pub(super) fn json_tool(file: &str) -> Result<Self> {
        ensure!(
            !file.starts_with('-')
                && !file.chars().any(char::is_control)
                && file.split('/').all(|part| !matches!(part, "" | "." | "..")),
            "expected a relative JSON input file"
        );
        let input = Value::Open {
            path: Box::new(Value::LitStr { v: file.into() }),
            mode: "r".into(),
        };
        let formatted = Value::CallPure { args: vec![input] };
        Ok(Self {
            stmts: vec![
                Statement::Import {
                    module: "json.tool".into(),
                    names: vec![],
                },
                Statement::Expr {
                    expr: Value::Stdout {
                        val: Box::new(formatted),
                    },
                },
            ],
        })
    }

    fn opaque(line: usize, reason: &str) -> Self {
        Self {
            stmts: vec![Statement::Opaque {
                line,
                reason: reason.to_owned(),
            }],
        }
    }

    pub fn rejection(&self) -> Option<&str> {
        match self.stmts.first() {
            Some(Statement::Opaque { reason, .. }) => Some(reason),
            _ => None,
        }
    }
}

pub fn parse(source: &str) -> Python {
    if source.len() > 65536 || source.contains('\0') {
        return Python::opaque(1, "invalid Python source");
    }
    let line = |offset: usize| {
        1 + source.as_bytes()[..offset]
            .iter()
            .filter(|b| **b == b'\n')
            .count()
    };
    // Bound the tree before parsing. Punctuation in string data is one token.
    let mut tokens = Vec::new();
    for token in lexer::lex(source, Mode::Module) {
        if tokens.len() >= 256 {
            return Python::opaque(1, "Python source too complex");
        }
        // An f-string is one token, but its expressions are parsed too. Each
        // nesting level takes at least one byte, so bound their length.
        if let Ok((Tok::String { value, kind, .. }, span)) = &token
            && kind.is_any_fstring()
            && let (Some(first), Some(last)) = (value.find('{'), value.rfind('}'))
            && last.saturating_sub(first) > 1024
        {
            return Python::opaque(line(span.start().to_usize()), "formatted string too long");
        }
        tokens.push(token);
    }
    if let Some(offset) = reused_target(&tokens) {
        return Python::opaque(line(offset), "use of an assignment expression's name");
    }
    let names = name_uses(&tokens);
    let suite = match ast::Suite::parse_tokens(tokens, "<input>") {
        Ok(suite) => suite,
        Err(err) => {
            return Python::opaque(
                line(err.offset.to_usize().min(source.len())),
                "Python syntax",
            );
        }
    };
    let mut stmts = Vec::new();
    let mut bindings: Bindings = Vec::new();
    let mut defs: Vec<(String, Vec<String>, Expr)> = Vec::new();
    let mut program = Vec::new();
    for stmt in suite.iter() {
        match register_def(&defs, stmt) {
            Ok(Some(def)) => defs.push(def),
            Ok(None) => match keep_defs(stmt, &defs)
                .and_then(|()| expand_stmt(stmt, &defs, 0))
                .and_then(|expanded| {
                    let lowered = statement(&mut bindings, &expanded, false);
                    program.push(expanded);
                    lowered
                }) {
                Ok(s) => stmts.push(s),
                Err(err) => return Python::opaque(line(stmt.start().to_usize()), &err.to_string()),
            },
            Err(err) => return Python::opaque(line(stmt.start().to_usize()), &err.to_string()),
        }
    }
    if let Some(offset) = nested_loop_target(&suite, &names) {
        return Python::opaque(line(offset), "nested loop variable used outside its loop");
    }
    Python {
        stmts: update_shared(stmts, &Sharing::of(&program)),
    }
}

/// Builtins that return a number, a string or another value that Python
/// cannot change in place.
const IMMUTABLE_RESULT_CALLS: &[&str] = &[
    "abs",
    "all",
    "any",
    "ascii",
    "bin",
    "bool",
    "chr",
    "complex",
    "float",
    "format",
    "hash",
    "hex",
    "id",
    "int",
    "isinstance",
    "len",
    "oct",
    "ord",
    "repr",
    "round",
    "str",
];

/// Methods that return a number, a string or a truth value. A method that
/// returns a list, a set or a dict must not be here, also if the object is new:
/// `l.copy()` shares the items of `l`, and `d = s.union(t); e = d` shares `d`.
const IMMUTABLE_RESULT_METHODS: &[&str] = &[
    "read",
    "readline",
    "read_text",
    "read_bytes",
    "strip",
    "lstrip",
    "rstrip",
    "removeprefix",
    "removesuffix",
    "lower",
    "upper",
    "title",
    "capitalize",
    "casefold",
    "swapcase",
    "expandtabs",
    "replace",
    "join",
    "format",
    "translate",
    "encode",
    "decode",
    "zfill",
    "center",
    "ljust",
    "rjust",
    "count",
    "find",
    "rfind",
    "index",
    "rindex",
    "startswith",
    "endswith",
    "hexdigest",
    "issubset",
    "issuperset",
    "isdisjoint",
    "hex",
    // Numeric value methods return a number, a string or a fresh
    // bytes value; none mutates its receiver.
    "bit_length",
    "is_integer",
    "as_integer_ratio",
    "to_bytes",
];

/// The accepted argument-count range of a value-only class constructor
/// on a bare type name (`bytes.fromhex`, `str.maketrans`,
/// `dict.fromkeys`), or `None` for any other class or method. Every
/// form lowers through the one generic `call_pure` rule over every
/// argument, exactly as a value-only builtin does; the class name and
/// the range are the only per-name facts, so a wrong class, a count
/// outside the range or a keyword stays opaque. A `dict.fromkeys`
/// call builds a mapping from its iterable, so a value is only the
/// second argument.
/// The accepted argument-count range of a pure `os.path` value
/// function, or `None` for any other name. Every form lowers through
/// the one generic `call_pure` rule over every argument, exactly as
/// a value-only builtin does; the name and the range are the only
/// per-name facts, so a count outside the range or a keyword stays
/// opaque.
fn path_value_arity(method: &str) -> Option<(usize, usize)> {
    Some(match method {
        "basename" | "dirname" | "normpath" | "splitext" => (1, 1),
        "relpath" | "commonpath" => (1, usize::MAX),
        _ => return None,
    })
}

fn class_value_arity(class: &str, method: &str) -> Option<(usize, usize)> {
    Some(match (class, method) {
        ("bytes", "fromhex") => (1, 1),
        ("str", "maketrans") => (1, 3),
        ("dict", "fromkeys") => (1, 2),
        ("int", "from_bytes") => (2, 3),
        _ => return None,
    })
}

/// Which variables can hold the same object. In `m = l; m += [x]`, the
/// update also changes `l`, because `+=` changes a list in place.
#[derive(Default)]
struct Sharing {
    /// Variables that hold only values that cannot change in place.
    scalars: Vec<String>,
    /// A target, and a name whose object can be a part of its value.
    edges: Vec<(String, String)>,
}

impl Sharing {
    fn of(program: &[Stmt]) -> Self {
        let mut assigned = Vec::new();
        assignments(program, &mut assigned);
        let mut sharing = Self::default();
        for (target, _, _) in &assigned {
            if !sharing.scalars.contains(target) {
                sharing.scalars.push(target.clone());
            }
        }
        // Remove each name with a value that is not a scalar, until no name
        // changes.
        while let Some((target, _, _)) = assigned.iter().find(|(target, value, plain)| {
            sharing.scalars.contains(target) && !(*plain && sharing.scalar(value))
        }) {
            sharing.scalars.retain(|name| name != target);
        }
        for (target, value, _) in &assigned {
            let mut parts = Vec::new();
            sharing.parts(value, &mut parts);
            sharing
                .edges
                .extend(parts.into_iter().map(|part| (target.clone(), part)));
        }
        sharing
    }

    fn scalar(&self, expr: &Expr) -> bool {
        match expr {
            Expr::Constant(_) | Expr::JoinedStr(_) | Expr::Compare(_) | Expr::UnaryOp(_) => true,
            Expr::Name(e) => self.scalars.iter().any(|name| name == e.id.as_str()),
            Expr::BinOp(e) => self.scalar(&e.left) && self.scalar(&e.right),
            Expr::IfExp(e) => self.scalar(&e.body) && self.scalar(&e.orelse),
            Expr::BoolOp(e) => e.values.iter().all(|value| self.scalar(value)),
            Expr::Call(e) => match e.func.as_ref() {
                Expr::Name(f) => IMMUTABLE_RESULT_CALLS.contains(&f.id.as_str()),
                Expr::Attribute(f) => IMMUTABLE_RESULT_METHODS.contains(&f.attr.as_str()),
                _ => false,
            },
            _ => false,
        }
    }

    /// The names whose object can be a part of the value.
    fn parts(&self, expr: &Expr, out: &mut Vec<String>) {
        if self.scalar(expr) {
            return;
        }
        match expr {
            Expr::Name(e) => out.push(e.id.to_string()),
            Expr::Call(e) => {
                // `d.keys()` changes with `d`.
                if let Expr::Attribute(f) = e.func.as_ref() {
                    self.parts(&f.value, out);
                }
                e.args.iter().for_each(|arg| self.parts(arg, out));
                e.keywords.iter().for_each(|kw| self.parts(&kw.value, out));
            }
            Expr::BinOp(e) => {
                self.parts(&e.left, out);
                self.parts(&e.right, out);
            }
            Expr::BoolOp(e) => e.values.iter().for_each(|value| self.parts(value, out)),
            Expr::IfExp(e) => {
                self.parts(&e.body, out);
                self.parts(&e.orelse, out);
            }
            Expr::NamedExpr(e) => self.parts(&e.value, out),
            Expr::Attribute(e) => self.parts(&e.value, out),
            Expr::Subscript(e) => self.parts(&e.value, out),
            Expr::Starred(e) => self.parts(&e.value, out),
            Expr::List(e) => e.elts.iter().for_each(|elt| self.parts(elt, out)),
            Expr::Tuple(e) => e.elts.iter().for_each(|elt| self.parts(elt, out)),
            Expr::Set(e) => e.elts.iter().for_each(|elt| self.parts(elt, out)),
            Expr::Dict(e) => {
                let keys = e.keys.iter().flatten();
                keys.chain(&e.values).for_each(|elt| self.parts(elt, out));
            }
            Expr::ListComp(e) => self.comprehension(&[&*e.elt], &e.generators, out),
            Expr::SetComp(e) => self.comprehension(&[&*e.elt], &e.generators, out),
            Expr::GeneratorExp(e) => self.comprehension(&[&*e.elt], &e.generators, out),
            Expr::DictComp(e) => self.comprehension(&[&*e.key, &*e.value], &e.generators, out),
            _ => {}
        }
    }

    fn comprehension(
        &self,
        elts: &[&Expr],
        generators: &[ast::Comprehension],
        out: &mut Vec<String>,
    ) {
        elts.iter().for_each(|elt| self.parts(elt, out));
        generators.iter().for_each(|g| self.parts(&g.iter, out));
    }

    /// The other variables that can hold an object of `name` or a part of it.
    fn others(&self, name: &str) -> Vec<String> {
        let mut found = vec![name.to_owned()];
        let mut next = 0;
        while let Some(current) = found.get(next).cloned() {
            for (a, b) in &self.edges {
                for (from, to) in [(a, b), (b, a)] {
                    if *from == current && !found.contains(to) {
                        found.push(to.clone());
                    }
                }
            }
            next += 1;
        }
        found.split_off(1)
    }
}

/// Each target with its value, and whether the target gets exactly this value
/// (and not, for example, one item of it).
fn assignments(stmts: &[Stmt], out: &mut Vec<(String, Expr, bool)>) {
    let mut add = |target: &Expr, value: &Expr, plain: bool| {
        let mut names = Vec::new();
        target_names(target, &mut names);
        let plain = plain && matches!(target, Expr::Name(_));
        out.extend(names.into_iter().map(|name| (name, value.clone(), plain)));
    };
    let mut bodies: Vec<&[Stmt]> = Vec::new();
    for stmt in stmts {
        match stmt {
            Stmt::Assign(s) => {
                s.targets.iter().for_each(|t| add(t, &s.value, true));
                // `d[k] = v` makes `d` hold `k` and `v`, so both
                // count as parts of `d` even though the lowering
                // records no plain assignment for them: `update_shared`
                // then gives a later update of `k` or `v` to every
                // other name of `d`, as for a mutator's arguments.
                for target in &s.targets {
                    if let Expr::Subscript(sub) = target
                        && let Expr::Name(container) = sub.value.as_ref()
                    {
                        let receiver = Expr::Name(container.clone());
                        add(&receiver, &sub.slice, false);
                        add(&receiver, &s.value, false);
                    }
                }
            }
            Stmt::AnnAssign(s) => {
                if let Some(value) = &s.value {
                    add(&s.target, value, true);
                }
            }
            Stmt::AugAssign(s) => {
                add(&s.target, &s.value, true);
                // `d[k] op= v` likewise makes `d` hold `k` and `v`.
                if let Expr::Subscript(sub) = s.target.as_ref()
                    && let Expr::Name(container) = sub.value.as_ref()
                {
                    let receiver = Expr::Name(container.clone());
                    add(&receiver, &sub.slice, false);
                    add(&receiver, &s.value, false);
                }
            }
            Stmt::For(s) => {
                add(&s.target, &s.iter, false);
                bodies.extend([&*s.body, &*s.orelse]);
            }
            Stmt::With(s) => {
                for item in &s.items {
                    if let Some(target) = &item.optional_vars {
                        add(target, &item.context_expr, false);
                    }
                }
                bodies.push(&s.body);
            }
            Stmt::While(s) => bodies.extend([&*s.body, &*s.orelse]),
            Stmt::If(s) => bodies.extend([&*s.body, &*s.orelse]),
            Stmt::Match(s) => bodies.extend(s.cases.iter().map(|case| &*case.body)),
            Stmt::Try(s) => {
                bodies.extend([&*s.body, &*s.orelse, &*s.finalbody]);
                for handler in &s.handlers {
                    let ast::ExceptHandler::ExceptHandler(handler) = handler;
                    bodies.push(&handler.body);
                }
            }
            // `p.append(l)` makes `l` a part of `p`.
            _ => {
                if let Some((receiver, args)) = mutator(stmt) {
                    let receiver = Expr::Name(receiver.clone());
                    args.iter().for_each(|arg| add(&receiver, arg, true));
                }
            }
        }
    }
    for body in bodies {
        assignments(body, out);
    }
}

/// After an update of a variable from its old value, give its value also to
/// each variable that can share its object. An update inside a branch or a
/// loop is refused, so only the top level has one.
fn update_shared(stmts: Vec<Statement>, sharing: &Sharing) -> Vec<Statement> {
    let var = |name: &String| Value::Var { name: name.clone() };
    let mut out = Vec::new();
    for stmt in stmts {
        let mut shared = Vec::new();
        if let Statement::Assign {
            var: target,
            expr: Value::CallPure { args },
        } = &stmt
            && let [Value::Var { name }, rhs] = args.as_slice()
            && name == target
            && !constant(rhs)
            && !sharing.scalars.contains(target)
        {
            let others = sharing.others(target).into_iter();
            shared.extend(others.map(|other| Statement::Assign {
                expr: Value::CallPure {
                    args: vec![var(&other), var(target)],
                },
                var: other,
            }));
        }
        out.push(stmt);
        out.extend(shared);
    }
    out
}

/// Does a value read no variable and no file?
fn constant(value: &Value) -> bool {
    match value {
        Value::LitStr { .. } | Value::LitOther => true,
        Value::CallPure { args } => args.iter().all(constant),
        Value::Binop { left, right } => constant(left) && constant(right),
        _ => false,
    }
}

/// Where `NAME := value` assigns a name that the program also has in
/// another place. The lowering keeps the value but not the assignment,
/// so each other use would get the old value. An f-string is one token,
/// so a name in its text counts as a use.
fn reused_target(tokens: &[lexer::LexResult]) -> Option<usize> {
    let token = |i: usize| tokens.get(i).and_then(|token| token.as_ref().ok());
    (0..tokens.len()).find_map(|i| {
        let (Tok::Name { name }, span) = token(i)? else {
            return None;
        };
        if !matches!(token(i + 1), Some((Tok::ColonEqual, _))) {
            return None;
        }
        let used = tokens.iter().enumerate().any(|(j, other)| match other {
            Ok((Tok::Name { name: other }, _)) => i != j && name == other,
            Ok((Tok::String { value, kind, .. }, _)) => {
                kind.is_any_fstring() && value.contains(name.as_str())
            }
            _ => false,
        });
        used.then(|| span.start().to_usize())
    })
}

/// The offset and the text of each name and each f-string.
fn name_uses(tokens: &[lexer::LexResult]) -> Vec<(usize, String, bool)> {
    tokens
        .iter()
        .flatten()
        .filter_map(|(token, span)| match token {
            Tok::Name { name } => Some((span.start().to_usize(), name.clone(), false)),
            Tok::String { value, kind, .. } if kind.is_any_fstring() => {
                Some((span.start().to_usize(), value.clone(), true))
            }
            _ => None,
        })
        .collect()
}

/// Where a loop inside a branch or another loop has a target that the program
/// also has outside the bodies of its loops. The checker drops the assignments
/// of a branch after it, and decides only one iteration, so such a use would
/// not get the value.
fn nested_loop_target(suite: &[Stmt], names: &[(usize, String, bool)]) -> Option<usize> {
    fn loops<'a>(stmts: &'a [Stmt], nested: bool, out: &mut Vec<(&'a ast::StmtFor, bool)>) {
        for stmt in stmts {
            match stmt {
                Stmt::For(s) => {
                    out.push((s, nested));
                    loops(&s.body, true, out);
                    loops(&s.orelse, true, out);
                }
                Stmt::While(s) => {
                    loops(&s.body, true, out);
                    loops(&s.orelse, true, out);
                }
                Stmt::If(s) => {
                    loops(&s.body, true, out);
                    loops(&s.orelse, true, out);
                }
                Stmt::Match(s) => s.cases.iter().for_each(|case| loops(&case.body, true, out)),
                Stmt::With(s) => loops(&s.body, nested, out),
                Stmt::Try(s) => {
                    for part in [&s.body, &s.orelse, &s.finalbody] {
                        loops(part, nested, out);
                    }
                    for handler in &s.handlers {
                        let ast::ExceptHandler::ExceptHandler(handler) = handler;
                        loops(&handler.body, nested, out);
                    }
                }
                _ => {}
            }
        }
    }
    let targets = |s: &ast::StmtFor| {
        let mut out = Vec::new();
        target_names(&s.target, &mut out);
        out
    };
    let mut all = Vec::new();
    loops(suite, false, &mut all);
    all.iter().filter(|(_, nested)| *nested).find_map(|(s, _)| {
        let leaks = targets(s).iter().any(|target| {
            names.iter().any(|(at, text, fstring)| {
                (if *fstring {
                    text.contains(target.as_str())
                } else {
                    text == target
                }) && !all.iter().any(|(other, _)| {
                    let start = other.start().to_usize();
                    // An `else` also runs if the iterable is empty.
                    let end = other
                        .orelse
                        .first()
                        .map_or(other.end(), |stmt| stmt.start())
                        .to_usize();
                    (start..end).contains(at) && targets(other).contains(target)
                })
            })
        });
        leaks.then(|| s.start().to_usize())
    })
}

/// Register a top-level `def` for later inlining, mirroring the shell
/// function expansion. Only positional parameters and a single
/// `return` with a value are accepted; any other `def` stays opaque
/// rather than being silently dropped.
fn register_def(
    defs: &[(String, Vec<String>, Expr)],
    stmt: &Stmt,
) -> Result<Option<(String, Vec<String>, Expr)>> {
    let Stmt::FunctionDef(def) = stmt else {
        return Ok(None);
    };
    identifier(def.name.as_str(), true)?;
    let params: Vec<String> = def
        .args
        .posonlyargs
        .iter()
        .chain(def.args.args.iter())
        .map(|arg| {
            ensure!(
                arg.default.is_none()
                    && arg.def.annotation.is_none()
                    && arg.def.type_comment.is_none(),
                "unsupported Python function definition"
            );
            Ok(identifier(arg.def.arg.as_str(), true)?.to_owned())
        })
        .collect::<Result<Vec<_>>>()?;
    ensure!(
        def.args.vararg.is_none()
            && def.args.kwarg.is_none()
            && def.args.kwonlyargs.is_empty()
            && def.decorator_list.is_empty()
            && def.returns.is_none()
            && def.type_params.is_empty()
            && def.type_comment.is_none(),
        "unsupported Python function definition"
    );
    let [Stmt::Return(ret)] = def.body.as_slice() else {
        bail!("unsupported Python function body")
    };
    let Some(value) = ret.value.as_deref() else {
        bail!("unsupported Python function body")
    };
    ensure!(
        !defs.iter().any(|(name, _, _)| *name == def.name.as_str()),
        "duplicate Python function definition"
    );
    Ok(Some((def.name.to_string(), params, value.clone())))
}

/// Refuse a statement that binds the name of a registered `def` again:
/// later calls would use the new value. A statement that is not listed
/// here could bind a name, so it is refused too.
fn keep_defs(stmt: &Stmt, defs: &[(String, Vec<String>, Expr)]) -> Result<()> {
    let mut names = Vec::new();
    let mut nested: Vec<&[Stmt]> = Vec::new();
    match stmt {
        Stmt::Assign(s) => s.targets.iter().for_each(|t| target_names(t, &mut names)),
        Stmt::AnnAssign(s) => target_names(&s.target, &mut names),
        Stmt::AugAssign(s) => target_names(&s.target, &mut names),
        Stmt::Delete(s) => s.targets.iter().for_each(|t| target_names(t, &mut names)),
        Stmt::For(s) => {
            target_names(&s.target, &mut names);
            nested.extend([&s.body[..], &s.orelse]);
        }
        Stmt::With(s) => {
            for target in s.items.iter().filter_map(|i| i.optional_vars.as_deref()) {
                target_names(target, &mut names);
            }
            nested.push(&s.body);
        }
        Stmt::If(s) => nested.extend([&s.body[..], &s.orelse]),
        Stmt::While(s) => nested.extend([&s.body[..], &s.orelse]),
        Stmt::Match(s) => nested.extend(s.cases.iter().map(|case| &case.body[..])),
        Stmt::Try(s) => {
            nested.extend([&s.body[..], &s.orelse[..], &s.finalbody[..]]);
            for handler in &s.handlers {
                let ast::ExceptHandler::ExceptHandler(handler) = handler;
                if let Some(name) = &handler.name {
                    names.push(name.as_str().to_owned());
                }
                nested.push(&handler.body);
            }
        }
        Stmt::Import(s) => {
            // An import binds its local name, replacing a function
            // of that name, so a later call expands the import,
            // not the definition. Collect every bound name.
            for alias in &s.names {
                let local = alias
                    .asname
                    .as_ref()
                    .map_or(alias.name.as_str(), |n| n.as_str());
                names.push(local.split('.').next().unwrap_or(local).to_owned());
            }
        }
        Stmt::ImportFrom(s) => {
            for alias in &s.names {
                let local = alias
                    .asname
                    .as_ref()
                    .map_or(alias.name.as_str(), |n| n.as_str());
                names.push(local.split('.').next().unwrap_or(local).to_owned());
            }
        }
        Stmt::Expr(_)
        | Stmt::Pass(_)
        | Stmt::Global(_)
        | Stmt::Break(_)
        | Stmt::Continue(_)
        | Stmt::Assert(_)
        | Stmt::Raise(_) => {}
        _ => ensure!(
            defs.is_empty(),
            "unsupported Python statement after a function definition"
        ),
    }
    ensure!(
        !names
            .iter()
            .any(|name| defs.iter().any(|(def, _, _)| def == name)),
        "rebinding a Python function name"
    );
    nested
        .into_iter()
        .flatten()
        .try_for_each(|stmt| keep_defs(stmt, defs))
}

/// Expand calls to registered `def`s in a statement, before lowering.
/// Definitions are inlined textually, so the emitted tree uses only
/// the existing IR nodes and the checker decides the expanded effects
/// unchanged. Calls before their definition, recursion beyond the
/// depth bound, wrong arity and keyword calls stay opaque.
fn expand_stmt(stmt: &Stmt, defs: &[(String, Vec<String>, Expr)], depth: usize) -> Result<Stmt> {
    match stmt {
        Stmt::Expr(s) => Ok(Stmt::Expr(ast::StmtExpr {
            range: s.range,
            value: Box::new(expand_expr(&s.value, defs, depth, &[])?),
        })),
        Stmt::Assign(s) => Ok(Stmt::Assign(ast::StmtAssign {
            range: s.range,
            targets: s.targets.clone(),
            value: Box::new(expand_expr(&s.value, defs, depth, &[])?),
            type_comment: s.type_comment.clone(),
        })),
        Stmt::AnnAssign(s) => Ok(Stmt::AnnAssign(ast::StmtAnnAssign {
            range: s.range,
            target: s.target.clone(),
            annotation: Box::new(expand_expr(&s.annotation, defs, depth, &[])?),
            value: s
                .value
                .as_deref()
                .map(|v| expand_expr(v, defs, depth, &[]))
                .transpose()
                .map(|v| v.map(Box::new))?,
            simple: s.simple,
        })),
        Stmt::AugAssign(s) => Ok(Stmt::AugAssign(ast::StmtAugAssign {
            range: s.range,
            target: s.target.clone(),
            op: s.op,
            value: Box::new(expand_expr(&s.value, defs, depth, &[])?),
        })),
        Stmt::Assert(s) => Ok(Stmt::Assert(ast::StmtAssert {
            range: s.range,
            test: Box::new(expand_expr(&s.test, defs, depth, &[])?),
            msg: s
                .msg
                .as_deref()
                .map(|m| expand_expr(m, defs, depth, &[]))
                .transpose()
                .map(|m| m.map(Box::new))?,
        })),
        Stmt::Delete(s) => Ok(Stmt::Delete(ast::StmtDelete {
            range: s.range,
            targets: s.targets.clone(),
        })),
        Stmt::If(s) => Ok(Stmt::If(ast::StmtIf {
            range: s.range,
            test: Box::new(expand_expr(&s.test, defs, depth, &[])?),
            body: expand_stmts(&s.body, defs, depth)?,
            orelse: expand_stmts(&s.orelse, defs, depth)?,
        })),
        Stmt::While(s) => Ok(Stmt::While(ast::StmtWhile {
            range: s.range,
            test: Box::new(expand_expr(&s.test, defs, depth, &[])?),
            body: expand_stmts(&s.body, defs, depth)?,
            orelse: expand_stmts(&s.orelse, defs, depth)?,
        })),
        Stmt::For(s) => Ok(Stmt::For(ast::StmtFor {
            range: s.range,
            target: s.target.clone(),
            iter: Box::new(expand_expr(&s.iter, defs, depth, &[])?),
            body: expand_stmts(&s.body, defs, depth)?,
            orelse: expand_stmts(&s.orelse, defs, depth)?,
            type_comment: s.type_comment.clone(),
        })),
        Stmt::Raise(s) => Ok(Stmt::Raise(ast::StmtRaise {
            range: s.range,
            exc: s
                .exc
                .as_deref()
                .map(|exc| expand_expr(exc, defs, depth, &[]))
                .transpose()?
                .map(Box::new),
            cause: s
                .cause
                .as_deref()
                .map(|cause| expand_expr(cause, defs, depth, &[]))
                .transpose()?
                .map(Box::new),
        })),
        Stmt::With(s) => Ok(Stmt::With(ast::StmtWith {
            range: s.range,
            items: s
                .items
                .iter()
                .map(|item| {
                    Ok(ast::WithItem {
                        range: item.range,
                        context_expr: expand_expr(&item.context_expr, defs, depth, &[])?,
                        optional_vars: item.optional_vars.clone(),
                    })
                })
                .collect::<Result<Vec<_>>>()?,
            body: expand_stmts(&s.body, defs, depth)?,
            type_comment: s.type_comment.clone(),
        })),
        Stmt::Try(s) => Ok(Stmt::Try(ast::StmtTry {
            range: s.range,
            body: expand_stmts(&s.body, defs, depth)?,
            handlers: s
                .handlers
                .iter()
                .map(|handler| {
                    let ast::ExceptHandler::ExceptHandler(handler) = handler;
                    Ok(ast::ExceptHandler::ExceptHandler(
                        ast::ExceptHandlerExceptHandler {
                            range: handler.range,
                            type_: handler
                                .type_
                                .as_deref()
                                .map(|expr| expand_expr(expr, defs, depth, &[]))
                                .transpose()?
                                .map(Box::new),
                            name: handler.name.clone(),
                            body: expand_stmts(&handler.body, defs, depth)?,
                        },
                    ))
                })
                .collect::<Result<Vec<_>>>()?,
            orelse: expand_stmts(&s.orelse, defs, depth)?,
            finalbody: expand_stmts(&s.finalbody, defs, depth)?,
        })),
        _ => Ok(stmt.clone()),
    }
}

fn expand_stmts(
    stmts: &[Stmt],
    defs: &[(String, Vec<String>, Expr)],
    depth: usize,
) -> Result<Vec<Stmt>> {
    stmts
        .iter()
        .map(|stmt| expand_stmt(stmt, defs, depth))
        .collect()
}

/// Expand a call to a registered `def` by substituting its arguments
/// for the parameters in the return expression, then expanding the
/// result again so calls to earlier definitions inline too. `blocked`
/// names are bound by an enclosing comprehension target or lambda,
/// so a call through one of them is not a definition call.
fn expand_expr(
    expr: &Expr,
    defs: &[(String, Vec<String>, Expr)],
    depth: usize,
    blocked: &[String],
) -> Result<Expr> {
    match expr {
        Expr::Call(call) => {
            if let Expr::Name(func) = call.func.as_ref()
                && !blocked.contains(&func.id.as_str().to_owned())
                && let Some((_, params, body)) = defs
                    .iter()
                    .rev()
                    .find(|(name, _, _)| *name == func.id.as_str())
            {
                ensure!(
                    depth < 8 && call.keywords.is_empty() && call.args.len() == params.len(),
                    "unsupported Python function call"
                );
                let args = Arguments {
                    values: &call.args,
                    used: RefCell::new(vec![false; params.len()]),
                    captured: Cell::new(false),
                };
                let expanded = substitute(body, params, &args);
                ensure!(
                    !args.captured.get(),
                    "Python function argument under a comprehension target"
                );
                // Python evaluates an argument even if the body does
                // not use it, so its effects must stay in the tree.
                let used = args.used.borrow();
                ensure!(
                    call.args.iter().zip(used.iter()).all(
                        |(arg, used)| *used || matches!(arg, Expr::Constant(_) | Expr::Name(_))
                    ),
                    "unused Python function argument"
                );
                return expand_expr(&expanded, defs, depth + 1, blocked);
            }
            Ok(Expr::Call(ast::ExprCall {
                range: call.range,
                func: Box::new(expand_expr(&call.func, defs, depth, blocked)?),
                args: call
                    .args
                    .iter()
                    .map(|arg| expand_expr(arg, defs, depth, blocked))
                    .collect::<Result<Vec<_>>>()?,
                keywords: call
                    .keywords
                    .iter()
                    .map(|kw| {
                        Ok(ast::Keyword {
                            range: kw.range,
                            arg: kw.arg.clone(),
                            value: expand_expr(&kw.value, defs, depth, blocked)?,
                        })
                    })
                    .collect::<Result<Vec<_>>>()?,
            }))
        }
        Expr::Lambda(_) => Ok(expr.clone()),
        Expr::ListComp(list) => {
            let (generators, blocked) = expand_generators(&list.generators, defs, depth, blocked)?;
            Ok(Expr::ListComp(ast::ExprListComp {
                range: list.range,
                elt: Box::new(expand_expr(&list.elt, defs, depth, &blocked)?),
                generators,
            }))
        }
        Expr::SetComp(set) => {
            let (generators, blocked) = expand_generators(&set.generators, defs, depth, blocked)?;
            Ok(Expr::SetComp(ast::ExprSetComp {
                range: set.range,
                elt: Box::new(expand_expr(&set.elt, defs, depth, &blocked)?),
                generators,
            }))
        }
        Expr::DictComp(dict) => {
            let (generators, blocked) = expand_generators(&dict.generators, defs, depth, blocked)?;
            Ok(Expr::DictComp(ast::ExprDictComp {
                range: dict.range,
                key: Box::new(expand_expr(&dict.key, defs, depth, &blocked)?),
                value: Box::new(expand_expr(&dict.value, defs, depth, &blocked)?),
                generators,
            }))
        }
        Expr::GeneratorExp(gen_exp) => {
            let (generators, blocked) =
                expand_generators(&gen_exp.generators, defs, depth, blocked)?;
            Ok(Expr::GeneratorExp(ast::ExprGeneratorExp {
                range: gen_exp.range,
                elt: Box::new(expand_expr(&gen_exp.elt, defs, depth, &blocked)?),
                generators,
            }))
        }
        _ => Ok(substitute_children(expr, defs, depth, blocked)?),
    }
}

/// Expand each comprehension generator in order, accumulating the
/// names each target binds so later generators and the body see them
/// as blocked.
fn expand_generators(
    generators: &[ast::Comprehension],
    defs: &[(String, Vec<String>, Expr)],
    depth: usize,
    blocked: &[String],
) -> Result<(Vec<ast::Comprehension>, Vec<String>)> {
    let mut out = Vec::with_capacity(generators.len());
    let mut blocked: Vec<String> = blocked.to_vec();
    for clause in generators {
        let expanded = ast::Comprehension {
            range: clause.range,
            target: clause.target.clone(),
            iter: expand_expr(&clause.iter, defs, depth, &blocked)?,
            ifs: clause
                .ifs
                .iter()
                .map(|cond| expand_expr(cond, defs, depth, &blocked))
                .collect::<Result<Vec<_>>>()?,
            is_async: clause.is_async,
        };
        target_names(&clause.target, &mut blocked);
        out.push(expanded);
    }
    Ok((out, blocked))
}

fn target_names(target: &Expr, out: &mut Vec<String>) {
    match target {
        Expr::Name(name) => out.push(name.id.as_str().to_owned()),
        Expr::Tuple(tuple) => tuple.elts.iter().for_each(|elt| target_names(elt, out)),
        Expr::List(list) => list.elts.iter().for_each(|elt| target_names(elt, out)),
        Expr::Starred(starred) => target_names(&starred.value, out),
        _ => {}
    }
}

/// Expand the children of an expression whose shape is not special:
/// every remaining variant carries only child expressions.
fn substitute_children(
    expr: &Expr,
    defs: &[(String, Vec<String>, Expr)],
    depth: usize,
    blocked: &[String],
) -> Result<Expr> {
    let expand = |child: &Expr| expand_expr(child, defs, depth, blocked);
    let expand_many = |children: &[Expr]| children.iter().map(expand).collect::<Result<Vec<_>>>();
    Ok(match expr {
        Expr::BoolOp(op) => Expr::BoolOp(ast::ExprBoolOp {
            range: op.range,
            op: op.op,
            values: expand_many(&op.values)?,
        }),
        Expr::NamedExpr(named) => Expr::NamedExpr(ast::ExprNamedExpr {
            range: named.range,
            target: named.target.clone(),
            value: Box::new(expand(&named.value)?),
        }),
        Expr::BinOp(op) => Expr::BinOp(ast::ExprBinOp {
            range: op.range,
            left: Box::new(expand(&op.left)?),
            op: op.op,
            right: Box::new(expand(&op.right)?),
        }),
        Expr::UnaryOp(op) => Expr::UnaryOp(ast::ExprUnaryOp {
            range: op.range,
            op: op.op,
            operand: Box::new(expand(&op.operand)?),
        }),
        Expr::IfExp(if_exp) => Expr::IfExp(ast::ExprIfExp {
            range: if_exp.range,
            test: Box::new(expand(&if_exp.test)?),
            body: Box::new(expand(&if_exp.body)?),
            orelse: Box::new(expand(&if_exp.orelse)?),
        }),
        Expr::Dict(dict) => Expr::Dict(ast::ExprDict {
            range: dict.range,
            keys: dict
                .keys
                .iter()
                .map(|key| key.as_ref().map(expand).transpose())
                .collect::<Result<Vec<_>>>()?,
            values: expand_many(&dict.values)?,
        }),
        Expr::Set(set) => Expr::Set(ast::ExprSet {
            range: set.range,
            elts: expand_many(&set.elts)?,
        }),
        Expr::Await(await_expr) => Expr::Await(ast::ExprAwait {
            range: await_expr.range,
            value: Box::new(expand(&await_expr.value)?),
        }),
        Expr::Yield(yield_expr) => Expr::Yield(ast::ExprYield {
            range: yield_expr.range,
            value: yield_expr
                .value
                .as_ref()
                .map(|value| expand(value))
                .transpose()?
                .map(Box::new),
        }),
        Expr::YieldFrom(yield_from) => Expr::YieldFrom(ast::ExprYieldFrom {
            range: yield_from.range,
            value: Box::new(expand(&yield_from.value)?),
        }),
        Expr::Compare(compare) => Expr::Compare(ast::ExprCompare {
            range: compare.range,
            left: Box::new(expand(&compare.left)?),
            ops: compare.ops.clone(),
            comparators: expand_many(&compare.comparators)?,
        }),
        Expr::FormattedValue(formatted) => Expr::FormattedValue(ast::ExprFormattedValue {
            range: formatted.range,
            value: Box::new(expand(&formatted.value)?),
            conversion: formatted.conversion,
            format_spec: formatted
                .format_spec
                .as_ref()
                .map(|spec| expand(spec))
                .transpose()?
                .map(Box::new),
        }),
        Expr::JoinedStr(joined) => Expr::JoinedStr(ast::ExprJoinedStr {
            range: joined.range,
            values: expand_many(&joined.values)?,
        }),
        Expr::Attribute(attr) => Expr::Attribute(ast::ExprAttribute {
            range: attr.range,
            value: Box::new(expand(&attr.value)?),
            attr: attr.attr.clone(),
            ctx: attr.ctx,
        }),
        Expr::Subscript(subscript) => Expr::Subscript(ast::ExprSubscript {
            range: subscript.range,
            value: Box::new(expand(&subscript.value)?),
            slice: Box::new(expand(&subscript.slice)?),
            ctx: subscript.ctx,
        }),
        Expr::Starred(starred) => Expr::Starred(ast::ExprStarred {
            range: starred.range,
            value: Box::new(expand(&starred.value)?),
            ctx: starred.ctx,
        }),
        Expr::List(list) => Expr::List(ast::ExprList {
            range: list.range,
            elts: expand_many(&list.elts)?,
            ctx: list.ctx,
        }),
        Expr::Tuple(tuple) => Expr::Tuple(ast::ExprTuple {
            range: tuple.range,
            elts: expand_many(&tuple.elts)?,
            ctx: tuple.ctx,
        }),
        Expr::Slice(slice) => Expr::Slice(ast::ExprSlice {
            range: slice.range,
            lower: slice
                .lower
                .as_ref()
                .map(|lower| expand(lower))
                .transpose()?
                .map(Box::new),
            upper: slice
                .upper
                .as_ref()
                .map(|upper| expand(upper))
                .transpose()?
                .map(Box::new),
            step: slice
                .step
                .as_ref()
                .map(|step| expand(step))
                .transpose()?
                .map(Box::new),
        }),
        Expr::Constant(_) | Expr::Name(_) => expr.clone(),
        Expr::Call(_)
        | Expr::Lambda(_)
        | Expr::ListComp(_)
        | Expr::SetComp(_)
        | Expr::DictComp(_)
        | Expr::GeneratorExp(_) => unreachable!("handled by expand_expr"),
    })
}

/// The arguments of one call, and what the substitution did with them.
struct Arguments<'a> {
    values: &'a [Expr],
    /// Whether each argument occurs in the result.
    used: RefCell<Vec<bool>>,
    /// Whether an argument that is not a constant went under a
    /// comprehension target.
    captured: Cell<bool>,
}

/// Replace each parameter name in `expr` by the corresponding call
/// argument, so a parameter never survives as a free variable. A
/// parameter shadowed by a comprehension target or a lambda parameter
/// is left alone in the shadowed scope, since the nested form binds
/// its own name.
fn substitute(expr: &Expr, params: &[String], args: &Arguments) -> Expr {
    fn replace(expr: &Expr, params: &[String], args: &Arguments, shadowed: &[String]) -> Expr {
        let children = |children: &[Expr]| {
            children
                .iter()
                .map(|child| replace(child, params, args, shadowed))
                .collect::<Vec<_>>()
        };
        match expr {
            Expr::Name(name) if name.ctx == ast::ExprContext::Load => {
                match params
                    .iter()
                    .position(|param| param == name.id.as_str() && !shadowed.contains(param))
                {
                    Some(i) => {
                        args.used.borrow_mut()[i] = true;
                        // A target of an enclosing comprehension could
                        // have the same name as one in the argument.
                        if !shadowed.is_empty() && !matches!(args.values[i], Expr::Constant(_)) {
                            args.captured.set(true);
                        }
                        args.values[i].clone()
                    }
                    None => expr.clone(),
                }
            }
            Expr::Lambda(_) | Expr::Constant(_) => expr.clone(),
            Expr::ListComp(list) => {
                let mut shadowed = shadowed.to_vec();
                let mut generators = Vec::with_capacity(list.generators.len());
                for clause in &list.generators {
                    generators.push(ast::Comprehension {
                        range: clause.range,
                        target: clause.target.clone(),
                        iter: replace(&clause.iter, params, args, &shadowed),
                        ifs: clause
                            .ifs
                            .iter()
                            .map(|cond| replace(cond, params, args, &shadowed))
                            .collect(),
                        is_async: clause.is_async,
                    });
                    target_names(&clause.target, &mut shadowed);
                }
                Expr::ListComp(ast::ExprListComp {
                    range: list.range,
                    elt: Box::new(replace(&list.elt, params, args, &shadowed)),
                    generators,
                })
            }
            Expr::SetComp(set) => {
                let mut shadowed = shadowed.to_vec();
                let mut generators = Vec::with_capacity(set.generators.len());
                for clause in &set.generators {
                    generators.push(ast::Comprehension {
                        range: clause.range,
                        target: clause.target.clone(),
                        iter: replace(&clause.iter, params, args, &shadowed),
                        ifs: clause
                            .ifs
                            .iter()
                            .map(|cond| replace(cond, params, args, &shadowed))
                            .collect(),
                        is_async: clause.is_async,
                    });
                    target_names(&clause.target, &mut shadowed);
                }
                Expr::SetComp(ast::ExprSetComp {
                    range: set.range,
                    elt: Box::new(replace(&set.elt, params, args, &shadowed)),
                    generators,
                })
            }
            Expr::DictComp(dict) => {
                let mut shadowed = shadowed.to_vec();
                let mut generators = Vec::with_capacity(dict.generators.len());
                for clause in &dict.generators {
                    generators.push(ast::Comprehension {
                        range: clause.range,
                        target: clause.target.clone(),
                        iter: replace(&clause.iter, params, args, &shadowed),
                        ifs: clause
                            .ifs
                            .iter()
                            .map(|cond| replace(cond, params, args, &shadowed))
                            .collect(),
                        is_async: clause.is_async,
                    });
                    target_names(&clause.target, &mut shadowed);
                }
                Expr::DictComp(ast::ExprDictComp {
                    range: dict.range,
                    key: Box::new(replace(&dict.key, params, args, &shadowed)),
                    value: Box::new(replace(&dict.value, params, args, &shadowed)),
                    generators,
                })
            }
            Expr::GeneratorExp(gen_exp) => {
                let mut shadowed = shadowed.to_vec();
                let mut generators = Vec::with_capacity(gen_exp.generators.len());
                for clause in &gen_exp.generators {
                    generators.push(ast::Comprehension {
                        range: clause.range,
                        target: clause.target.clone(),
                        iter: replace(&clause.iter, params, args, &shadowed),
                        ifs: clause
                            .ifs
                            .iter()
                            .map(|cond| replace(cond, params, args, &shadowed))
                            .collect(),
                        is_async: clause.is_async,
                    });
                    target_names(&clause.target, &mut shadowed);
                }
                Expr::GeneratorExp(ast::ExprGeneratorExp {
                    range: gen_exp.range,
                    elt: Box::new(replace(&gen_exp.elt, params, args, &shadowed)),
                    generators,
                })
            }
            Expr::Call(call) => Expr::Call(ast::ExprCall {
                range: call.range,
                func: Box::new(replace(&call.func, params, args, shadowed)),
                args: children(&call.args),
                keywords: call
                    .keywords
                    .iter()
                    .map(|kw| ast::Keyword {
                        range: kw.range,
                        arg: kw.arg.clone(),
                        value: replace(&kw.value, params, args, shadowed),
                    })
                    .collect(),
            }),
            Expr::BoolOp(op) => Expr::BoolOp(ast::ExprBoolOp {
                range: op.range,
                op: op.op,
                values: children(&op.values),
            }),
            Expr::NamedExpr(named) => Expr::NamedExpr(ast::ExprNamedExpr {
                range: named.range,
                target: named.target.clone(),
                value: Box::new(replace(&named.value, params, args, shadowed)),
            }),
            Expr::BinOp(op) => Expr::BinOp(ast::ExprBinOp {
                range: op.range,
                left: Box::new(replace(&op.left, params, args, shadowed)),
                op: op.op,
                right: Box::new(replace(&op.right, params, args, shadowed)),
            }),
            Expr::UnaryOp(op) => Expr::UnaryOp(ast::ExprUnaryOp {
                range: op.range,
                op: op.op,
                operand: Box::new(replace(&op.operand, params, args, shadowed)),
            }),
            Expr::IfExp(if_exp) => Expr::IfExp(ast::ExprIfExp {
                range: if_exp.range,
                test: Box::new(replace(&if_exp.test, params, args, shadowed)),
                body: Box::new(replace(&if_exp.body, params, args, shadowed)),
                orelse: Box::new(replace(&if_exp.orelse, params, args, shadowed)),
            }),
            Expr::Dict(dict) => Expr::Dict(ast::ExprDict {
                range: dict.range,
                keys: dict
                    .keys
                    .iter()
                    .map(|key| key.as_ref().map(|k| replace(k, params, args, shadowed)))
                    .collect(),
                values: children(&dict.values),
            }),
            Expr::Set(set) => Expr::Set(ast::ExprSet {
                range: set.range,
                elts: children(&set.elts),
            }),
            Expr::Await(await_expr) => Expr::Await(ast::ExprAwait {
                range: await_expr.range,
                value: Box::new(replace(&await_expr.value, params, args, shadowed)),
            }),
            Expr::Yield(yield_expr) => Expr::Yield(ast::ExprYield {
                range: yield_expr.range,
                value: yield_expr
                    .value
                    .as_ref()
                    .map(|value| Box::new(replace(value, params, args, shadowed))),
            }),
            Expr::YieldFrom(yield_from) => Expr::YieldFrom(ast::ExprYieldFrom {
                range: yield_from.range,
                value: Box::new(replace(&yield_from.value, params, args, shadowed)),
            }),
            Expr::Compare(compare) => Expr::Compare(ast::ExprCompare {
                range: compare.range,
                left: Box::new(replace(&compare.left, params, args, shadowed)),
                ops: compare.ops.clone(),
                comparators: children(&compare.comparators),
            }),
            Expr::FormattedValue(formatted) => Expr::FormattedValue(ast::ExprFormattedValue {
                range: formatted.range,
                value: Box::new(replace(&formatted.value, params, args, shadowed)),
                conversion: formatted.conversion,
                format_spec: formatted
                    .format_spec
                    .as_ref()
                    .map(|spec| Box::new(replace(spec, params, args, shadowed))),
            }),
            Expr::JoinedStr(joined) => Expr::JoinedStr(ast::ExprJoinedStr {
                range: joined.range,
                values: children(&joined.values),
            }),
            Expr::Attribute(attr) => Expr::Attribute(ast::ExprAttribute {
                range: attr.range,
                value: Box::new(replace(&attr.value, params, args, shadowed)),
                attr: attr.attr.clone(),
                ctx: attr.ctx,
            }),
            Expr::Subscript(subscript) => Expr::Subscript(ast::ExprSubscript {
                range: subscript.range,
                value: Box::new(replace(&subscript.value, params, args, shadowed)),
                slice: Box::new(replace(&subscript.slice, params, args, shadowed)),
                ctx: subscript.ctx,
            }),
            Expr::Starred(starred) => Expr::Starred(ast::ExprStarred {
                range: starred.range,
                value: Box::new(replace(&starred.value, params, args, shadowed)),
                ctx: starred.ctx,
            }),
            Expr::List(list) => Expr::List(ast::ExprList {
                range: list.range,
                elts: children(&list.elts),
                ctx: list.ctx,
            }),
            Expr::Tuple(tuple) => Expr::Tuple(ast::ExprTuple {
                range: tuple.range,
                elts: children(&tuple.elts),
                ctx: tuple.ctx,
            }),
            Expr::Slice(slice) => Expr::Slice(ast::ExprSlice {
                range: slice.range,
                lower: slice
                    .lower
                    .as_ref()
                    .map(|lower| Box::new(replace(lower, params, args, shadowed))),
                upper: slice
                    .upper
                    .as_ref()
                    .map(|upper| Box::new(replace(upper, params, args, shadowed))),
                step: slice
                    .step
                    .as_ref()
                    .map(|step| Box::new(replace(step, params, args, shadowed))),
            }),
            Expr::Name(_) => expr.clone(),
        }
    }
    replace(expr, params, args, &[])
}

/// What an assigned name is known to hold, mirroring the Lean source
/// frontend's `Bind` scope. Only file handles and `Path` values are
/// resolved; `Data` records that the name has some other value.
#[derive(Clone)]
pub(super) enum Binding {
    File {
        path: Value,
        mode: String,
    },
    Path {
        value: Value,
    },
    Data,
    /// A `with` target after its block: the handle is closed, so any
    /// later use of the name stays opaque.
    Closed,
    /// A name bound by a `from` import to one modeled function or
    /// class of a modeled module, as in `from os import getenv`.
    /// The qualified form (`os.getenv`) is the same lowering.
    ModuleFn {
        module: &'static str,
        name: &'static str,
    },
    /// A name bound by `from os import path` to the `os.path`
    /// submodule: `path.join` is the qualified `os.path.join`.
    PathMod,
    /// A name bound by `from pathlib import Path` to the `Path`
    /// class, including under `as`.
    PathCls,
}

/// Most-recent-first statement bindings consulted when lowering a
/// receiver or a path argument.
type Bindings = Vec<(String, Binding)>;

/// No statement bindings: submodules lowering a nested expression have
/// no preceding statements to resolve a bound receiver against.
pub(super) fn empty_bindings() -> Bindings {
    Vec::new()
}

fn lookup<'a>(bindings: &'a Bindings, name: &str) -> Option<&'a Binding> {
    bindings
        .iter()
        .find(|(n, b)| n == name && !matches!(b, Binding::Data))
        .map(|(_, b)| b)
}

impl Binding {
    /// Does assigning `var` change what the lowered path refers to? The
    /// checker evaluates the path at its use, not where it was bound.
    fn depends_on(&self, var: &str) -> bool {
        fn mentions(path: &Value, var: &str) -> bool {
            match path {
                Value::LitStr { .. } => false,
                Value::Var { name } => name == var,
                Value::JoinPath { parts } => parts.iter().any(|part| mentions(part, var)),
                _ => true,
            }
        }
        match self {
            Self::File { path, .. } | Self::Path { value: path } => mentions(path, var),
            Self::Data | Self::Closed | Self::ModuleFn { .. } | Self::PathMod | Self::PathCls => {
                false
            }
        }
    }
}

/// Bindings made by an import statement, consulted by the dispatch
/// helpers below in place of literal module names. An unbound name
/// falls back to the literal name check, so an `import os` program
/// lowers exactly as before.
fn module_fn(bindings: &Bindings, name: &str) -> Option<(&'static str, &'static str)> {
    match lookup(bindings, name) {
        Some(Binding::ModuleFn { module, name }) => Some((module, name)),
        _ => None,
    }
}

/// Whether `name` is bound to the `Path` class or the `os.path`
/// submodule by a `from` import.
fn is_path_cls(bindings: &Bindings, name: &str) -> bool {
    matches!(lookup(bindings, name), Some(Binding::PathCls))
}

fn is_path_mod(bindings: &Bindings, name: &str) -> bool {
    matches!(lookup(bindings, name), Some(Binding::PathMod))
}

/// Whether the receiver is the `os.path` module: the qualified
/// `os.path` attribute or a `from os import path` binding.
fn is_os_path(bindings: &Bindings, recv: &Expr) -> bool {
    match recv {
        Expr::Name(n) => is_path_mod(bindings, &n.id),
        Expr::Attribute(attr) => {
            attr.attr.as_str() == "path"
                && matches!(&*attr.value, Expr::Name(n) if n.id.as_str() == "os")
        }
        _ => false,
    }
}

/// Record what an assignment binds, after its right-hand side has been
/// lowered against the previous bindings. Any other right-hand side
/// is recorded as `Data`, so a rebinding never keeps a stale path.
/// So are bindings whose path uses the assigned name.
fn record(bindings: &mut Bindings, var: &str, rhs: &Expr, lowered: &Value) {
    let propagated = match rhs {
        Expr::Name(n) if n.id.as_str() != var => {
            let binding = lookup(bindings, &n.id).cloned();
            // A module function or the `Path` class aliases only
            // under the same name; an alias under a new name is a
            // distinct binding, so the propagation keeps only the
            // file and path forms.
            binding.filter(|b| matches!(b, Binding::File { .. } | Binding::Path { .. }))
        }
        _ => None,
    };
    bindings.retain(|(name, _)| name != var);
    for (_, binding) in bindings.iter_mut() {
        if binding.depends_on(var) {
            *binding = Binding::Data;
        }
    }
    let bound = propagated.or_else(|| match rhs {
        Expr::Call(call) if name(&call.func).ok() == Some("open") => {
            if let Value::Open { path, mode } = lowered {
                Some(Binding::File {
                    path: (**path).clone(),
                    mode: mode.clone(),
                })
            } else {
                None
            }
        }
        Expr::Call(call)
            if call.keywords.is_empty()
                && call.args.len() == 1
                && name(&call.func)
                    .ok()
                    .is_some_and(|n| n == "Path" || is_path_cls(bindings, n)) =>
        {
            Some(Binding::Path {
                value: lowered.clone(),
            })
        }
        Expr::BinOp(b)
            if b.op == ast::Operator::Div && matches!(lowered, Value::JoinPath { .. }) =>
        {
            Some(Binding::Path {
                value: lowered.clone(),
            })
        }
        _ => None,
    });
    let bound = bound.filter(|bound| !bound.depends_on(var));
    bindings.insert(0, (var.to_owned(), bound.unwrap_or(Binding::Data)));
}

const MODULES: &[&str] = &[
    "ast",
    "csv",
    "json",
    "os",
    "re",
    "statistics",
    "sys",
    "tomllib",
];

/// Whether an annotation is built only from names, constants, attributes,
/// subscripts, lists, tuples and `|`, as in `dict[str, int] | None`. In
/// particular, it contains no call.
fn is_type(expr: &Expr) -> bool {
    match expr {
        Expr::Name(_) | Expr::Constant(_) => true,
        Expr::Attribute(e) => is_type(&e.value),
        Expr::Subscript(e) => is_type(&e.value) && is_type(&e.slice),
        Expr::List(e) => e.elts.iter().all(is_type),
        Expr::Tuple(e) => e.elts.iter().all(is_type),
        Expr::BinOp(e) => e.op == ast::Operator::BitOr && is_type(&e.left) && is_type(&e.right),
        _ => false,
    }
}

/// Lower a type argument of `isinstance` or `issubclass`: a name, attribute chain,
/// subscript, union or tuple of types carries no effect, so it
/// lowers to a constant. A reserved name such as `str` is a type
/// here, not a value load, so it does not go through `value`'s
/// name gate, as in the Lean frontend's `typeArg`.
fn type_value(expr: &Expr) -> Result<Value> {
    ensure!(is_type(expr), "unsupported isinstance class argument");
    Ok(Value::LitOther)
}

pub(super) fn name(expr: &Expr) -> Result<&str> {
    if let Expr::Name(n) = expr {
        return identifier(n.id.as_str(), n.ctx == ast::ExprContext::Store);
    }
    bail!("expected simple Python name")
}

/// The accepted argument-count range of a value-only builtin, or
/// `None` for any other name. Every form lowers through the one
/// generic `call_pure` rule over every argument, exactly as the
/// single-argument forms do; the range is the only per-name fact,
/// so a count outside it and keyword forms stay opaque.
fn value_only_arity(name: &str) -> Option<(usize, usize)> {
    Some(match name {
        "pow" | "isinstance" | "issubclass" => (2, 3),
        // `divmod` takes exactly two arguments; a third is a
        // type error in Python, not a modulus form as with `pow`.
        "divmod" => (2, 2),
        "hasattr" => (2, 2),
        // The three-argument form carries a default value, which
        // decides through the same rule as the other arguments.
        "getattr" => (2, 3),
        "ascii" => (1, 1),
        // `int()`, `float()` and `str()` are valid zero-argument
        // calls; `round`, `sum` and `next` raise with none.
        "int" | "float" | "str" => (0, 2),
        "round" | "sum" | "next" => (1, 2),
        "min" | "max" => (1, usize::MAX),
        "zip" => (0, usize::MAX),
        "enumerate" => (1, 2),
        "reversed" | "any" | "all" | "iter" | "memoryview" => (1, 1),
        // `input` reads one line from stdin, which names no file, so
        // it reports no event of its own; `value` prints a prompt.
        "input" => (0, 1),
        "slice" => (1, 3),
        // `vars()` returns the value of each variable, also of a secret one,
        // but the call names none of them. `dir()` returns only names.
        "dir" => (0, 1),
        "vars" => (1, 1),
        "tuple" => (0, 1),
        // `list()`, `set()` and `frozenset()` are valid zero-argument
        // calls, like `tuple()`.
        "list" | "set" | "frozenset" => (0, 1),
        "bool" => (0, 1),
        "complex" | "bytes" | "bytearray" | "dict" => (0, 2),
        _ => return None,
    })
}

/// Is this the literal name of an attribute that does not start with `_`?
/// `f.__globals__` has the value of each global variable, also of a secret
/// one, but the expression names none of them.
fn public_attribute(expr: &Expr) -> bool {
    matches!(expr, Expr::Constant(c)
        if matches!(&c.value, Constant::Str(name) if !name.starts_with('_')))
}

fn value_only_arity_ok(name: &str, argc: usize) -> bool {
    value_only_arity(name).is_some_and(|(lo, hi)| lo <= argc && argc <= hi)
}

pub(super) fn is_fixed_call_name(id: &str) -> bool {
    matches!(
        id,
        "Counter"
            | "Path"
            | "all"
            | "any"
            | "bool"
            | "bytearray"
            | "bytes"
            | "complex"
            | "dict"
            | "float"
            | "frozenset"
            | "int"
            | "isinstance"
            | "iter"
            | "len"
            | "list"
            | "map"
            | "max"
            | "min"
            | "next"
            | "open"
            | "print"
            | "set"
            | "sorted"
            | "str"
            | "sum"
            | "tuple"
    ) || MODULES.contains(&id)
}

pub(super) fn identifier(id: &str, binding: bool) -> Result<&str> {
    ensure!(
        id.is_ascii()
            && !id.contains("__")
            && !matches!(id, "eval" | "exec" | "compile" | "ctypes" | "setattr"),
        "expected simple Python name"
    );
    // Keep fixed calls unambiguous in every binding context, including
    // comprehension targets and selector parameters.
    const RESERVED: &[&str] = &[
        "Counter",
        "Path",
        "abs",
        "bytearray",
        "bytes",
        "complex",
        "dict",
        "format",
        "all",
        "any",
        "bin",
        "iter",
        "next",
        "bool",
        "chr",
        "float",
        "frozenset",
        "hex",
        "hash",
        "callable",
        "id",
        "int",
        "isinstance",
        "len",
        "list",
        "map",
        "filter",
        "max",
        "min",
        "oct",
        "open",
        "ord",
        "print",
        "range",
        "repr",
        "round",
        "set",
        "sorted",
        "str",
        "sum",
        "tuple",
        "type",
        "iter",
        "next",
        "pow",
        "divmod",
        "zip",
        "enumerate",
        "reversed",
        "hasattr",
        "getattr",
        "issubclass",
        "slice",
        "memoryview",
        "dir",
        "vars",
        "ascii",
        "input",
    ];
    ensure!(
        !binding || (!MODULES.contains(&id) && !RESERVED.contains(&id)),
        "rebinding a reserved name"
    );
    Ok(id)
}

/// Lower a `with` block: decide each context expression, bind its
/// target for the body, decide the body, then close every target.
/// Context expressions are lowered in order against the bindings
/// accumulated so far, so a later opening may use an earlier handle.
/// The caller has already expanded any registered `def` calls.
fn with_block(bindings: &mut Bindings, block: &ast::StmtWith, in_loop: bool) -> Result<Statement> {
    let mut local = bindings.clone();
    let mut opening = Vec::new();
    let mut targets = Vec::new();
    for item in &block.items {
        let expr = value(&local, &item.context_expr)?;
        if let Some(target) = &item.optional_vars {
            let handle = name(target)?.to_owned();
            match &expr {
                Value::Open { path, mode } => {
                    local.insert(
                        0,
                        (
                            handle.clone(),
                            Binding::File {
                                path: (**path).clone(),
                                mode: mode.clone(),
                            },
                        ),
                    );
                }
                _ => local.insert(0, (handle.clone(), Binding::Data)),
            }
            targets.push(handle.clone());
            // The target holds the contents, as after `h = open(...)`:
            // `list(h)` reads them without a method call.
            opening.push(Statement::Assign { var: handle, expr });
        } else {
            opening.push(Statement::Expr { expr });
        }
    }
    let mut body = branch(&local, &block.body, in_loop)?;
    opening.append(&mut body);
    // The targets stay bound in Python after the block, but the
    // handle is closed, so drop bindings that depended on a target
    // and shadow each target as closed, as the old single-handle
    // lowering did.
    for target in &targets {
        for (_, binding) in bindings.iter_mut() {
            if binding.depends_on(target) {
                *binding = Binding::Data;
            }
        }
        bindings.retain(|(n, _)| n != target);
        bindings.insert(0, (target.clone(), Binding::Closed));
    }
    if let [single] = opening.as_slice() {
        Ok(single.clone())
    } else {
        Ok(Statement::Seq { stmts: opening })
    }
}

/// Collect the plain names of a `for` target. A single name is the
/// common case; a tuple or list target unpacks into nested plain
/// names, collected in order. A starred element (`*rest`) or any
/// other shape stays opaque: the unpacked value is not represented,
/// and the names are decided against the outer scope exactly as for
/// a single name.
fn collect_loop_targets<'a>(target: &'a Expr, out: &mut Vec<&'a str>) -> Result<()> {
    match target {
        Expr::Name(_) => {
            out.push(name(target)?);
            Ok(())
        }
        Expr::Tuple(tuple) => {
            for elt in &tuple.elts {
                collect_loop_targets(elt, out)?;
            }
            Ok(())
        }
        Expr::List(list) => {
            for elt in &list.elts {
                collect_loop_targets(elt, out)?;
            }
            Ok(())
        }
        _ => bail!("unsupported loop target"),
    }
}

/// The modeled module of a `from` import alias and the binding the
/// local name receives. A name the module does not model, an alias
/// for a module name itself, or a `*` import stays unbound, so the
/// statement stays opaque. `Counter` is recorded as an import only
/// by the statement arm, so it has no binding here.
fn from_import(module: &str, alias: &ast::Alias) -> Option<(&'static str, Binding)> {
    let name = alias.name.as_str();
    Some(match (module, name) {
        ("os", "getenv" | "listdir" | "scandir" | "remove" | "unlink" | "replace") => (
            "os",
            Binding::ModuleFn {
                module: "os",
                name: match name {
                    "getenv" => "getenv",
                    "listdir" => "listdir",
                    "scandir" => "scandir",
                    "remove" => "remove",
                    "unlink" => "unlink",
                    _ => "replace",
                },
            },
        ),
        ("os", "path") => ("os", Binding::PathMod),
        ("pathlib", "Path") => ("pathlib", Binding::PathCls),
        ("json", "loads" | "dumps" | "load" | "dump") => (
            "json",
            Binding::ModuleFn {
                module: "json",
                name: match name {
                    "loads" => "loads",
                    "dumps" => "dumps",
                    "load" => "load",
                    _ => "dump",
                },
            },
        ),
        ("re", "findall") => (
            "re",
            Binding::ModuleFn {
                module: "re",
                name: "findall",
            },
        ),
        ("statistics", "median" | "stdev" | "quantiles") => (
            "statistics",
            Binding::ModuleFn {
                module: "statistics",
                name: match name {
                    "median" => "median",
                    "stdev" => "stdev",
                    _ => "quantiles",
                },
            },
        ),
        ("tomllib", "loads" | "load") => (
            "tomllib",
            Binding::ModuleFn {
                module: "tomllib",
                name: match name {
                    "loads" => "loads",
                    _ => "load",
                },
            },
        ),
        ("ast", "parse" | "walk") => (
            "ast",
            Binding::ModuleFn {
                module: "ast",
                name: match name {
                    "parse" => "parse",
                    _ => "walk",
                },
            },
        ),
        ("csv", "reader" | "DictReader") => (
            "csv",
            Binding::ModuleFn {
                module: "csv",
                name: match name {
                    "reader" => "reader",
                    _ => "DictReader",
                },
            },
        ),
        _ => return None,
    })
}

/// The local name a `from` alias binds: the `as` name, else the
/// imported name. A reserved or `__` name stays unbound, so the
/// import stays opaque.
fn local_name(alias: &ast::Alias) -> Option<&str> {
    let local = alias
        .asname
        .as_ref()
        .map_or(alias.name.as_str(), |n| n.as_str());
    if local.contains("__") {
        return None;
    }
    // `Path` is reserved as a binding name, but importing the class
    // under its own name is the modeled form, as in the existing arm.
    if local == "Path" && alias.asname.is_none() && alias.name.as_str() == "Path" {
        return Some(local);
    }
    identifier(local, true).ok()?;
    Some(local)
}

fn statement(bindings: &mut Bindings, stmt: &Stmt, in_loop: bool) -> Result<Statement> {
    match stmt {
        // `if` and the loops lower to the checker's over-approximation:
        // both branches of an `if`, and one iteration of a loop, are
        // decided. The condition and iterable must lower to an
        // effect-free value, or a read nested in them would be dropped;
        // a loop `else` is folded into the one decided iteration, so
        // its effects are decided too. Branches are lowered against a
        // copy of the bindings, so a binding made inside a branch never
        // leaks out, and a branch that assigns is rejected, matching
        // the checker's `isAssign` gate.
        Stmt::If(s) => {
            ensure!(!has_walrus(&s.test), "assignment expression in condition");
            ensure!(pure(&value(bindings, &s.test)?), "effectful condition");
            Ok(Statement::If {
                then_body: branch(bindings, &s.body, in_loop)?,
                else_body: branch(bindings, &s.orelse, in_loop)?,
            })
        }
        // A `match` lowers to the same over-approximation as an `if`:
        // every case body is decided, nested as the `else` arm of the
        // preceding case, and an unmatched subject contributes nothing.
        // The subject must lower to an effect-free value, and no case
        // may bind a name or carry a guard, so no binding made by a
        // pattern is ever visible to a body or a later statement.
        Stmt::Match(s) => {
            ensure!(
                !has_walrus(&s.subject),
                "assignment expression in match subject"
            );
            ensure!(
                pure(&value(bindings, &s.subject)?),
                "effectful match subject"
            );
            match_cases(bindings, &s.cases, in_loop)
        }
        Stmt::While(s) => {
            ensure!(!has_walrus(&s.test), "assignment expression in condition");
            ensure!(pure(&value(bindings, &s.test)?), "effectful condition");
            // The `else` runs when the loop finishes normally, so a
            // `break`/`continue` there is stray and stays opaque.
            let mut body = branch(bindings, &s.body, true)?;
            body.extend(branch(bindings, &s.orelse, false)?);
            Ok(Statement::Loop { body })
        }
        Stmt::For(s) if s.type_comment.is_none() => {
            // Each target holds a part of the iterable, or its old value if
            // the iterable is empty, so the loop follows an assignment of
            // both to each target. The targets get
            // no frontend binding, and an earlier binding of the same name
            // would be used instead. A tuple or list target unpacks the item
            // into plain names, which the body decides against the
            // outer scope exactly as for a single name; a starred or
            // non-name element, a repeated name, or a name the
            // program already assigned stays opaque, so no unpacked
            // value can hide behind a binding the checker drops.
            let mut targets = Vec::new();
            collect_loop_targets(s.target.as_ref(), &mut targets)?;
            ensure!(!targets.is_empty(), "unsupported loop target");
            ensure!(
                targets
                    .iter()
                    .all(|t| !bindings.iter().any(|(n, _)| n == t)),
                "loop target already assigned"
            );
            ensure!(
                targets
                    .iter()
                    .all(|t| targets.iter().filter(|u| *u == t).count() == 1),
                "repeated loop target"
            );
            ensure!(!has_walrus(&s.iter), "assignment expression in iterable");
            let iterable = value(bindings, &s.iter)?;
            ensure!(pure(&iterable), "effectful iterable");
            // The `else` runs when the loop is exhausted, so a
            // `break`/`continue` there is stray and stays opaque.
            let mut body = branch(bindings, &s.body, true)?;
            body.extend(branch(bindings, &s.orelse, false)?);
            let mut stmts: Vec<_> = targets
                .iter()
                .map(|target| Statement::Assign {
                    var: (*target).to_owned(),
                    expr: Value::CallPure {
                        args: vec![
                            Value::Var {
                                name: (*target).to_owned(),
                            },
                            iterable.clone(),
                        ],
                    },
                })
                .collect();
            stmts.push(Statement::Loop { body });
            Ok(Statement::Seq { stmts })
        }
        // Each context expression is lowered against the bindings before
        // its target exists, so an opening is decided by the same rules
        // as a bare statement, and the body is lowered against the
        // handles the block binds, through the same branch rule as an
        // `if` body. A bound `open` handle becomes a `File` binding, so
        // its `read`, `readline` and `write` calls decide against the
        // opened path and mode; any other context expression leaves its
        // target as `Data`. The openings and the body are emitted as
        // statements in order, so every effect they carry reaches the
        // checker. Afterwards each target shadows as closed, so a later
        // statement cannot resolve it as a still-open file; a method
        // call or bare use on a closed handle stays opaque.
        // A `try` lowers to the checker's over-approximation: the body,
        // every handler body, the `else` body and the `finally` body
        // are all decided against the entry bindings, like the arms of
        // an `if`. Handler types are evaluated when the statement runs,
        // so one carrying an effect is rejected, and a handler name
        // binds nothing: the parts share no binding. A part that
        // assigns is rejected by `branch`, matching the `if` gate.
        // `try` with `except*` stays opaque: exception groups have no
        // handler-by-handler split.
        Stmt::Try(s) => {
            ensure!(
                !s.handlers.is_empty() || !s.finalbody.is_empty(),
                "bare try"
            );
            for handler in &s.handlers {
                let ast::ExceptHandler::ExceptHandler(handler) = handler;
                ensure!(handler.name.is_none(), "binding handler name");
                if let Some(t) = &handler.type_ {
                    ensure!(pure(&value(bindings, t)?), "effectful handler type");
                }
            }
            let mut body = branch(bindings, &s.body, in_loop)?;
            for handler in &s.handlers {
                let ast::ExceptHandler::ExceptHandler(handler) = handler;
                body.extend(branch(bindings, &handler.body, in_loop)?);
            }
            body.extend(branch(bindings, &s.orelse, in_loop)?);
            body.extend(branch(bindings, &s.finalbody, in_loop)?);
            Ok(Statement::Loop { body })
        }
        Stmt::With(block) => with_block(bindings, block, in_loop),
        Stmt::Assign(s) => {
            let [target] = s.targets.as_slice() else {
                bail!("multiple targets")
            };
            // An item assignment on a plain data container only
            // changes that container, so it decides through the one
            // generic `call_pure` rule over the container, the key
            // and the value, exactly as `del name[key]` and
            // `rows.append(v)` do; a read in any of the three
            // reaches the checker. The container binding is kept,
            // so a later use still resolves to it.
            if let Expr::Subscript(sub) = target
                && let Expr::Name(container) = sub.value.as_ref()
            {
                ensure!(
                    holds_data(bindings, container.id.as_str()),
                    "item assignment through a non-data container"
                );
                ensure!(
                    !matches!(sub.slice.as_ref(), Expr::Slice(_)),
                    "item assignment with a slice key"
                );
                // `update_shared` needs exactly two operands, so the
                // key and the value are one inner `call_pure`, as for
                // a mutator's arguments.
                let args = vec![
                    Value::Var {
                        name: container.id.to_string(),
                    },
                    Value::CallPure {
                        args: vec![value(bindings, &sub.slice)?, value(bindings, &s.value)?],
                    },
                ];
                return Ok(Statement::Assign {
                    var: container.id.to_string(),
                    expr: Value::CallPure { args },
                });
            }
            let var = name(target)?.to_owned();
            let expr = value(bindings, &s.value)?;
            record(bindings, &var, &s.value, &expr);
            Ok(Statement::Assign { var, expr })
        }
        // An annotated assignment with a value is an ordinary assignment.
        // Before Python 3.14, the annotation runs too, so it may contain
        // only expressions without effects. A bare annotation binds nothing.
        Stmt::AnnAssign(s) => {
            let Some(rhs) = s.value.as_deref() else {
                bail!("annotation without a value")
            };
            ensure!(is_type(&s.annotation), "unsupported Python annotation");
            let var = name(&s.target)?.to_owned();
            let expr = value(bindings, rhs)?;
            record(bindings, &var, rhs, &expr);
            Ok(Statement::Assign { var, expr })
        }
        // An augmented assignment reads the old value and then stores
        // the result of the operation. Every operator lowers through
        // the one generic `call_pure` rule over the old value and the
        // right-hand side, so the checker decides both sides' effects
        // and no per-operator semantics is written. The name's binding
        // is invalidated afterwards: the new value is not the old one.
        // An item assignment `name[key] op= value` decides the
        // container, the key and the right-hand side through the
        // same rule, and keeps the container binding.
        Stmt::AugAssign(s) => {
            if let Expr::Subscript(sub) = s.target.as_ref()
                && let Expr::Name(container) = sub.value.as_ref()
            {
                ensure!(
                    holds_data(bindings, container.id.as_str()),
                    "item assignment through a non-data container"
                );
                ensure!(
                    !matches!(sub.slice.as_ref(), Expr::Slice(_)),
                    "item assignment with a slice key"
                );
                // As for `d[k] = v`: the key and the value are one
                // inner `call_pure`, so `update_shared` fires.
                let args = vec![
                    Value::Var {
                        name: container.id.to_string(),
                    },
                    Value::CallPure {
                        args: vec![value(bindings, &sub.slice)?, value(bindings, &s.value)?],
                    },
                ];
                return Ok(Statement::Assign {
                    var: container.id.to_string(),
                    expr: Value::CallPure { args },
                });
            }
            let var = name(&s.target)?.to_owned();
            let expr = Value::CallPure {
                args: vec![Value::Var { name: var.clone() }, value(bindings, &s.value)?],
            };
            bindings.retain(|(name, _)| *name != var);
            bindings.insert(0, (var.clone(), Binding::Data));
            Ok(Statement::Assign { var, expr })
        }
        // `assert test` always evaluates the test; a message is
        // evaluated only when the test fails. Decide both parts through
        // the one generic `call_pure` rule, the same over-approximation
        // as the branches of an `if`.
        Stmt::Assert(s) => {
            let mut args = vec![value(bindings, &s.test)?];
            if let Some(msg) = s.msg.as_deref() {
                // Python prints the message when the test fails.
                args.push(Value::Stdout {
                    val: Box::new(value(bindings, msg)?),
                });
            }
            Ok(Statement::Expr {
                expr: Value::CallPure { args },
            })
        }
        // A `raise` evaluates its exception and then its cause, in that
        // order, before propagating. Both expressions lower through the
        // same generic `call_pure` rule as every other effectful
        // expression, so a read nested in either reaches the checker
        // and a bare `raise` decides nothing. A call of a built-in
        // exception is a constructor: only its arguments are evaluated.
        // Other calls stay on the ordinary call path, where they are
        // refused unless already modeled. Python prints an exception that
        // nothing catches, with its arguments and its cause, so the
        // values also flow to the output.
        Stmt::Raise(s) => {
            let mut args = Vec::new();
            if let Some(exc) = s.exc.as_deref() {
                args.push(raise_exception(bindings, exc)?);
            }
            if let Some(cause) = s.cause.as_deref() {
                args.push(value(bindings, cause)?);
            }
            let raised = Value::CallPure { args };
            Ok(Statement::Expr {
                expr: if s.exc.is_some() {
                    Value::Stdout {
                        val: Box::new(raised),
                    }
                } else {
                    raised
                },
            })
        }
        // `del name` removes a name binding; it touches no file. Drop
        // the binding so a later use of the name does not resolve to a
        // stale file handle or path. `del name[key]` removes one entry
        // from a plain data container, so it changes the object the
        // name refers to: lower it as an assignment of the one generic
        // `call_pure` rule over the old value and the key, exactly as
        // an in-place mutator does, so `update_shared` gives the key's
        // label to every other name of the object. A `del` inside
        // control flow stays opaque with the other assignments. A file
        // handle, a `Path`, a module or a nested receiver, or a slice
        // key, stays opaque, so no read in the receiver or the key is
        // dropped.
        Stmt::Delete(s) => {
            let [target] = s.targets.as_slice() else {
                bail!("multiple delete targets")
            };
            if let Expr::Subscript(sub) = target
                && let Expr::Name(container) = sub.value.as_ref()
            {
                ensure!(
                    holds_data(bindings, container.id.as_str()),
                    "delete through a non-data container"
                );
                ensure!(
                    !matches!(sub.slice.as_ref(), Expr::Slice(_)),
                    "delete with a slice key"
                );
                let key = value(bindings, &sub.slice)?;
                let name = container.id.to_string();
                return Ok(Statement::Assign {
                    var: name.clone(),
                    expr: Value::CallPure {
                        args: vec![Value::Var { name }, key],
                    },
                });
            }
            let var = name(target)?.to_owned();
            bindings.retain(|(name, _)| *name != var);
            Ok(Statement::Expr {
                expr: Value::LitOther,
            })
        }
        Stmt::Expr(s) => {
            // `rows.append(v)` is an assignment of the one generic
            // `call_pure` rule over the old value and the arguments, as
            // `rows += v` is. `update_shared` needs exactly two operands,
            // so more arguments are one inner `call_pure`.
            if let Some((receiver, args)) = mutator(stmt)
                && holds_data(bindings, &receiver.id)
            {
                let var = receiver.id.to_string();
                let mut args = args
                    .iter()
                    .map(|arg| value(bindings, arg))
                    .collect::<Result<Vec<_>>>()?;
                if args.len() > 1 {
                    args = vec![Value::CallPure { args }];
                }
                args.insert(0, Value::Var { name: var.clone() });
                return Ok(Statement::Assign {
                    var,
                    expr: Value::CallPure { args },
                });
            }
            Ok(Statement::Expr {
                expr: value(bindings, &s.value)?,
            })
        }
        Stmt::Import(s) => {
            let [alias] = s.names.as_slice() else {
                bail!("multiple imports")
            };
            ensure!(
                alias.asname.is_none() && MODULES.contains(&alias.name.as_str()),
                "unsupported module"
            );
            Ok(Statement::Import {
                module: alias.name.to_string(),
                names: vec![],
            })
        }
        Stmt::ImportFrom(s)
            if s.level.is_none_or(|level| level.to_u32() == 0)
                && let Some(module) = s.module.as_deref()
                && let [alias] = s.names.as_slice()
                && ((matches!((module, alias.name.as_str()), ("collections", "Counter"))
                    && alias.asname.is_none())
                    || (from_import(module, alias).is_some() && local_name(alias).is_some())) =>
        {
            if let Some((_, bound)) = from_import(module, alias)
                && let Some(local) = local_name(alias)
            {
                bindings.retain(|(name, _)| *name != local);
                bindings.insert(0, (local.to_owned(), bound));
            }
            Ok(Statement::Import {
                module: module.into(),
                names: vec![alias.name.to_string()],
            })
        }
        // `pass` carries no effect. `break`/`continue` steer only the
        // loop the checker already decides once, over-approximately,
        // so they change no decided effect inside a loop body and
        // lower the same way. Outside a loop body they are a CPython
        // syntax error, so they stay opaque.
        Stmt::Pass(_) => Ok(Statement::Expr {
            expr: Value::LitOther,
        }),
        // A `global` declaration names module-scope variables, which
        // is already the scope of every accepted statement: it binds
        // nothing and carries no effect, so it lowers like `pass`.
        // A `nonlocal` has no enclosing function scope at module
        // level, so CPython rejects it and it stays opaque.
        Stmt::Global(_) => Ok(Statement::Expr {
            expr: Value::LitOther,
        }),
        Stmt::Break(_) | Stmt::Continue(_) if in_loop => Ok(Statement::Expr {
            expr: Value::LitOther,
        }),
        _ => bail!("unsupported Python statement"),
    }
}

/// Lower the remaining `match` cases to nested `if` statements deciding
/// each case body in turn. A case with a guard, or a pattern that
/// binds a name, is refused: a guard can observe a capture, and a
/// capture would change what a later statement refers to, which the
/// checker's branch handling cannot represent.
fn match_cases(bindings: &Bindings, cases: &[ast::MatchCase], in_loop: bool) -> Result<Statement> {
    let Some((first, rest)) = cases.split_first() else {
        return Ok(Statement::Expr {
            expr: Value::LitOther,
        });
    };
    ensure!(first.guard.is_none(), "guarded match case");
    pure_pattern(bindings, &first.pattern)?;
    let else_body = match rest {
        [] => Vec::new(),
        _ => vec![match_cases(bindings, rest, in_loop)?],
    };
    Ok(Statement::If {
        then_body: branch(bindings, &first.body, in_loop)?,
        else_body,
    })
}

/// Whether a pattern can match without binding a name and without
/// consulting an effectful value. Value, singleton and nested
/// structural patterns qualify; any capture, wildcard binding or
/// mapping rest is refused.
fn pure_pattern(bindings: &Bindings, pattern: &ast::Pattern) -> Result<()> {
    match pattern {
        ast::Pattern::MatchValue(v) => {
            ensure!(
                !has_walrus(&v.value),
                "assignment expression in match pattern"
            );
            ensure!(pure(&value(bindings, &v.value)?), "effectful match pattern");
            Ok(())
        }
        ast::Pattern::MatchSingleton(_) => Ok(()),
        ast::Pattern::MatchSequence(s) => {
            for sub in &s.patterns {
                pure_pattern(bindings, sub)?;
            }
            Ok(())
        }
        ast::Pattern::MatchMapping(m) => {
            ensure!(m.rest.is_none(), "binding match pattern");
            for key in &m.keys {
                ensure!(!has_walrus(key), "assignment expression in match pattern");
                ensure!(pure(&value(bindings, key)?), "effectful match pattern");
            }
            for sub in &m.patterns {
                pure_pattern(bindings, sub)?;
            }
            Ok(())
        }
        ast::Pattern::MatchClass(c) => {
            ensure!(
                !has_walrus(&c.cls),
                "assignment expression in match pattern"
            );
            ensure!(pure(&value(bindings, &c.cls)?), "effectful match pattern");
            for sub in c.patterns.iter().chain(c.kwd_patterns.iter()) {
                pure_pattern(bindings, sub)?;
            }
            Ok(())
        }
        ast::Pattern::MatchStar(s) => {
            ensure!(s.name.is_none(), "binding match pattern");
            Ok(())
        }
        ast::Pattern::MatchAs(a) => {
            ensure!(a.name.is_none(), "binding match pattern");
            match &a.pattern {
                Some(inner) => pure_pattern(bindings, inner),
                None => Ok(()),
            }
        }
        ast::Pattern::MatchOr(o) => {
            for sub in &o.patterns {
                pure_pattern(bindings, sub)?;
            }
            Ok(())
        }
    }
}

/// Lower a control-flow branch against a copy of the bindings. The copy
/// keeps a binding made inside a branch from leaking out, and the
/// checker's `isAssign` gate rejects an assigning branch, so a branch
/// can only add effects, never change what a later path refers to.
fn branch(bindings: &Bindings, stmts: &[Stmt], in_loop: bool) -> Result<Vec<Statement>> {
    let mut local = bindings.clone();
    let mut out = Vec::new();
    for stmt in stmts.iter() {
        // The checker drops bindings across branches and iterations, so
        // an assignment inside a branch would not be seen by a later
        // statement; reject it here rather than emit a branch the
        // checker refuses.
        ensure!(
            !matches!(
                stmt,
                Stmt::Assign(_) | Stmt::AnnAssign(_) | Stmt::AugAssign(_) | Stmt::Delete(_)
            ) && mutator(stmt).is_none(),
            "assignment inside control flow"
        );
        out.push(statement(&mut local, stmt, in_loop)?);
    }
    Ok(out)
}

/// Does a lowered value carry no effect of its own? A value holding a
/// file open, a path or environment read, or a print can sit inside a
/// pure-looking wrapper, so the check recurses through every compound.
fn pure(v: &Value) -> bool {
    match v {
        Value::LitStr { .. } | Value::LitOther | Value::Var { .. } => true,
        Value::JoinPath { parts } => parts.iter().all(pure),
        Value::Binop { left, right } => pure(left) && pure(right),
        Value::CallPure { args } => args.iter().all(pure),
        _ => false,
    }
}

/// Whether an expression contains an assignment expression anywhere
/// inside it. The `pure` gates refuse a condition, iterable, match
/// subject or pattern holding one: lowering would drop the rebinding
/// while the lowered value stays `call_pure` over the value alone.
/// Walruses inside a generator target or a function body do not
/// rebind here, but a generator body and a lambda are opaque anyway,
/// so a plain syntactic scan is sound.
pub(super) fn has_walrus(expr: &Expr) -> bool {
    fn comp<'a>(
        mut generators: impl Iterator<Item = &'a ast::Comprehension>,
        parts: &[&Expr],
    ) -> bool {
        parts.iter().any(|p| expr_has(p))
            || generators
                .any(|g| expr_has(&g.target) || expr_has(&g.iter) || g.ifs.iter().any(expr_has))
    }
    fn expr_has(e: &Expr) -> bool {
        match e {
            Expr::NamedExpr(_) => true,
            Expr::BoolOp(o) => o.values.iter().any(expr_has),
            Expr::BinOp(o) => expr_has(&o.left) || expr_has(&o.right),
            Expr::UnaryOp(o) => expr_has(&o.operand),
            Expr::IfExp(o) => expr_has(&o.test) || expr_has(&o.body) || expr_has(&o.orelse),
            Expr::Dict(o) => o.keys.iter().flatten().chain(o.values.iter()).any(expr_has),
            Expr::Set(o) => o.elts.iter().any(expr_has),
            Expr::List(o) => o.elts.iter().any(expr_has),
            Expr::Tuple(o) => o.elts.iter().any(expr_has),
            Expr::Starred(o) => expr_has(&o.value),
            Expr::Subscript(o) => expr_has(&o.value) || expr_has(&o.slice),
            Expr::Slice(o) => {
                o.lower.as_deref().is_some_and(expr_has)
                    || o.upper.as_deref().is_some_and(expr_has)
                    || o.step.as_deref().is_some_and(expr_has)
            }
            Expr::Attribute(o) => expr_has(&o.value),
            Expr::Call(o) => {
                expr_has(&o.func)
                    || o.args.iter().any(expr_has)
                    || o.keywords.iter().any(|kw| expr_has(&kw.value))
            }
            Expr::JoinedStr(o) => o.values.iter().any(expr_has),
            Expr::FormattedValue(o) => {
                expr_has(&o.value) || o.format_spec.as_deref().is_some_and(expr_has)
            }
            Expr::ListComp(o) => comp(o.generators.iter(), &[&*o.elt]),
            Expr::SetComp(o) => comp(o.generators.iter(), &[&*o.elt]),
            Expr::GeneratorExp(o) => comp(o.generators.iter(), &[&*o.elt]),
            Expr::DictComp(o) => comp(o.generators.iter(), &[&*o.key, &*o.value]),
            Expr::Lambda(o) => {
                o.args
                    .posonlyargs
                    .iter()
                    .any(|a| a.default.as_deref().is_some_and(expr_has))
                    || o.args
                        .args
                        .iter()
                        .any(|a| a.default.as_deref().is_some_and(expr_has))
                    || o.args
                        .kwonlyargs
                        .iter()
                        .any(|a| a.default.as_deref().is_some_and(expr_has))
                    || expr_has(&o.body)
            }
            Expr::Await(o) => expr_has(&o.value),
            Expr::Yield(o) => o.value.as_deref().is_some_and(expr_has),
            Expr::YieldFrom(o) => expr_has(&o.value),
            Expr::Compare(o) => expr_has(&o.left) || o.comparators.iter().any(expr_has),
            Expr::Constant(_) | Expr::Name(_) => false,
        }
    }
    expr_has(expr)
}

fn positive_integer(expr: &Expr) -> bool {
    matches!(expr, Expr::Constant(c) if matches!(&c.value, Constant::Int(n) if *n > 0.into()))
}

/// The built-in exception classes. Calling one has no effect other than
/// the effects of its arguments.
const EXCEPTIONS: &[&str] = &[
    "ArithmeticError",
    "AssertionError",
    "AttributeError",
    "BaseException",
    "BaseExceptionGroup",
    "BlockingIOError",
    "BrokenPipeError",
    "BufferError",
    "BytesWarning",
    "ChildProcessError",
    "ConnectionAbortedError",
    "ConnectionError",
    "ConnectionRefusedError",
    "ConnectionResetError",
    "DeprecationWarning",
    "EOFError",
    "EnvironmentError",
    "Exception",
    "ExceptionGroup",
    "FileExistsError",
    "FileNotFoundError",
    "FloatingPointError",
    "FutureWarning",
    "GeneratorExit",
    "IOError",
    "ImportError",
    "ImportWarning",
    "IndentationError",
    "IndexError",
    "InterruptedError",
    "IsADirectoryError",
    "KeyError",
    "KeyboardInterrupt",
    "LookupError",
    "MemoryError",
    "ModuleNotFoundError",
    "NameError",
    "NotADirectoryError",
    "NotImplementedError",
    "OSError",
    "OverflowError",
    "PendingDeprecationWarning",
    "PermissionError",
    "ProcessLookupError",
    "RecursionError",
    "ReferenceError",
    "ResourceWarning",
    "RuntimeError",
    "RuntimeWarning",
    "StopAsyncIteration",
    "StopIteration",
    "SyntaxError",
    "SyntaxWarning",
    "SystemError",
    "SystemExit",
    "TabError",
    "TimeoutError",
    "TypeError",
    "UnboundLocalError",
    "UnicodeDecodeError",
    "UnicodeEncodeError",
    "UnicodeError",
    "UnicodeTranslateError",
    "UnicodeWarning",
    "UserWarning",
    "ValueError",
    "Warning",
    "ZeroDivisionError",
];

/// Lower the exception expression of a `raise`. A call the ordinary
/// lowering models keeps its full semantics. A call of a built-in
/// exception that the program does not bind again is a constructor:
/// only its arguments are decided. Other calls, such as `exec(…)`, can
/// run any code, so they stay refused.
fn raise_exception(bindings: &Bindings, exc: &Expr) -> Result<Value> {
    match value(bindings, exc) {
        Ok(lower) => Ok(lower),
        Err(_)
            if let Expr::Call(call) = exc
                && call.keywords.is_empty()
                && let Expr::Name(class) = call.func.as_ref()
                && EXCEPTIONS.contains(&class.id.as_str())
                && !bindings.iter().any(|(n, _)| n == class.id.as_str()) =>
        {
            Ok(Value::CallPure {
                args: call
                    .args
                    .iter()
                    .map(|arg| value(bindings, arg))
                    .collect::<Result<Vec<_>>>()?,
            })
        }
        Err(err) => Err(err),
    }
}

/// The string a key spells, when it is a string literal or a
/// concatenation of string literals. Mirrors the Lean frontend's
/// `constStr` for the `os.environ` gate, which decides the entry
/// only by its constant name.
fn const_str(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Constant(c) => match &c.value {
            Constant::Str(v) => Some(v.clone()),
            _ => None,
        },
        Expr::BinOp(b) if b.op == ast::Operator::Add => {
            Some(format!("{}{}", const_str(&b.left)?, const_str(&b.right)?))
        }
        _ => None,
    }
}

pub(super) fn value(bindings: &Bindings, expr: &Expr) -> Result<Value> {
    match expr {
        Expr::Constant(c) => match &c.value {
            Constant::Str(v) => Ok(Value::LitStr { v: v.clone() }),
            // A float or complex constant carries no effect of its
            // own, exactly as an int, bool or None: the value is
            // fixed by the source, so it lowers to the same
            // `lit_other` the Lean frontend gives every constant.
            Constant::Int(_)
            | Constant::Bool(_)
            | Constant::None
            | Constant::Float(_)
            | Constant::Complex { .. } => Ok(Value::LitOther),
            _ => bail!("unsupported Python literal"),
        },
        // An assignment expression decides its value through the one
        // generic `call_pure` rule, exactly as `assert` and an augmented
        // assignment do. The target binds nothing, and
        // `reused_target` refuses any other use of its name. The
        // `pure` gates below refuse it in conditions, iterables, match
        // subjects and patterns, where a rebinding would be dropped.
        Expr::NamedExpr(named) => Ok(Value::CallPure {
            args: vec![value(bindings, &named.value)?],
        }),
        Expr::Name(_) => {
            let id = name(expr)?;
            ensure!(
                !matches!(lookup(bindings, id), Some(Binding::Closed)),
                "use of a closed file handle"
            );
            // A module is not data: `os.replace(a, b)` renames a file, but
            // it has the form of the string method `replace`. A name
            // bound by a `from` import is not a value either, so a
            // bare use of it stays opaque.
            ensure!(
                !MODULES.contains(&id)
                    && !matches!(
                        lookup(bindings, id),
                        Some(Binding::ModuleFn { .. } | Binding::PathMod | Binding::PathCls)
                    ),
                "module used as a value"
            );
            Ok(Value::Var {
                name: id.to_owned(),
            })
        }
        Expr::ListComp(list) => generators::projection(list)
            .or_else(|_| comprehension(&list.generators, &[&*list.elt])),
        Expr::SetComp(set) => {
            // The fixed first-field prefix projection keeps its narrow
            // shape; every other set comprehension decides its
            // generators and element through the generic rule.
            generators::prefix_source(&set.elt, &set.generators)
                .and_then(|source| {
                    Ok(Value::CallPure {
                        args: vec![Value::Var {
                            name: name(source)?.to_owned(),
                        }],
                    })
                })
                .or_else(|_| comprehension(&set.generators, &[&*set.elt]))
        }
        // A dictionary literal is data: every key and value is decided
        // through the generic `call_pure` rule, exactly as a list,
        // tuple or set literal decides its elements. A literal string
        // key with a `Path(...).read_text()` value (optionally
        // `.strip()`-ed) still uses the report-dict gate above, which
        // requires every field to be a text read; any other shape —
        // a non-literal key, a `**` unpacking, a non-text value — is
        // decided through `call_pure`, so a read in any key or value
        // reaches the checker. An empty literal decides nothing. The
        // report gate runs first because `text_fields` rejects a
        // non-text value, and the generic rule must not widen it: a
        // report dict keeps its exact read shape only when every
        // field qualifies.
        Expr::Dict(dict) => {
            if !dict.keys.is_empty()
                && dict.keys.iter().all(|key| {
                    matches!(key, Some(Expr::Constant(c)) if matches!(&c.value, Constant::Str(_)))
                })
                && dict
                    .values
                    .iter()
                    .all(reports::is_text_field)
            {
                reports::text_fields(dict)
            } else {
                Ok(Value::CallPure {
                    args: dict
                        .keys
                        .iter()
                        .flatten()
                        .chain(dict.values.iter())
                        .map(|part| value(bindings, part))
                        .collect::<Result<Vec<_>>>()?,
                })
            }
        }
        // A starred element unpacks a value into its enclosing list,
        // tuple, set or call: the unpacking carries no effect of its
        // own, so only the unpacked value decides, through the one
        // generic `call_pure` rule, exactly as a plain element does.
        // The pure gate at the `if`/`while`/`for` sites still rejects
        // a guard or iterable carrying a read through a starred value.
        Expr::Starred(starred) => Ok(Value::CallPure {
            args: vec![value(bindings, &starred.value)?],
        }),
        // A general comparison decides every operand through the generic
        // `call_pure` rule, exactly as an `Eq` byte comparison and as
        // boolean and ternary choices do: the checker does not need the
        // comparison outcome, only that each operand's effects are
        // decided. The `pure` gate at the `if`/`while`/`for` sites
        // still rejects a guard or iterable carrying a read. Chained
        // comparisons decide each side once, in order.
        Expr::Compare(cmp) => {
            let mut args = vec![value(bindings, &cmp.left)?];
            for comparator in &cmp.comparators {
                args.push(value(bindings, comparator)?);
            }
            Ok(Value::CallPure { args })
        }
        // A `set(...) - set(...)` difference keeps the line-set
        // reduction, which reads each source through its own gate;
        // any other subtraction decides both operands through the
        // generic `call_pure` rule below.
        Expr::BinOp(b)
            if b.op == ast::Operator::Sub && is_set_call(&b.left) && is_set_call(&b.right) =>
        {
            Ok(Value::CallPure {
                args: vec![reports::line_set(&b.left)?, reports::line_set(&b.right)?],
            })
        }
        // `and`/`or` evaluate only until the deciding operand, so
        // lowering every operand to one `call_pure` decides a
        // superset: each operand's effects and taint are kept, and
        // the checker's `call_pure` rule unions them all.
        Expr::BoolOp(bool_op) => Ok(Value::CallPure {
            args: bool_op
                .values
                .iter()
                .map(|v| value(bindings, v))
                .collect::<Result<Vec<_>>>()?,
        }),
        // A conditional expression takes one branch, but which one
        // the test picks is not decided here; deciding both branches
        // (and the test) as a `call_pure` keeps every effect either
        // branch could perform.
        Expr::IfExp(if_exp) => Ok(Value::CallPure {
            args: vec![
                value(bindings, &if_exp.body)?,
                value(bindings, &if_exp.orelse)?,
                value(bindings, &if_exp.test)?,
            ],
        }),
        // `not`, unary `+`/`-` and `~` change only the value, not the
        // effects or taint of their operand, so the operand alone,
        // wrapped as a `call_pure`, carries exactly what the checker
        // must decide.
        Expr::UnaryOp(unary) => Ok(Value::CallPure {
            args: vec![value(bindings, &unary.operand)?],
        }),
        Expr::DictComp(dict) => comprehension(
            &dict.generators,
            &[&*dict.key, &*dict.value],
        ),
        Expr::GeneratorExp(gen_exp) => comprehension(
            &gen_exp.generators,
            &[&*gen_exp.elt],
        ),
        Expr::Call(call) => function(bindings, call),
        // A collection literal is data: every element is decided
        // through the generic `call_pure` rule, so a literal carrying a
        // file read in an iterable still names that read. An empty
        // literal decides nothing.
        Expr::List(list) => collection_literal(bindings, &list.elts),
        Expr::Tuple(tuple) => collection_literal(bindings, &tuple.elts),
        Expr::Set(set) => collection_literal(bindings, &set.elts),
        Expr::BinOp(b) if b.op == ast::Operator::Add => Ok(Value::Binop {
            left: boxed(bindings, &b.left)?,
            right: boxed(bindings, &b.right)?,
        }),
        // `Path('d') / 'f'` joins path components. The checker folds the
        // parts only when every one is determined, and rejects a part
        // that is absolute or undetermined, so chained joins stay sound.
        Expr::BinOp(b) if b.op == ast::Operator::Div => join_parts(bindings, &b.left, &b.right),
        // An f-string lowers to a `call_pure` over its parts, exactly as
        // the Lean frontend lowers `JoinedStr`. A `FormattedValue` keeps
        // only its value when it has no format spec; the `!s`/`!r`/`!a`
        // conversions are plain stringification, which the semantics does
        // not model. A format spec is an evaluated expression, so when
        // one is present the value and the spec both decide through the
        // one generic `call_pure` rule: a nested interpolation inside
        // the spec can read, exactly like the value itself. Only the
        // parts carry reads and taint; the literal pieces have none.
        Expr::JoinedStr(joined) => Ok(Value::CallPure {
            args: joined
                .values
                .iter()
                .map(|v| value(bindings, v))
                .collect::<Result<Vec<_>>>()?,
        }),
        Expr::FormattedValue(fv) if fv.format_spec.is_none() => Ok(value(bindings, &fv.value)?),
        Expr::FormattedValue(fv) => {
            let Some(spec) = &fv.format_spec else {
                bail!("unsupported Python expression")
            };
            Ok(Value::CallPure {
                args: vec![value(bindings, &fv.value)?, value(bindings, spec)?],
            })
        }
        // A `count` floor division keeps its own gate: the divisor
        // must be a positive integer literal, and the count call
        // itself is lowered in its place.
        Expr::BinOp(b)
            if b.op == ast::Operator::FloorDiv
                && is_count_call(&b.left)
                && positive_integer(&b.right) =>
        {
            Ok(Value::CallPure {
                args: vec![value(bindings, &b.left)?, Value::LitOther],
            })
        }
        // Any other binary operation except floor division decides
        // both operands through the one generic `call_pure` rule,
        // exactly as a comparison or an augmented assignment does:
        // the checker needs each operand's effects, not the
        // operation's result, and the `pure` gate at the
        // `if`/`while`/`for` sites still rejects a guard or
        // iterable carrying a read. `+` keeps its string-concatenation
        // lowering and `/` the path join above. Floor division other
        // than the `count` gate above stays opaque: only the count
        // report decides a `//`, and its divisor must be a positive
        // integer literal.
        Expr::BinOp(b) if b.op != ast::Operator::FloorDiv => Ok(Value::CallPure {
            args: vec![value(bindings, &b.left)?, value(bindings, &b.right)?],
        }),
        Expr::Subscript(s) => {
            // `os.environ[key]` reads one environment entry, exactly
            // as `os.getenv(key)` does: the checker needs the
            // constant name, and a key it cannot determine stays
            // opaque. A slice on `os.environ` stays refused by the
            // same constant-key gate. Every other subscript only
            // selects a value: the container and the key decide
            // through the generic `call_pure` rule, as for a
            // comparison, so a read in either reaches the checker.
            // A slice decides the container and each present bound
            // through the same rule, in order; an absent bound
            // contributes nothing.
            if let Expr::Attribute(attr) = s.value.as_ref()
                && attr.attr.as_str() == "environ"
                && let Expr::Name(module) = attr.value.as_ref()
                && module.id.as_str() == "os"
                && let Some(key) = const_str(&s.slice)
            {
                return Ok(Value::EnvRead {
                    key: Box::new(Value::LitStr { v: key }),
                });
            }
            if let Expr::Slice(slice) = s.slice.as_ref() {
                let mut args = vec![value(bindings, &s.value)?];
                for bound in [&slice.lower, &slice.upper, &slice.step].into_iter().flatten() {
                    args.push(value(bindings, bound)?);
                }
                return Ok(Value::CallPure { args });
            }
            Ok(Value::CallPure {
                args: vec![value(bindings, &s.value)?, value(bindings, &s.slice)?],
            })
        }
        _ => bail!("unsupported Python expression"),
    }
}

/// Decide a comprehension through the one generic `call_pure` rule,
/// when every free name in its iterables, filters and output parts
/// is a target bound by an earlier generator. A name read from the
/// enclosing scope would be decided against a stale or unknown
/// value, so such a comprehension stays opaque, as do the
/// specialised `projection` and `prefix_source` gates, which run
/// first. Each generator lowers in turn against the bindings
/// accumulated from the earlier targets, so a read in any part
/// reaches the checker and a target shadows the outer binding
/// only inside the comprehension.
fn comprehension(generators: &[ast::Comprehension], parts: &[&Expr]) -> Result<Value> {
    let mut local: Bindings = Vec::new();
    let mut args = Vec::new();
    for clause in generators {
        ensure!(!clause.is_async, "async comprehension");
        let mut targets = Vec::new();
        target_names(&clause.target, &mut targets);
        ensure!(
            !targets.is_empty()
                && targets
                    .iter()
                    .all(|target| identifier(target, true).is_ok())
                && targets
                    .iter()
                    .collect::<std::collections::HashSet<_>>()
                    .len()
                    == targets.len(),
            "unsupported comprehension target"
        );
        args.push(closed_value(&local, &clause.iter)?);
        for cond in &clause.ifs {
            args.push(closed_value(&local, cond)?);
        }
        for target in targets {
            local.insert(0, (target, Binding::Data));
        }
    }
    for part in parts {
        args.push(closed_value(&local, part)?);
    }
    Ok(Value::CallPure { args })
}

/// Lower an expression that may mention only the names bound by
/// earlier comprehension targets (plus constants and builtins).
/// An unbound name, or one bound by the enclosing scope, stays
/// opaque: the comprehension rule decides no stale outer value.
fn closed_value(bindings: &Bindings, expr: &Expr) -> Result<Value> {
    fn closed(expr: &Expr, bound: &[&str]) -> Result<()> {
        match expr {
            Expr::Name(n) if n.ctx == ast::ExprContext::Load => {
                ensure!(
                    bound.contains(&n.id.as_str())
                        || MODULES.contains(&n.id.as_str())
                        || is_fixed_call_name(&n.id)
                        || value_only_arity(&n.id).is_some()
                        || matches!(
                            n.id.as_str(),
                            "abs"
                                | "repr"
                                | "chr"
                                | "ord"
                                | "hex"
                                | "oct"
                                | "bin"
                                | "type"
                                | "hash"
                                | "callable"
                                | "id"
                                | "open"
                        ),
                    "free name in comprehension"
                );
                Ok(())
            }
            Expr::Name(_) | Expr::Constant(_) => Ok(()),
            Expr::Lambda(_) => bail!("lambda in comprehension"),
            Expr::ListComp(o) => comp(o.generators.iter(), &[&*o.elt]),
            Expr::SetComp(o) => comp(o.generators.iter(), &[&*o.elt]),
            Expr::GeneratorExp(o) => comp(o.generators.iter(), &[&*o.elt]),
            Expr::DictComp(o) => comp(o.generators.iter(), &[&*o.key, &*o.value]),
            Expr::Call(o) if matches!(o.func.as_ref(), Expr::Attribute(attr) if attr.attr.as_str() == "read") =>
            {
                // A `.read()` call in a comprehension is a read
                // in its own right, which the specialised gates
                // keep refusing in iterables and filters.
                bail!("read in comprehension")
            }
            Expr::Call(o) => {
                // `open` reads a file only in read mode; a
                // writable open inside a comprehension decides
                // nothing, so the specialised gates keep
                // refusing it.
                if name(&o.func).is_ok_and(|n| n == "open")
                    && (o.keywords.iter().any(|kw| {
                        kw.arg.as_deref() == Some("mode")
                            && !matches!(&kw.value, Expr::Constant(c)
                                if matches!(&c.value, Constant::Str(s) if s == "r" || s == "rb"))
                    }) || matches!(
                        o.args.get(1),
                        Some(Expr::Constant(c))
                            if !matches!(&c.value, Constant::Str(s) if s == "r" || s == "rb")
                    ))
                {
                    bail!("non-read open in comprehension");
                }
                children(expr)
                    .into_iter()
                    .try_for_each(|child| closed(child, bound))
            }
            _ => children(expr)
                .into_iter()
                .try_for_each(|child| closed(child, bound)),
        }
    }
    fn comp<'a>(
        generators: impl Iterator<Item = &'a ast::Comprehension>,
        parts: &[&Expr],
    ) -> Result<()> {
        let mut bound: Vec<String> = Vec::new();
        for clause in generators {
            if clause.is_async {
                bail!("async comprehension");
            }
            let names: Vec<&str> = bound.iter().map(String::as_str).collect();
            closed(&clause.iter, &names)?;
            for cond in &clause.ifs {
                closed(cond, &names)?;
            }
            let mut targets: Vec<String> = Vec::new();
            target_names(&clause.target, &mut targets);
            if targets.is_empty()
                || !targets.iter().all(|t| identifier(t, true).is_ok())
                || targets
                    .iter()
                    .collect::<std::collections::HashSet<_>>()
                    .len()
                    != targets.len()
            {
                bail!("unsupported comprehension target");
            }
            bound.extend(targets);
        }
        let names: Vec<&str> = bound.iter().map(String::as_str).collect();
        parts.iter().try_for_each(|part| closed(part, &names))
    }
    fn children(expr: &Expr) -> Vec<&Expr> {
        use ast::*;
        match expr {
            Expr::BoolOp(o) => o.values.iter().collect(),
            Expr::BinOp(o) => vec![&*o.left, &*o.right],
            Expr::UnaryOp(o) => vec![&*o.operand],
            Expr::IfExp(o) => vec![&*o.test, &*o.body, &*o.orelse],
            Expr::Dict(o) => o.keys.iter().flatten().chain(o.values.iter()).collect(),
            Expr::Set(o) => o.elts.iter().collect(),
            Expr::List(o) => o.elts.iter().collect(),
            Expr::Tuple(o) => o.elts.iter().collect(),
            Expr::Starred(o) => vec![&*o.value],
            Expr::Subscript(o) => vec![&*o.value, &*o.slice],
            Expr::Slice(o) => [&o.lower, &o.upper, &o.step]
                .into_iter()
                .flatten()
                .map(|b| &**b)
                .collect(),
            Expr::Attribute(o) => vec![&*o.value],
            Expr::Call(o) => o
                .args
                .iter()
                .chain(o.keywords.iter().map(|kw| &kw.value))
                .chain(std::iter::once(&*o.func))
                .collect::<Vec<_>>(),
            Expr::JoinedStr(o) => o.values.iter().collect(),
            Expr::FormattedValue(o) => {
                let mut v = vec![&*o.value];
                if let Some(spec) = &o.format_spec {
                    v.push(&**spec);
                }
                v
            }
            Expr::Compare(o) => std::iter::once(&*o.left)
                .chain(o.comparators.iter())
                .collect(),
            Expr::NamedExpr(o) => vec![&*o.value],
            Expr::Await(o) => vec![&*o.value],
            Expr::Yield(o) => o.value.as_deref().into_iter().collect(),
            Expr::YieldFrom(o) => vec![&*o.value],
            _ => Vec::new(),
        }
    }
    let bound: Vec<&str> = bindings.iter().map(|(name, _)| name.as_str()).collect();
    closed(expr, &bound)?;
    value(bindings, expr)
}

fn function(bindings: &Bindings, call: &ast::ExprCall) -> Result<Value> {
    let args = call.args.as_slice();
    let keywords = call.keywords.as_slice();
    if let Expr::Attribute(attr) = call.func.as_ref() {
        if csv::is_reader(&call.func) {
            let [file] = args else {
                bail!("expected one CSV file")
            };
            return csv::reader(file, keywords);
        }
        return method(bindings, attr, args, keywords);
    }
    // A bare name bound by a `from` import lowers exactly as its
    // qualified form (`from os import getenv` is `os.getenv`). The
    // CSV reader keeps its own gate, which takes only a file input.
    if csv::is_reader_bound(&call.func, bindings) {
        let [file] = args else {
            bail!("expected one CSV file")
        };
        return csv::reader(file, keywords);
    }
    if let Some((module, fname)) = module_fn(bindings, name(&call.func)?) {
        return module_function(bindings, module, fname, args, keywords);
    }
    match (name(&call.func)?, args, keywords) {
        ("Counter", [input], []) => reports::counter(input),
        // A `Path` construction in value position lowers to its single
        // argument, so `p = Path('a')` can be recorded as a bound path
        // value and later `p.read_text()` reaches the checker.
        ("Path", [path], []) if !is_path_cls(bindings, "Path") => value(bindings, path),
        (fname, [path], []) if is_path_cls(bindings, fname) => value(bindings, path),
        // Interpreter version metadata is independent of workspace inputs.
        // Keep this exception local to print, outside general attribute lookup.
        ("print", [Expr::Attribute(attr)], [])
            if matches!(attr.attr.as_str(), "version" | "version_info")
                && name(&attr.value)? == "sys" =>
        {
            Ok(Value::Stdout {
                val: Box::new(Value::CallPure { args: vec![] }),
            })
        }
        // A lone column with no keyword keeps its bare value; every
        // other print form joins its columns through `call_pure`.
        ("print", [column], []) => Ok(Value::Stdout {
            val: boxed(bindings, column)?,
        }),
        ("print", _, _) => labelled_print(bindings, args, keywords),
        ("open", _, _) => open_call(bindings, args, keywords),
        ("sorted", [set @ Expr::Call(inner)], [])
            if matches!(&*inner.func, Expr::Name(n) if n.id.as_str() == "set")
                && inner.keywords.is_empty()
                && matches!(inner.args.as_slice(), [Expr::Name(_) | Expr::Call(_)]) =>
        {
            Ok(Value::CallPure {
                args: vec![reports::line_set(set)?],
            })
        }
        // `sorted(iterable, reverse=<bool literal>)` only changes the
        // order of the result, not which values it is built from, so
        // the iterable decides through the generic `call_pure` rule
        // and the flag through the same rule, as a constant. A
        // non-literal flag, a `key=`, or any other keyword stays
        // opaque below, as does `reverse` on `min`/`max`. A `set(...)`
        // iterable keeps the line-set gate above, so it stays opaque
        // here too.
        ("sorted", [input], [kw])
            if kw.arg.as_deref() == Some("reverse")
                && matches!(&kw.value, Expr::Constant(c) if matches!(c.value, Constant::Bool(_)))
                && !matches!(input, Expr::Call(inner) if matches!(&*inner.func, Expr::Name(n) if n.id.as_str() == "set")) =>
        {
            Ok(Value::CallPure {
                args: vec![value(bindings, input)?, value(bindings, &kw.value)?],
            })
        }
        // `dict(name=value, ...)` with only named arguments builds a
        // mapping from those values: each value decides through the
        // generic `call_pure` rule, and a key name is not a value.
        // A positional argument, a `**` unpacking or a duplicate
        // name stays opaque below, as in a dict literal's own gate.
        ("dict", [], kws) if !kws.is_empty() => {
            let mut seen: Vec<&str> = Vec::with_capacity(kws.len());
            let mut lowered = Vec::with_capacity(kws.len());
            for kw in kws {
                let Some(key) = kw.arg.as_deref() else {
                    bail!("unsupported dict keyword")
                };
                // `fromkeys` is a reserved `dict` keyword with its
                // own iterable-plus-value form, not a mapping key.
                ensure!(
                    key != "fromkeys" && !seen.contains(&key),
                    "unsupported dict keyword"
                );
                seen.push(key);
                lowered.push(value(bindings, &kw.value)?);
            }
            Ok(Value::CallPure { args: lowered })
        }
        // `format(value, spec)` renders a value with a format spec:
        // both inputs decide through the generic `call_pure` rule,
        // as for an f-string's parts. One argument (the bare
        // `str(value)`) is decided by the rule above; a third
        // argument stays opaque below.
        ("format", [v, spec], []) => Ok(Value::CallPure {
            args: vec![value(bindings, v)?, value(bindings, spec)?],
        }),
        // `range` bounds are values only: lowering each through the
        // generic `call_pure` rule decides any read they carry, and the
        // `pure` gate at the `for` site rejects one. Keywords and
        // extra arguments stay opaque below.
        ("range", bounds @ [..], []) if !bounds.is_empty() && bounds.len() <= 3 => {
            Ok(Value::CallPure {
                args: bounds
                    .iter()
                    .map(|bound| value(bindings, bound))
                    .collect::<Result<Vec<_>>>()?,
            })
        }
        (op @ ("sum" | "all" | "any" | "set"), [Expr::GeneratorExp(generator)], []) => {
            generators::reduction(op, generator)
                .or_else(|_| comprehension(&generator.generators, &[&*generator.elt]))
        }
        // Multi-argument, value-only builtins carry no effect of
        // their own: every argument decides through the one generic
        // `call_pure` rule, exactly as the single-argument forms
        // do, so a read in any argument reaches the checker.
        // `isinstance` and `issubclass` test only their first
        // arguments against type arguments, so every argument after
        // the first must stay a type shape: a read smuggled in a
        // class argument would otherwise lower as a plain variable
        // and hide behind the gate. The
        // arity table is the only other per-name fact; an argument
        // count outside it, a keyword, or a name the earlier arms
        // claim with a narrower shape stays opaque below. After
        // the generator reduction, so `sum`/`all`/`any`/`set` over
        // a generator keep their line-reduction gate.
        (name, args, []) if value_only_arity_ok(name, args.len()) => {
            ensure!(
                name != "getattr" || public_attribute(&args[1]),
                "expected a literal public attribute name"
            );
            let mut lowered = Vec::with_capacity(args.len());
            for (index, arg) in args.iter().enumerate() {
                lowered.push(
                    if matches!(name, "isinstance" | "issubclass") && index > 0 {
                        type_value(arg)?
                    } else if name == "input" && !matches!(arg, Expr::Constant(_)) {
                        // `input` prints its prompt.
                        Value::Stdout {
                            val: Box::new(value(bindings, arg)?),
                        }
                    } else {
                        value(bindings, arg)?
                    },
                );
            }
            Ok(Value::CallPure { args: lowered })
        }
        // Single-argument, value-only builtins carry no effect of
        // their own: only the operand's effects reach the checker,
        // through the one generic `call_pure` rule. A second
        // argument names a base, digit count, default, encoding or
        // real/imaginary part that is not modeled, and keywords
        // stay unmodeled too, so those forms stay opaque below.
        // After the generator reduction above, so a `set(genexp)`
        // keeps its field-shape gate; after the CSV and line-set
        // rules, so those keep their own lowering.
        (
            "len" | "str" | "int" | "repr" | "sorted" | "abs" | "float" | "bool" | "round" | "chr"
            | "ord" | "hex" | "oct" | "bin" | "type" | "hash" | "callable" | "id" | "tuple"
            | "frozenset" | "bytes" | "bytearray" | "dict" | "complex",
            [v],
            [],
        ) => Ok(Value::CallPure {
            args: vec![value(bindings, v)?],
        }),
        ("map" | "filter", [callback, input], []) => reductions::mapped(callback, input),
        ("list", [input @ Expr::Call(inner)], []) if csv::is_reader(&inner.func) => {
            Ok(Value::CallPure {
                args: vec![value(bindings, input)?],
            })
        }
        // A `list`/`set` of a plain name or a bare `open` keeps the
        // narrow data-source shape; every other operand is a
        // value-only conversion through the generic rule above.
        ("list" | "set", [input], []) => {
            // A plain name or a bare `open` keeps the narrow
            // data-source shape; every other operand is a value-only
            // conversion through the generic rule.
            let bare_open = matches!(
                input,
                Expr::Call(call)
                    if matches!(call.func.as_ref(), Expr::Name(n) if n.id.as_str() == "open")
            );
            if matches!(input, Expr::Name(_)) || bare_open {
                reductions::transform(input)
            } else {
                Ok(Value::CallPure {
                    args: vec![value(bindings, input)?],
                })
            }
        }
        ("sum", [input], []) => reductions::transform(input),
        (op @ ("min" | "max" | "sorted"), [input], [kw]) if kw.arg.as_deref() == Some("key") => {
            reductions::keyed(op, input, &kw.value)
        }
        // Keyword-only value arguments on pure builtins: `reverse`
        // on `sorted`, `start` on `sum` and `enumerate`, `strict`
        // on `zip`, and `ndigits` on `round`, plus `base` on
        // `int` and `encoding`/`errors` on `str`, `bytes` and
        // `bytearray`. A keyword value is an ordinary value
        // expression, so it decides through the one generic
        // `call_pure` rule alongside the positional arguments,
        // exactly as the positional forms do — a read in any of
        // them reaches the checker. Only the listed keywords of
        // each builtin are accepted: `reverse` on `min`/`max`
        // and any other keyword (a `key` combined with `reverse`,
        // a `start` on `sorted`, a `default` on `min`) stays
        // opaque below. `encoding` and `errors` travel together
        // on the decoding conversions, so the pair decides as
        // one keyword form. A duplicate keyword is a parse error
        // in Python itself, and a `**` unpacking carries no name
        // here. `key=` above keeps its narrower gate, so the
        // keyword-value rule never claims a key. The `sorted`
        // arm above owns `reverse` as a bool literal; a
        // non-literal flag and a `set(...)` iterable fall through
        // to it, and this arm takes the non-literal flag only.
        (name, args, keywords) if !keywords.is_empty() && !is_set_input(name, args) => {
            let lowered = keyword_values(bindings, name, args, keywords)?;
            Ok(Value::CallPure { args: lowered })
        }
        _ => bail!("unsupported Python call"),
    }
}

/// The keyword-only value arguments a pure builtin accepts, as a
/// `(builtin, keywords, positional count)` form: each value carries
/// no effect of its own beyond the value expression it names. Every
/// other pairing stays opaque, so this table is the only per-name
/// fact for keyword forms, exactly as the arity table is for
/// positional ones. `zip` alone takes no positional, as in its
/// arity range; the others name the keyword's own argument. The
/// decoding conversions take `encoding` alone or with `errors`,
/// in either order, so the pair is one form; `bytes`/`bytearray`
/// with no positional argument encode a constant source instead,
/// which is the same value rule over the keyword values alone.
fn keyword_values(
    bindings: &Bindings,
    name: &str,
    args: &[Expr],
    keywords: &[ast::Keyword],
) -> Result<Vec<Value>> {
    let names: Vec<Option<&str>> = keywords.iter().map(|kw| kw.arg.as_deref()).collect();
    let ok = matches!(
        (name, names.as_slice(), args.len()),
        ("sorted", [Some("reverse")], 1..)
            | ("sum", [Some("start")], 1..)
            | ("enumerate", [Some("start")], 1..)
            | ("zip", [Some("strict")], _)
            | ("round", [Some("ndigits")], 1..)
            // `pow` names its third argument `mod` only with
            // exactly two positionals: the three-argument form
            // rejects a `mod` keyword in CPython, and one
            // positional misses the required exponent. `min` and
            // `max` name a `default` only over one positional
            // iterable: multiple positionals reject `default` in
            // CPython.
            | ("pow", [Some("mod")], 2)
            | ("min" | "max", [Some("default")], 1)
            | ("int", [Some("base")], 1)
            | ("str", [Some("encoding")], 1)
            | (
                "str",
                [Some("encoding"), Some("errors")] | [Some("errors"), Some("encoding")],
                1
            )
            | ("bytes" | "bytearray", [Some("encoding")], 0..=1)
            | (
                "bytes" | "bytearray",
                [Some("encoding"), Some("errors")] | [Some("errors"), Some("encoding")],
                0..=1
            )
    );
    ensure!(ok, "unsupported Python keyword");
    let mut lowered: Vec<Value> = args
        .iter()
        .map(|arg| value(bindings, arg))
        .collect::<Result<Vec<_>>>()?;
    for kw in keywords {
        lowered.push(value(bindings, &kw.value)?);
    }
    Ok(lowered)
}

/// Whether a `sorted` call's single input is a `set(...)` call, whose
/// own line-set gate owns the call.
fn is_set_input(name: &str, args: &[Expr]) -> bool {
    name == "sorted"
        && matches!(args, [Expr::Call(inner)] if matches!(&*inner.func, Expr::Name(n) if n.id.as_str() == "set"))
}

fn labelled_print(
    bindings: &Bindings,
    columns: &[Expr],
    keywords: &[ast::Keyword],
) -> Result<Value> {
    // Every column decides through the one generic `call_pure` rule,
    // so a read in any column reaches the checker. The separator and
    // terminator only choose how the columns join on stdout, and
    // flushing only changes when they arrive, so a literal string
    // separator or terminator is appended to the columns, as a
    // separator already is, and a literal boolean flush flag decides
    // nothing. A computed separator, terminator or flush, a `file`
    // target, an unknown keyword or a duplicate keyword stays
    // unmodeled.
    let mut args = columns
        .iter()
        .map(|c| value(bindings, c))
        .collect::<Result<Vec<_>>>()?;
    let mut seen_sep = false;
    let mut seen_end = false;
    let mut seen_flush = false;
    for kw in keywords {
        match kw.arg.as_deref() {
            Some("sep") if !seen_sep => {
                seen_sep = true;
                let separator = value(bindings, &kw.value)?;
                ensure!(
                    matches!(separator, Value::LitStr { .. }),
                    "expected a literal print separator"
                );
                args.push(separator);
            }
            Some("end") if !seen_end => {
                seen_end = true;
                let terminator = value(bindings, &kw.value)?;
                ensure!(
                    matches!(terminator, Value::LitStr { .. }),
                    "expected a literal print terminator"
                );
                args.push(terminator);
            }
            Some("flush") if !seen_flush => {
                seen_flush = true;
                ensure!(
                    matches!(
                        &kw.value,
                        Expr::Constant(c) if matches!(c.value, Constant::Bool(_))
                    ),
                    "expected a literal print flush flag"
                );
            }
            _ => bail!("unsupported print keyword"),
        }
    }
    Ok(Value::Stdout {
        val: Box::new(Value::CallPure { args }),
    })
}

// Check the source shape before lowering. A subsequent .read() would
// otherwise be indistinguishable from the file object itself in the IR.
fn read_open(bindings: &Bindings, expr: &Expr, modes: &[&str]) -> Result<Value> {
    ensure!(
        matches!(expr, Expr::Call(file) if name(&file.func)? == "open"),
        "expected a direct file open"
    );
    let input = value(bindings, expr)?;
    ensure!(
        matches!(&input, Value::Open {mode, ..} if modes.contains(&mode.as_str())),
        "unsupported file input mode"
    );
    Ok(input)
}

/// `open(file, mode, buffering, encoding, errors, newline, closefd)`
/// with the option arguments in either form. The path and the mode
/// decide through the ordinary gates: the path any value, the mode a
/// constant string, normalised to the effect class, as the Lean
/// source frontend does. The remaining options carry no effect of
/// their own: `buffering` picks a buffering strategy, `encoding` and
/// `errors` pick a text decoding, `newline` picks a line-ending
/// translation and `closefd` only says whether the caller owns the
/// descriptor. Each is accepted as a literal only, so a read smuggled
/// into an option reaches no lowering; a positional option past the
/// mode, an unknown or duplicated keyword, or a `**` unpacking stays
/// opaque. A keyword `file` or `mode` replaces the positional slot
/// of the same name, and both spellings of one slot together stay
/// opaque.
fn open_call(bindings: &Bindings, args: &[Expr], keywords: &[ast::Keyword]) -> Result<Value> {
    let mut path: Option<&Expr> = None;
    let mut mode: Option<&Expr> = None;
    for (index, arg) in args.iter().enumerate() {
        match index {
            0 => path = Some(arg),
            1 => mode = Some(arg),
            _ => bail!("positional open option"),
        }
    }
    for kw in keywords {
        let Some(key) = kw.arg.as_deref() else {
            bail!("unsupported open keyword")
        };
        match key {
            "file" => {
                ensure!(path.is_none(), "duplicate open file");
                path = Some(&kw.value);
            }
            "mode" => {
                ensure!(mode.is_none(), "duplicate open mode");
                mode = Some(&kw.value);
            }
            "buffering" => ensure!(is_open_literal(&kw.value), "dynamic open option"),
            "encoding" | "errors" | "newline" => {
                let Expr::Constant(c) = &kw.value else {
                    bail!("dynamic open option")
                };
                ensure!(
                    matches!(&c.value, Constant::Str(_) | Constant::None),
                    "dynamic open option"
                );
            }
            "closefd" => ensure!(
                matches!(&kw.value, Expr::Constant(c)
                    if matches!(&c.value, Constant::Bool(_) | Constant::Int(_))),
                "dynamic open option"
            ),
            _ => bail!("unsupported open keyword"),
        }
    }
    let Some(path) = path else {
        bail!("missing open path")
    };
    let mode = match mode {
        None => "r".to_owned(),
        Some(mode) => {
            let Value::LitStr { v } = value(bindings, mode)? else {
                bail!("dynamic open mode")
            };
            // Normalise to the effect class, as the Lean source
            // frontend does: text and binary spellings of one access
            // share the read/write decision, and `x` creates the
            // file like `w`. A `+` mode is the same access with
            // both directions enabled, so it normalises to the one
            // read-write class `rw` below, in either spelling order
            // and with either text or binary suffix.
            match v.as_str() {
                "r" | "rt" => "r".to_owned(),
                "rb" => "rb".to_owned(),
                "w" | "wb" | "a" | "ab" | "x" | "xb" => "w".to_owned(),
                "r+" | "rb+" | "r+b" | "w+" | "wb+" | "w+b" | "a+" | "ab+" | "a+b" | "x+"
                | "xb+" | "x+b" => "rw".to_owned(),
                _ => bail!("unsupported open mode"),
            }
        }
    };
    Ok(Value::Open {
        path: boxed(bindings, path)?,
        mode,
    })
}

/// Whether an `open` option value is a literal: a number, a
/// boolean, `None` or a string. A unary minus on a numeric
/// literal is the one signed spelling.
fn is_open_literal(expr: &Expr) -> bool {
    match expr {
        Expr::Constant(c) => matches!(
            &c.value,
            Constant::Int(_) | Constant::Bool(_) | Constant::None | Constant::Str(_)
        ),
        Expr::UnaryOp(op) if matches!(op.op, ast::UnaryOp::USub) => {
            matches!(&*op.operand, Expr::Constant(c) if matches!(&c.value, Constant::Int(_)))
        }
        _ => false,
    }
}

/// The variable and the arguments of a statement such as `rows.append(v)`,
/// which changes the object of a variable in place. A keyword, or a count
/// outside the range of the method, stays opaque. The arity table is the
/// only per-name fact, as for `value_only_arity`.
fn mutator(stmt: &Stmt) -> Option<(&ast::ExprName, &[Expr])> {
    let Stmt::Expr(s) = stmt else { return None };
    let Expr::Call(call) = &*s.value else {
        return None;
    };
    let Expr::Attribute(attr) = call.func.as_ref() else {
        return None;
    };
    let Expr::Name(receiver) = attr.value.as_ref() else {
        return None;
    };
    let arity = match attr.attr.as_str() {
        "append" | "add" | "discard" | "remove" | "extend" => 1..=1,
        "insert" => 2..=2,
        "update" => 0..=usize::MAX,
        "pop" => 0..=2,
        "setdefault" => 1..=2,
        "clear" | "sort" | "reverse" => 0..=0,
        _ => return None,
    };
    (call.keywords.is_empty() && arity.contains(&call.args.len())).then_some((receiver, &call.args))
}

/// Does the name hold a value that the program assigned? A module does not:
/// `os.remove(p)` deletes a file.
fn holds_data(bindings: &Bindings, name: &str) -> bool {
    !MODULES.contains(&name)
        && matches!(
            bindings.iter().find(|(n, _)| n == name),
            Some((_, Binding::Data))
        )
}

// Lower a path join. A leading `Path(...)` receiver or an `os.path.join`
// call is flattened, so `Path('d') / 'f'` and `os.path.join('d', 'f')`
// share the checker's `joinPath` folding. Only a `Path(...)` base is
// accepted, so a plain string division (`x / 2`) never becomes a join.
/// A bare-name call bound by `from` import: the same gates as the
/// qualified `module.name` form in `method`, over the bound
/// module and function name, so the two spellings cannot drift.
fn module_function(
    bindings: &Bindings,
    module: &str,
    fname: &str,
    args: &[Expr],
    keywords: &[ast::Keyword],
) -> Result<Value> {
    match (module, fname, args, keywords) {
        ("os", "getenv", [key], []) => Ok(Value::EnvRead {
            key: boxed(bindings, key)?,
        }),
        ("os", "listdir" | "scandir", [], []) => Ok(Value::PathRead {
            path: Box::new(Value::LitStr { v: ".".into() }),
        }),
        ("os", "listdir" | "scandir", [dir], []) => metadata_read(bindings, dir),
        ("os", "remove" | "unlink", [path], []) => Ok(Value::PathDelete {
            path: boxed(bindings, path)?,
        }),
        ("os", "replace", [src, dst], []) => Ok(Value::CallPure {
            args: vec![metadata_read(bindings, src)?, metadata_read(bindings, dst)?],
        }),
        ("json", "loads", [v], []) => Ok(Value::CallPure {
            args: vec![value(bindings, v)?],
        }),
        ("json", "dumps", [input], _) => reports::json_format(bindings, input, keywords),
        ("json", "load", [input], []) => Ok(Value::CallPure {
            args: vec![read_open(bindings, input, &["r", "rb", "rw"])?],
        }),
        ("json", "dump", [data, dest], _) => {
            // `json.dump(data, handle)` writes the serialized data to
            // the bound handle. Only a `File` binding opened for
            // writing accepts it, as for the qualified form.
            let Expr::Name(dest_name) = dest else {
                bail!("unsupported json.dump destination")
            };
            ensure!(
                !matches!(data, Expr::Name(n) if n.id == dest_name.id),
                "json.dump data is the destination handle"
            );
            if let Some(Binding::File { path, mode }) = lookup(bindings, dest_name.id.as_str())
                && (mode == "w" || mode == "rw")
            {
                return Ok(Value::PathWrite {
                    path: Box::new(path.clone()),
                    val: Box::new(reports::json_format(bindings, data, keywords)?),
                });
            }
            bail!("unsupported json.dump destination")
        }
        ("re", "findall", [pattern, text, flags @ ..], []) => {
            findall(bindings, pattern, text, flags)
        }
        ("statistics", "median" | "stdev", [input], []) => reductions::statistic(input),
        ("statistics", "quantiles", [input], [kw])
            if kw.arg.as_deref() == Some("n") && positive_integer(&kw.value) =>
        {
            Ok(Value::CallPure {
                args: vec![reductions::data_source(input)?, Value::LitOther],
            })
        }
        ("tomllib", "loads", [text], []) => Ok(Value::CallPure {
            args: vec![report_text(bindings, text)?],
        }),
        ("tomllib", "load", [input], []) => Ok(Value::CallPure {
            args: vec![read_open(bindings, input, &["rb", "rw"])?],
        }),
        ("ast", "parse", [text], []) => Ok(Value::CallPure {
            args: vec![report_text(bindings, text)?],
        }),
        ("ast", "walk", [tree], []) => Ok(Value::CallPure {
            args: vec![value(bindings, tree)?],
        }),
        _ => bail!("unsupported Python call"),
    }
}

fn join_parts(bindings: &Bindings, left: &Expr, right: &Expr) -> Result<Value> {
    // Walk the left spine, collecting components right-to-left, then
    // reverse once so the `Path(...)` base comes first.
    let mut parts = Vec::new();
    let mut cur = left;
    loop {
        match cur {
            Expr::Call(call)
                if (name(&call.func)? == "Path" || is_path_cls(bindings, name(&call.func)?))
                    && call.keywords.is_empty() =>
            {
                let [single] = call.args.as_slice() else {
                    bail!("unsupported path join")
                };
                parts.push(value(bindings, single)?);
                break;
            }
            Expr::BinOp(b) if b.op == ast::Operator::Div => {
                parts.push(value(bindings, &b.right)?);
                cur = &b.left;
            }
            _ => bail!("unsupported path join"),
        }
    }
    parts.reverse();
    parts.push(value(bindings, right)?);
    Ok(Value::JoinPath { parts })
}

/// A collection literal is data: every element is decided through the
/// generic `call_pure` rule, so a literal carrying a file read in an
/// iterable still names that read. An empty literal decides nothing.
fn collection_literal(bindings: &Bindings, elts: &[Expr]) -> Result<Value> {
    Ok(Value::CallPure {
        args: elts
            .iter()
            .map(|elt| value(bindings, elt))
            .collect::<Result<Vec<_>>>()?,
    })
}

/// A bare `set(source)` call: the only subtraction operands the
/// line-set reduction accepts, so other subtractions fall through
/// to the generic `call_pure` rule instead of being misread.
/// A `.count(...)` attribute call: the numerator the floor-division
/// gate above accepts, so other `//` operations fall through to the
/// generic `call_pure` rule instead of being misread as counts.
fn is_count_call(expr: &Expr) -> bool {
    let Expr::Call(call) = expr else {
        return false;
    };
    matches!(
        call.func.as_ref(),
        Expr::Attribute(attr) if attr.attr.as_str() == "count"
    )
}

fn is_set_call(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Call(call)
            if call.keywords.is_empty() && call.args.len() == 1 && name(&call.func).ok() == Some("set")
    )
}

fn boxed(bindings: &Bindings, expr: &Expr) -> Result<Box<Value>> {
    Ok(Box::new(value(bindings, expr)?))
}

fn report_text(bindings: &Bindings, expr: &Expr) -> Result<Value> {
    // Lowering erases .read() and the distinction between text and bytes.
    let method = if let Expr::Call(call) = expr
        && let Expr::Attribute(attr) = call.func.as_ref()
    {
        Some(attr.attr.as_str())
    } else {
        None
    };
    let input = value(bindings, expr)?;
    match (&input, method) {
        (Value::LitStr { .. } | Value::Var { .. }, None)
        | (Value::EnvRead { .. }, Some("getenv"))
        | (Value::PathRead { .. }, Some("read_text")) => Ok(input),
        (Value::Open { mode, .. }, Some("read")) if mode == "r" || mode == "rw" => Ok(input),
        _ => bail!("expected a text input"),
    }
}

fn findall(bindings: &Bindings, pattern: &Expr, text: &Expr, flags: &[Expr]) -> Result<Value> {
    let pattern = value(bindings, pattern)?;
    ensure!(
        matches!(pattern, Value::LitStr { .. }),
        "expected a literal pattern"
    );
    let mut args = vec![pattern, report_text(bindings, text)?];
    match flags {
        [] => (),
        [Expr::Attribute(flag)]
            if name(&flag.value)? == "re" && matches!(flag.attr.as_str(), "M" | "MULTILINE") =>
        {
            args.push(Value::LitOther);
        }
        _ => bail!("unsupported search flags"),
    }
    Ok(Value::CallPure { args })
}

/// Lower a method on a bound file handle or `Path` value. Reads and
/// writes require the mode the binding was opened or written in, so a
/// handle opened for reading never becomes a write. A `Path` write keeps
/// the lowered payload, so taint flows through it as in a direct call.
fn bound_method(
    bindings: &Bindings,
    binding: &Binding,
    method: &str,
    args: &[Expr],
    keywords: &[ast::Keyword],
) -> Result<Value> {
    ensure!(keywords.is_empty(), "unsupported Python keyword");
    match (binding, method, args) {
        (Binding::File { path, mode }, "read" | "readline", [])
            if mode == "r" || mode == "rb" || mode == "rw" =>
        {
            Ok(Value::PathRead {
                path: Box::new(path.clone()),
            })
        }
        (Binding::File { path, mode }, "write", [v]) if mode == "w" || mode == "rw" => {
            Ok(Value::PathWrite {
                path: Box::new(path.clone()),
                val: boxed(bindings, v)?,
            })
        }
        (Binding::File { .. }, "read" | "readline" | "write", _) => {
            bail!("unsupported file handle method")
        }
        (Binding::Path { value }, "exists" | "is_file" | "is_dir" | "is_symlink", []) => {
            Ok(Value::PathRead {
                path: Box::new(value.clone()),
            })
        }
        // Enumerating a directory discloses its entry names, and nothing
        // else; a read of the directory is the same gate `ls` uses.
        // A pattern may not leave the directory (`..`, absolute, NUL).
        (Binding::Path { value }, "iterdir", []) => Ok(Value::PathRead {
            path: Box::new(value.clone()),
        }),
        (Binding::Path { value: bound }, "glob" | "rglob", [pattern]) => {
            let pattern = value(bindings, pattern)?;
            ensure!(
                matches!(&pattern, Value::LitStr { v }
                    if !v.is_empty() && !v.starts_with('/') && !v.contains('\0')
                        && !v.split('/').any(|part| part == "..")),
                "expected a safe literal glob pattern"
            );
            Ok(Value::PathRead {
                path: Box::new(bound.clone()),
            })
        }
        (Binding::Path { value }, "read_text" | "read_bytes", []) => Ok(Value::PathRead {
            path: Box::new(value.clone()),
        }),
        (Binding::Path { value }, "write_text" | "write_bytes", [v]) => Ok(Value::PathWrite {
            path: Box::new(value.clone()),
            val: boxed(bindings, v)?,
        }),
        (Binding::Path { value }, "unlink", []) => Ok(Value::PathDelete {
            path: Box::new(value.clone()),
        }),
        (Binding::Path { value }, "samefile", [other]) => Ok(Value::CallPure {
            args: vec![
                Value::PathRead {
                    path: Box::new(value.clone()),
                },
                metadata_read(bindings, other)?,
            ],
        }),
        _ => bail!("unsupported Python method"),
    }
}

// File size and identity can disclose information about a path. Use the
// same read and taint as for file contents, without consulting the host.
fn metadata_read(bindings: &Bindings, expr: &Expr) -> Result<Value> {
    let path = boxed(bindings, expr)?;
    ensure!(
        matches!(&*path, Value::LitStr { v }
            if !v.is_empty() && !v.contains('\0')
                && !v.split('/').any(|part| part == "..")),
        "expected a literal metadata path"
    );
    Ok(Value::PathRead { path })
}

fn method(
    bindings: &Bindings,
    attr: &ast::ExprAttribute,
    args: &[Expr],
    keywords: &[ast::Keyword],
) -> Result<Value> {
    let method = attr.attr.as_str();
    match (method, args, keywords) {
        ("quantiles", [input], [kw])
            if name(&attr.value)? == "statistics"
                && kw.arg.as_deref() == Some("n")
                && positive_integer(&kw.value) =>
        {
            return Ok(Value::CallPure {
                args: vec![reductions::data_source(input)?, Value::LitOther],
            });
        }
        ("most_common", [limit], [])
            if positive_integer(limit)
                && let Expr::Call(call) = attr.value.as_ref()
                && name(&call.func)? == "Counter" =>
        {
            return Ok(Value::CallPure {
                args: vec![function(bindings, call)?, Value::LitOther],
            });
        }
        ("dumps", [input], _) if name(&attr.value)? == "json" => {
            return reports::json_format(bindings, input, keywords);
        }
        ("dump", [data, dest], _) if name(&attr.value)? == "json" => {
            // `json.dump(data, handle)` writes the serialized data to
            // the bound handle. Only a `File` binding opened for
            // writing accepts it.
            let Expr::Name(dest_name) = dest else {
                bail!("unsupported json.dump destination")
            };
            ensure!(
                !matches!(data, Expr::Name(n) if n.id == dest_name.id),
                "json.dump data is the destination handle"
            );
            if let Some(Binding::File { path, mode }) = lookup(bindings, dest_name.id.as_str())
                && (mode == "w" || mode == "rw")
            {
                return Ok(Value::PathWrite {
                    path: Box::new(path.clone()),
                    val: Box::new(reports::json_format(bindings, data, keywords)?),
                });
            }
            bail!("unsupported json.dump destination")
        }
        ("getsize" | "exists" | "isfile" | "isdir" | "lexists" | "islink", [path], [])
            if is_os_path(bindings, &attr.value) =>
        {
            // Existence and type are weaker than the size and identity
            // metadata above, so the same read and taint is a sound
            // over-approximation for them too.
            return metadata_read(bindings, path);
        }
        (_, _, []) => (),
        _ => bail!("unsupported Python keyword"),
    }
    // `sys.stdin.read()` / `.readline()` / `.readlines()` with no
    // argument reads the process input, which names no file: it is
    // a `stdin_read` whose value carries the `__stdin__` taint, so
    // the dependency on the preceding pipeline stage stays visible.
    // A sized read, a read on another stream, or a read through a
    // bound name stays opaque below. The receiver must be the
    // `sys` module itself, not a rebound name.
    if keywords.is_empty()
        && args.is_empty()
        && matches!(method, "read" | "readline" | "readlines")
        && let Expr::Attribute(stream) = attr.value.as_ref()
        && stream.attr.as_str() == "stdin"
        && let Expr::Name(module) = stream.value.as_ref()
        && module.id.as_str() == "sys"
        && lookup(bindings, "sys").is_none()
    {
        return Ok(Value::StdinRead);
    }
    // A bound name can be a file handle (`f = open(...)`, then `f.read()`)
    // or a `Path` value (`p = Path('d') / 'f'`, then `p.read_text()`).
    // The binding carries the lowered path and mode, so the same
    // read/write/delete decisions as a direct call are emitted. A bound
    // value that does not fit the method stays opaque. A `from` import
    // binding (`path`, `Path`) is a module or class, not a value, so
    // it falls through to the module gates below.
    if let Expr::Name(recv) = attr.value.as_ref()
        && let Some(binding) = lookup(bindings, &recv.id)
        && !matches!(
            binding,
            Binding::ModuleFn { .. } | Binding::PathMod | Binding::PathCls
        )
    {
        return bound_method(bindings, binding, method, args, keywords);
    }
    // Mapping projections only assemble values: the receiver and,
    // for `get`, the key and default decide through the one generic
    // `call_pure` rule, exactly as a subscript does, so a read in
    // any input reaches the checker. A receiver that is not a plain
    // name or a pure expression stays opaque, as for `keys()`, and
    // keywords and wrong arities stay opaque too. Mutating methods
    // (`setdefault`, `pop`, `update`, ...) never reach this arm.
    if keywords.is_empty()
        && ((matches!(method, "keys" | "values" | "items") && args.is_empty())
            || (method == "get" && (1..=2).contains(&args.len())))
    {
        let mapping = value(bindings, &attr.value)?;
        ensure!(
            matches!(mapping, Value::Var { .. } | Value::CallPure { .. }),
            "unsupported mapping receiver"
        );
        let mut inputs = vec![mapping];
        for arg in args {
            inputs.push(value(bindings, arg)?);
        }
        return Ok(Value::CallPure { args: inputs });
    }
    // Value-argument string methods change only the value, not the
    // effects or taint of the receiver and arguments, so every input
    // decides through the one generic `call_pure` rule, exactly as
    // the zero-argument `strip`/`lower` forms already do. The table
    // records only each method's arity; `split` with a separator and
    // the `splitlines` flag forms keep their narrower literal gates
    // above, and a call on a module attribute (`os.path.split`) is
    // not a string method. Keywords and wrong arities stay opaque.
    let value_args = match method {
        "strip" | "lstrip" | "rstrip" | "removeprefix" | "removesuffix" => Some((0, 1)),
        "replace" | "partition" | "rpartition" => Some((2, 2)),
        "startswith" | "endswith" => Some((1, 1)),
        "find" | "index" | "rfind" | "rindex" | "count" => Some((1, 3)),
        "rsplit" => Some((0, 2)),
        "encode" | "decode" => Some((0, 2)),
        "translate" => Some((1, 1)),
        "center" | "zfill" => Some((1, 1)),
        "ljust" | "rjust" => Some((1, 2)),
        // Set algebra and `copy` build a new set, dict or list, and
        // `hex` renders a bytes value as text: each returns a fresh
        // value, so the receiver and every operand decide through
        // the same generic `call_pure` rule. Class methods on a
        // type name (`dict.fromkeys`, `bytes.fromhex`) stay opaque.
        // The numeric methods below read only the receiver value
        // and their arguments: `bit_length` and `is_integer` take
        // none, `as_integer_ratio` none, `hex` on a float none,
        // and `to_bytes` takes a length, a byte order and an
        // optional signed flag, so each decides the same way.
        "union" | "intersection" | "difference" | "symmetric_difference" => Some((1, usize::MAX)),
        "issubset" | "issuperset" | "isdisjoint" => Some((1, 1)),
        "copy" => Some((0, 0)),
        "hex" => Some((0, 2)),
        "bit_length" | "is_integer" | "as_integer_ratio" => Some((0, 0)),
        "to_bytes" => Some((2, 3)),
        "isalnum" | "isalpha" | "isdecimal" | "isdigit" | "isidentifier" | "islower"
        | "isnumeric" | "isprintable" | "isspace" | "istitle" | "isupper" | "isascii" => {
            Some((0, 0))
        }
        "title" | "capitalize" | "swapcase" | "casefold" | "lower" | "upper" => Some((0, 0)),
        "expandtabs" => Some((0, 1)),
        _ => None,
    };
    // `os.replace(a, b)` is a module call, not the string method
    // `replace`: its receiver is the `os` module, so it is decided
    // by the qualified gate below, not by the value rule here.
    let is_os_replace = method == "replace"
        && matches!(&*attr.value, Expr::Name(recv) if recv.id.as_str() == "os")
        && lookup(bindings, "os").is_none();
    if !is_os_replace
        && let Some((lo, hi)) = value_args
        && (lo..=hi).contains(&args.len())
        && !matches!(&*attr.value, Expr::Attribute(_))
    {
        let mut inputs = vec![value(bindings, &attr.value)?];
        for arg in args {
            inputs.push(value(bindings, arg)?);
        }
        return Ok(Value::CallPure { args: inputs });
    }
    // A `split` or `splitlines` changes only the value: the receiver
    // and every argument decide through the one generic `call_pure`
    // rule, exactly as the other value-argument string methods do.
    // The table records only each method's arity, so a separator, a
    // split count or a line-break flag may be any value, and a call
    // on an attribute receiver stays refused. Keywords and wrong
    // arities stay opaque.
    let split_args = match method {
        "split" => Some((0, 2)),
        "splitlines" => Some((0, 1)),
        _ => None,
    };
    if let Some((lo, hi)) = split_args
        && (lo..=hi).contains(&args.len())
        && !matches!(&*attr.value, Expr::Attribute(_))
    {
        let mut inputs = vec![value(bindings, &attr.value)?];
        for arg in args {
            inputs.push(value(bindings, arg)?);
        }
        return Ok(Value::CallPure { args: inputs });
    }
    // A string `sep.join(items)`, `tmpl.format(...)` and
    // `tmpl.format_map(mapping)` only assemble values: the separator,
    // the template and every argument are decided through the generic
    // `call_pure` rule, as for an f-string. A call on the `os.path`
    // module is the path join below, not a string join. Keywords
    // (`format`'s `**` unpacking is an argument, not a keyword) and
    // an `os.path` receiver stay opaque or fall through below.
    if ((matches!(method, "join" | "format_map") && args.len() == 1)
        || (method == "format" && !args.is_empty()))
        && keywords.is_empty()
        && !is_os_path(bindings, &attr.value)
    {
        let mut inputs = vec![value(bindings, &attr.value)?];
        for arg in args {
            inputs.push(value(bindings, arg)?);
        }
        return Ok(Value::CallPure { args: inputs });
    }
    // `os.path.join(...)` joins path components. The checker folds the
    // parts only when every one is determined, and rejects a part that
    // is absolute or undetermined, so an escape through a later absolute
    // part stays opaque instead of discarding the prefix.
    if method == "join"
        && keywords.is_empty()
        && !args.is_empty()
        && is_os_path(bindings, &attr.value)
    {
        return Ok(Value::JoinPath {
            parts: args
                .iter()
                .map(|a| value(bindings, a))
                .collect::<Result<Vec<_>>>()?,
        });
    }
    // Pure `os.path` value functions touch no file: `basename`,
    // `dirname`, `normpath` and `splitext` take exactly one path
    // argument, and `relpath` and `commonpath` take at least one.
    // Every argument decides through the one generic `call_pure`
    // rule, exactly as a value-only builtin does, so a read in any
    // argument reaches the checker. Unlike the metadata gates above,
    // the argument is any value, not a literal path: the result
    // names no file. A keyword, a count outside the table, or a
    // receiver that is not the `os.path` module stays opaque.
    if keywords.is_empty()
        && is_os_path(bindings, &attr.value)
        && path_value_arity(method).is_some_and(|(lo, hi)| (lo..=hi).contains(&args.len()))
    {
        return Ok(Value::CallPure {
            args: args
                .iter()
                .map(|a| value(bindings, a))
                .collect::<Result<Vec<_>>>()?,
        });
    }
    if let Expr::Call(call) = attr.value.as_ref() {
        if name(&call.func)? == "open" {
            if method == "read" && args.is_empty() {
                return value(bindings, &attr.value);
            }
            if method == "readline" && args.is_empty() {
                return read_open(bindings, &attr.value, &["r", "rw"]);
            }
            if method == "write" && args.len() == 1 {
                let Value::Open { path, .. } = read_open(bindings, &attr.value, &["w", "rw"])?
                else {
                    bail!("unsupported open mode")
                };
                return Ok(Value::PathWrite {
                    path,
                    val: boxed(bindings, &args[0])?,
                });
            }
            bail!("unsupported method receiver")
        }
        ensure!(call.keywords.is_empty(), "unsupported method receiver");
        let [path] = call.args.as_slice() else {
            bail!("unsupported path")
        };
        ensure!(
            name(&call.func)? == "Path" || is_path_cls(bindings, name(&call.func)?),
            "unsupported method receiver"
        );
        if let ("samefile", [other]) = (method, args) {
            return Ok(Value::CallPure {
                args: vec![
                    metadata_read(bindings, path)?,
                    metadata_read(bindings, other)?,
                ],
            });
        }
        let path = boxed(bindings, path)?;
        return match (method, args) {
            ("exists" | "is_file" | "is_dir" | "is_symlink", []) => Ok(Value::PathRead { path }),
            ("iterdir", []) => Ok(Value::PathRead { path }),
            ("glob" | "rglob", [pattern]) => {
                let pattern = value(bindings, pattern)?;
                ensure!(
                    matches!(&pattern, Value::LitStr { v }
                        if !v.is_empty() && !v.starts_with('/') && !v.contains('\0')
                            && !v.split('/').any(|part| part == "..")),
                    "expected a safe literal glob pattern"
                );
                Ok(Value::PathRead { path })
            }
            ("read_text" | "read_bytes", []) => Ok(Value::PathRead { path }),
            ("write_text" | "write_bytes", [v]) => Ok(Value::PathWrite {
                path,
                val: boxed(bindings, v)?,
            }),
            ("unlink", []) => Ok(Value::PathDelete { path }),
            _ => bail!("unsupported path method"),
        };
    }
    // A value-only class constructor on a bare type name carries no
    // effect of its own: every argument decides through the one
    // generic `call_pure` rule, exactly as a value-only builtin does.
    // A rebound class name, a qualified or attribute receiver, a
    // keyword, or a count outside the table stays opaque.
    if keywords.is_empty()
        && let Expr::Name(class) = &*attr.value
        && lookup(bindings, class.id.as_str()).is_none()
        && let Some((lo, hi)) = class_value_arity(class.id.as_str(), method)
        && (lo..=hi).contains(&args.len())
    {
        return Ok(Value::CallPure {
            args: args
                .iter()
                .map(|arg| value(bindings, arg))
                .collect::<Result<Vec<_>>>()?,
        });
    }
    // A qualified module call: the receiver must be the module
    // itself, unbound, so `os.getenv` means `os` and a rebound
    // name cannot borrow the module's gate.
    if let Expr::Name(recv) = &*attr.value
        && lookup(bindings, &recv.id).is_none()
    {
        match (recv.id.as_str(), method, args) {
            ("statistics", "median" | "stdev", [Expr::GeneratorExp(generator)]) => {
                return generators::reduction(method, generator);
            }
            ("statistics", "median" | "stdev", [input]) => return reductions::statistic(input),
            // Listing a directory discloses its entry names only; a
            // read of the directory is the same gate `ls` uses. No
            // argument reads the current directory, which the checker
            // joins to its cwd.
            ("os", "listdir" | "scandir", []) => {
                return Ok(Value::PathRead {
                    path: Box::new(Value::LitStr { v: ".".into() }),
                });
            }
            ("os", "listdir" | "scandir", [dir]) => return metadata_read(bindings, dir),
            ("os", "getenv", [key]) => {
                return Ok(Value::EnvRead {
                    key: boxed(bindings, key)?,
                });
            }
            ("json", "load", [input]) => {
                return Ok(Value::CallPure {
                    args: vec![read_open(bindings, input, &["r", "rb", "rw"])?],
                });
            }
            ("tomllib", "load", [input]) => {
                return Ok(Value::CallPure {
                    args: vec![read_open(bindings, input, &["rb", "rw"])?],
                });
            }
            ("ast", "parse", [text]) | ("tomllib", "loads", [text]) => {
                return Ok(Value::CallPure {
                    args: vec![report_text(bindings, text)?],
                });
            }
            ("re", "findall", [pattern, text, flags @ ..]) => {
                return findall(bindings, pattern, text, flags);
            }
            ("json", "loads", [v]) => {
                return Ok(Value::CallPure {
                    args: vec![value(bindings, v)?],
                });
            }
            // `os.remove` deletes the named file; `os.replace`
            // renames, so both paths are read. The bare-name forms
            // lower the same way through `module_function`.
            ("os", "remove" | "unlink", [path]) => {
                return Ok(Value::PathDelete {
                    path: boxed(bindings, path)?,
                });
            }
            ("os", "replace", [src, dst]) => {
                return Ok(Value::CallPure {
                    args: vec![metadata_read(bindings, src)?, metadata_read(bindings, dst)?],
                });
            }
            _ => {}
        }
    }
    bail!("unsupported Python method")
}
