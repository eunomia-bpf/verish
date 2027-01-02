//! `test` / `[` expressions.  File primaries name operands the checker
//! records as reads; string, numeric and `-t` primaries name no file.
//! Logical operators and parentheses pass through.  Dangling primaries,
//! unknown primaries, non-numeric `-t` operands and `[` without a
//! closing `]` stay opaque.  Neither form has a native lowering.

use crate::frontend::sh_parse::Word;

/// Whether a word can be an operand of a `test` expression: a
/// literal or a variable, or an assign-default (`${name:=word}`)
/// whose replacement is itself an operand.  The checker decides
/// an assign-default from the environment it binds, exactly as
/// for the same word in a command argument, so it is one operand
/// here too; a write to a loop variable, `IFS`, a special
/// variable or an arithmetic name is refused by the parser's
/// assign-default gate before this runs.  A concatenation, glob
/// or other expansion is not a single operand, so it stays
/// opaque.
fn operand_word(w: &Word) -> bool {
    match w {
        Word::Lit(_) | Word::Var(_) => true,
        Word::Split(word) => match &**word {
            Word::Var(_) => true,
            Word::Assign { replacement, .. } => operand_word(replacement),
            _ => false,
        },
        Word::Assign { replacement, .. } => operand_word(replacement),
        _ => false,
    }
}

const FILE_PRIMS: &[&str] = &[
    "-e", "-f", "-d", "-s", "-r", "-w", "-x", "-L", "-h", "-O", "-G", "-N", "-b", "-c", "-p", "-S",
];
const FILE_BINARY_PRIMS: &[&str] = &["-nt", "-ot", "-ef"];
const INT_PRIMS: &[&str] = &["-eq", "-ne", "-lt", "-le", "-gt", "-ge"];
// `=~` is the `[[ ]]` regex-match primary: two operands, the pattern
// never matched by the checker, and neither operand names a file.
const STRING_PRIMS: &[&str] = &["=", "!=", "<", ">", "==", "=~"];

fn is_digits(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
}

fn is_int(s: &str) -> bool {
    match s.strip_prefix(['+', '-']) {
        Some(rest) => is_digits(rest),
        None => is_digits(s),
    }
}

fn operand(args: &[&str], i: &mut usize) -> bool {
    if args.get(*i).is_some() {
        *i += 1;
        true
    } else {
        false
    }
}

fn primary(args: &[&str], i: &mut usize) -> bool {
    let Some(p) = args.get(*i).copied() else {
        return false;
    };
    // A leading `=~` has no left operand; the bare-operand branch
    // below would accept it as a primary, so refuse it here.
    if p == "=~" {
        return false;
    }
    if p == "!" {
        *i += 1;
        return primary(args, i);
    }
    if p == "(" {
        *i += 1;
        return expr(args, i) && operand(args, i) && args[*i - 1] == ")";
    }
    *i += 1; // consume the primary itself
    if FILE_PRIMS.contains(&p) {
        return operand(args, i);
    }
    if FILE_BINARY_PRIMS.contains(&p) {
        return operand(args, i) && operand(args, i);
    }
    if INT_PRIMS.contains(&p) {
        let first = operand(args, i);
        let second = operand(args, i);
        return first && second && is_int(args[*i - 2]) && is_int(args[*i - 1]);
    }
    if STRING_PRIMS.contains(&p) {
        return operand(args, i) && operand(args, i);
    }
    if p == "-t" {
        return operand(args, i) && is_digits(args[*i - 1]);
    }
    if p == "-z" || p == "-n" {
        return operand(args, i);
    }
    if p == "-" || !p.starts_with('-') {
        // A bare operand followed by a binary primary forms that primary:
        // `a -nt b`, `1 -eq 2`, `x = y`.  The primary itself is already
        // consumed above, so the next token is the primary.
        if let Some(next) = args.get(*i).copied()
            && (FILE_BINARY_PRIMS.contains(&next)
                || INT_PRIMS.contains(&next)
                || STRING_PRIMS.contains(&next))
        {
            let first = p;
            *i += 1; // consume the primary
            let second = operand(args, i);
            if INT_PRIMS.contains(&next) {
                return second && is_int(first) && is_int(args[*i - 1]);
            }
            return second;
        }
        return true;
    }
    false
}

fn expr(args: &[&str], i: &mut usize) -> bool {
    if !primary(args, i) {
        return false;
    }
    while matches!(args.get(*i).copied(), Some("-a") | Some("-o")) {
        *i += 1;
        if !primary(args, i) {
            return false;
        }
    }
    true
}

/// Whether `cmd args` is a supported `test` or `[` expression with
/// symbolic operands.  Each argument is either a literal word, a
/// variable, or an assign-default whose replacement is an operand;
/// the checker decides the value.  A concatenation or glob
/// argument is not a single operand, so it stays opaque.  Variables
/// are masked as a non-numeric token, so `report`'s shape rules
/// reject them in `-t` and integer positions exactly as a dynamic
/// word would be, while string and file primaries still accept a
/// distinct operand.
pub fn report_words(cmd: &str, args: &[Word]) -> bool {
    let mut text: Vec<&str> = Vec::with_capacity(args.len());
    for w in args {
        if !operand_word(w) {
            return false;
        }
        text.push(match w {
            Word::Lit(s) => s.as_str(),
            Word::Var(_) | Word::Split(_) | Word::Assign { .. } => "\u{1}",
            _ => unreachable!(),
        });
    }
    report(cmd, &text)
}

/// Whether `cmd args` is a supported `test` or `[` expression.
pub fn report(cmd: &str, args: &[&str]) -> bool {
    let body: &[&str] = match cmd {
        "test" => args,
        "[" => match args.split_last() {
            Some((last, rest)) if *last == "]" => rest,
            _ => return false,
        },
        _ => return false,
    };
    let mut i = 0;
    expr(body, &mut i) && i == body.len()
}
