use super::sh_parse::Word;
use anyhow::{Result, bail, ensure};
use std::iter::Peekable;
use std::str::Chars;

#[derive(Clone, Debug, PartialEq)]
pub enum Token {
    Word(Word),
    Op(&'static str),
    /// The raw inner text of a `(( ... ))` arithmetic command or
    /// C-style `for` header. The lexer rejects quotes, expansions,
    /// command substitution and unbalanced parentheses; the parser
    /// splits and validates each clause.
    Arith(String),
    /// The raw inner text of a `<(...)` (producer, `input`) or
    /// `>(...)` (consumer, `output`) process substitution. The
    /// lexer captures the body balanced over parentheses, quotes,
    /// escapes and backticks; the parser lexes the body as a shell
    /// program through the same pipeline as a top-level program and
    /// desugars it around the enclosing simple command. A
    /// substitution glued to other word text, inside a quoted word,
    /// or inside another substitution body stays opaque.
    ProcSubst {
        input: bool,
        body: String,
    },
    /// A heredoc body collected at the end of its command line:
    /// `(delimiter, quoted, body)`. `quoted` records whether any
    /// part of the delimiter was quoted, which keeps the body
    /// literal in bash; an unquoted body is rejected by the parser
    /// when it contains `$`, a backtick or a backslash, since bash
    /// would expand it. The parser pairs this token with the
    /// preceding `heredoc` operator in token order.
    Heredoc(String, bool, String),
}

pub fn identifier(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn flush(lit: &mut String, parts: &mut Vec<Word>) {
    if !lit.is_empty() {
        parts.push(Word::Lit(std::mem::take(lit)));
    }
}

/// Fold a constant integer arithmetic expansion `$(( … ))` to a
/// decimal literal, using Bash's C-like precedence: comma, ternary
/// `?:`, `||`, `&&`, `|`, `^`, `&`, equality, relational, shift,
/// additive, multiplicative, `**` (right-associative), unary
/// `!`/`~`/`+`/`-`, and primaries. Unary binds tighter than `**`,
/// so `-2**2` is `4`. Overflow wraps in the 64-bit signed word,
/// division and modulo truncate toward zero, and shifts are
/// arithmetic on signed values. Integer literals may be decimal,
/// leading-zero octal, `0x` hex, `0b` binary, or `base#digits`
/// with base 2..=36. A variable, assignment, `++`/`--`, nested
/// expansion, a zero divisor, a negative exponent, an invalid
/// based literal or a bad literal is opaque: the fold must be
/// exactly the value bash computes, never a guess.
///
/// Skip whitespace between arithmetic tokens. Bash allows spaces,
/// tabs and newlines anywhere inside `$(( … ))`.
fn skip_ws(chars: &mut Peekable<Chars<'_>>) {
    while chars
        .next_if(|c| *c == ' ' || *c == '\t' || *c == '\n')
        .is_some()
    {}
}

fn arithmetic(chars: &mut Peekable<Chars<'_>>) -> Result<Word> {
    let value = parse_comma(chars)?;
    // The closing `))` is the terminator; a lone `)` stays a
    // closing parenthesis error for the caller, which reports
    // `unsupported expansion` on the leftover character.
    skip_ws(chars);
    ensure!(chars.next_if_eq(&')').is_some(), "unsupported expansion");
    // The two closing parentheses must touch, as in bash: a space
    // between them is not part of the expansion.
    ensure!(chars.next_if_eq(&')').is_some(), "unsupported expansion");
    Ok(Word::Lit(value.to_string()))
}

/// Comma: the lowest-precedence operator, evaluates every operand
/// left to right and yields the last one.
fn parse_comma(chars: &mut Peekable<Chars<'_>>) -> Result<i64> {
    let mut value = parse_ternary(chars)?;
    loop {
        skip_ws(chars);
        if chars.next_if_eq(&',').is_some() {
            value = parse_ternary(chars)?;
        } else {
            return Ok(value);
        }
    }
}

/// Ternary `cond ? then : else`: both arms are full comma-level
/// expressions (so `1 ? 2, 3 : 4` picks `3`), and the else arm is
/// itself a ternary, making chains nest to the right.
fn parse_ternary(chars: &mut Peekable<Chars<'_>>) -> Result<i64> {
    let cond = parse_or(chars)?;
    skip_ws(chars);
    if chars.next_if_eq(&'?').is_none() {
        return Ok(cond);
    }
    let then_value = parse_comma(chars)?;
    skip_ws(chars);
    ensure!(chars.next_if_eq(&':').is_some(), "unsupported expansion");
    let else_value = parse_ternary(chars)?;
    Ok(if cond != 0 { then_value } else { else_value })
}

/// `||`: both operands fold, the result is 1 when either is
/// nonzero. Constant folding is exact here because no operand can
/// have an effect.
fn parse_or(chars: &mut Peekable<Chars<'_>>) -> Result<i64> {
    let mut value = parse_and(chars)?;
    loop {
        skip_ws(chars);
        if take_pair(chars, "||") {
            let rhs = parse_and(chars)?;
            value = if value != 0 || rhs != 0 { 1 } else { 0 };
        } else {
            return Ok(value);
        }
    }
}

/// `&&`: the result is 1 when both operands are nonzero.
fn parse_and(chars: &mut Peekable<Chars<'_>>) -> Result<i64> {
    let mut value = parse_bitor(chars)?;
    loop {
        skip_ws(chars);
        if take_pair(chars, "&&") {
            let rhs = parse_bitor(chars)?;
            value = if value != 0 && rhs != 0 { 1 } else { 0 };
        } else {
            return Ok(value);
        }
    }
}

fn parse_bitor(chars: &mut Peekable<Chars<'_>>) -> Result<i64> {
    let mut value = parse_bitxor(chars)?;
    loop {
        skip_ws(chars);
        // `||` belongs to the level above, so a pair is left for it.
        if chars.peek() == Some(&'|') && chars.clone().nth(1) == Some('|') {
            return Ok(value);
        }
        if take_single(chars, '|') {
            value |= parse_bitxor(chars)?;
        } else {
            return Ok(value);
        }
    }
}

fn parse_bitxor(chars: &mut Peekable<Chars<'_>>) -> Result<i64> {
    let mut value = parse_bitand(chars)?;
    loop {
        skip_ws(chars);
        if take_single(chars, '^') {
            value ^= parse_bitand(chars)?;
        } else {
            return Ok(value);
        }
    }
}

fn parse_bitand(chars: &mut Peekable<Chars<'_>>) -> Result<i64> {
    let mut value = parse_equality(chars)?;
    loop {
        skip_ws(chars);
        // `&&` belongs to the level above, so a pair is left for it.
        if chars.peek() == Some(&'&') && chars.clone().nth(1) == Some('&') {
            return Ok(value);
        }
        if take_single(chars, '&') {
            value &= parse_equality(chars)?;
        } else {
            return Ok(value);
        }
    }
}

fn parse_equality(chars: &mut Peekable<Chars<'_>>) -> Result<i64> {
    let mut value = parse_relational(chars)?;
    loop {
        skip_ws(chars);
        if take_pair(chars, "==") {
            value = if value == parse_relational(chars)? {
                1
            } else {
                0
            };
        } else if take_pair(chars, "!=") {
            value = if value != parse_relational(chars)? {
                1
            } else {
                0
            };
        } else {
            return Ok(value);
        }
    }
}

fn parse_relational(chars: &mut Peekable<Chars<'_>>) -> Result<i64> {
    let mut value = parse_shift(chars)?;
    loop {
        skip_ws(chars);
        if take_pair(chars, "<=") {
            value = if value <= parse_shift(chars)? { 1 } else { 0 };
        } else if take_pair(chars, ">=") {
            value = if value >= parse_shift(chars)? { 1 } else { 0 };
        } else if take_single(chars, '<') {
            value = if value < parse_shift(chars)? { 1 } else { 0 };
        } else if take_single(chars, '>') {
            value = if value > parse_shift(chars)? { 1 } else { 0 };
        } else {
            return Ok(value);
        }
    }
}

fn parse_shift(chars: &mut Peekable<Chars<'_>>) -> Result<i64> {
    let mut value = parse_add(chars)?;
    loop {
        skip_ws(chars);
        if take_pair(chars, "<<") {
            // Bash wraps the shift count modulo the word size and
            // keeps the 64-bit signed result.
            value = value.wrapping_shl(parse_add(chars)? as u32);
        } else if take_pair(chars, ">>") {
            value = value.wrapping_shr(parse_add(chars)? as u32);
        } else {
            return Ok(value);
        }
    }
}

fn parse_add(chars: &mut Peekable<Chars<'_>>) -> Result<i64> {
    let mut value = parse_mul(chars)?;
    loop {
        skip_ws(chars);
        match chars.next_if(|c| *c == '+' || *c == '-') {
            Some('+') => value = value.wrapping_add(parse_mul(chars)?),
            Some('-') => value = value.wrapping_sub(parse_mul(chars)?),
            _ => break,
        }
    }
    Ok(value)
}

fn parse_mul(chars: &mut Peekable<Chars<'_>>) -> Result<i64> {
    let mut value = parse_pow(chars)?;
    loop {
        skip_ws(chars);
        match chars.next_if(|c| *c == '*' || *c == '/' || *c == '%') {
            Some('*') => value = value.wrapping_mul(parse_pow(chars)?),
            Some('/') => {
                let divisor = parse_pow(chars)?;
                ensure!(divisor != 0, "unsupported expansion");
                // i64::MIN / -1 wraps to i64::MIN in bash.
                value = value.wrapping_div(divisor);
            }
            Some('%') => {
                let divisor = parse_pow(chars)?;
                ensure!(divisor != 0, "unsupported expansion");
                value = value.wrapping_rem(divisor);
            }
            _ => break,
        }
    }
    Ok(value)
}

/// `**`: right-associative, and its operands are unary expressions,
/// so `-2**2` parses as `(-2)**2`. A negative exponent is an error
/// in bash; repeated wrapping multiplication keeps the 64-bit
/// signed result (a zero base with a zero exponent is 1).
fn parse_pow(chars: &mut Peekable<Chars<'_>>) -> Result<i64> {
    let base = parse_unary(chars)?;
    skip_ws(chars);
    if !take_pair(chars, "**") {
        return Ok(base);
    }
    let exponent = parse_pow(chars)?;
    ensure!(exponent >= 0, "unsupported expansion");
    let mut value = 1_i64;
    let mut e = exponent;
    let mut factor = base;
    while e > 0 {
        if e % 2 == 1 {
            value = value.wrapping_mul(factor);
        }
        e /= 2;
        if e > 0 {
            factor = factor.wrapping_mul(factor);
        }
    }
    Ok(value)
}

fn parse_unary(chars: &mut Peekable<Chars<'_>>) -> Result<i64> {
    skip_ws(chars);
    match chars.next() {
        Some('+') => parse_unary(chars),
        Some('-') => Ok(parse_unary(chars)?.wrapping_neg()),
        Some('!') => Ok(if parse_unary(chars)? == 0 { 1 } else { 0 }),
        Some('~') => Ok(!parse_unary(chars)?),
        Some('(') => {
            let value = parse_comma(chars)?;
            skip_ws(chars);
            ensure!(chars.next_if_eq(&')').is_some(), "unsupported expansion");
            Ok(value)
        }
        Some(c) if c.is_ascii_digit() => literal(chars, c),
        _ => bail!("unsupported expansion"),
    }
}

/// Take a two-character operator when it starts at the current
/// position. A lone `*`, `&`, `|`, `<` or `>` is never taken here,
/// so `1 * *2` and similar malformed forms stay opaque.
fn take_pair(chars: &mut Peekable<Chars<'_>>, op: &str) -> bool {
    let mut probe = chars.clone();
    let mut ok = true;
    for c in op.chars() {
        if probe.next_if_eq(&c).is_none() {
            ok = false;
            break;
        }
    }
    if ok {
        *chars = probe;
    }
    ok
}

/// Take one character when it is the current one.
fn take_single(chars: &mut Peekable<Chars<'_>>, c: char) -> bool {
    chars.next_if_eq(&c).is_some()
}

/// Parse an integer literal whose first digit has been consumed.
/// `0x`/`0X` is hex, and a bare `0x` is `0` in bash. `0b`/`0B` is
/// rejected: bash errors on the prefix, with or without digits
/// following it. A leading zero makes the rest octal, `base#digits`
/// uses base 2..=64 with bash's digit table, and anything else is
/// decimal. Bash errors on a digit outside the base, on a base
/// outside 2..=64 and on a `base#` whose base is written with a
/// leading zero, so each stays opaque rather than folding to a
/// guess.
fn literal(chars: &mut Peekable<Chars<'_>>, first: char) -> Result<i64> {
    if first == '0' {
        match chars.peek().copied() {
            Some('x' | 'X') => {
                chars.next();
                return based(chars, 16, true);
            }
            Some('b' | 'B') => bail!("unsupported expansion"),
            _ => {}
        }
    }
    let mut digits = String::from(first);
    while let Some(d) = chars.next_if(|c| c.is_ascii_digit()) {
        digits.push(d);
    }
    if chars.peek() == Some(&'#') {
        chars.next();
        // A base written with a leading zero (`010#`, `0#`) is an
        // error in bash, not an octal base.
        ensure!(
            digits.len() == 1 || !digits.starts_with('0'),
            "unsupported expansion"
        );
        let base: u32 = digits
            .parse()
            .map_err(|_| anyhow::anyhow!("unsupported expansion"))?;
        ensure!((2..=64).contains(&base), "unsupported expansion");
        return based(chars, base, false);
    }
    if digits.len() > 1 && digits.starts_with('0') {
        // Leading zero: octal, and digits 8/9 are errors.
        ensure!(
            digits.bytes().all(|b| (b'0'..=b'7').contains(&b)),
            "unsupported expansion"
        );
        let mut value: i64 = 0;
        for b in digits.bytes() {
            value = value
                .checked_mul(8)
                .and_then(|v| v.checked_add((b - b'0') as i64))
                .ok_or_else(|| anyhow::anyhow!("unsupported expansion"))?;
        }
        return Ok(value);
    }
    digits
        .parse::<i64>()
        .map_err(|_| anyhow::anyhow!("unsupported expansion"))
}

/// Accumulate a based literal (`0x` or `base#`), requiring at least
/// one digit unless `allow_empty` (a bare `0x` is `0` in bash).
fn based(chars: &mut Peekable<Chars<'_>>, base: u32, allow_empty: bool) -> Result<i64> {
    let mut value: i64 = 0;
    let mut any = false;
    while let Some(d) = chars.next_if(|c| c.is_ascii_alphanumeric() || *c == '@' || *c == '_') {
        let digit = digit_value(d, base).ok_or_else(|| anyhow::anyhow!("unsupported expansion"))?;
        value = value
            .checked_mul(base as i64)
            .and_then(|v| v.checked_add(digit as i64))
            .ok_or_else(|| anyhow::anyhow!("unsupported expansion"))?;
        any = true;
    }
    ensure!(allow_empty || any, "unsupported expansion");
    Ok(value)
}

/// Bash's digit value for `c` in `base`, or `None` when bash errors
/// on it. Bases up to 36 are case-insensitive over `0-9a-z`; bases
/// above 36 use `a-z` for 10..=35, `A-Z` for 36..=61, `@` for 62
/// and `_` for 63.
fn digit_value(c: char, base: u32) -> Option<u32> {
    let v = match c {
        '0'..='9' => c as u32 - '0' as u32,
        'a'..='z' => c as u32 - 'a' as u32 + 10,
        'A'..='Z' if base <= 36 => c as u32 - 'A' as u32 + 10,
        'A'..='Z' => c as u32 - 'A' as u32 + 36,
        '@' => 62,
        '_' => 63,
        _ => return None,
    };
    (v < base).then_some(v)
}

/// Capture the raw body of a `$( … )` command substitution, whose
/// opening `$(` is already consumed: parentheses, quotes, escapes
/// and backticks are balanced, and a `$(( … ))` arithmetic
/// expansion inside the body is skipped whole, so a `)` inside
/// either never ends the body. The closing `)` is consumed. A
/// nested `$( … )` inside the body is captured with the same
/// balance, so the body can itself contain substitutions.
fn cmdsubst_body(chars: &mut Peekable<Chars<'_>>) -> Result<String> {
    let mut body = String::new();
    let mut depth = 1i32;
    while let Some(&ch) = chars.peek() {
        match ch {
            '\\' => {
                body.push(ch);
                chars.next();
                match chars.next() {
                    Some(esc) => body.push(esc),
                    None => bail!("unterminated command substitution"),
                }
            }
            '\'' | '"' => {
                let quote = ch;
                body.push(ch);
                chars.next();
                let mut closed = false;
                while let Some(&qch) = chars.peek() {
                    body.push(qch);
                    chars.next();
                    if qch == quote {
                        closed = true;
                        break;
                    }
                }
                ensure!(closed, "unterminated command substitution");
            }
            '`' => {
                let tick = backtick_body(chars)?;
                body.push('`');
                body.push_str(&tick);
                body.push('`');
            }
            '(' => {
                depth += 1;
                body.push(ch);
                chars.next();
            }
            ')' => {
                depth -= 1;
                chars.next();
                if depth == 0 {
                    return Ok(body);
                }
                body.push(')');
            }
            _ => {
                body.push(ch);
                chars.next();
            }
        }
    }
    bail!("unterminated command substitution")
}

/// Capture the raw body of a backtick command substitution, whose
/// opening backtick is already consumed. Inside, a backslash
/// escapes only the backtick, the dollar and the backslash, so a
/// `\n` keeps its backslash; the closing backtick is consumed.
fn backtick_body(chars: &mut Peekable<Chars<'_>>) -> Result<String> {
    let mut body = String::new();
    while let Some(&ch) = chars.peek() {
        match ch {
            '\\' if chars
                .clone()
                .nth(1)
                .is_some_and(|c| c == '`' || c == '$' || c == '\\') =>
            {
                body.push(ch);
                chars.next();
                if let Some(escaped) = chars.next() {
                    body.push(escaped);
                }
            }
            '`' => {
                chars.next();
                ensure!(!body.is_empty(), "unterminated command substitution");
                return Ok(body);
            }
            _ => {
                body.push(ch);
                chars.next();
            }
        }
    }
    bail!("unterminated command substitution")
}

/// Skip each backslash-newline here. Bash removes them before it
/// reads tokens.
fn skip_continuations(chars: &mut Peekable<Chars<'_>>) {
    while chars.peek() == Some(&'\\') && chars.clone().nth(1) == Some('\n') {
        chars.next();
        chars.next();
    }
}

fn variable(chars: &mut Peekable<Chars<'_>>) -> Result<Word> {
    // A backslash-newline can be before the name and also inside it:
    // `$f\<newline>o` is `$fo`.
    skip_continuations(chars);
    if chars.next_if_eq(&'(').is_some() {
        // `$((` opens an arithmetic expansion, not a command
        // substitution.
        if chars.next_if_eq(&'(').is_some() {
            return arithmetic(chars);
        }
        // `$( … )`: the parser resolves the body only where the
        // substituted value is discarded, an assignment value.
        return cmdsubst_body(chars).map(Word::CmdSubst);
    }
    if let Some(c) = chars.next_if(|c| *c == '@' || *c == '*') {
        // `$@` and `$*`: every positional parameter. Function-call
        // expansion splices the call arguments in place; outside a
        // function body the parameter stays unbound and is opaque.
        return Ok(if c == '@' { Word::All } else { Word::Star });
    }
    if chars.next_if_eq(&'{').is_none() {
        let mut name = String::new();
        while let Some(c) = chars.next_if(|c| c.is_ascii_alphanumeric() || *c == '_') {
            name.push(c);
            skip_continuations(chars);
        }
        // A single digit is a positional parameter (`$1`, `$0`). The
        // function expansion in `sh_parse` substitutes it; elsewhere
        // it stays opaque because no binding is known for it.
        if name.len() == 1 && name.as_bytes()[0].is_ascii_digit() {
            return Ok(Word::Var(name));
        }
        ensure!(identifier(&name), "unsupported expansion");
        return Ok(Word::Var(name));
    }
    if chars.next_if_eq(&'#').is_some() {
        // `${#name}`: the length of the value, in bytes.
        let mut name = String::new();
        while let Some(c) = chars.next_if(|c| c.is_ascii_alphanumeric() || *c == '_') {
            name.push(c);
        }
        ensure!(identifier(&name), "unsupported expansion");
        ensure!(chars.next() == Some('}'), "unsupported expansion");
        return Ok(Word::Length { name });
    }
    if chars.next_if_eq(&'!').is_some() {
        // `${!name}`: the value of the variable named by the value
        // of `name`. A plain identifier only: the `${!prefix*}`
        // and `${!prefix@}` name-listing forms and digit names
        // have no single result the checker can decide.
        let mut name = String::new();
        while let Some(c) = chars.next_if(|c| c.is_ascii_alphanumeric() || *c == '_') {
            name.push(c);
        }
        ensure!(identifier(&name), "unsupported expansion");
        ensure!(chars.next() == Some('}'), "unsupported expansion");
        return Ok(Word::Indirect { name });
    }
    if let Some(c) = chars.next_if(|c| *c == '@' || *c == '*') {
        // `${@}` and `${*}`: the same all-parameter forms as the
        // unbraced spellings. Only the bare form is accepted.
        ensure!(chars.next() == Some('}'), "unsupported expansion");
        return Ok(if c == '@' { Word::All } else { Word::Star });
    }
    let mut name = String::new();
    while let Some(c) = chars.next_if(|c| c.is_ascii_alphanumeric() || *c == '_') {
        name.push(c);
    }
    if name.len() == 1 && name.as_bytes()[0].is_ascii_digit() {
        ensure!(chars.next() == Some('}'), "unsupported expansion");
        return Ok(Word::Var(name));
    }
    ensure!(identifier(&name), "unsupported expansion");
    if chars.next_if_eq(&'}').is_some() {
        return Ok(Word::Var(name));
    }
    if let Some('#') = chars.peek() {
        // A prefix trim: `${name#pat}` or `${name##pat}`. The
        // pattern is a literal word only; a glob pattern has many
        // match lengths and stays unsupported.
        chars.next();
        let longest = chars.next_if_eq(&'#').is_some();
        return trim(chars, name, true, longest);
    }
    if let Some('%') = chars.peek() {
        chars.next();
        let longest = chars.next_if_eq(&'%').is_some();
        return trim(chars, name, false, longest);
    }
    if let Some('/') = chars.peek() {
        // A pattern substitution: `${name/pat/repl}` or
        // `${name//pat/repl}`, with the replacement omitted
        // (deleting matches) when no second `/` follows. The
        // `/` anchors and back-references stay opaque.
        chars.next();
        let all = chars.next_if_eq(&'/').is_some();
        return subst(chars, name, all);
    }
    if let Some('^' | ',') = chars.peek() {
        // A case conversion: `${name^^}`, `${name^}`, `${name,,}`
        // or `${name,}`. The doubled form converts every
        // character, the single form only the first.
        let upper = chars.next() == Some('^');
        let all = chars.next_if_eq(&if upper { '^' } else { ',' }).is_some();
        ensure!(chars.next() == Some('}'), "unsupported expansion");
        return Ok(Word::Case { name, upper, all });
    }
    if chars.peek() == Some(&'@') {
        // The `@` case conversions: `${name@U}` converts every
        // character to upper case and `${name@L}` to lower case.
        // Any other `@` operator (quoting, prompt expansion, key
        // binding, attribute listing) is a different expansion
        // and stays unsupported.
        chars.next();
        let upper = match chars.next() {
            Some('U') => true,
            Some('L') => false,
            _ => return Err(anyhow::anyhow!("unsupported expansion")),
        };
        ensure!(chars.next() == Some('}'), "unsupported expansion");
        return Ok(Word::Case {
            name,
            upper,
            all: true,
        });
    }
    if matches!(chars.peek(), Some(':')) && is_substring(chars) {
        // A substring: `${name:offset}` or `${name:offset:length}`,
        // with integer-literal bounds only. A `:` followed by
        // `-` or `+` and a word is a default or alternate form,
        // handled below.
        return substring(chars, name);
    }
    // Parameter expansion with a default, alternate, assign or
    // error word: `${name:-word}`, `${name-word}`, `${name:+word}`,
    // `${name+word}`, `${name:=word}`, `${name=word}`,
    // `${name:?word}` and `${name?word}`. The word after the
    // operator is parsed with the same word rules, so nested
    // expansions keep their structure. A `=` form may name a
    // variable the program must not change (a loop variable, a
    // special variable or an arithmetic name), so the parser
    // gates its target after lexing; a `?` form's message is
    // never evaluated by the checker.
    let colon = chars.next_if_eq(&':').is_some();
    let op = match chars.next_if(|c| matches!(c, '-' | '+' | '=' | '?')) {
        Some(op) => op,
        None => bail!("unsupported expansion"),
    };
    // The whole word has the mark if this expansion is not in quotes.
    let word = word_inner(chars, true, &mut false, false)?;
    ensure!(chars.next() == Some('}'), "unsupported expansion");
    Ok(match op {
        '-' | '+' => Word::Default {
            name,
            use_default: op == '-',
            colon,
            replacement: Box::new(word),
        },
        '=' => Word::Assign {
            name,
            colon,
            replacement: Box::new(word),
        },
        _ => Word::Error {
            name,
            colon,
            message: Box::new(word),
        },
    })
}

/// Parse the pattern of a `${name#pat}` or `${name%pat}` trim up
/// to the closing brace. Only a literal pattern is accepted: the
/// same `word_inner` rules as a default replacement, but any
/// expansion, glob or concatenation keeps the word opaque.
fn trim(
    chars: &mut Peekable<Chars<'_>>,
    name: String,
    prefix: bool,
    longest: bool,
) -> Result<Word> {
    let pattern = word_inner(chars, true, &mut false, false)?;
    ensure!(chars.next() == Some('}'), "unsupported expansion");
    match pattern {
        Word::Lit(text) if !text.is_empty() => Ok(Word::Trim {
            name,
            prefix,
            longest,
            pattern: text,
        }),
        _ => bail!("unsupported expansion"),
    }
}

/// Parse a `${name/pat/repl}` or `${name//pat/repl}` pattern
/// substitution. The pattern is a literal word only, read up to
/// the next unquoted `/` or `}`; a glob, an expansion, an empty
/// pattern or an anchor stays opaque. The replacement is a
/// general word, read to the closing `}`, and may be omitted, in
/// which case the matches are deleted.
fn subst(chars: &mut Peekable<Chars<'_>>, name: String, all: bool) -> Result<Word> {
    let pattern = word_inner(chars, true, &mut false, true)?;
    match pattern {
        Word::Lit(text) if !text.is_empty() => {
            let replacement = if chars.next_if_eq(&'/').is_some() {
                word_inner(chars, true, &mut false, false)?
            } else {
                Word::Lit(String::new())
            };
            ensure!(chars.next() == Some('}'), "unsupported expansion");
            Ok(Word::Subst {
                name,
                all,
                pattern: text,
                replacement: Box::new(replacement),
            })
        }
        _ => bail!("unsupported expansion"),
    }
}

/// Is this `:` a substring colon? A `:` followed by `-` or `+`
/// and a word is a default or alternate form, never a substring,
/// so a negative offset needs the space bash itself requires:
/// `${name: -2}`. Otherwise the next character must be a digit.
fn is_substring(chars: &Peekable<Chars<'_>>) -> bool {
    let mut rest = chars.clone();
    if rest.next() != Some(':') {
        return false;
    }
    match rest.next() {
        Some(' ') => matches!(rest.next(), Some(c) if c == '-' || c == '+' || c.is_ascii_digit()),
        Some(c) => c.is_ascii_digit(),
        None => false,
    }
}

/// Read one integer-literal bound of a substring, with an optional
/// leading sign and an optional leading space. A negative bound
/// without the space is taken from the next sign instead, so it
/// must be preceded by the space; otherwise the colon form is
/// ambiguous with a default and stays opaque.
fn substring_int(chars: &mut Peekable<Chars<'_>>) -> Result<i64> {
    let _ = chars.next_if_eq(&' ');
    let sign = if chars.next_if_eq(&'-').is_some() {
        -1
    } else {
        let _ = chars.next_if_eq(&'+');
        1
    };
    let mut digits = String::new();
    while let Some(c) = chars.next_if(|c| c.is_ascii_digit()) {
        digits.push(c);
    }
    ensure!(!digits.is_empty(), "unsupported expansion");
    let value: i64 = digits
        .parse()
        .map_err(|_| anyhow::anyhow!("unsupported expansion"))?;
    Ok(sign * value)
}

/// Parse a `${name:offset[:length]}` substring. Both bounds are
/// integer literals; an arithmetic expression stays opaque.
fn substring(chars: &mut Peekable<Chars<'_>>, name: String) -> Result<Word> {
    ensure!(chars.next() == Some(':'), "unsupported expansion");
    let offset = substring_int(chars)?;
    let length = if chars.next_if_eq(&':').is_some() {
        Some(substring_int(chars)?)
    } else {
        None
    };
    ensure!(chars.next() == Some('}'), "unsupported expansion");
    Ok(Word::Sub {
        name,
        offset,
        length,
    })
}

/// Read a heredoc delimiter after `<<` or `<<-`. The delimiter is a word
/// whose quote characters are removed; any quoting makes the body literal
/// in bash. A bare delimiter with no word, or one containing an expansion
/// or glob, stays opaque.
fn heredoc_delimiter(chars: &mut Peekable<Chars<'_>>) -> Result<(String, bool)> {
    let mut delim = String::new();
    let mut quoted = false;
    let mut quote: Option<char> = None;
    let mut saw = false;
    while let Some(&c) = chars.peek() {
        if quote.is_none() && " \t\n;|&<>".contains(c) {
            break;
        }
        chars.next();
        match (quote, c) {
            (Some(q), _) if q == c => quote = None,
            (None, '\'' | '"') => {
                quoted = true;
                quote = Some(c);
            }
            (Some('\''), _) => {
                delim.push(c);
                saw = true;
            }
            (_, '$' | '`') => bail!("unsupported heredoc delimiter"),
            (_, '\\') => {
                quoted = true;
                let escaped = chars
                    .next()
                    .ok_or_else(|| anyhow::anyhow!("unfinished escape"))?;
                ensure!(escaped != '\n', "line continuation");
                delim.push(escaped);
                saw = true;
            }
            (None, '*' | '?') => bail!("unsupported heredoc delimiter"),
            (None, _) if !c.is_ascii_alphanumeric() && !"_.-".contains(c) => {
                bail!("unsupported heredoc delimiter")
            }
            _ => {
                delim.push(c);
                saw = true;
            }
        }
    }
    ensure!(
        quote.is_none() && saw && !delim.is_empty(),
        "unsupported heredoc delimiter"
    );
    Ok((delim, quoted))
}

/// Collect one heredoc body: lines until a line whose tab-stripped
/// form equals `delim`. Returns the body text (lines joined with
/// newlines, no trailing newline). A `<<-` body strips leading tabs
/// from every line, as bash does. EOF before the delimiter is opaque.
fn collect_heredoc(
    chars: &mut Peekable<Chars<'_>>,
    delim: &str,
    strip_tabs: bool,
) -> Result<String> {
    let mut body = String::new();
    loop {
        let mut line = String::new();
        let mut got = false;
        while let Some(&c) = chars.peek() {
            got = true;
            chars.next();
            if c == '\n' {
                break;
            }
            line.push(c);
        }
        ensure!(got, "unterminated heredoc");
        let check = if strip_tabs {
            line.trim_start_matches('\t')
        } else {
            &line[..]
        };
        if check == delim {
            return Ok(body);
        }
        let stored = if strip_tabs { check.to_owned() } else { line };
        if !body.is_empty() {
            body.push('\n');
        }
        body.push_str(&stored);
    }
}

/// Maximum number of words one brace expansion may fan a word into.
/// Bash has no such cap; the bound keeps a huge range from turning
/// one short source into an unbounded plan. An expansion past it is
/// opaque.
const BRACE_EXPANSION_LIMIT: usize = 64;

/// Characters that keep a brace alternative from expanding as a
/// literal: an expansion, a quote, an escape or a glob. A nested
/// brace group is expanded by the caller instead.
fn brace_dynamic(text: &str) -> bool {
    text.chars()
        .any(|c| matches!(c, '$' | '`' | '\\' | '\'' | '"' | '*' | '?'))
}

/// Split a brace body on its top-level commas. The split keeps
/// nested groups whole, so a nested comma still expands on the
/// next pass.
fn split_top_commas(body: &str) -> Vec<String> {
    let mut alts: Vec<String> = Vec::new();
    let mut cur = String::new();
    let mut depth = 0usize;
    for c in body.chars() {
        match c {
            '{' => {
                depth += 1;
                cur.push(c);
            }
            '}' => {
                depth = depth.saturating_sub(1);
                cur.push(c);
            }
            ',' if depth == 0 => alts.push(std::mem::take(&mut cur)),
            _ => cur.push(c),
        }
    }
    alts.push(cur);
    alts
}

/// Expand one brace body (the text between `{` and `}`) into its
/// alternatives, or return `None` when the body is not a brace
/// expansion in bash: no top-level comma and no integer range.
/// A comma list must carry at least one top-level comma. An
/// alternative that carries an expansion, a quote, an escape or a
/// glob keeps the whole expansion opaque. The caller expands any
/// nested group an alternative still holds.
fn brace_body(body: &str) -> Result<Option<Vec<String>>> {
    // Bash looks for commas first: `{a,../b}` is a list, not a range.
    let alts = split_top_commas(body);
    if alts.len() > 1 {
        ensure!(
            !alts.iter().any(|a| brace_dynamic(a)),
            "unsupported expansion"
        );
        return Ok(Some(alts));
    }
    if let Some((lo, rest)) = body.split_once("..") {
        // A `..` body is a range candidate, and a malformed one
        // (`{1..}`, `{1..x}`, `{1...5}`) stays literal text.
        let (hi, step) = match rest.split_once("..") {
            Some((hi, step)) if !step.contains("..") => (hi, Some(step)),
            Some(_) => return Ok(None),
            None => (rest, None),
        };
        let width = lo.len().max(hi.len());
        let Some((lo, lo_pad)) = range_bound(lo)? else {
            return Ok(None);
        };
        let Some((hi, hi_pad)) = range_bound(hi)? else {
            return Ok(None);
        };
        // With a leading zero in one bound, Bash fills each value to the
        // length of the longer bound, and the sign counts.
        let pad = if lo_pad || hi_pad { width } else { 0 };
        return integer_range(lo, hi, pad, step);
    }
    Ok(None)
}

/// Whether Bash expands `{body}` as a range of numbers or letters.
fn is_range(body: &str) -> bool {
    let letter = |s: &str| s.len() == 1 && s.as_bytes()[0].is_ascii_alphabetic();
    let number = |s: &str| {
        let digits = s.strip_prefix(['-', '+']).unwrap_or(s);
        !digits.is_empty() && digits.bytes().all(|c| c.is_ascii_digit())
    };
    let parts: Vec<&str> = body.split("..").collect();
    matches!(parts.len(), 2 | 3)
        && (parts[..2].iter().all(|s| letter(s)) || parts[..2].iter().all(|s| number(s)))
        && parts[2..].iter().all(|s| number(s))
}

/// The values of an integer range `{lo..hi}` or `{lo..hi..step}`,
/// stepping from `lo` toward `hi` and zero-padding to the widest
/// bound. A zero step or a step whose sign points away from `hi`
/// is opaque, as is any range past the word limit.
fn integer_range(lo: i64, hi: i64, pad: usize, step: Option<&str>) -> Result<Option<Vec<String>>> {
    let step = match step {
        Some(text) => {
            let Some((step, _)) = range_bound(text)? else {
                return Ok(None);
            };
            ensure!(step != 0, "unsupported expansion");
            ensure!((hi >= lo) == (step > 0), "unsupported expansion");
            step
        }
        None => {
            if hi >= lo {
                1
            } else {
                -1
            }
        }
    };
    let mut values = Vec::new();
    let mut current = lo;
    loop {
        values.push(range_value(current, pad));
        ensure!(
            values.len() <= BRACE_EXPANSION_LIMIT,
            "unsupported expansion"
        );
        if (step > 0 && current >= hi) || (step < 0 && current <= hi) {
            break;
        }
        current = current
            .checked_add(step)
            .ok_or_else(|| anyhow::anyhow!("unsupported expansion"))?;
    }
    Ok(Some(values))
}

/// One integer bound of a range: a decimal integer with an
/// optional leading sign. `None` for a spelling bash does not
/// take as a number. The flag tells whether it has a leading zero.
fn range_bound(text: &str) -> Result<Option<(i64, bool)>> {
    let (sign, digits) = match text.strip_prefix('-') {
        Some(rest) => ("-", rest),
        None => match text.strip_prefix('+') {
            Some(rest) => ("+", rest),
            None => ("", text),
        },
    };
    if digits.is_empty() || !digits.bytes().all(|c| c.is_ascii_digit()) {
        return Ok(None);
    }
    let value: i64 = digits
        .parse()
        .map_err(|_| anyhow::anyhow!("unsupported expansion"))?;
    let value = if sign == "-" { -value } else { value };
    let pad = sign != "+" && digits.len() > 1 && digits.starts_with('0');
    Ok(Some((value, pad)))
}

fn range_value(value: i64, pad: usize) -> String {
    let digits = value.unsigned_abs().to_string();
    let sign = if value < 0 { "-" } else { "" };
    let zeros = pad.saturating_sub(sign.len() + digits.len());
    format!("{sign}{}{digits}", "0".repeat(zeros))
}

fn word(chars: &mut Peekable<Chars<'_>>) -> Result<Word> {
    let mut expands = false;
    let word = word_inner(chars, false, &mut expands, false)?;
    Ok(match word {
        // Constant arithmetic is a number already.
        Word::Glob(_) | Word::Lit(_) => word,
        Word::Concat(ref parts) if parts.iter().all(|part| matches!(part, Word::Lit(_))) => word,
        _ if expands => Word::Split(Box::new(word)),
        _ => word,
    })
}

/// Expand the brace groups of one raw word into one literal word
/// per alternative, in bash's order. The first unquoted `{` is
/// tried first; a group whose body has no top-level comma and is
/// no integer range is not an expansion, so the search retries
/// from the next `{` inside it (`{a{b,c}d}` fans to `{abd}`
/// `{acd}`, `{{a,b}}` to `{a}` `{b}`). A group that never expands
/// leaves the word literal, as does an unterminated group. An
/// expansion, a quote, an escape or a glob before the first group
/// or inside an alternative keeps the word opaque, so every
/// result is plain literal text. `start` is the byte offset the
/// search resumes from, so a `{` already tried stays literal.
fn expand_brace_text(text: &str, start: usize) -> Result<Option<Vec<String>>> {
    let bytes = text.as_bytes();
    let mut i = start;
    while i < bytes.len() {
        match bytes[i] {
            b'{' => break,
            b'\\' | b'$' | b'`' | b'\'' | b'"' | b'*' | b'?' => return Ok(None),
            _ => i += 1,
        }
    }
    if i >= bytes.len() {
        return Ok(None);
    }
    // Find the `}` matching this `{`.
    let mut depth = 1usize;
    let mut j = i + 1;
    while j < bytes.len() && depth > 0 {
        match bytes[j] {
            b'{' => depth += 1,
            b'}' => depth -= 1,
            _ => {}
        }
        j += 1;
    }
    if depth > 0 {
        // Unterminated: bash keeps the text literal.
        return Ok(None);
    }
    let body = &text[i + 1..j - 1];
    let Some(alternatives) = brace_body(body)? else {
        // Bash can remove the outer braces of `{{a,b}../c}` and `{a}../b{,}}`.
        let rest = &text[j..];
        ensure!(
            !(body.contains('{') && body.contains(".."))
                && !(rest.contains('}') && (rest.contains(',') || rest.contains(".."))),
            "unsupported expansion"
        );
        return expand_brace_text(text, i + 1);
    };
    let prefix = &text[..i];
    let suffix = &text[j..];
    if brace_dynamic(suffix) {
        bail!("unsupported expansion");
    }
    let mut words: Vec<String> = Vec::new();
    for alt in alternatives {
        let combined = format!("{prefix}{alt}{suffix}");
        match expand_brace_text(&combined, 0)? {
            Some(fanned) => words.extend(fanned),
            None => words.push(combined),
        }
        ensure!(
            words.len() <= BRACE_EXPANSION_LIMIT,
            "unsupported expansion"
        );
    }
    Ok(Some(words))
}

/// Lex one word, fanning an unquoted brace expansion out into one
/// word per alternative. The raw word is collected first, so a
/// group anywhere in it (prefix, suffix or nested) expands
/// through `expand_brace_text`; a word with no expansion is lexed
/// by the plain word rules, which keep the braces as text. Words
/// inside `${...}` never reach here, so a `}` there keeps ending
/// the replacement word.
fn lex_word(chars: &mut Peekable<Chars<'_>>) -> Result<Vec<Word>> {
    if matches!(chars.peek(), Some('\\' | '$' | '`' | '\'' | '"')) {
        return Ok(vec![word(chars)?]);
    }
    let mut scan = chars.clone();
    let mut raw = String::new();
    while let Some(&c) = scan.peek() {
        if " \t\n;|&<>()".contains(c) {
            break;
        }
        raw.push(c);
        scan.next();
    }
    if !raw.contains('{') {
        return Ok(vec![word(chars)?]);
    }
    let Some(words) = expand_brace_text(&raw, 0)? else {
        return Ok(vec![word(chars)?]);
    };
    // Bash does not expand braces in the value of an assignment, and a word
    // that gets the form of an assignment from its braces is none.
    ensure!(
        !std::iter::once(&raw).chain(&words).any(|w| {
            w.split_once('=')
                .is_some_and(|(name, _)| identifier(name.strip_suffix('+').unwrap_or(name)))
        }),
        "brace expansion in an assignment"
    );
    *chars = scan;
    // The other rules for words apply to each result.
    words
        .iter()
        .map(|text| {
            let mut rest = text.chars().peekable();
            let word = word(&mut rest)?;
            ensure!(rest.peek().is_none(), "unsupported expansion");
            Ok(word)
        })
        .collect()
}

/// Whether Bash expands a `~` after the unquoted text `lit`, because the
/// word looks like an assignment: directly after `name=`, or after a `:`
/// in the value.
fn assigns_here(lit: &str) -> bool {
    lit.split_once('=')
        .is_some_and(|(name, value)| identifier(name) && (value.is_empty() || value.ends_with(':')))
}

/// Lex one word. When `in_default` is set, an unquoted `}` ends the
/// word without being consumed, so a `${name:-word}` replacement
/// stops at its closing brace. `expands` becomes true at an expansion
/// without quotes, whose value Bash splits and matches with file names.
fn word_inner(
    chars: &mut Peekable<Chars<'_>>,
    in_default: bool,
    expands: &mut bool,
    stop_slash: bool,
) -> Result<Word> {
    let mut lit = String::new();
    let mut parts = Vec::new();
    let mut quote = None;
    // Whether the word has no quote or escape so far.
    let mut plain = true;
    let mut saw_glob = false;
    // Whether the word has a `{` without quotes, whether a comma can come after
    // it, and the text without quotes after the last `{`.
    let (mut braces, mut list) = (false, false);
    let mut group: Option<String> = None;
    while let Some(&c) = chars.peek() {
        if stop_slash && quote.is_none() && c == '/' {
            break;
        }
        if quote.is_none() && " \t\n;|&<>".contains(c) {
            break;
        }
        // `)` closes a `case` pattern list, except when it closes a
        // folded `name()` function header.
        if quote.is_none()
            && c == ')'
            && !(parts.is_empty()
                && lit.ends_with('(')
                && lit[..lit.len() - 1]
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || c == '_'))
        {
            break;
        }
        if in_default && quote.is_none() && c == '}' {
            break;
        }
        chars.next();
        // A comma counts also in quotes: Bash removes the braces of `{","a}`.
        list |= braces && (c == ',' || c == '$' && chars.peek() == Some(&'{'));
        if let Some(group) = &mut group
            && quote.is_none()
            && c != '{'
            && c != '}'
        {
            group.push(c);
        }
        match (quote, c) {
            (Some(q), _) if q == c => quote = None,
            (None, '\'' | '"') => {
                quote = Some(c);
                plain = false;
            }
            (Some('\''), _) => lit.push(c),
            (_, '$') => {
                flush(&mut lit, &mut parts);
                *expands |= quote.is_none();
                parts.push(match variable(chars)? {
                    // Without quotes, Bash splits `$*` into words, as it
                    // does for `$@`.
                    Word::Star if quote.is_none() => Word::All,
                    other => other,
                });
            }
            (_, '`') => {
                flush(&mut lit, &mut parts);
                *expands |= quote.is_none();
                parts.push(Word::CmdSubst(backtick_body(chars)?));
            }
            (_, '\\') => {
                plain = false;
                let escaped = chars
                    .next()
                    .ok_or_else(|| anyhow::anyhow!("unfinished escape"))?;
                // A backslash-newline is removed before tokenization,
                // inside words and double quotes alike. Single quotes
                // never reach this arm: the arm above keeps their
                // backslashes literal.
                if escaped == '\n' {
                    continue;
                }
                if quote.is_some() && !"\\\"$`".contains(escaped) {
                    lit.push('\\');
                }
                lit.push(escaped);
            }
            // `)` closes a `case` pattern list; the peek check above
            // stops before it, so it never reaches this match.
            // `*` and `?` are glob characters in ordinary words, but
            // they are the only pattern syntax a `case` arm accepts
            // here. The lexer flags them so the parser rejects them
            // outside a `case` pattern list.
            (None, '*' | '?') => {
                saw_glob = true;
                lit.push(c);
            }
            // A `#` inside a word is literal text, as in `a#b` or
            // `foo#bar.txt`. Only a `#` at the start of a word is a
            // comment, and the top-level loop discards those before
            // a word starts.
            (None, '#') => lit.push(c),
            // A leading `~` expands to `$HOME`, and so does one at the
            // start of the value, or after a `:` in the value, of a
            // word that looks like an assignment, such as `a=~/f` or
            // `PATH=/bin:~/bin`. Nothing before it may be quoted. The
            // word becomes a concatenation with the variable, or the
            // bare variable for a lone `~`. The checker decides
            // `HOME` from the environment it binds, exactly as for
            // `$HOME`; unbound, it stays opaque. In `${x:-~}` the
            // result depends on quotes outside the braces.
            (None, '~')
                if plain
                    && !in_default
                    && parts.is_empty()
                    && (lit.is_empty() || assigns_here(&lit))
                    && chars
                        .peek()
                        .is_none_or(|c| *c == '/' || " \t\n;|&<>".contains(*c)) =>
            {
                flush(&mut lit, &mut parts);
                parts.push(Word::Var("HOME".to_owned()));
            }
            // In these places Bash may expand `~` in another way, as in
            // `~user`, or keep it, as in `--a=~/f`, so refuse it. After
            // other characters `~` and `^` are literal, as in `HEAD~1`
            // and `v1^`.
            (None, '~') if (parts.is_empty() && lit.is_empty()) || lit.ends_with(['=', ':']) => {
                bail!("unsupported shell metacharacter")
            }
            (None, '^') if parts.is_empty() && (lit.is_empty() || lit.ends_with(['=', ':'])) => {
                bail!("unsupported shell metacharacter")
            }
            // `()` after a bare identifier is a function-definition
            // header; the parser decides from the token stream. `()`
            // anywhere else is a metacharacter, as before.
            (None, '(')
                if parts.is_empty()
                    && !lit.is_empty()
                    && lit.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') =>
            {
                lit.push(c);
            }
            (None, ')') if parts.is_empty() && lit.ends_with('(') => {
                lit.push(c);
            }
            // Braces that are not a brace expansion stay literal,
            // as in bash: `{a}` and an unterminated `{a` are
            // ordinary word text.
            // `expand_brace_text` has expanded the supported forms. In the
            // other words, such as `"a"{b,c}` or `{a},b}`, a group with a
            // comma or a range can also be an expansion.
            (None, '{' | '}') => {
                ensure!(
                    c == '{' || !(list || group.as_deref().is_some_and(is_range)),
                    "unsupported expansion"
                );
                group = (c == '{').then(String::new);
                braces |= c == '{';
                lit.push(c);
            }
            (None, _) if !c.is_ascii_alphanumeric() && !"_./,:@%+=-~^".contains(c) => {
                bail!("unsupported shell metacharacter")
            }
            _ => lit.push(c),
        }
    }
    ensure!(quote.is_none(), "unterminated quote");
    if parts.is_empty() {
        ensure!(
            !matches!(chars.peek(), Some('<' | '>'))
                || lit.is_empty()
                || !lit.bytes().all(|c| c.is_ascii_digit()),
            "descriptor redirection"
        );
        // `{name}>file` also sets the variable.
        ensure!(
            !matches!(chars.peek(), Some('<' | '>'))
                || !lit
                    .strip_prefix('{')
                    .and_then(|s| s.strip_suffix('}'))
                    .is_some_and(identifier),
            "descriptor redirection"
        );
        return if saw_glob {
            Ok(Word::Glob(lit))
        } else {
            Ok(Word::Lit(lit))
        };
    }
    flush(&mut lit, &mut parts);
    if parts.len() == 1 {
        let part = parts.remove(0);
        return if saw_glob {
            match part {
                Word::Lit(s) => Ok(Word::Glob(s)),
                Word::Default { .. } | Word::Assign { .. } | Word::Error { .. } => {
                    bail!("unsupported expansion")
                }
                other => Ok(other),
            }
        } else {
            Ok(part)
        };
    }
    if saw_glob {
        ensure!(
            !parts.iter().any(|p| matches!(
                p,
                Word::Default { .. } | Word::Assign { .. } | Word::Error { .. }
            )),
            "unsupported expansion"
        );
        Ok(Word::Glob(
            parts
                .iter()
                .map(|p| match p {
                    Word::Lit(s) => s.clone(),
                    Word::Glob(s) => s.clone(),
                    _ => String::new(),
                })
                .collect::<Vec<_>>()
                .join(""),
        ))
    } else {
        Ok(Word::Concat(parts))
    }
}

/// Read a descriptor-numbered redirection at the start of a token.
/// The digits are a descriptor only when unquoted and touching the
/// operator, so this is decided here: the parser no longer sees
/// quotes or spaces. `1<`, `1>`, `1>>`, `1>&M` and `1<&M` keep the
/// plain kinds of the unnumbered forms, since the shell treats the
/// first descriptor as the default one. A leading `2>` keeps its
/// historical spelling, as do `2>>` and `2>&1`. Every other
/// descriptor lowers to one generic `fd` operator carrying `N`, the
/// operator and the dup target; the parser maps a file form to a
/// `fd_in` / `fd_out` kind and a dup form to `fd_dup`. `&>FILE`
/// and `&>>FILE` are the both-streams forms of `1>` and `1>>` and
/// keep the plain output kinds. An empty dup target, a non-digit
/// dup target, or a dup that does not end on a delimiter stays
/// opaque. A bare `&` is the background separator, handled by
/// the parser.
fn fd_operator(chars: &mut Peekable<Chars<'_>>) -> Result<Option<String>> {
    // Unnumbered dups: `>&M`, `>&-`, `<&M` and `<&-` name the
    // default descriptor, `1` for output and `0` for input, so they
    // take the same `fd:` operators as `1>&M` and `0<&M` and the
    // parser decides them through the one dup rule. A non-digit or
    // multi-digit target, or one glued to more text, stays opaque.
    if matches!(chars.peek(), Some('>' | '<')) && chars.clone().nth(1) == Some('&') {
        let mut rest = chars.clone();
        let Some(opener) = rest.next() else {
            return Ok(None);
        };
        rest.next();
        let tail = match rest.next() {
            Some('-') => {
                ensure!(
                    rest.peek().is_none_or(|c| " \t\n;|&".contains(*c)),
                    "descriptor redirection"
                );
                format!("{opener}&-")
            }
            Some(d) if d.is_ascii_digit() => {
                let mut target = String::from(d);
                while let Some(d) = rest.next_if(|c| c.is_ascii_digit()) {
                    target.push(d);
                }
                ensure!(
                    target.parse::<i32>().is_ok_and(|n| n <= 9)
                        && rest.peek().is_none_or(|c| " \t\n;|&".contains(*c)),
                    "descriptor redirection"
                );
                format!("{opener}&{target}")
            }
            _ => return Err(anyhow::anyhow!("descriptor redirection")),
        };
        *chars = rest;
        return Ok(Some(format!(
            "fd:{}{tail}",
            if opener == '>' { "1" } else { "0" }
        )));
    }
    // Both-streams forms: `&>` / `&>>` are `1>` / `1>>` in one
    // operator, so they keep the plain output kinds.
    if chars.peek() == Some(&'&') && chars.clone().nth(1) == Some('>') {
        let mut rest = chars.clone();
        rest.next();
        rest.next();
        if rest.next_if_eq(&'>').is_some() {
            *chars = rest;
            return Ok(Some(">>".to_owned()));
        }
        *chars = rest;
        return Ok(Some(">".to_owned()));
    }
    let mut rest = chars.clone();
    let mut digits = String::new();
    while let Some(d) = rest.next_if(|c| c.is_ascii_digit()) {
        digits.push(d);
    }
    if digits.is_empty() {
        return Ok(None);
    }
    let Some(op) = rest.peek().copied() else {
        return Ok(None);
    };
    if op != '<' && op != '>' {
        return Ok(None);
    }
    rest.next();
    let fd: i32 = digits
        .parse()
        .map_err(|_| anyhow::anyhow!("descriptor redirection"))?;
    ensure!(fd <= 9, "descriptor redirection");
    let mut tail = String::from(&digits);
    tail.push(op);
    if op == '>' && rest.next_if_eq(&'>').is_some() {
        // `N>>&M` is not a form Bash accepts, so a `&` after the
        // append marker is refused here rather than read as a dup.
        ensure!(rest.peek() != Some(&'&'), "descriptor redirection");
        tail.push('>');
    } else if op == '<' && rest.next_if_eq(&'<').is_some() {
        // `N<<<` is a herestring on descriptor `N`.
        if rest.next_if_eq(&'<').is_some() {
            tail.push('<');
            tail.push('<');
        } else {
            return Err(anyhow::anyhow!("descriptor redirection"));
        }
    }
    if rest.peek() == Some(&'&') {
        rest.next();
        match rest.next() {
            Some('-') => {
                ensure!(
                    rest.peek().is_none_or(|c| " \t\n;|&".contains(*c)),
                    "descriptor redirection"
                );
                tail.push('&');
                tail.push('-');
            }
            Some(d) if d.is_ascii_digit() => {
                let mut target = String::from(d);
                while let Some(d) = rest.next_if(|c| c.is_ascii_digit()) {
                    target.push(d);
                }
                ensure!(
                    target.parse::<i32>().is_ok_and(|n| n <= 9)
                        && rest.peek().is_none_or(|c| " \t\n;|&".contains(*c)),
                    "descriptor redirection"
                );
                tail.push('&');
                tail.push_str(&target);
            }
            _ => return Err(anyhow::anyhow!("descriptor redirection")),
        }
    }
    *chars = rest;
    // The unnumbered-equivalent spellings stay byte-identical:
    // descriptor 1 is the default for output and descriptor 0
    // for input, so `1>`, `0<`, `1>>` and the `1>&M` / `1<&M`
    // dups keep the plain kinds of their unnumbered forms.
    if tail == "1>" || tail == "1>>" || tail == "0<" || tail == "2>" || tail == "2>>" {
        return Ok(Some(
            tail.replace("1>", ">")
                .replace("1>>", ">>")
                .replace("0<", "<"),
        ));
    }
    if tail == "2>&1" {
        return Ok(Some(tail));
    }
    Ok(Some(format!("fd:{tail}")))
}

pub fn lex(source: &str) -> Result<Vec<Token>> {
    ensure!(
        source.len() <= 65536 && !source.contains('\0'),
        "invalid shell source"
    );
    let mut chars = source.chars().peekable();
    let mut tokens = Vec::new();
    let mut operators = 0;
    // Heredocs pending collection, in order:
    // (delimiter, quoted, strip_tabs, index of the `heredoc` token).
    // Bodies are read when the newline ending the command line is
    // reached, and each body token is spliced directly after its
    // operator so later words on the line do not separate them.
    let mut pending: Vec<(String, bool, bool, usize)> = Vec::new();
    while let Some(&c) = chars.peek() {
        ensure!(tokens.len() < 512 && operators < 32, "shell plan too large");
        if c == ' ' || c == '\t' {
            chars.next();
            continue;
        }
        // A backslash-newline between tokens is removed before
        // tokenization, so it joins nothing and separates nothing.
        if c == '\\' {
            let mut rest = chars.clone();
            rest.next();
            if rest.next_if_eq(&'\n').is_some() {
                chars = rest;
                continue;
            }
        }
        // A `#` at the start of a word starts a comment: discard the
        // rest of the line. The newline itself is left in place so
        // the comment still separates the words before and after it
        // exactly as a line break does. A `#` inside a word never
        // reaches here, because `word` consumes the whole word.
        if c == '#' {
            while let Some(&d) = chars.peek() {
                if d == '\n' {
                    break;
                }
                chars.next();
            }
            continue;
        }
        if let Some(op) = fd_operator(&mut chars)? {
            // Leak the one heap string so the token set stays
            // `'static` like the others; a command line has at most
            // 32 operators, so the leak is bounded by the input.
            tokens.push(Token::Op(op.leak()));
            operators += 1;
            continue;
        }
        // `=~` is the `[[ ]]` regex-match operator only as a whole
        // token, so a `=~` glued to a word stays part of the word.
        let mut pair = chars.clone();
        if c == '='
            && pair.next().is_some()
            && pair.next_if_eq(&'~').is_some()
            && pair.peek().is_none_or(|d| " \t\n;|&<>".contains(*d))
        {
            chars = pair;
            tokens.push(Token::Op("=~"));
            operators += 1;
            continue;
        }
        // `[[` and `]]` are condition operators only as whole tokens,
        // so a bracket pair glued to a word stays part of the word.
        let mut pair = chars.clone();
        if (c == '[' || c == ']')
            && pair.next().is_some()
            && pair.next_if_eq(&c).is_some()
            && pair.peek().is_none_or(|d| " \t\n;|&<>".contains(*d))
        {
            chars = pair;
            tokens.push(Token::Op(if c == '[' { "[[" } else { "]]" }));
            operators += 1;
            continue;
        }
        // `[`, `]` and `!` are literal as whole words. Within a word they can
        // form a pattern that the shell expands, such as `[s]ecret`.
        let mut rest = chars.clone();
        if "[]!".contains(c)
            && rest.next().is_some()
            && rest.peek().is_none_or(|c| " \t\n;|&<>".contains(*c))
        {
            chars = rest;
            tokens.push(Token::Word(Word::Lit(c.to_string())));
            continue;
        }
        // `(( ... ))` arithmetic: capture the raw expression so the
        // parser can desugar it without giving the checker a command
        // to model. Nested parentheses are tracked so a `))` inside
        // them does not end the command early.
        if c == '(' {
            let mut peek = chars.clone();
            peek.next();
            if peek.next_if_eq(&'(').is_some() {
                chars.next();
                chars.next();
                let mut depth: i32 = 0;
                let mut expr = String::new();
                let mut closed = false;
                while let Some(&ch) = chars.peek() {
                    let mut pair = chars.clone();
                    if depth == 0
                        && pair.next_if_eq(&')').is_some()
                        && pair.next_if_eq(&')').is_some()
                    {
                        chars.next();
                        chars.next();
                        closed = true;
                        break;
                    }
                    match ch {
                        '(' => depth += 1,
                        ')' => {
                            if depth == 0 {
                                bail!("unterminated arithmetic");
                            }
                            depth -= 1;
                        }
                        '"' | '\'' | '$' | '`' | '\\' | '\n' => {
                            bail!("unsupported arithmetic");
                        }
                        _ => {}
                    }
                    expr.push(ch);
                    chars.next();
                }
                ensure!(
                    closed && depth == 0 && !expr.trim().is_empty(),
                    "unsupported arithmetic"
                );
                tokens.push(Token::Arith(expr));
                operators += 1;
                continue;
            }
        }
        // Process substitution: `<(...)` feeds the enclosing command
        // from a child program and `>(...)` drains it into one, so
        // the operator is recognised only as a whole token. A
        // `<` or `>` followed by `(` inside a word keeps its previous
        // handling. The body is captured raw, with parentheses,
        // quotes, escapes and backticks balanced, so the parser can
        // lex it as its own program; a nested substitution inside
        // the body is refused there.
        if (c == '<' || c == '>') && chars.clone().nth(1) == Some('(') {
            let input = c == '<';
            chars.next();
            chars.next();
            let mut depth = 1i32;
            let mut body = String::new();
            let mut closed = false;
            while let Some(&ch) = chars.peek() {
                match ch {
                    '\\' => {
                        body.push(ch);
                        chars.next();
                        match chars.next() {
                            Some(esc) => body.push(esc),
                            None => bail!("unterminated process substitution"),
                        }
                    }
                    '\'' | '"' => {
                        let quote = ch;
                        body.push(ch);
                        chars.next();
                        let mut closed_quote = false;
                        while let Some(&qch) = chars.peek() {
                            body.push(qch);
                            chars.next();
                            if qch == quote {
                                closed_quote = true;
                                break;
                            }
                        }
                        ensure!(closed_quote, "unterminated process substitution");
                    }
                    '`' => {
                        body.push(ch);
                        chars.next();
                        let mut closed_tick = false;
                        while let Some(&tch) = chars.peek() {
                            body.push(tch);
                            chars.next();
                            if tch == '`' {
                                closed_tick = true;
                                break;
                            }
                        }
                        ensure!(closed_tick, "unterminated process substitution");
                    }
                    '(' => {
                        depth += 1;
                        body.push(ch);
                        chars.next();
                    }
                    ')' => {
                        depth -= 1;
                        chars.next();
                        if depth == 0 {
                            closed = true;
                            break;
                        }
                        body.push(')');
                    }
                    _ => {
                        body.push(ch);
                        chars.next();
                    }
                }
            }
            ensure!(
                closed && !body.trim().is_empty(),
                "unterminated process substitution"
            );
            tokens.push(Token::ProcSubst { input, body });
            operators += 1;
            continue;
        }
        // A fd operator was not matched above, so a digit word
        // touching `<` or `>` is a descriptor form the fd reader
        // refused (a descriptor over 9, a fourth `<`, a bad dup);
        // never let it fall through to a plain word.
        if c.is_ascii_digit()
            && chars
                .clone()
                .find(|ch| !ch.is_ascii_digit())
                .is_some_and(|ch| ch == '<' || ch == '>')
        {
            bail!("descriptor redirection");
        }
        if c == ')' || c == '(' {
            chars.next();
            tokens.push(Token::Op(if c == ')' { ")" } else { "(" }));
            operators += 1;
            continue;
        }
        // `{` and `}` are reserved words only as whole tokens, so they
        // become operators only when a delimiter follows. A brace
        // inside a word keeps its previous handling.
        if (c == '{' || c == '}')
            && chars
                .clone()
                .nth(1)
                .is_none_or(|d| " \t\n;|&<>()".contains(d))
        {
            chars.next();
            tokens.push(Token::Op(if c == '{' { "{" } else { "}" }));
            operators += 1;
            continue;
        }
        if !"\n;|&<>".contains(c) {
            for word in lex_word(&mut chars)? {
                tokens.push(Token::Word(word));
            }
            continue;
        }
        // A heredoc operator is handled here, not by the generic match:
        // the delimiter is read now, and the body is collected when the
        // newline ending this command line is reached.
        if c == '<' && chars.clone().nth(1) == Some('<') && chars.clone().nth(2) != Some('<') {
            chars.next();
            chars.next();
            let strip_tabs = chars.next_if_eq(&'-').is_some();
            let (delim, quoted) = heredoc_delimiter(&mut chars)?;
            tokens.push(Token::Op("heredoc"));
            pending.push((delim, quoted, strip_tabs, tokens.len() - 1));
            operators += 1;
            continue;
        }
        chars.next();
        let op = match c {
            // `<<<` is a herestring: it feeds one word plus a newline on
            // stdin. A fourth `<` has no meaning here, so it stays opaque.
            '<' if chars.next_if_eq(&'<').is_some() => {
                if chars.next_if_eq(&'<').is_some() {
                    "herestring"
                } else {
                    bail!("unsupported shell metacharacter")
                }
            }
            // A newline ends the command line: collect every pending
            // heredoc body, in order, before the `;` token is emitted.
            // A blank line with no pending heredocs stays skipped.
            '\n' if !pending.is_empty() => {
                let queued = std::mem::take(&mut pending);
                // Collect bodies in operator order, then splice
                // each directly after its `heredoc` token, last
                // first so earlier insertions do not shift indices.
                let mut bodies = Vec::with_capacity(queued.len());
                for (delim, quoted, strip_tabs, at) in &queued {
                    bodies.push((
                        *at,
                        *quoted,
                        delim.clone(),
                        collect_heredoc(&mut chars, delim, *strip_tabs)?,
                    ));
                }
                for (at, quoted, delim, body) in bodies.into_iter().rev() {
                    tokens.insert(at + 1, Token::Heredoc(delim, quoted, body));
                }
                if tokens.is_empty() || matches!(tokens.last(), Some(Token::Op(";"))) {
                    continue;
                }
                ";"
            }
            // A newline right after a pipe or logical operator is a
            // continuation, not a separator: the next command still
            // belongs to the same pipeline. This is also what lets a
            // comment end a line after `|`, `&&` or `||`.
            '\n' if tokens.is_empty()
                || matches!(
                    tokens.last(),
                    Some(Token::Op(";"))
                        | Some(Token::Op("|"))
                        | Some(Token::Op("&&"))
                        | Some(Token::Op("||"))
                ) =>
            {
                continue;
            }
            ';' => {
                if chars.next_if_eq(&';').is_some() {
                    if chars.next_if_eq(&'&').is_some() {
                        ";;&"
                    } else {
                        ";;"
                    }
                } else if chars.next_if_eq(&'&').is_some() {
                    ";&"
                } else {
                    ";"
                }
            }
            '\n' => ";",
            '&' if chars.next_if_eq(&'&').is_some() => "&&",
            '&' => "&",
            '|' if chars.next_if_eq(&'|').is_some() => "||",
            '|' => "|",
            '>' if chars.next_if_eq(&'>').is_some() => ">>",
            '>' => ">",
            '<' => "<",
            _ => bail!("background execution"),
        };
        tokens.push(Token::Op(op));
        operators += 1;
    }
    // A heredoc whose command line never ends is malformed.
    ensure!(pending.is_empty(), "unterminated heredoc");
    Ok(tokens)
}
