mod awk;
mod find;
mod git;
mod lines;
mod test;

use super::{
    py_parse::{self, Python},
    sh_parse::Word,
};
use anyhow::{Result, bail, ensure};

/// Literal `set` option words only: clusters of `e`, `u`, `f` or `x`
/// under `-` or `+`, and `-o`/`+o` with the `pipefail` name. Anything
/// else (`-a`, `--`, bare words, `-o` with another name) is opaque.
fn set_options(args: &[Word]) -> Result<()> {
    ensure!(!args.is_empty(), "unsupported set arguments");
    let mut rest = args;
    while let Some(word) = rest.first() {
        let flag = word.literal()?;
        let letters = match flag.strip_prefix('-').or_else(|| flag.strip_prefix('+')) {
            Some(letters) => letters,
            None => bail!("unsupported set arguments"),
        };
        if letters == "o" {
            let Some(name) = rest.get(1).and_then(|w| w.literal().ok()) else {
                bail!("unsupported set arguments");
            };
            ensure!(name == "pipefail", "unsupported set arguments");
            rest = &rest[2..];
        } else {
            ensure!(
                !letters.is_empty() && letters.chars().all(|c| "eufx".contains(c)),
                "unsupported set arguments"
            );
            rest = &rest[1..];
        }
    }
    Ok(())
}

/// Literal `read` options and variable names: the valueless flags
/// `-a`, `-d`, `-e`, `-n`, `-N`, `-p`, `-r`, `-s`, `-t`, `-u` take
/// one following value except `-r` and `-s` and `-e`, and the
/// remaining words are plain identifiers. `read` consumes stdin and
/// binds variables, which the checker does not track, so the
/// builtin reports no effects; a `<` redirect records the input
/// read through the redirect rules. An `-a` array, `-d` delimiter,
/// `-e` interactive use, `-n`/`-N` character counts, `-p` prompt,
/// `-t` timeout, `-u` descriptor or an unknown flag names state
/// that is not modeled here and stays opaque, as do dynamic words.
fn read_ok(args: &[Word]) -> Result<()> {
    ensure!(!args.is_empty(), "unsupported read arguments");
    let mut rest = args;
    let mut names = 0;
    while let Some(word) = rest.first() {
        let flag = word.literal()?;
        match flag {
            "-r" | "-s" => rest = &rest[1..],
            "-a" | "-d" | "-e" | "-n" | "-N" | "-p" | "-t" | "-u" => {
                bail!("unsupported read arguments")
            }
            _ if flag.starts_with('-') => bail!("unsupported read arguments"),
            _ => {
                ensure!(
                    super::sh_lex::identifier(flag),
                    "unsupported read arguments"
                );
                names += 1;
                rest = &rest[1..];
            }
        }
    }
    ensure!(names > 0, "unsupported read arguments");
    Ok(())
}

/// Literal `getopts` optstring and bound name, mirroring the
/// checker's `getoptsOk`: `getopts OPTSTRING NAME` or
/// `getopts -n PROG OPTSTRING NAME`. The optstring is a nonempty
/// literal of option letters and digits with `:` and `?` markers
/// and at least one option; the names are plain identifiers. The
/// builtin binds only `NAME`, `OPTARG` and `OPTIND`, consumes no
/// stdin and opens no file, so it reports no effects of its own.
/// A bad optstring, a flag-like name, a dynamic word or any other
/// shape stays opaque.
fn getopts_ok(args: &[Word]) -> Result<()> {
    let (spec, name) = match args {
        [spec, name] => (spec, name),
        [flag, prog, spec, name] if flag.literal()? == "-n" => {
            ensure!(nonflag(prog.literal()?), "unsupported getopts arguments");
            (spec, name)
        }
        _ => bail!("unsupported getopts arguments"),
    };
    let text = spec.literal()?;
    ensure!(
        !text.is_empty()
            && text
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == ':' || c == '?')
            && text.chars().any(|c| c.is_ascii_alphanumeric()),
        "unsupported getopts arguments"
    );
    ensure!(
        super::sh_lex::identifier(name.literal()?),
        "unsupported getopts arguments"
    );
    Ok(())
}

/// Literal `mapfile`/`readarray` options and array name: only the
/// valueless flags `-r` (keep backslashes literal) and `-t` (strip
/// the trailing delimiter) and one plain identifier. Every other
/// flag takes a value that changes what is read (`-d` delimiter,
/// `-n` count, `-O` origin, `-s` skip, `-u` descriptor) or names a
/// callback (`-C`/`-c`), which can run commands, so those forms
/// stay opaque. The builtin consumes stdin and binds one array,
/// which the checker does not track, so it reports no effects of
/// its own; a `<` redirect records the input read through the
/// redirect rules. `mapfile` and `readarray` are the same builtin.
fn mapfile_ok(args: &[Word]) -> Result<()> {
    ensure!(!args.is_empty(), "unsupported mapfile arguments");
    let mut rest = args;
    let mut names = 0;
    while let Some(word) = rest.first() {
        let flag = word.literal()?;
        match flag {
            "-r" | "-t" => rest = &rest[1..],
            _ if flag.starts_with('-') => bail!("unsupported mapfile arguments"),
            _ => {
                ensure!(
                    super::sh_lex::identifier(flag),
                    "unsupported mapfile arguments"
                );
                names += 1;
                rest = &rest[1..];
            }
        }
    }
    ensure!(names == 1, "unsupported mapfile arguments");
    Ok(())
}

/// Literal declaration forms shared by `export`, `declare`, `local`,
/// `readonly` and `typeset`. A leading `-` flag cluster naming a
/// listing (`-p`, `-P`, `-f` or `-F`, possibly with valueless
/// attributes such as `-ip`) prints only in-memory declarations or
/// function definitions: it opens no file and changes no state the
/// model tracks, and its operands, when present, are plain
/// identifiers only — a `name=value` word would bind, and a
/// subscript is not a name. Otherwise, valueless attribute flags
/// as single `-`/`+` clusters precede at least one literal
/// operand that is a plain identifier or a literal `name=value`
/// word, and the builtin binds shell variables only, which the
/// checker does not track. Every form reports no effects of its
/// own. A flag that names a value (`-u`, `-L`, `-R`), an array
/// subscript, a dynamic word or an expansion stays opaque; the
/// parser additionally refuses binding names the shell or a tool
/// reads, loop variables and function names, and `local` outside
/// a function body. The name check below refuses a subscript
/// (`arr[0]` is not an identifier and has no literal `=` head).
fn decl_ok(args: &[Word]) -> Result<()> {
    ensure!(!args.is_empty(), "unsupported declaration arguments");
    // A listing cluster in the leading `-` flags switches the whole
    // invocation to the print-only form.
    let mut listing = false;
    let mut scan = args;
    while let Some(word) = scan.first() {
        let flag = word.literal()?;
        if !flag.starts_with('-') || flag == "-" || flag.starts_with('+') {
            break;
        }
        if flag[1..].chars().any(|c| ['p', 'P', 'f', 'F'].contains(&c)) {
            listing = true;
        }
        scan = &scan[1..];
    }
    if listing {
        let mut rest = args;
        while let Some(word) = rest.first() {
            let flag = word.literal()?;
            if !flag.starts_with('-') || flag == "-" {
                break;
            }
            ensure!(
                !flag[1..].is_empty() && flag[1..].chars().all(|c| "ainrxgpPfF".contains(c)),
                "unsupported declaration arguments"
            );
            rest = &rest[1..];
        }
        for word in rest {
            let name = word.literal()?;
            ensure!(
                !name.contains('=') && super::sh_lex::identifier(name),
                "unsupported declaration arguments"
            );
        }
        return Ok(());
    }
    let mut rest = args;
    let mut names = 0;
    while let Some(word) = rest.first() {
        let flag = word.literal()?;
        if flag.starts_with('-') || flag.starts_with('+') {
            // Attribute flags precede the operands, as in the
            // checker's `declOk`. Listing clusters were handled
            // above, so only valueless attributes reach this gate:
            // `-u` names a nameref target and `-L`/`-R` take a
            // length, so none of them (or a cluster holding one)
            // is accepted.
            ensure!(names == 0, "unsupported declaration arguments");
            let letters = flag[1..].to_string();
            ensure!(
                !letters.is_empty() && letters.chars().all(|c| "ainrxg".contains(c)),
                "unsupported declaration arguments"
            );
            rest = &rest[1..];
            continue;
        }
        let name = flag.split_once('=').map_or(flag, |(n, _)| n);
        ensure!(
            super::sh_lex::identifier(name),
            "unsupported declaration arguments"
        );
        names += 1;
        rest = &rest[1..];
    }
    ensure!(names > 0, "unsupported declaration arguments");
    Ok(())
}

/// Literal shell variable names for the `unset` builtin: each argument
/// is a plain identifier. `unset` only drops bindings from the shell
/// environment, which the checker does not track, so it reports no
/// effects. `-v` (variable) is the default and is accepted; `-f`
/// (function), `-n` (nameref) and other flags name state that is not
/// modeled here and stay opaque, as do dynamic words.
fn unset_ok(args: &[Word]) -> Result<()> {
    ensure!(!args.is_empty(), "unsupported unset arguments");
    let mut rest = args;
    let mut names = 0;
    while let Some(word) = rest.first() {
        let flag = word.literal()?;
        if flag == "-v" {
            rest = &rest[1..];
            continue;
        }
        ensure!(
            !flag.starts_with('-') && super::sh_lex::identifier(flag),
            "unsupported unset arguments"
        );
        names += 1;
        rest = &rest[1..];
    }
    ensure!(names > 0, "unsupported unset arguments");
    Ok(())
}

/// Literal `umask` arguments: none (print the mask) or one nonempty
/// octal word. A symbolic mode names the same shell state but is a
/// different spelling, and any second argument is refused.
fn umask_ok(args: &[Word]) -> Result<()> {
    ensure!(args.len() <= 1, "unsupported umask arguments");
    if let Some(word) = args.first() {
        let value = word.literal()?;
        ensure!(
            !value.is_empty() && value.bytes().all(|c| (b'0'..=b'7').contains(&c)),
            "unsupported umask arguments"
        );
    }
    Ok(())
}

/// `ulimit` forms the checker accepts (`ulimitOk`): mode flags
/// `-H`/`-S`/`-h` in any number, at most one `-x` resource flag and
/// at most one numeric, `unlimited`, `hard` or `soft` value. A bare
/// `ulimit` prints every limit. Unknown letters, clustered forms,
/// other flags, a negative or non-numeric value and extra operands
/// stay opaque.
fn ulimit_ok(args: &[Word]) -> Result<()> {
    let mut rest = args;
    while let Some(word) = rest.first() {
        match word.literal()? {
            "-H" | "-S" | "-h" => rest = &rest[1..],
            flag if flag.len() == 2
                && flag.starts_with('-')
                && "abcdefilmnpqrstuvx".contains(flag.as_bytes()[1] as char) =>
            {
                rest = &rest[1..];
                match rest {
                    [] => return Ok(()),
                    [value] => {
                        let value = value.literal()?;
                        ensure!(
                            (!value.is_empty() && value.bytes().all(|b| b.is_ascii_digit()))
                                || matches!(value, "unlimited" | "hard" | "soft"),
                            "unsupported ulimit arguments"
                        );
                        return Ok(());
                    }
                    _ => bail!("unsupported ulimit arguments"),
                }
            }
            value
                if !value.is_empty()
                    && value.bytes().all(|b| b.is_ascii_digit())
                    && rest.len() == 1 =>
            {
                return Ok(());
            }
            _ => bail!("unsupported ulimit arguments"),
        }
    }
    Ok(())
}

/// Literal `curl` fetch forms only: http(s) URLs and value-free short
/// flag clusters, mirroring the checker's `fetchOptionsOk`. Options
/// that name a file or a body (`-o`, `-d`, `-K`, …), long options and
/// non-URL words stay opaque, as does a bare `curl` (stdin).
fn curl_ok(args: &[Word]) -> Result<bool> {
    let mut seen_url = false;
    let mut rest = args;
    if rest.first().map(Word::literal).transpose()? == Some("--") {
        rest = &rest[1..];
        for word in rest {
            if word.literal()?.starts_with("http://") || word.literal()?.starts_with("https://") {
                seen_url = true;
            } else {
                return Ok(false);
            }
        }
        return Ok(seen_url);
    }
    for word in rest {
        let value = word.literal()?;
        if value.starts_with("http://") || value.starts_with("https://") {
            seen_url = true;
        } else if !value.starts_with('-')
            || value.len() == 1
            || !value
                .bytes()
                .skip(1)
                .all(|c| "sSkiIjvq46#N".as_bytes().contains(&c))
        {
            return Ok(false);
        }
    }
    Ok(seen_url)
}

/// Literal report-only shell-state query arguments, mirroring the
/// checker's `callerOk`, `helpOk`, `shoptOk`, `enableOk`, `bindOk`,
/// `fcOk`, `logoutOk` and `trapOk`. Each form only names a call
/// frame, help text, a shell option, a builtin listing, a readline
/// binding, an in-memory history entry, a trap report or a
/// login-shell exit status and opens no file. The mutating forms
/// (setting options, enabling builtins, installing trap handlers,
/// installing bindings, editing history, reading or writing the
/// history file) stay opaque, as do dynamic words.
fn nonflag(text: &str) -> bool {
    !text.is_empty() && !text.starts_with('-')
}

fn decimal(text: &str) -> bool {
    !text.is_empty() && text.bytes().all(|b| b.is_ascii_digit())
}

fn caller_ok(args: &[Word]) -> Result<()> {
    match args {
        [] => Ok(()),
        [a] => {
            ensure!(decimal(a.literal()?), "unsupported caller arguments");
            Ok(())
        }
        _ => bail!("unsupported caller arguments"),
    }
}

fn help_ok(args: &[Word]) -> Result<()> {
    match args {
        [] => Ok(()),
        [a] => {
            ensure!(nonflag(a.literal()?), "unsupported help arguments");
            Ok(())
        }
        _ => bail!("unsupported help arguments"),
    }
}

fn shopt_ok(args: &[Word]) -> Result<()> {
    match args {
        [] => Ok(()),
        [flag] if matches!(flag.literal()?, "-p" | "-o") => Ok(()),
        [flag, name] if matches!(flag.literal()?, "-o" | "-q") => {
            ensure!(nonflag(name.literal()?), "unsupported shopt arguments");
            Ok(())
        }
        _ => bail!("unsupported shopt arguments"),
    }
}

/// `dirs` forms the checker accepts (`dirsOk`): no argument, or
/// flag clusters of `-v` and `-l` only. Clearing, separator,
/// indexed and dynamic forms stay opaque.
fn dirs_ok(args: &[Word]) -> Result<()> {
    for word in args {
        let text = word.literal()?;
        ensure!(
            text.len() > 1
                && text.starts_with('-')
                && text[1..].bytes().all(|b| b == b'v' || b == b'l'),
            "unsupported dirs arguments"
        );
    }
    Ok(())
}

fn enable_ok(args: &[Word]) -> Result<()> {
    match args {
        [] => Ok(()),
        [flag] if matches!(flag.literal()?, "-p" | "-a") => Ok(()),
        _ => bail!("unsupported enable arguments"),
    }
}

fn trap_ok(args: &[Word]) -> Result<()> {
    match args {
        [flag] if matches!(flag.literal()?, "-p" | "-l") => Ok(()),
        [flag, sig] if flag.literal()? == "-p" => {
            ensure!(nonflag(sig.literal()?), "unsupported trap arguments");
            Ok(())
        }
        _ => bail!("unsupported trap arguments"),
    }
}

fn bind_ok(args: &[Word]) -> Result<()> {
    match args {
        [] => Ok(()),
        [flag] if matches!(flag.literal()?, "-l" | "-p" | "-q" | "-V") => Ok(()),
        [flag, name] if flag.literal()? == "-v" => {
            ensure!(nonflag(name.literal()?), "unsupported bind arguments");
            Ok(())
        }
        _ => bail!("unsupported bind arguments"),
    }
}

fn fc_ok(args: &[Word]) -> Result<()> {
    match args {
        [flag] if flag.literal()? == "-l" => Ok(()),
        [flag, a] if flag.literal()? == "-l" => {
            ensure!(decimal(a.literal()?), "unsupported fc arguments");
            Ok(())
        }
        [flag, a, b] if flag.literal()? == "-l" => {
            ensure!(
                decimal(a.literal()?) && decimal(b.literal()?),
                "unsupported fc arguments"
            );
            Ok(())
        }
        _ => bail!("unsupported fc arguments"),
    }
}

fn logout_ok(args: &[Word]) -> Result<()> {
    match args {
        [] => Ok(()),
        [a] => {
            ensure!(decimal(a.literal()?), "unsupported logout arguments");
            Ok(())
        }
        _ => bail!("unsupported logout arguments"),
    }
}

/// `times` takes no argument: it only prints process times, so
/// every argument stays opaque.
fn times_ok(args: &[Word]) -> Result<()> {
    ensure!(args.is_empty(), "unsupported times arguments");
    Ok(())
}

/// `kill -l` and `kill -L` only print the fixed signal
/// name/number table, mirroring the checker's `killOk`: a single
/// literal `-l` or `-L` and nothing else. Every other form sends
/// a signal to a process or job, so it stays opaque.
fn kill_ok(args: &[Word]) -> Result<()> {
    match args {
        [flag] if matches!(flag.literal()?, "-l" | "-L") => Ok(()),
        _ => bail!("unsupported kill arguments"),
    }
}

/// Literal report-only `alias` arguments, mirroring the checker's
/// `aliasOk`: no argument, `-p`, or one nonempty nonflag name with
/// no `=`. A `name=value` word defines an alias, so it and any
/// other flag or extra operand stay opaque, as do dynamic words.
fn alias_ok(args: &[Word]) -> Result<()> {
    match args {
        [] => Ok(()),
        [flag] if flag.literal()? == "-p" => Ok(()),
        [a] => {
            let text = a.literal()?;
            ensure!(
                nonflag(text) && !text.contains('='),
                "unsupported alias arguments"
            );
            Ok(())
        }
        _ => bail!("unsupported alias arguments"),
    }
}

/// Literal `unalias` arguments, mirroring the checker's
/// `unaliasOk`: `-a` alone clears the whole alias table, or one or
/// more nonempty nonflag names with no `=`. `unalias` only drops
/// entries from the shell's alias table, which the checker does
/// not track, so it reports no effects. `-v` and `--` forms and
/// dynamic words stay opaque, as do extra operands.
fn unalias_ok(args: &[Word]) -> Result<()> {
    match args {
        [flag] if flag.literal()? == "-a" => Ok(()),
        first @ [_, ..] => {
            ensure!(
                first.iter().all(|a| a
                    .literal()
                    .is_ok_and(|text| nonflag(text) && !text.contains('='))),
                "unsupported unalias arguments"
            );
            Ok(())
        }
        _ => bail!("unsupported unalias arguments"),
    }
}

/// Literal report-only `history` arguments, mirroring the checker's
/// `historyOk`: no argument, one decimal count, or `-p` with one or
/// more nonempty nonflag words. Clearing, deleting, appending to
/// the list, and reading or writing the history file stay opaque,
/// as do dynamic words.
fn history_ok(args: &[Word]) -> Result<()> {
    match args {
        [] => Ok(()),
        [a] => {
            ensure!(decimal(a.literal()?), "unsupported history arguments");
            Ok(())
        }
        [flag, first, rest @ ..] if flag.literal()? == "-p" => {
            ensure!(
                rest.iter()
                    .chain(std::iter::once(first))
                    .all(|a| a.literal().is_ok_and(nonflag)),
                "unsupported history arguments"
            );
            Ok(())
        }
        _ => bail!("unsupported history arguments"),
    }
}

pub fn inspect(cmd: &str, args: &[Word]) -> Result<Option<Python>> {
    match cmd {
        name if super::native::supports(name) => return Ok(None),
        // `printf -v NAME` sets a variable, and it evaluates a
        // subscript in the name, which can run a command, so a
        // name with a subscript stays opaque and a plain name is
        // bound only when the parser's gate (in `validate`) accepts
        // it. The first word must be literal: a word that expands
        // to a `-vNAME` spelling, such as `printf "$f" x` with
        // `f=-vPATH`, would set that variable without passing the
        // gate every other assignment goes through. A leading `-`
        // on a literal first word is an option, not a format, so
        // only `--` (which makes the next word a format) is
        // accepted there.
        "printf" => {
            let Some(first) = args.first() else {
                bail!("unsupported printf arguments")
            };
            let first = first.literal()?;
            if first == "-v" {
                let Some(name) = args.get(1) else {
                    bail!("unsupported printf arguments")
                };
                let name = name.literal()?;
                ensure!(
                    super::sh_lex::identifier(name),
                    "unsupported printf arguments"
                );
            } else if let Some(name) = first.strip_prefix("-v") {
                ensure!(
                    !name.is_empty() && super::sh_lex::identifier(name),
                    "unsupported printf arguments"
                );
            } else {
                ensure!(
                    !first.starts_with('-') || first == "--",
                    "unsupported printf arguments"
                );
            }
            return Ok(None);
        }
        "head" | "tail" | "cut" | "tr" | "pwd" | "ls" | "sort" | "uniq" => {
            return Ok(None);
        }
        // `:` is the null builtin: it evaluates its words and exits 0,
        // with no other effect. `set` only enables or disables the
        // shell options the checker gates on (`-e`/`+e`, `-u`/`+u`,
        // `-f`/`+f`, `-x`/`+x`, `-o pipefail`/`+o pipefail`): no
        // parameter assignments, `-`, `+` or bare `set` alone read
        // state. Both are analysis-only: `run` has no native plan.
        ":" => {
            for a in args {
                a.literal()?;
            }
            return Ok(None);
        }
        "set" => {
            set_options(args)?;
            return Ok(None);
        }
        // `unset` only drops shell variable bindings, which the
        // checker does not track: no file effect. It is analysis-only
        // and has no native lowering.
        "unset" => {
            unset_ok(args)?;
            return Ok(None);
        }
        // `read` consumes stdin and binds variables, which the
        // checker does not track: no file effect of its own. A `<`
        // redirect records the input read through the redirect rules,
        // and a herestring names no file. It is analysis-only and
        // has no native lowering.
        "read" => {
            read_ok(args)?;
            return Ok(None);
        }
        // `mapfile` and `readarray` consume stdin and bind one array,
        // which the checker does not track: no file effect of their
        // own. A `<` redirect records the input read through the
        // redirect rules, and a herestring names no file. The gate
        // mirrors the checker (`mapfileOk`): only the valueless
        // `-r` and `-t` flags and one literal array name. It is
        // analysis-only and has no native lowering.
        "mapfile" | "readarray" => {
            mapfile_ok(args)?;
            return Ok(None);
        }
        // `export`, `declare`, `local`, `readonly` and `typeset`
        // only bind shell variables, which the checker does not
        // track: no file effect. The one generic gate mirrors the
        // checker's `declOk`, and the parser refuses names the
        // shell or a tool reads, loop variables and function names.
        // All are analysis-only and have no native lowering.
        "getopts" => {
            getopts_ok(args)?;
            return Ok(None);
        }
        "export" | "declare" | "local" | "readonly" | "typeset" => {
            decl_ok(args)?;
            return Ok(None);
        }
        // `wait`, `jobs`, `disown`, `fg` and `bg` only inspect,
        // detach or bring forward the shell's own job table: they
        // spawn nothing and open no file. `jobs -x` runs a command
        // and `wait -p` sets a variable, so the checker accepts
        // only job ids and the other options. `shift` only
        // discards positional parameters the checker does not
        // track, so a count is all it needs. `suspend` only stops
        // the current shell. A dynamic word stays opaque, as for
        // the other analysis-only builtins.
        "wait" | "jobs" | "disown" | "shift" | "fg" | "bg" => {
            for a in args {
                a.literal()?;
            }
            return Ok(None);
        }
        "suspend" => {
            ensure!(
                args.len() <= 1 && args.iter().all(|a| a.literal().is_ok()),
                "unsupported suspend arguments"
            );
            return Ok(None);
        }
        // `umask` only prints or sets the file creation mask, and
        // `ulimit` only prints or sets process limits: neither
        // opens a file. Both are analysis-only and have no
        // native lowering.
        "umask" => {
            umask_ok(args)?;
            return Ok(None);
        }
        "ulimit" => {
            ulimit_ok(args)?;
            return Ok(None);
        }
        // Report-only shell-state queries: each names a call frame,
        // help text, a shell option, a builtin listing, a readline
        // binding, an in-memory history entry or a login-shell exit
        // status, and opens no file. The mutating forms stay opaque.
        // They are analysis-only and have no native lowering.
        "caller" => {
            caller_ok(args)?;
            return Ok(None);
        }
        "help" => {
            help_ok(args)?;
            return Ok(None);
        }
        "shopt" => {
            shopt_ok(args)?;
            return Ok(None);
        }
        "enable" => {
            enable_ok(args)?;
            return Ok(None);
        }
        "trap" => {
            trap_ok(args)?;
            return Ok(None);
        }
        "bind" => {
            bind_ok(args)?;
            return Ok(None);
        }
        "fc" => {
            fc_ok(args)?;
            return Ok(None);
        }
        "logout" => {
            logout_ok(args)?;
            return Ok(None);
        }
        // `times` only prints the current shell's and its children's
        // process times and takes no argument: it opens no file and
        // changes no state the model tracks. Any argument stays
        // opaque. It is analysis-only and has no native lowering.
        "times" => {
            times_ok(args)?;
            return Ok(None);
        }
        // `kill -l` and `kill -L` only print the fixed signal
        // name/number table: they send no signal, open no file and
        // change no state the model tracks. Every signalling form
        // stays opaque. It is analysis-only and has no native
        // lowering.
        "kill" => {
            kill_ok(args)?;
            return Ok(None);
        }
        // `alias` (no argument, `-p` or one name) and `history`
        // (no argument, one count or `-p` words) only report the
        // alias table and the in-memory history list; neither
        // opens a file. The defining, clearing, deleting and
        // history-file forms stay opaque. They are analysis-only
        // and have no native lowering.
        "alias" => {
            alias_ok(args)?;
            return Ok(None);
        }
        // `unalias` only drops entries from the alias table, which
        // the checker does not track: no file effect. The gate
        // mirrors the checker (`unaliasOk`): `-a` alone, or one or
        // more literal alias names. It is analysis-only and has
        // no native lowering.
        "unalias" => {
            unalias_ok(args)?;
            return Ok(None);
        }
        "history" => {
            history_ok(args)?;
            return Ok(None);
        }
        // `type` only reports where a name would be found, and
        // `hash` only prints or forgets the command table: neither
        // opens a file. `type` without a name lists aliases, and
        // `hash -d`/`-p` change later resolution, so the checker
        // gates their options and operands; the frontend only
        // requires literal arguments. Both are analysis-only and
        // have no native lowering.
        "type" | "hash" => {
            for a in args {
                a.literal()?;
            }
            return Ok(None);
        }
        // `dirs` only lists the directory stack in the report-only
        // forms the checker accepts (`dirsOk`). It is analysis-only
        // and has no native lowering, like `cd`. `popd` stays
        // opaque: it pops the unmodeled stack.
        "dirs" => {
            dirs_ok(args)?;
            return Ok(None);
        }
        // The checker threads the directory into later commands
        // (evalShCwd), so one nonempty literal argument is all it needs.
        // `pushd DIR` threads like `cd DIR`: the pushed stack entry is
        // never read back by an accepted command, and `popd` and the
        // `+N`/`-N` stack-index forms stay opaque. `pushd DIR1 DIR2`
        // pushes `DIR1` and switches to `DIR2`, so it threads `DIR2`
        // the same way; `cd` still takes one argument. Neither has a
        // native lowering, so `run` still refuses them.
        "cd" => {
            ensure!(
                matches!(args, [dir] if !dir.literal()?.is_empty()
                    && !dir.literal()?.starts_with('-')
                    && !dir.literal()?.starts_with('+')),
                "unsupported cd arguments"
            );
            return Ok(None);
        }
        "pushd" => {
            let dirs = |dir: &Word| -> Result<bool> {
                let text = dir.literal()?;
                Ok(!text.is_empty() && !text.starts_with('-') && !text.starts_with('+'))
            };
            ensure!(
                matches!(args, [d] if dirs(d)?)
                    || matches!(args, [d1, d2] if dirs(d1)? && dirs(d2)?),
                "unsupported pushd arguments"
            );
            return Ok(None);
        }
        // The checker gates `curl` to http(s) URLs and value-free
        // short flags (`fetchOptionsOk`) and reports one net event
        // per URL; the frontend mirrors that gate on literal words.
        // Options naming a file or body stay opaque, and `curl` has
        // no native lowering, so `run` still refuses it.
        "curl" => {
            ensure!(curl_ok(args)?, "unsupported curl arguments");
            return Ok(None);
        }
        // The checker gates these tools' options and operand counts
        // (`toolOptionsOk`), so the frontend only requires literal
        // arguments. None has a native lowering, so `run` still refuses.
        "cp" | "mv" | "rm" | "mkdir" => {
            for a in args {
                a.literal()?;
            }
            return Ok(None);
        }
        // The checker gates these tools' options (`toolOptionsOk`), so
        // the frontend only requires literal arguments. None has a
        // native lowering, so `run` still refuses.
        "du" | "diff" | "cmp" | "comm" | "sha256sum" | "md5sum" | "sha1sum" | "rg" | "tee"
        | "touch" | "base64" | "od" | "xxd" | "nl"
        // `chmod` and `chown` write only the metadata of their file
        // operands, gated by `toolOptionsOk` on the mode or owner
        // specification and the valueless flags.
        | "chmod" | "chown"
        // Path/name inspection: `basename`/`dirname` are pure string
        // operations, the rest read their operands. The checker gates
        // their options (`toolOptionsOk`). None has a native lowering,
        // so `run` still refuses.
        | "basename" | "dirname" | "realpath" | "readlink" | "stat" | "file" => {
            for a in args {
                a.literal()?;
            }
            return Ok(None);
        }
        // `test` and `[` take symbolic operands: the checker's
        // `evalWord` decides each word, so the gate only needs the
        // word shapes (a variable or a single parameter expansion
        // is a distinct operand, a concatenation or glob is not).
        // A `case` subject reaches this gate as such a word, and a
        // plain `test "$f" = a` goes through the same path.
        "test" | "[" if test::report_words(cmd, args) => return Ok(None),
        "python3" | "sed" | "awk" | "find" | "git" => (),
        _ => bail!("unsupported command"),
    }
    let args = args.iter().map(Word::literal).collect::<Result<Vec<_>>>()?;
    match cmd {
        "python3" => match args.as_slice() {
            ["-c", source] => {
                let py = py_parse::parse(source);
                if let Some(reason) = py.rejection() {
                    bail!("embedded Python: {reason}")
                }
                return Ok(Some(py));
            }
            ["-m", "json.tool", file] => return Python::json_tool(file).map(Some),
            _ => bail!("unsupported python3 arguments"),
        },
        "sed" => {
            // Repeated `-n` / `-i` / `-e` flags before the file
            // operands: each script is checked by the same
            // `lines::sed_script` as a bare positional script, and
            // the checker validates every `-e` script and reads (and,
            // under a bare `-i`, writes) every file operand. A bare
            // positional script mixed with `-e`, a missing script, a
            // backup suffix on `-i`, stdin, or an option after the
            // files stays opaque.
            let mut rest = args.as_slice();
            let mut scripts = 0;
            let mut in_place = false;
            while let Some((flag, tail)) = rest.split_first() {
                if matches!(*flag, "-n") {
                    rest = tail;
                } else if *flag == "-i" {
                    in_place = true;
                    rest = tail;
                } else if *flag == "-e" {
                    let Some((code, tail)) = tail.split_first() else {
                        bail!("unsupported sed script or flags");
                    };
                    ensure!(lines::sed_script(code), "unsupported sed script or flags");
                    scripts += 1;
                    rest = tail;
                } else {
                    break;
                }
            }
            ensure!(
                scripts > 0 || (!rest.is_empty() && lines::sed_script(rest[0])),
                "unsupported sed script or flags"
            );
            let paths = if scripts > 0 { rest } else { &rest[1..] };
            ensure!(
                paths.iter().all(|p| !p.starts_with('-')),
                "unsupported sed script or flags"
            );
            // An in-place edit needs at least one named file; `-`
            // names stdin, which has no file to edit.
            ensure!(
                !in_place || (!paths.is_empty() && !paths.contains(&"-")),
                "unsupported sed script or flags"
            );
        }
        "awk" => {
            ensure!(awk::report(&args), "unsupported awk program or flags");
        }
        "find" => {
            ensure!(find::report(&args), "unsupported find action");
        }
        "git" => {
            ensure!(git::query(&args), "unsupported git subcommand or flags");
        }
        "test" | "[" => {
            ensure!(test::report(cmd, &args), "unsupported test expression");
        }
        _ => bail!("unsupported command"),
    }
    Ok(None)
}
