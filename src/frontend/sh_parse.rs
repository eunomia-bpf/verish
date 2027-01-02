use super::{
    py_parse::Python,
    sh_lex::{Token, identifier, lex},
    specs,
};
use anyhow::{Result, bail, ensure};
use serde::Serialize;
use std::collections::VecDeque;

#[derive(Clone, Debug, PartialEq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Word {
    Lit(String),
    Var(String),
    Concat(Vec<Word>),
    /// An unquoted `*` or `?` in a literal. Only `case` patterns
    /// accept this; every other position rejects it.
    Glob(String),
    /// A `${name:-word}`, `${name-word}`, `${name:+word}` or
    /// `${name+word}` parameter expansion. `use_default` is true
    /// for `-`, false for `+`; `colon` records the `:` form, which
    /// treats an empty value as unset.
    Default {
        name: String,
        use_default: bool,
        colon: bool,
        replacement: Box<Word>,
    },
    /// A `${name:=word}` or `${name=word}` assign-default. `colon`
    /// records the `:` form, which also treats an empty value as
    /// unset. The assignment itself is unmodeled: the checker
    /// tracks no bindings, so only the expanded value is decided,
    /// and an unbound name stays undecided like the `:-` form.
    /// The parser refuses a target it must not change, as it
    /// does for assignments.
    Assign {
        name: String,
        colon: bool,
        replacement: Box<Word>,
    },
    /// A `${name:?word}` or `${name?word}` error expansion.
    /// `colon` records the `:` form, which also treats an empty
    /// value as unset. A usable value expands to itself; an
    /// unusable one stays undecided, and the message word is
    /// never evaluated.
    Error {
        name: String,
        colon: bool,
        message: Box<Word>,
    },
    /// A `${name#pat}`, `${name##pat}`, `${name%pat}` or
    /// `${name%%pat}` trim. The pattern is a literal word only, so
    /// a single match length exists and the shortest and longest
    /// forms agree; a glob pattern stays opaque.
    Trim {
        name: String,
        prefix: bool,
        longest: bool,
        pattern: String,
    },
    /// A `${name/pat/repl}`, `${name//pat/repl}`, `${name/pat}` or
    /// `${name//pat}` pattern substitution. The pattern is a
    /// literal word only, so every occurrence sits at a unique
    /// position; `all` selects every occurrence, otherwise only
    /// the first. The replacement is a general word, decided by
    /// the checker from the environment it binds.
    Subst {
        name: String,
        all: bool,
        pattern: String,
        replacement: Box<Word>,
    },
    /// A `${#name}` length expansion.
    Length {
        name: String,
    },
    /// A `${name:offset[:length]}` substring. The offset and the
    /// optional length are integer literals, so the slice is
    /// decided from the bound value; a negative offset counts
    /// from the end of the value and a negative length from its
    /// end as well.
    Sub {
        name: String,
        offset: i64,
        #[serde(skip_serializing_if = "Option::is_none")]
        length: Option<i64>,
    },
    /// A `$( … )` or backtick command substitution. The body is
    /// raw shell text, resolved by the parser only where the
    /// substituted value is discarded, an assignment value, so
    /// the inner program is decided through the same pipeline and
    /// its effects join the enclosing trace. Elsewhere the word
    /// stays opaque: its value is unknown.
    CmdSubst(String),
    /// A `${name^^}`, `${name^}`, `${name,,}`, `${name,}`,
    /// `${name@U}` or `${name@L}` case conversion, `upper` for the
    /// `^` and `@U` forms. The single-character forms convert only
    /// the first character of the value; the `@` forms convert
    /// every character.
    Case {
        name: String,
        upper: bool,
        all: bool,
    },
    /// A `${!name}` indirect expansion: the value of the variable
    /// named by the value of `name`. The name must be a plain
    /// identifier, so the checker can decide it from the two
    /// bindings it creates; the `${!prefix*}` / `${!prefix@}`
    /// name-listing forms and digit names stay opaque.
    Indirect {
        name: String,
    },
    /// A word with an expansion that is not in quotes. Bash splits the
    /// value at blanks, matches it with file names and drops an empty
    /// one. The checker refuses a value where that makes a difference.
    Split(Box<Word>),
    /// `$@` or `${@}`, or `$*` or `${*}` without quotes: every
    /// positional parameter, one word each.
    /// Function-call expansion splices the call arguments in place;
    /// anywhere else the parameters are unbound and the word is
    /// opaque. The IR never carries this form.
    All,
    /// `"$*"` or `"${*}"`: every positional parameter joined into one
    /// word, with a space between them. Function-call expansion
    /// replaces it with a concatenation; anywhere else it is opaque. The IR never carries this form.
    Star,
}

impl Word {
    pub fn literal(&self) -> Result<&str> {
        match self {
            Word::Lit(text) => Ok(text),
            _ => bail!("dynamic word"),
        }
    }

    /// The word in a place where Bash does not split it: an assignment,
    /// `[[ ]]`, a `case` subject or a here-string.
    fn unsplit(self) -> Word {
        match self {
            Word::Split(word) => *word,
            word => word,
        }
    }

    /// Mark a word again after its parameters got their values.
    fn split(self) -> Result<Word> {
        let one_word = |text: &str| !text.contains([' ', '\t', '\n', '*', '?', '[', '\\']);
        match self {
            Word::Lit(text) => {
                ensure!(
                    !text.is_empty() && one_word(&text),
                    "function argument that Bash splits or matches with files"
                );
                Ok(Word::Lit(text))
            }
            Word::Concat(parts)
                if parts
                    .iter()
                    .all(|part| matches!(part, Word::Lit(s) if !s.is_empty() && one_word(s))) =>
            {
                Ok(Word::Concat(parts))
            }
            word @ Word::Split(_) => Ok(word),
            word => Ok(Word::Split(Box::new(word))),
        }
    }
}

/// Whether Bash or a program that it starts reads the variable `name`.
/// A change can select other code, such as `PATH`, `LD_PRELOAD` or
/// `PYTHONPATH`, other files or another host. Bash also sets some of
/// these itself, so a loop over them does not see its items.
fn special_variable(name: &str) -> bool {
    const PREFIXES: &[&str] = &[
        "LD_",
        "GLIBC_",
        "MALLOC_",
        "GCONV_",
        "BASH",
        "COMP_",
        "PROMPT",
        "PYTHON",
        "GIT_",
        "CURL_",
        "SSL",
        "OPENSSL_",
        "SSH_",
        "XDG_",
        "GREP_",
        "LESS",
        "RES_",
        "HIST",
        "EPOCH",
        "RIPGREP_",
        // The NSS family: `NSS_CONFIG_DIR`, `NSS_CERT_DB_DIR`,
        // `NSS_CERT_DB_NAME` and `NSS_DB_CLASS` select the
        // certificate database a TLS client trusts, so a change
        // makes a later command verify against other roots, as
        // with `SSL_CERT_FILE` or `CURL_CA_BUNDLE`. The prefix
        // stops at the underscore, so a plain `NSS` stays an
        // ordinary variable.
        "NSS_",
        // Runtime and tool search-path and credential families:
        // their value names a directory a runtime searches for
        // modules or a file that holds credentials, so a change
        // selects other code or another identity, as with
        // `NODE_PATH`, `PERL5LIB`, `RUBYLIB`, `CLASSPATH`,
        // `GNUPGHOME`, `KUBECONFIG` or `AWS_PROFILE`.
        "NODE_",
        "PERL5",
        "RUBY",
        "JAVA_",
        "AWS_",
        // Tool families whose names select the index, registry,
        // configuration directory or plugin search path a later
        // command reads, so a change selects other code or another
        // host, as with `PIP_INDEX_URL`, `NPM_CONFIG_PREFIX`,
        // `UV_INDEX_URL`, `GH_CONFIG_DIR` or `QT_PLUGIN_PATH`.
        // The prefix stops at the underscore, so plain names such
        // as `PIP`, `NPM` or `GH` stay ordinary variables.
        "PIP_",
        "NPM_",
        "UV_",
        "GH_",
        "PYENV_",
        "CONDA_",
        "AZURE_",
        "KRB5_",
        "SUDO_",
        "QT_",
        "CARGO_",
        "RUSTUP_",
        "NVM_",
        // The Go family: every `GO...` name selects the build
        // cache, module proxy, toolchain root or flags a later
        // `go` command uses, so a change selects other code or
        // another host, as with `GOCACHE`, `GOPROXY`, `GOROOT` or
        // `GOFLAGS`. The bare prefix matches the `PYTHON` and
        // `RUBY` families above.
        "GO",
        // Container, Python HTTP, build-tool, package-manager
        // and Android configuration families: their value names
        // an endpoint, a trust anchor, a flag string, an install
        // root or a home directory a later command reads, so a
        // change selects another host, another certificate bundle
        // or other code, as with `DOCKER_HOST`, `REQUESTS_CA_BUNDLE`,
        // `MAVEN_ARGS`, `GRADLE_USER_HOME`, `HOMEBREW_PREFIX` or
        // `ANDROID_HOME`. The prefixes stop at the underscore, so
        // plain names such as `DOCKER`, `MAVEN` or `ANDROID` stay
        // ordinary variables.
        "DOCKER_",
        "REQUESTS_",
        "MAVEN_",
        "GRADLE_",
        "HOMEBREW_",
        "ANDROID_",
    ];
    const NAMES: &[&str] = &[
        "_",
        "PATH",
        "IFS",
        "ENV",
        "HOME",
        "PWD",
        "OLDPWD",
        "CDPATH",
        "SHELL",
        "SHELLOPTS",
        "GLOBIGNORE",
        "EXECIGNORE",
        "POSIXLY_CORRECT",
        "_POSIX2_VERSION",
        "TMPDIR",
        "TMP",
        "TEMP",
        "LOCPATH",
        "NLSPATH",
        "LANGUAGE",
        "TZ",
        "TZDIR",
        "HOSTALIASES",
        "LOCALDOMAIN",
        "NETRC",
        "MAGIC",
        // The legacy spelling of the NSS certificate database
        // directory; the `NSS_` prefix above covers its newer
        // names.
        "NSSDIR",
        "INPUTRC",
        "DISPLAY",
        "VIRTUAL_ENV",
        "NVM_DIR",
        "CC",
        "CXX",
        "CFLAGS",
        "LDFLAGS",
        "MAKEFLAGS",
        "CPATH",
        "LIBRARY_PATH",
        "PYTHONSTARTUP",
        "BASH_ENV",
        "PS1",
        "PS2",
        "PS3",
        "PS4",
        // Runtime option variables: their value is a flag string
        // that the interpreter passes to itself, so a change can
        // preload a file or add a search path before the program
        // runs, as with `NODE_OPTIONS`, `PERL5OPT`, `RUBYOPT` or
        // `JAVA_TOOL_OPTIONS`.
        "NODE_OPTIONS",
        "PERL5OPT",
        "PERL5DB",
        "RUBYOPT",
        "JAVA_TOOL_OPTIONS",
        "JAVA_OPTS",
        "MAVEN_OPTS",
        "GRADLE_OPTS",
        // Search-path and credential-file variables: their value
        // names a directory searched for modules or a file that
        // holds keys or configuration, so a change selects other
        // code or another identity.
        "CLASSPATH",
        "GNUPGHOME",
        "KUBECONFIG",
        "DOCKER_CONFIG",
        "XAUTHORITY",
        "PKG_CONFIG_PATH",
        "MANPATH",
        "INFOPATH",
        "GOPATH",
        "GOMODCACHE",
        "CARGO_HOME",
        "RUSTUP_HOME",
        "RUSTFLAGS",
        "GEM_HOME",
        "GEM_PATH",
        "BUNDLE_PATH",
        "BUNDLE_GEMFILE",
        "BROWSER",
        "TERMINAL",
        "PAGER",
        "EDITOR",
        "VISUAL",
        "TERM",
        "TERMINFO",
        "TERMCAP",
        "VERSION_CONTROL",
        "SIMPLE_BACKUP_SUFFIX",
        "TIMEFORMAT",
        "TMOUT",
        "RANDOM",
        "SRANDOM",
        "SECONDS",
        "LINENO",
        "FUNCNAME",
        "FUNCNEST",
        "GROUPS",
        "DIRSTACK",
        "PIPESTATUS",
        "MAPFILE",
        "COPROC",
        "REPLY",
        "OPTIND",
        "OPTARG",
        "OPTERR",
        "UID",
        "EUID",
        "PPID",
        "PS0",
        "PS4",
    ];
    NAMES.contains(&name)
        || PREFIXES.iter().any(|prefix| name.starts_with(prefix))
        || name.to_ascii_lowercase().ends_with("_proxy")
}

/// The names in the text of arithmetic commands.
fn arith_names(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
}

/// Every target of an assign-default (`${name:=word}` or
/// `${name=word}`) in `w`, at any nesting, in order.
fn assign_targets(w: &Word) -> Vec<String> {
    fn go(w: &Word, out: &mut Vec<String>) {
        match w {
            Word::Assign {
                name, replacement, ..
            } => {
                out.push(name.clone());
                go(replacement, out);
            }
            Word::Default { replacement, .. }
            | Word::Error {
                message: replacement,
                ..
            } => {
                go(replacement, out);
            }
            Word::Subst { replacement, .. } => go(replacement, out),
            Word::Split(inner) => go(inner, out),
            Word::Concat(parts) => {
                for part in parts {
                    go(part, out);
                }
            }
            _ => {}
        }
    }
    let mut out = Vec::new();
    go(w, &mut out);
    out
}

/// Whether a tree has a loop that binds `var`.
fn binds(sh: &Sh, var: &str) -> bool {
    match sh {
        Sh::Simple { .. } | Sh::Opaque { .. } => false,
        Sh::Neg { child } | Sh::Subshell { child } => binds(child, var),
        Sh::Pipe { left, right }
        | Sh::Seq { left, right }
        | Sh::And { left, right }
        | Sh::Or { left, right } => binds(left, var) || binds(right, var),
        Sh::ForIn {
            var: name, body, ..
        } => name == var || binds(body, var),
        Sh::IfElse {
            cond,
            then_branch,
            else_branch,
        } => binds(cond, var) || binds(then_branch, var) || binds(else_branch, var),
        Sh::WhileDo { cond, body } => binds(cond, var) || binds(body, var),
        Sh::FuncDef { body, .. } => binds(body, var),
    }
}

/// Whether a tree has a `shift` command.
fn shifts(sh: &Sh) -> bool {
    match sh {
        Sh::Simple { cmd, .. } => matches!(cmd, Word::Lit(name) if name == "shift"),
        Sh::Opaque { .. } => false,
        Sh::Neg { child } | Sh::Subshell { child } => shifts(child),
        Sh::Pipe { left, right }
        | Sh::Seq { left, right }
        | Sh::And { left, right }
        | Sh::Or { left, right } => shifts(left) || shifts(right),
        Sh::ForIn { body, .. } | Sh::FuncDef { body, .. } => shifts(body),
        Sh::IfElse {
            cond,
            then_branch,
            else_branch,
        } => shifts(cond) || shifts(then_branch) || shifts(else_branch),
        Sh::WhileDo { cond, body } => shifts(cond) || shifts(body),
    }
}

#[derive(Clone, Serialize)]
pub struct Redir {
    pub kind: &'static str,
    pub target: Word,
}

#[derive(Clone, Serialize)]
#[serde(tag = "op", rename_all = "snake_case")]
pub enum Sh {
    Simple {
        cmd: Word,
        args: Vec<Word>,
        redirects: Vec<Redir>,
        env_assigns: Vec<(String, Word)>,
        #[serde(skip_serializing_if = "Option::is_none")]
        embedded_py: Option<Python>,
    },
    Pipe {
        left: Box<Sh>,
        right: Box<Sh>,
    },
    And {
        left: Box<Sh>,
        right: Box<Sh>,
    },
    Subshell {
        child: Box<Sh>,
    },
    Neg {
        child: Box<Sh>,
    },
    Or {
        left: Box<Sh>,
        right: Box<Sh>,
    },
    Seq {
        left: Box<Sh>,
        right: Box<Sh>,
    },
    ForIn {
        var: String,
        items: Vec<Word>,
        body: Box<Sh>,
    },
    IfElse {
        cond: Box<Sh>,
        then_branch: Box<Sh>,
        else_branch: Box<Sh>,
    },
    WhileDo {
        cond: Box<Sh>,
        body: Box<Sh>,
    },
    /// A function definition, present only while parsing. `expand`
    /// turns it into the inert `true` command and records the body
    /// for call sites that follow it, so a definition never reaches
    /// the serialized IR.
    FuncDef {
        name: String,
        body: Box<Sh>,
    },
    Opaque {
        reason: String,
    },
}

pub fn parse(source: &str) -> Sh {
    fn program(source: &str) -> Result<Sh> {
        ensure!(!source.contains('\0'), "NUL in the script");
        let mut parser = Parser {
            tokens: VecDeque::from(lex(source)?),
            depth: 0,
            loop_depth: 0,
            func_depth: 0,
            loops: Vec::new(),
            skips_functions: false,
            loop_names: vec!["IFS".to_owned()],
            arith: String::new(),
            functions: Vec::new(),
        };
        let tree = parser.sequence(&[])?;
        ensure!(
            parser.tokens.pop_front().is_none(),
            "unexpected trailing syntax"
        );
        // An arithmetic command may assign a name, and Bash evaluates
        // the text of a value as an expression, which can run commands.
        // The checker models neither, so such a command may not use a
        // name that a loop binds anywhere in the program.
        ensure!(
            !parser
                .arith
                .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                .any(|word| parser.loop_names.iter().any(|name| name == word)),
            "change of a loop variable or IFS"
        );
        ensure!(
            !arith_names(&parser.arith)
                .any(|name| special_variable(name) && name != "REPLY" && name != "BASH_REMATCH"),
            "change of a variable that Bash or a tool reads"
        );
        let mut seen: Vec<(String, Sh)> = Vec::new();
        let tree = parser.define(tree, &mut seen)?;
        ensure!(
            seen.is_empty() || !parser.skips_functions,
            "command, builtin or exec with function definitions"
        );
        parser.functions = seen.into_iter().map(|(name, _)| name).collect();
        // Parsing defers `specs::inspect` until every call has been
        // expanded and its arguments substituted, so a body that
        // used a modeled tool still needs literal, supported
        // arguments on the final words.
        parser.validate(tree)
    }
    program(source).unwrap_or_else(|e| Sh::Opaque {
        reason: e.to_string(),
    })
}

struct Parser {
    tokens: VecDeque<Token>,
    depth: usize,
    /// Number of loop bodies enclosing the command being parsed.
    /// `break` and `continue` lower to the inert `true` only inside
    /// one, where steering the iteration names no file.
    loop_depth: usize,
    /// Number of function bodies enclosing the command being parsed.
    /// `local` only binds inside one, so it stays opaque outside.
    func_depth: usize,
    /// Names bound by enclosing `for` loops, innermost last. The
    /// checker binds a loop variable for each item, so a
    /// `${name-op}` word for one of these names is decided by the
    /// checker from the bound value.
    loops: Vec<String>,
    /// Whether `command`, `builtin` or `exec` occurred. They run a command
    /// even when a function has its name, but the tree drops them.
    skips_functions: bool,
    /// Every `for` variable of the program, and `IFS`. A program must
    /// not change their values in another way: `IFS` decides how Bash
    /// splits and joins words.
    loop_names: Vec<String>,
    /// The text of all arithmetic commands and `for ((…))` headers, and
    /// other names that the program may change.
    arith: String,
    /// Every function name of the program, known after `define`.
    functions: Vec<String>,
}

impl Parser {
    fn take(&mut self, op: &str) -> bool {
        if matches!(self.tokens.front(), Some(Token::Op(s)) if *s == op) {
            self.tokens.pop_front();
            true
        } else {
            false
        }
    }

    fn keyword(&mut self, name: &str) -> bool {
        if matches!(self.tokens.front(), Some(Token::Word(Word::Lit(s))) if s == name) {
            self.tokens.pop_front();
            true
        } else {
            false
        }
    }
}

impl Parser {
    fn arith_token(&mut self) -> Option<String> {
        if matches!(self.tokens.front(), Some(Token::Arith(_))) {
            match self.tokens.pop_front() {
                Some(Token::Arith(expr)) => {
                    self.arith.push_str(&expr);
                    self.arith.push(' ');
                    Some(expr)
                }
                _ => None,
            }
        } else {
            None
        }
    }

    /// Consume one redirection operator and its target word, in the
    /// same kinds as the trailing list. `2>&1` takes no target word.
    /// A descriptor-numbered form (`fd:3>`, `fd:3>&1`, `fd:0<&-`)
    /// keeps the file event for a `N<` / `N>` open, dups only to a
    /// descriptor, and closes only by the `-` form, so the checker
    /// never needs to know which descriptor held the file.
    fn take_redirect(&mut self) -> Result<(&'static str, Word)> {
        let Some(Token::Op(op)) = self.tokens.front().cloned() else {
            bail!("expected redirection")
        };
        let (kind, no_word) = match op {
            "<" => ("in", false),
            "herestring" => ("herestring", false),
            "heredoc" => ("heredoc", false),
            ">" => ("out", false),
            ">>" => ("append", false),
            "2>" => ("err_out", false),
            "2>>" => ("err_append", false),
            "2>&1" => ("err_merge", true),
            _ if op.starts_with("fd:") => return self.fd_redirect(),
            _ => bail!("expected redirection"),
        };
        self.tokens.pop_front();
        let target = if no_word {
            Word::Lit("1".to_owned())
        } else if kind == "heredoc" {
            self.heredoc_target()?
        } else if kind == "in" || kind == "out" || kind == "append" {
            // A plain redirect's target is glued to the operator
            // in `>out`, so the lexer may have kept it in the same
            // token; the parser reads the next word as before.
            self.word()?
        } else {
            self.word()?.unsplit()
        };
        Ok((kind, target))
    }

    /// Resolve a descriptor-numbered operator (`fd:N<`, `fd:N>`,
    /// `fd:N>>`, `fd:N<<<`, `fd:N>&M`, `fd:N<&M`, `fd:N>&-`,
    /// `fd:N<&-`) to a redirect kind. A file form keeps its open as
    /// a `fd_in` / `fd_out` read or write; a dup keeps no file event,
    /// so the checker records no read or write for it. A `N>&M`
    /// dup keeps a flow to stdout when `M` is `1`, matching the
    /// plain `2>&1` rule, and when `N` is `1`.
    fn fd_redirect(&mut self) -> Result<(&'static str, Word)> {
        let Some(Token::Op(op)) = self.tokens.front().cloned() else {
            bail!("expected redirection")
        };
        let Some(rest) = op.strip_prefix("fd:") else {
            bail!("expected redirection")
        };
        let digit_end = rest
            .find(|c: char| !c.is_ascii_digit())
            .unwrap_or(rest.len());
        let fd = &rest[..digit_end];
        ensure!(
            !fd.is_empty() && fd.parse::<i32>().is_ok_and(|n| n <= 9),
            "descriptor redirection"
        );
        let mut tail = &rest[digit_end..];
        let Some(opener) = tail.chars().next() else {
            bail!("descriptor redirection")
        };
        ensure!(opener == '<' || opener == '>', "descriptor redirection");
        tail = &tail[1..];
        let mut append = false;
        if opener == '>' && tail.starts_with('>') {
            append = true;
            tail = &tail[1..];
        }
        let mut herestring = false;
        if opener == '<' && tail.starts_with("<<") {
            herestring = true;
            tail = &tail[2..];
        }
        ensure!(
            tail.is_empty() || tail.starts_with('&'),
            "descriptor redirection"
        );
        let is_dup = tail.starts_with('&');
        // Pop the operator first: a file or herestring target is
        // the next word; a dup target is the descriptor named in
        // the operator itself.
        self.tokens.pop_front();
        let target = if is_dup {
            let dup = &tail[1..];
            if dup == "-" {
                // Closing a descriptor opens no file.
                Word::Lit("-".to_owned())
            } else {
                ensure!(
                    dup.chars().all(|c| c.is_ascii_digit())
                        && dup.parse::<i32>().is_ok_and(|n| n <= 9),
                    "descriptor redirection"
                );
                Word::Lit(dup.to_owned())
            }
        } else {
            self.word()?
        };
        if is_dup {
            // `1>&M` sends the output to another stream, such as
            // stderr, even if an earlier redirection discarded it.
            let moves_stdout = fd.parse() == Ok(1) && target.literal()? != "-";
            let kind = if moves_stdout || (target.literal()? == "1" && opener == '>') {
                "fd_dup_out"
            } else {
                "fd_dup"
            };
            return Ok((kind, target));
        }
        if herestring {
            return Ok(("fd_herestring", target));
        }
        if opener == '<' {
            Ok(("fd_in", target))
        } else if append {
            Ok(("fd_append", target))
        } else {
            Ok(("fd_out", target))
        }
    }

    /// The body of a heredoc, as the next token. The lexer collects
    /// the body at the newline ending the command line; a quoted
    /// delimiter keeps it literal. An unquoted body containing `$`,
    /// a backtick or a backslash would be expanded by bash, so it
    /// stays opaque rather than being read as data.
    fn heredoc_target(&mut self) -> Result<Word> {
        match self.tokens.pop_front() {
            Some(Token::Heredoc(_, quoted, body))
                if quoted || !body.chars().any(|c| matches!(c, '$' | '`' | '\\')) =>
            {
                Ok(Word::Lit(body))
            }
            _ => bail!("unsupported heredoc body"),
        }
    }

    fn arith_redirects(&mut self) -> Result<Vec<Redir>> {
        let mut redirects = Vec::new();
        while let Some(token) = self.tokens.front().cloned() {
            let kind = match token {
                Token::Op("<") => "in",
                Token::Op(">") => "out",
                Token::Op(">>") => "append",
                Token::Op("2>") => "err_out",
                Token::Op("2>>") => "err_append",
                Token::Op("2>&1") => "err_merge",
                Token::Op("heredoc") => "heredoc",
                Token::Op(op) if op.starts_with("fd:") => {
                    let (kind, target) = self.fd_redirect()?;
                    ensure!(
                        !kind.starts_with("err_")
                            || !redirects.iter().any(|r: &Redir| r.kind.starts_with("err_")),
                        "duplicate stderr redirection"
                    );
                    redirects.push(Redir { kind, target });
                    continue;
                }
                _ => break,
            };
            self.tokens.pop_front();
            ensure!(
                !kind.starts_with("err_")
                    || !redirects.iter().any(|r: &Redir| r.kind.starts_with("err_")),
                "duplicate stderr redirection"
            );
            let target = if kind == "err_merge" {
                Word::Lit("1".to_owned())
            } else if kind == "heredoc" {
                self.heredoc_target()?
            } else if kind == "herestring" {
                self.word()?.unsplit()
            } else {
                self.word()?
            };
            redirects.push(Redir { kind, target });
        }
        Ok(redirects)
    }
}

/// The inert command an arithmetic command lowers to: it opens no
/// files, so a bare `(( expr ))` needs no checker rule of its own.
/// Parse one command-substitution body as a shell program through
/// the same pipeline as a top-level program, at the nesting level
/// the enclosing parse is at. A body is any program, including a
/// pipeline, sequence or nested substitution: the desugar sequences
/// it before the enclosing command exactly as a process substitution
/// does, so every effect it has joins the enclosing trace. A
/// function definition inside the body is refused, since the body
/// runs in a subshell and a definition there never reaches the
/// enclosing shell; the enclosing parser's own function table is
/// not used here, so a body command that names a function the
/// enclosing program defined is treated as an ordinary command and
/// stays opaque unless it is a modeled tool.
fn cmdsubst_program(body: &str, depth: usize, loop_depth: usize) -> Result<Sh> {
    let tokens = lex(body)?;
    let mut parser = Parser {
        tokens: VecDeque::from(tokens),
        depth,
        loop_depth,
        func_depth: 0,
        loops: Vec::new(),
        skips_functions: false,
        loop_names: vec!["IFS".to_owned()],
        arith: String::new(),
        functions: Vec::new(),
    };
    let tree = parser.sequence(&[])?;
    ensure!(
        parser.tokens.pop_front().is_none(),
        "unexpected trailing syntax in command substitution"
    );
    let mut seen: Vec<(String, Sh)> = Vec::new();
    let tree = parser.define(tree, &mut seen)?;
    ensure!(
        seen.is_empty(),
        "function definition in command substitution"
    );
    ensure!(
        !parser.skips_functions,
        "command, builtin or exec in command substitution"
    );
    // The body runs in a subshell, so a `cd` inside it ends with
    // the body and never moves the enclosing command.
    Ok(Sh::Subshell {
        child: Box::new(tree),
    })
}

/// Whether `w` contains a command substitution, at any nesting.
/// The only places a substitution may be resolved are assignment
/// values, so a substitution anywhere else stays opaque.
fn contains_cmdsubst(w: &Word) -> bool {
    match w {
        Word::CmdSubst(_) => true,
        Word::Split(inner) => contains_cmdsubst(inner),
        Word::Concat(parts) => parts.iter().any(contains_cmdsubst),
        Word::Default { replacement, .. } => contains_cmdsubst(replacement),
        Word::Assign { replacement, .. } => contains_cmdsubst(replacement),
        Word::Error { message, .. } => contains_cmdsubst(message),
        Word::Subst { replacement, .. } => contains_cmdsubst(replacement),
        _ => false,
    }
}

fn inert_true() -> Sh {
    Sh::Simple {
        cmd: Word::Lit("true".to_owned()),
        args: Vec::new(),
        redirects: Vec::new(),
        env_assigns: Vec::new(),
        embedded_py: None,
    }
}

/// The placeholder word a process substitution leaves behind in the
/// enclosing command. It names no file: the checker refuses the
/// sentinel as a command word, a redirect target, a loop item or an
/// assignment value, and the native planner takes no `Seq`, so a
/// desugared program never reaches a real pathname. A script cannot
/// contain this word, because `parse` refuses NUL. In the argument
/// list the checker keeps it in its position, where the operand
/// scans see it as a stream, so it never names a file and never
/// changes the role of the words around it.
const PROC_SUBST_SENTINEL: &str = "\0procsubst";
/// The placeholder word a command substitution leaves behind in
/// an assignment value: the value is discarded, so the word is
/// never read, and the checker never sees a NUL-prefixed name
/// that a script cannot spell.
const CMDSUBST_SENTINEL: &str = "\0cmdsubst";

/// Parse one process-substitution body as a shell program through
/// the same pipeline as a top-level program. The body must be one
/// simple command: no nested substitution, function definition,
/// pipeline, sequence or `cd`, since a `cd` in a `Seq` would move
/// the enclosing command's directory. `input` records `<(...)`
/// (a producer) against `>(...)` (a consumer); the caller orders
/// producers before and consumers after the enclosing command.
fn proc_subst_program(_input: bool, body: &str) -> Result<Sh> {
    let tokens = lex(body)?;
    ensure!(
        !tokens.iter().any(|t| matches!(t, Token::ProcSubst { .. })),
        "nested process substitution"
    );
    let mut parser = Parser {
        tokens: VecDeque::from(tokens),
        depth: 0,
        loop_depth: 0,
        func_depth: 0,
        loops: Vec::new(),
        skips_functions: false,
        loop_names: vec!["IFS".to_owned()],
        arith: String::new(),
        functions: Vec::new(),
    };
    let tree = parser.sequence(&[])?;
    ensure!(
        parser.tokens.pop_front().is_none(),
        "unexpected trailing syntax in process substitution"
    );
    ensure!(
        !parser
            .arith
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .any(|word| parser.loop_names.iter().any(|name| name == word)),
        "change of a loop variable or IFS in process substitution"
    );
    let mut seen: Vec<(String, Sh)> = Vec::new();
    let tree = parser.define(tree, &mut seen)?;
    ensure!(
        seen.is_empty(),
        "function definition in process substitution"
    );
    ensure!(
        !parser.skips_functions,
        "command, builtin or exec in process substitution"
    );
    match &tree {
        Sh::Simple { cmd, .. } => {
            ensure!(
                !matches!(cmd, Word::Lit(c) if c == "cd" || c == "pushd"),
                "cd in process substitution"
            );
        }
        _ => bail!("process substitution is not a simple command"),
    }
    parser.validate(tree)
}

/// Wrap a simple command in its process substitutions. Producers
/// sequence before the command and consumers after it, each group
/// in the order the substitutions appeared, with the sentinel
/// standing in for each placeholder. The checker's `Seq` rules
/// join the traces in that order, so a producer's reads flow to
/// the enclosing command's writes and the enclosing command's
/// reads flow to a consumer's writes, exactly as the concurrent
/// streams do. A substitution in the command word or in a
/// redirection never reaches here: the parser refuses it.
fn wrap_proc_subst(simple: Sh, subs: Vec<(bool, Sh)>) -> Sh {
    let mut tree = simple;
    for inner in subs.iter().filter(|(input, _)| *input).rev() {
        tree = Sh::Seq {
            left: Box::new(inner.1.clone()),
            right: Box::new(tree),
        };
    }
    for inner in subs.into_iter().filter(|(input, _)| !input) {
        tree = Sh::Seq {
            left: Box::new(tree),
            right: Box::new(inner.1),
        };
    }
    tree
}

/// Validate an arithmetic expression without evaluating it: names,
/// numeric literals, operators and balanced parentheses only. The
/// checker never sees the value, so every well-formed expression —
/// assignment, increment, comparison, ternary — is one generic rule,
/// and a malformed one stays opaque. Quotes, expansions and command
/// substitution never reach here; the lexer rejects them.
fn valid_arith(expr: &str) -> bool {
    let chars: Vec<char> = expr.chars().collect();
    let mut i = 0;
    let mut depth: i32 = 0;
    let mut expect_operand = true;
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if c.is_ascii_alphabetic() || c == '_' {
            if !expect_operand {
                return false;
            }
            while i < chars.len() && (chars[i].is_ascii_alphanumeric() || chars[i] == '_') {
                i += 1;
            }
            expect_operand = false;
            continue;
        }
        if c.is_ascii_digit() {
            if !expect_operand {
                return false;
            }
            if c == '0'
                && i + 1 < chars.len()
                && (chars[i + 1] == 'x' || chars[i + 1] == 'X')
                && i + 2 < chars.len()
                && chars[i + 2].is_ascii_hexdigit()
            {
                i += 2;
                while i < chars.len() && chars[i].is_ascii_hexdigit() {
                    i += 1;
                }
            } else if c == '0'
                && i + 1 < chars.len()
                && (chars[i + 1] == 'b' || chars[i + 1] == 'B')
                && i + 2 < chars.len()
                && (chars[i + 2] == '0' || chars[i + 2] == '1')
            {
                i += 2;
                while i < chars.len() && (chars[i] == '0' || chars[i] == '1') {
                    i += 1;
                }
            } else {
                while i < chars.len() && chars[i].is_ascii_digit() {
                    i += 1;
                }
                if i < chars.len() && (chars[i] == 'e' || chars[i] == 'E') {
                    let mut j = i + 1;
                    if j < chars.len() && (chars[j] == '+' || chars[j] == '-') {
                        j += 1;
                    }
                    if j < chars.len() && chars[j].is_ascii_digit() {
                        i = j;
                        while i < chars.len() && chars[i].is_ascii_digit() {
                            i += 1;
                        }
                    }
                }
            }
            expect_operand = false;
            continue;
        }
        let pair = |n: &str| chars[i..].iter().take(n.len()).collect::<String>() == n;
        if pair("<<=") || pair(">>=") || pair("**=") {
            i += 3;
            expect_operand = true;
            continue;
        }
        if pair("++") || pair("--") {
            i += 2;
            expect_operand = false;
            continue;
        }
        if [
            "<<", ">>", "<=", ">=", "==", "!=", "&&", "||", "+=", "-=", "*=", "/=", "%=", "&=",
            "|=", "^=", "**",
        ]
        .iter()
        .any(|op| pair(op))
        {
            i += 2;
            expect_operand = true;
            continue;
        }
        match c {
            '(' => {
                if !expect_operand {
                    return false;
                }
                depth += 1;
                expect_operand = true;
            }
            ')' => {
                if expect_operand || depth == 0 {
                    return false;
                }
                depth -= 1;
                expect_operand = false;
            }
            '+' | '-' | '*' | '/' | '%' | '<' | '>' | '=' | '&' | '|' | '^' | '!' | '~' | '?'
            | ':' | ',' => expect_operand = true,
            _ => return false,
        }
        i += 1;
    }
    depth == 0 && !expect_operand
}

impl Parser {
    /// A word outside a `case` pattern. Bash expands an unquoted `*` or `?`
    /// there to file names, which the checker does not model.
    fn word(&mut self) -> Result<Word> {
        let word = self.pattern_or_word()?;
        ensure!(!matches!(word, Word::Glob(_)), "glob outside case pattern");
        self.resolve(word)
    }

    /// A `${name:-word}` and its siblings stay in the IR: the
    /// checker evaluates them from the environment it binds, so
    /// loop variables and caller values take the same rule.
    fn resolve(&mut self, word: Word) -> Result<Word> {
        match word {
            Word::Concat(parts) => Ok(Word::Concat(
                parts
                    .into_iter()
                    .map(|part| self.resolve(part))
                    .collect::<Result<Vec<_>>>()?,
            )),
            other => Ok(other),
        }
    }

    /// Resolve a command substitution in an assignment value to
    /// its inner program: the value is discarded, so a sentinel
    /// stands in for it in the word, and the inner program is
    /// sequenced before the enclosing command by the caller. Any
    /// other word is returned unchanged.
    fn resolve_cmdsubst(&mut self, word: Word) -> Result<(Word, Vec<Sh>)> {
        match word {
            Word::CmdSubst(body) => {
                let inner = cmdsubst_program(&body, self.depth, self.loop_depth)?;
                Ok((Word::Lit(CMDSUBST_SENTINEL.to_owned()), vec![inner]))
            }
            Word::Split(inner) => {
                let (inner, subs) = self.resolve_cmdsubst(*inner)?;
                Ok((Word::Split(Box::new(inner)), subs))
            }
            Word::Concat(parts) => {
                let mut out = Vec::new();
                let mut subs = Vec::new();
                for part in parts {
                    let (part, mut part_subs) = self.resolve_cmdsubst(part)?;
                    out.push(part);
                    subs.append(&mut part_subs);
                }
                Ok((Word::Concat(out), subs))
            }
            Word::Default { .. } => bail!("command substitution in a default"),
            Word::Assign { .. } => bail!("command substitution in an assignment"),
            Word::Error { .. } => bail!("command substitution in an error message"),
            Word::Subst { .. } => bail!("command substitution in a substitution"),
            other => Ok((other, Vec::new())),
        }
    }

    fn pattern_or_word(&mut self) -> Result<Word> {
        match self.tokens.pop_front() {
            Some(Token::Word(word)) => Ok(word),
            _ => bail!("expected shell word"),
        }
    }

    fn sequence(&mut self, stops: &[&str]) -> Result<Sh> {
        ensure!(self.depth < 16, "shell nesting too deep");
        self.depth += 1;
        // The commands before the last separator, and the one after it.
        let mut done: Option<Sh> = None;
        let mut last = self.logical()?;
        // A trailing `&` backgrounds the list parsed so far. The
        // child runs in its own process, so it is isolated exactly
        // like a subshell: the trace is kept in full (the checker
        // still decides every read and write) and a `cd` in the
        // child ends with it, so the desugar is the existing
        // `subshell` node, not a new one. The list after `&` is
        // parsed as the next sequence element, so `a & b & c` keeps
        // every job, and a `&` at the end of the list backgrounds
        // the last job and leaves nothing after it. `&` cannot
        // appear inside `[[ ]]`, a `case` arm, or a compound head,
        // where the enclosing parse stops on the operator first.
        // The `stops` check also covers a `case` arm's terminator,
        // which ends the list without a separator of its own.
        let join = |done: Option<Sh>, last| match done {
            Some(done) => Sh::Seq {
                left: Box::new(done),
                right: Box::new(last),
            },
            None => last,
        };
        let at_stop = |parser: &Parser| {
            parser.tokens.front().is_none()
                || matches!(parser.tokens.front(), Some(Token::Word(Word::Lit(s))) if stops.contains(&s.as_str()))
                || matches!(parser.tokens.front(), Some(Token::Op(s)) if stops.contains(s) || [";;", ";&", ";;&"].contains(s))
        };
        loop {
            if self.take(";") {
                if at_stop(self) {
                    break;
                }
            } else if self.take("&") {
                // Background only the segment since the last
                // separator, not the whole list: `a; b &` runs
                // `a` in the parent shell and only `b` in a child.
                // In `{ a; b; } &`, both run in the child.
                last = Sh::Subshell {
                    child: Box::new(last),
                };
                if at_stop(self) {
                    break;
                }
            } else {
                break;
            }
            let next = self.logical()?;
            done = Some(join(done, last));
            last = next;
        }
        self.depth -= 1;
        Ok(join(done, last))
    }

    fn logical(&mut self) -> Result<Sh> {
        let mut tree = self.pipeline()?;
        loop {
            tree = if self.take("&&") {
                Sh::And {
                    left: Box::new(tree),
                    right: Box::new(self.pipeline()?),
                }
            } else if self.take("||") {
                Sh::Or {
                    left: Box::new(tree),
                    right: Box::new(self.pipeline()?),
                }
            } else {
                return Ok(tree);
            };
        }
    }

    fn pipeline(&mut self) -> Result<Sh> {
        // A leading whole-word `!` negates the pipeline that follows it
        // (POSIX). It changes only the exit status, never the effects,
        // so the checker evaluates the operand unchanged. A lone `!`
        // falls through to `command`, which finds no word and fails.
        if matches!(self.tokens.front(), Some(Token::Word(Word::Lit(s))) if s == "!") {
            self.tokens.pop_front();
            return Ok(Sh::Neg {
                child: Box::new(self.pipeline()?),
            });
        }
        // `time`, `command` and `builtin` only change how the pipeline
        // that follows is launched or timed, never what it does, so
        // they desugar to the wrapped pipeline and the checker decides
        // its effects unchanged. `time` takes only its `-p` and `-v`
        // format flags here; `command` and `builtin` take none, so a
        // `-p` PATH override (which can resolve a different binary)
        // stays opaque. The wrappers repeat and compose with `!`,
        // and a bare wrapper falls through to `command`, which finds
        // no word and fails.
        if self.keyword("time") {
            while self.keyword("-p") || self.keyword("-v") {}
            return self.pipeline();
        }
        // `command -v` / `command -V` / `builtin -v` only report a
        // name's resolution; they run nothing and open no file, so
        // the form lowers to the inert `true` command. `-p` only
        // changes the search path of the report, which no checker
        // rule reads. A dynamic name stays opaque.
        if let Some(tree) = self.command_query()? {
            let mut tree = tree;
            while self.take("|") {
                tree = Sh::Pipe {
                    left: Box::new(tree),
                    right: Box::new(self.command()?),
                };
            }
            return Ok(tree);
        }
        if self.keyword("command") || self.keyword("builtin") {
            self.skips_functions = true;
            return self.pipeline();
        }
        // `exec CMD ...` replaces the shell process with `CMD`, so
        // `CMD` runs in place of the shell and nothing after it can
        // run: desugaring to the wrapped pipeline is an
        // over-approximation that keeps every effect of `CMD` and
        // drops no trailing command. A bare `exec` or one whose
        // only words are flags still sets descriptors and then
        // exits, which the wrapped pipeline does not model, so
        // those stay opaque. `-a` names a different `argv[0]`, but
        // the checker models no `argv[0]` effect, so it is
        // accepted and dropped; `-c` clears the environment, which
        // the checker models no effect of either, so it is also
        // accepted and dropped. `-l` only prepends a dash to
        // `argv[0]`, the same as `-a`. Any other flag, or a flag
        // after the command word, stays opaque.
        // `exec` does not run a function with the name of `CMD`. A
        // function with the name `exec` would replace it, too.
        // `coproc` runs its command in a subshell connected by a
        // pair of pipes, so the command's effects are exactly the
        // wrapped pipeline's: desugar to a subshell around it,
        // the same node a `&` backgrounding uses. The optional
        // name before a compound command only names the pipe
        // array, which no checker rule reads, and is dropped;
        // before a simple command the first word is the command
        // itself, as in `coproc cat data` (which runs `cat`), so
        // a following compound start alone decides the name. A
        // bare `coproc` falls through to `command`, which finds
        // no word and fails, and a name before a simple command
        // names a command that does not exist, so it stays opaque.
        if self.keyword("coproc") {
            // A name before a compound command names the pipe
            // array only; drop it and parse the compound. Before
            // anything else the first word is the command word
            // itself, so `coproc cat data` runs `cat`.
            self.coproc_named()?;
            return Ok(Sh::Subshell {
                child: Box::new(self.pipeline()?),
            });
        }
        if self.keyword("exec") {
            self.skips_functions = true;
            while let Some(token) = self.tokens.front().cloned() {
                match token {
                    Token::Word(Word::Lit(flag)) if matches!(flag.as_str(), "-a" | "-c" | "-l") => {
                        self.tokens.pop_front();
                        if flag == "-a" {
                            let Some(Token::Word(_)) = self.tokens.front() else {
                                bail!("unsupported exec arguments");
                            };
                            self.tokens.pop_front();
                        }
                    }
                    Token::Word(Word::Lit(flag)) if flag.starts_with('-') => {
                        bail!("unsupported exec arguments");
                    }
                    _ => break,
                }
            }
            return self.pipeline();
        }
        let mut tree = self.command()?;
        while self.take("|") {
            tree = Sh::Pipe {
                left: Box::new(tree),
                right: Box::new(self.command()?),
            };
        }
        Ok(tree)
    }

    /// The inert `true` command for a `command`/`builtin` name
    /// report (`-v`/`-V`), or `None` when the next tokens are not
    /// such a report. Leading `-p` flags change only the search
    /// path and are dropped; a form with no `-v`/`-V` is left for
    /// the plain wrapper path. The report's words must be literal
    /// names, and a trailing redirection list is kept on the
    /// inert command exactly as for a simple command.
    fn command_query(&mut self) -> Result<Option<Sh>> {
        let Some(Token::Word(Word::Lit(kw))) = self.tokens.front().cloned() else {
            return Ok(None);
        };
        if kw != "command" && kw != "builtin" {
            return Ok(None);
        }
        let mut query = false;
        let mut flags = 0;
        while let Some(Token::Word(Word::Lit(flag))) = self.tokens.get(flags + 1).cloned() {
            if flag == "-p" {
                flags += 1;
            } else if flag == "-v" || flag == "-V" {
                query = true;
                flags += 1;
            } else {
                break;
            }
        }
        if !query {
            return Ok(None);
        }
        for _ in 0..=flags {
            self.tokens.pop_front();
        }
        self.skips_functions = true;
        let mut names = 0;
        while let Some(Token::Word(word)) = self.tokens.front().cloned() {
            word.literal()?;
            self.tokens.pop_front();
            names += 1;
        }
        ensure!(names > 0, "unsupported command arguments");
        let redirects = self.trailing_redirects()?;
        if redirects.is_empty() {
            Ok(Some(inert_true()))
        } else {
            Ok(Some(Sh::Seq {
                left: Box::new(inert_true()),
                right: Box::new(Sh::Simple {
                    cmd: Word::Lit("true".to_owned()),
                    args: Vec::new(),
                    redirects,
                    env_assigns: Vec::new(),
                    embedded_py: None,
                }),
            }))
        }
    }

    /// Whether the next tokens are a coproc name followed by a
    /// compound command: a literal identifier word, then `{`, `(`
    /// or a compound keyword. Before anything else the first word
    /// is the command itself, so nothing is consumed then. A
    /// name before a simple command (e.g. `coproc cat`) is not a
    /// name at all, so it is left for `command` to reject as an
    /// unknown command.
    fn coproc_named(&mut self) -> Result<bool> {
        let Some(Token::Word(Word::Lit(name))) = self.tokens.front().cloned() else {
            return Ok(false);
        };
        if !identifier(&name) || name.ends_with("()") {
            return Ok(false);
        }
        match self.tokens.get(1) {
            Some(Token::Op("(" | "{" | "[[")) => {}
            Some(Token::Word(Word::Lit(kw))) => {
                if !matches!(
                    kw.as_str(),
                    "if" | "for" | "while" | "until" | "select" | "case"
                ) {
                    return Ok(false);
                }
            }
            _ => return Ok(false),
        }
        self.tokens.pop_front();
        Ok(true)
    }
    fn command(&mut self) -> Result<Sh> {
        let tree = self.command_inner()?;
        // A trailing redirection list on a compound command is the
        // same construct as on a simple command, set up once in the
        // caller's directory: the compound runs with its stdin and
        // stdout retargeted, and the redirect's read or write is
        // recorded once. Desugar to the compound followed by an
        // inert `true` carrying the redirect list, so the checker's
        // existing redirect rules decide it and the sequence join
        // flows every read inside the compound to the redirect's
        // write. A simple command already consumed its own list, so
        // nothing follows here for it. `cdOk` still refuses a
        // redirect on a `cd`-only compound, and the native planner
        // takes no `Seq`, so these stay checker-only.
        let redirects = self.trailing_redirects()?;
        if redirects.is_empty() {
            Ok(tree)
        } else {
            Ok(Sh::Seq {
                left: Box::new(tree),
                right: Box::new(Sh::Simple {
                    cmd: Word::Lit("true".to_owned()),
                    args: Vec::new(),
                    redirects,
                    env_assigns: Vec::new(),
                    embedded_py: None,
                }),
            })
        }
    }

    /// Parse a trailing redirection list after a compound command.
    /// Returns an empty list when the next token is not a
    /// redirection, so simple commands and non-compound tails are
    /// untouched. Duplicate stderr redirections stay opaque, as
    /// for simple commands.
    fn trailing_redirects(&mut self) -> Result<Vec<Redir>> {
        let mut redirects = Vec::new();
        while let Some(token) = self.tokens.front() {
            // Descriptor-numbered forms share the one fd rule, as
            // on simple commands, including the unnumbered dups
            // the lexer lowers to `fd:1>&M` and `fd:0<&M`.
            if let Token::Op(op) = token
                && op.starts_with("fd:")
            {
                let (kind, target) = self.take_redirect()?;
                ensure!(
                    !kind.starts_with("err_")
                        || !redirects.iter().any(|r: &Redir| r.kind.starts_with("err_")),
                    "duplicate stderr redirection"
                );
                redirects.push(Redir { kind, target });
                continue;
            }
            let kind = match token {
                Token::Op("<") => "in",
                Token::Op("herestring") => "herestring",
                Token::Op("heredoc") => "heredoc",
                Token::Op(">") => "out",
                Token::Op(">>") => "append",
                Token::Op("2>") => "err_out",
                Token::Op("2>>") => "err_append",
                Token::Op("2>&1") => "err_merge",
                _ => break,
            };
            self.tokens.pop_front();
            ensure!(
                !kind.starts_with("err_")
                    || !redirects.iter().any(|r: &Redir| r.kind.starts_with("err_")),
                "duplicate stderr redirection"
            );
            let target = if kind == "err_merge" {
                Word::Lit("1".to_owned())
            } else if kind == "heredoc" {
                self.heredoc_target()?
            } else if kind == "herestring" {
                self.word()?.unsplit()
            } else {
                self.word()?
            };
            redirects.push(Redir { kind, target });
        }
        Ok(redirects)
    }

    fn command_inner(&mut self) -> Result<Sh> {
        // A function definition must be tried before the subshell
        // group: `f() { …; }` starts with the folded `f()` word, and
        // `f () { …; }` with a bare name, so either way the header
        // check comes first.
        if let Some(name) = self.function_name()? {
            // The parser replaces these before it looks for functions.
            ensure!(
                !matches!(name.as_str(), "break" | "continue" | "exit" | "return"),
                "function with the name of a control command"
            );
            let body = self.function_body()?;
            return Ok(Sh::FuncDef {
                name,
                body: Box::new(body),
            });
        }
        // `{ …; }` runs in the current shell, so it is the inner
        // sequence. `( … )` needs a node, because a `cd` in a subshell
        // must not move the commands that follow it.
        // A redirection on the group itself is not modeled:
        // the next token after the closing delimiter is left to the
        // enclosing context, which refuses a stray operator.
        if self.take("(") {
            // A subshell starts a new process, so it has no enclosing
            // loop: `break` inside it does not steer the outer loop.
            let saved = self.loop_depth;
            self.loop_depth = 0;
            let child = Box::new(self.sequence(&[")"])?);
            self.loop_depth = saved;
            ensure!(self.take(")"), "expected )");
            return Ok(Sh::Subshell { child });
        }
        if self.take("{") {
            let tree = self.sequence(&["}"])?;
            ensure!(self.take("}"), "expected }}");
            return Ok(tree);
        }
        if self.keyword("for") {
            // `for ((init; cond; incr))` is a `while` whose condition
            // never opens a file: lower it to `whileDo` with an inert
            // condition, so the checker evaluates the body once, exactly
            // as for `while`. Empty clauses are allowed, as in bash.
            if let Some(expr) = self.arith_token() {
                let clauses: Vec<&str> = expr.split(';').collect();
                ensure!(clauses.len() == 3, "expected three arithmetic clauses");
                for clause in &clauses {
                    if !clause.trim().is_empty() {
                        ensure!(valid_arith(clause), "unsupported arithmetic");
                    }
                }
                self.take(";");
                ensure!(self.keyword("do"), "expected do");
                self.take(";");
                self.loop_depth += 1;
                let body = Box::new(self.sequence(&["done"])?);
                self.loop_depth -= 1;
                ensure!(self.keyword("done"), "expected done");
                return Ok(Sh::WhileDo {
                    cond: Box::new(inert_true()),
                    body,
                });
            }
            let var = self.word()?.literal()?.to_owned();
            ensure!(
                identifier(&var) && self.keyword("in"),
                "expected for name in"
            );
            let mut items = Vec::new();
            while !self.take(";") {
                items.push(self.word()?);
            }
            ensure!(
                !items.iter().any(contains_cmdsubst),
                "command substitution in loop items"
            );
            ensure!(self.keyword("do"), "expected do");
            self.take(";");
            ensure!(var != "IFS", "assignment to IFS");
            self.loops.push(var.clone());
            self.loop_names.push(var.clone());
            self.loop_depth += 1;
            let body = Box::new(self.sequence(&["done"])?);
            self.loop_depth -= 1;
            self.loops.pop();
            ensure!(self.keyword("done"), "expected done");
            return Ok(Sh::ForIn { var, items, body });
        }
        if self.keyword("select") {
            // `select NAME in WORDS; do BODY; done` is a `for` over
            // the listed words, plus one run with the name bound to
            // the empty literal: a reply that names no word leaves
            // the name empty, and the body still runs once. The
            // trailing empty item makes the checker evaluate that
            // run too, so no body effect hides behind a reply. A
            // `select` with no `in`, or no words after `in`, lists
            // the functions of the shell, which are not literal
            // words, so it stays opaque.
            let var = self.word()?.literal()?.to_owned();
            ensure!(
                identifier(&var) && self.keyword("in"),
                "expected select name in"
            );
            // `select` also stores the line that it reads.
            self.arith.push_str("REPLY ");
            ensure!(var != "IFS", "assignment to IFS");
            let mut items = Vec::new();
            while !self.take(";") {
                items.push(self.word()?);
            }
            ensure!(
                !items.iter().any(contains_cmdsubst),
                "command substitution in loop items"
            );
            ensure!(!items.is_empty(), "expected select words");
            items.push(Word::Lit(String::new()));
            ensure!(self.keyword("do"), "expected do");
            self.take(";");
            self.loops.push(var.clone());
            self.loop_names.push(var.clone());
            self.loop_depth += 1;
            let body = Box::new(self.sequence(&["done"])?);
            self.loop_depth -= 1;
            self.loops.pop();
            ensure!(self.keyword("done"), "expected done");
            return Ok(Sh::ForIn { var, items, body });
        }
        if self.keyword("case") {
            // A `case` item runs when one of its literal patterns matches
            // the subject. Desugar to nested `ifElse` nodes whose
            // conditions are `test "$subject" = pattern` chains joined
            // by `-o`, so the checker's existing `ifElse`
            // over-approximation evaluates every arm in order. The
            // subject word is reused verbatim; a `cd` in any arm stays
            // refused by the existing `cdOk` rule. `;;` ends an arm,
            // `;;&` falls through to the next arm and `;&` to the next
            // arm's body: both re-dispatch on the same subject, so a
            // fall-through arm is modeled by re-testing its patterns.
            // A `*)` default is just a literal pattern, and an arm
            // with no `;;` runs into the next arm, which the same
            // nesting models. Dynamic subjects, `|` inside a pattern
            // list handled as separate patterns, and missing `esac`
            // stay opaque.
            let subject = self.word()?.unsplit();
            ensure!(self.keyword("in"), "expected case in");
            self.take(";");
            // Collect arms until `esac`. A pattern is a literal word,
            // optionally with unquoted `*`/`?` glob characters; a
            // variable or concatenation pattern stays opaque.
            fn pattern_word(parser: &mut Parser) -> Result<Word> {
                match parser.pattern_or_word()? {
                    Word::Lit(s) => Ok(Word::Lit(s)),
                    Word::Glob(s) => Ok(Word::Glob(s)),
                    _ => bail!("unsupported case pattern"),
                }
            }
            let mut arms: Vec<(Vec<Word>, Sh)> = Vec::new();
            loop {
                if self.keyword("esac") {
                    break;
                }
                let mut patterns = Vec::new();
                loop {
                    patterns.push(pattern_word(self)?);
                    if self.take("|") {
                        continue;
                    }
                    break;
                }
                ensure!(self.take(")"), "expected )");
                let body = self.sequence(&["esac"])?;
                // A fall-through terminator re-dispatches on the same
                // subject; the nested chain below re-tests the
                // remaining arms, so no arm's effects drop. A body
                // that runs straight into `esac` has no terminator.
                if !(self.take(";;&") || self.take(";&") || self.take(";;")) {
                    ensure!(
                        matches!(self.tokens.front(), Some(Token::Word(Word::Lit(s))) if s == "esac"),
                        "expected case terminator"
                    );
                }
                arms.push((patterns, body));
            }
            // Fold the arms into nested `ifElse` nodes, last first.
            // A `;;` arm leaves the rest of the chain as the else
            // branch, exactly like `elif`; a `;;&` or `;&` arm is
            // approximated by evaluating the remaining arms in the
            // else branch too, so no arm's effects are dropped.
            let mut chain: Sh = Sh::Simple {
                cmd: Word::Lit("true".to_owned()),
                args: Vec::new(),
                redirects: Vec::new(),
                env_assigns: Vec::new(),
                embedded_py: None,
            };
            for (patterns, body) in arms.into_iter().rev() {
                let mut cond_args: Vec<Word> = Vec::new();
                for (i, pat) in patterns.iter().enumerate() {
                    if i > 0 {
                        cond_args.push(Word::Lit("-o".to_owned()));
                    }
                    cond_args.push(subject.clone());
                    cond_args.push(Word::Lit("=".to_owned()));
                    cond_args.push(pat.clone());
                }
                // Convert a `Glob` pattern to its literal text for the
                // `test` condition; the pattern is never matched by
                // the checker, only its literal form is recorded.
                let cond_args: Vec<Word> = cond_args
                    .into_iter()
                    .map(|w| match w {
                        Word::Glob(s) => Word::Lit(s),
                        other => other,
                    })
                    .collect();
                let cond = Box::new(Sh::Simple {
                    cmd: Word::Lit("test".to_owned()),
                    args: cond_args,
                    redirects: Vec::new(),
                    env_assigns: Vec::new(),
                    embedded_py: None,
                });
                chain = Sh::IfElse {
                    cond,
                    then_branch: Box::new(body),
                    else_branch: Box::new(chain),
                };
            }
            return Ok(chain);
        }
        if self.keyword("if") {
            // `elif` and an omitted `else` desugar to nested `ifElse`
            // nodes; an omitted `else` becomes the inert `true` command,
            // whose checker events are empty, so the trace is unchanged.
            // Only the outermost call consumes the closing `fi`; a
            // nested `elif` leaves it for the caller.
            fn parse_if(parser: &mut Parser, outermost: bool) -> Result<Sh> {
                let cond = Box::new(parser.sequence(&["then"])?);
                ensure!(parser.keyword("then"), "expected then");
                parser.take(";");
                let then_branch = Box::new(parser.sequence(&["else", "elif", "fi"])?);
                parser.take(";");
                let else_branch = if parser.keyword("else") {
                    parser.take(";");
                    Box::new(parser.sequence(&["fi"])?)
                } else if parser.keyword("elif") {
                    Box::new(parse_if(parser, false)?)
                } else {
                    Box::new(Sh::Simple {
                        cmd: Word::Lit("true".to_owned()),
                        args: Vec::new(),
                        redirects: Vec::new(),
                        env_assigns: Vec::new(),
                        embedded_py: None,
                    })
                };
                if outermost {
                    ensure!(parser.keyword("fi"), "expected fi");
                }
                Ok(Sh::IfElse {
                    cond,
                    then_branch,
                    else_branch,
                })
            }
            return parse_if(self, true);
        }
        // `while`/`until` are both a condition followed by a body.
        // `until` runs the body while the condition fails, so it is the
        // same node with the condition negated: `!` changes only the
        // exit status, never the effects the checker reports.
        if self.keyword("until") {
            let cond = Box::new(self.sequence(&["do"])?);
            ensure!(self.keyword("do"), "expected do");
            self.take(";");
            self.loop_depth += 1;
            let body = Box::new(self.sequence(&["done"])?);
            self.loop_depth -= 1;
            ensure!(self.keyword("done"), "expected done");
            return Ok(Sh::WhileDo {
                cond: Box::new(Sh::Neg { child: cond }),
                body,
            });
        }
        if self.keyword("while") {
            let cond = Box::new(self.sequence(&["do"])?);
            ensure!(self.keyword("do"), "expected do");
            self.take(";");
            self.loop_depth += 1;
            let body = Box::new(self.sequence(&["done"])?);
            self.loop_depth -= 1;
            ensure!(self.keyword("done"), "expected done");
            return Ok(Sh::WhileDo { cond, body });
        }
        // `[[ expr ]]` desugars to the `test` node for the same
        // expression, reusing the existing file-primary gate and
        // checker read model: `&&`/`||` become `-a`/`-o`, `!`
        // passes through as the `test` negation, grouping
        // parentheses pass through, and `<`/`>` pass through as
        // the string primaries the checker already parses.
        // Unbalanced groups, redirects, globs, dynamic words and a
        // missing `]]` stay opaque, exactly as they do for `test`.
        // A redirect before `[[` is not a word, so it never reaches
        // here as a condition.
        if self.take("[[") {
            let mut args = Vec::new();
            let mut depth = 0usize;
            // True where a primary may start: at the head, after
            // `-a`/`-o`/`(`/`!`. Guards `!` and `(` positions.
            let mut at_primary_start = true;
            loop {
                match self.tokens.front() {
                    Some(Token::Op("]]")) => {
                        self.tokens.pop_front();
                        ensure!(depth == 0, "unbalanced [[ grouping");
                        break;
                    }
                    Some(Token::Op("&&")) => {
                        self.tokens.pop_front();
                        ensure!(!at_primary_start, "expected expression before &&");
                        args.push(Word::Lit("-a".to_owned()));
                        at_primary_start = true;
                    }
                    Some(Token::Op("||")) => {
                        self.tokens.pop_front();
                        ensure!(!at_primary_start, "expected expression before ||");
                        args.push(Word::Lit("-o".to_owned()));
                        at_primary_start = true;
                    }
                    Some(Token::Op("(")) => {
                        ensure!(at_primary_start, "unexpected [[ grouping");
                        self.tokens.pop_front();
                        depth += 1;
                        args.push(Word::Lit("(".to_owned()));
                    }
                    Some(Token::Op(")")) => {
                        ensure!(depth > 0 && !at_primary_start, "unexpected ]]");
                        self.tokens.pop_front();
                        depth -= 1;
                        args.push(Word::Lit(")".to_owned()));
                        at_primary_start = false;
                    }
                    // A lone `<`/`>` is a redirect operator outside
                    // `[[ ]]`; inside, it is a string comparison.
                    // `=~` is the regex-match primary: its right
                    // operand is a pattern word, kept verbatim, and
                    // the checker never matches it.
                    Some(Token::Op(op)) if *op == "<" || *op == ">" || *op == "=~" => {
                        ensure!(!at_primary_start, "expected operand before comparison");
                        let op = (*op).to_owned();
                        self.tokens.pop_front();
                        if op == "=~" {
                            // A match stores its text in this array.
                            self.arith.push_str("BASH_REMATCH ");
                        }
                        args.push(Word::Lit(op));
                        at_primary_start = true;
                    }
                    Some(Token::Word(Word::Lit(s))) if s == "!" && at_primary_start => {
                        self.tokens.pop_front();
                        args.push(Word::Lit("!".to_owned()));
                    }
                    Some(Token::Word(_)) => {
                        args.push(self.word()?.unsplit());
                        at_primary_start = false;
                    }
                    _ => bail!("expected ]]"),
                }
            }
            ensure!(!args.is_empty(), "empty [[ ]]");
            ensure!(
                !matches!(
                    args.last(),
                    Some(Word::Lit(s)) if s == "-a" || s == "-o" || s == "<" || s == ">" || s == "=~"
                ),
                "dangling [[ operator"
            );
            return Ok(Sh::Simple {
                cmd: Word::Lit("test".to_owned()),
                args,
                redirects: Vec::new(),
                env_assigns: Vec::new(),
                embedded_py: None,
            });
        }
        // `(( expr ))` only updates shell variables, which the checker
        // does not track, and opens no files: lower it to the inert
        // `true` command, keeping any redirects so a redirected
        // arithmetic command still records its write.
        if let Some(expr) = self.arith_token() {
            ensure!(valid_arith(&expr), "unsupported arithmetic");
            let redirects = self.arith_redirects()?;
            return Ok(Sh::Simple {
                cmd: Word::Lit("true".to_owned()),
                args: Vec::new(),
                redirects,
                env_assigns: Vec::new(),
                embedded_py: None,
            });
        }
        // `break` and `continue` only steer the enclosing loop, which
        // the checker already evaluates once and over-approximates,
        // and they name no file: lower them to the inert `true`
        // command, keeping any redirects so a redirected form still
        // records its write. A bare level (`break 1`) steers one
        // loop, the same as bare `break`; any other word, a level
        // that is not a positive decimal, or a form outside every
        // loop stays opaque, since Bash rejects it.
        if self.keyword("break") || self.keyword("continue") {
            ensure!(self.loop_depth > 0, "break or continue outside a loop");
            if let Some(Token::Word(_)) = self.tokens.front() {
                let word = self.word()?;
                let level = word.literal()?;
                ensure!(
                    !level.is_empty()
                        && level.bytes().all(|b| b.is_ascii_digit())
                        && !level.bytes().all(|b| b == b'0'),
                    "unsupported break or continue level"
                );
            }
            let redirects = self.arith_redirects()?;
            return Ok(Sh::Simple {
                cmd: Word::Lit("true".to_owned()),
                args: Vec::new(),
                redirects,
                env_assigns: Vec::new(),
                embedded_py: None,
            });
        }
        // `exit` and `return` only set the exit status: they read
        // and write no file, and the checker already evaluates the
        // commands around them, so a command Bash would skip still
        // contributes its effects to the summary. Lower both to
        // the inert `true` command, keeping any redirects so a
        // redirected form still records its write. A bare form
        // uses the current status and a single decimal form uses
        // that status; any other word, a second status or a
        // dynamic word stays opaque, as does a `return` Bash
        // would reject outside a function (no effects either, so
        // the same desugar is sound there).
        if self.keyword("exit") || self.keyword("return") {
            if let Some(Token::Word(_)) = self.tokens.front() {
                let word = self.word()?;
                let status = word.literal()?;
                ensure!(
                    !status.is_empty() && status.bytes().all(|b| b.is_ascii_digit()),
                    "unsupported exit or return status"
                );
            }
            let redirects = self.arith_redirects()?;
            return Ok(Sh::Simple {
                cmd: Word::Lit("true".to_owned()),
                args: Vec::new(),
                redirects,
                env_assigns: Vec::new(),
                embedded_py: None,
            });
        }
        // `let expr …` evaluates each argument as an arithmetic
        // expression, exactly as `(( expr ))` does: names, numeric
        // literals, operators and balanced parentheses only. A
        // dynamic word would be expanded before `let` sees it, and
        // an argument that is not an expression is an error in
        // bash, so both stay opaque. The names a `let` mentions are
        // recorded like an arithmetic command's, so changing a loop
        // variable or `IFS` through `let` is refused. Redirects on
        // `let` stay on the simple command and record their effects
        // through the existing redirect rules.
        if self.keyword("let") {
            let mut any = false;
            while let Some(Token::Word(_)) = self.tokens.front() {
                let word = self.word()?;
                let lit = word.literal()?;
                ensure!(valid_arith(lit), "unsupported arithmetic");
                self.arith.push_str(lit);
                self.arith.push(' ');
                any = true;
            }
            ensure!(any, "unsupported let");
            // No arguments are kept: `true` with no arguments is the
            // inert form native execution already lowers, and the
            // expressions have been validated and their names
            // recorded above.
            let redirects = self.arith_redirects()?;
            return Ok(Sh::Simple {
                cmd: Word::Lit("true".to_owned()),
                args: Vec::new(),
                redirects,
                env_assigns: Vec::new(),
                embedded_py: None,
            });
        }

        // Redirections may precede the command word (`> out cat data`),
        // assignments and all: Bash sets each one up in the caller's
        // directory before the command runs. They join the trailing
        // list below, so one generic redirect rule covers both
        // positions, including a statement with no command word at
        // all, which becomes the inert `true` carrying the list.
        let mut redirects: Vec<Redir> = Vec::new();
        let mut env_assigns: Vec<(String, Word)> = Vec::new();
        // Command substitutions in assignment values: each inner
        // program is sequenced before the enclosing command, in
        // the order the assignments were parsed.
        let mut cmdsubs: Vec<Sh> = Vec::new();
        // Process substitutions collected from the argument list:
        // `(input, inner program)`, in order of appearance. The
        // enclosing command is wrapped around them below.
        let mut subs: Vec<(bool, Sh)> = Vec::new();
        // Leading `name=value` words are assignments and redirections
        // may interleave with them (`FOO=bar > out cat data`); the
        // first non-assignment word is the command. A statement with
        // only assignments or redirections becomes the inert `true`
        // carrying them; with neither, there is no command at all.
        let mut cmd = Word::Lit("true".to_owned());
        let mut have_cmd = false;
        while let Some(token) = self.tokens.front().cloned() {
            match token {
                Token::Op("<")
                | Token::Op("herestring")
                | Token::Op("heredoc")
                | Token::Op(">")
                | Token::Op(">>")
                | Token::Op("2>")
                | Token::Op("2>>")
                | Token::Op("2>&1") => {
                    let (kind, target) = self.take_redirect()?;
                    ensure!(
                        !kind.starts_with("err_")
                            || !redirects.iter().any(|r: &Redir| r.kind.starts_with("err_")),
                        "duplicate stderr redirection"
                    );
                    redirects.push(Redir { kind, target });
                }
                Token::Op(op) if op.starts_with("fd:") => {
                    let (kind, target) = self.take_redirect()?;
                    ensure!(
                        !kind.starts_with("err_")
                            || !redirects.iter().any(|r: &Redir| r.kind.starts_with("err_")),
                        "duplicate stderr redirection"
                    );
                    redirects.push(Redir { kind, target });
                }
                Token::ProcSubst { .. } => {
                    bail!("process substitution as command word")
                }
                Token::Word(_) => {
                    let word = self.word()?;
                    // A literal `name=value` is an assignment. A
                    // concatenation whose first literal part ends in
                    // `=` is an assignment whose value carries
                    // expansions, e.g. `FOO=$@` or `FOO=$1`: the
                    // value is the rest of the word, with the
                    // literal prefix split at the `=`. Anything
                    // else is the command word.
                    let mut assignment: Option<(String, Word)> = None;
                    let whole = word.clone().unsplit();
                    if let Ok(lit) = whole.literal()
                        && let Some((name, val)) = lit.split_once('=')
                    {
                        ensure!(identifier(name), "invalid assignment");
                        assignment = Some((name.to_owned(), Word::Lit(val.to_owned())));
                    } else if let Word::Concat(parts) = &whole
                        && let Some(Word::Lit(first)) = parts.first()
                        && let Some((name, val)) = first.split_once('=')
                        && identifier(name)
                    {
                        // Drop an empty literal prefix (`FOO=$1`):
                        // the value is just the remaining parts.
                        let mut value_parts: Vec<Word> = Vec::new();
                        if !val.is_empty() {
                            value_parts.push(Word::Lit(val.to_owned()));
                        }
                        value_parts.extend(parts[1..].iter().cloned());
                        assignment = Some((
                            name.to_owned(),
                            if value_parts.len() == 1 {
                                value_parts.remove(0)
                            } else {
                                Word::Concat(value_parts)
                            },
                        ));
                    }
                    if let Some((name, value)) = assignment {
                        let (value, mut subs) = self.resolve_cmdsubst(value)?;
                        cmdsubs.append(&mut subs);
                        env_assigns.push((name, value));
                        continue;
                    }
                    cmd = word;
                    have_cmd = true;
                    break;
                }
                _ => break,
            }
        }
        ensure!(
            have_cmd || !redirects.is_empty() || !env_assigns.is_empty(),
            "expected shell word"
        );
        // `local` binds only inside a function body, which the
        // parser knows here but the expanded tree no longer shows.
        if cmd.literal()? == "local" && self.func_depth == 0 {
            bail!("local outside a function");
        }
        let mut args = Vec::new();
        while let Some(token) = self.tokens.front().cloned() {
            // Descriptor-numbered forms share the one fd rule.
            if let Token::Op(op) = &token
                && op.starts_with("fd:")
            {
                let (kind, target) = self.take_redirect()?;
                ensure!(
                    !kind.starts_with("err_")
                        || !redirects.iter().any(|r: &Redir| r.kind.starts_with("err_")),
                    "duplicate stderr redirection"
                );
                redirects.push(Redir { kind, target });
                continue;
            }
            let kind = match token {
                Token::Op("<") => "in",
                Token::Op("herestring") => "herestring",
                Token::Op("heredoc") => "heredoc",
                Token::Op(">") => "out",
                Token::Op(">>") => "append",
                Token::Op("2>") => "err_out",
                Token::Op("2>>") => "err_append",
                Token::Op("2>&1") => "err_merge",
                Token::Op(_) | Token::Arith(_) | Token::Heredoc(..) => break,
                // A process substitution is one argument whose
                // placeholder the sentinel replaces. The inner
                // program is parsed now and wrapped around the
                // enclosing command below.
                Token::ProcSubst { input, body } => {
                    self.tokens.pop_front();
                    let inner = proc_subst_program(input, &body)?;
                    subs.push((input, inner));
                    args.push(Word::Lit(PROC_SUBST_SENTINEL.to_owned()));
                    continue;
                }
                Token::Word(_) => {
                    args.push(self.word()?);
                    continue;
                }
            };
            self.tokens.pop_front();
            ensure!(
                !kind.starts_with("err_")
                    || !redirects.iter().any(|r: &Redir| r.kind.starts_with("err_")),
                "duplicate stderr redirection"
            );
            let target = if kind == "err_merge" {
                Word::Lit("1".to_owned())
            } else if kind == "heredoc" {
                self.heredoc_target()?
            } else if kind == "herestring" {
                self.word()?.unsplit()
            } else {
                self.word()?
            };
            redirects.push(Redir { kind, target });
        }
        // The checker threads `cd`/`pushd`'s directory and drops its
        // redirections, so a redirected form must never reach it.
        ensure!(
            cmd.literal()? != "cd" && cmd.literal()? != "pushd" || redirects.is_empty(),
            "redirected cd"
        );
        // A command substitution outside an assignment value is
        // opaque: its value is unknown, and no rule reads it.
        ensure!(
            !contains_cmdsubst(&cmd)
                && !args.iter().any(contains_cmdsubst)
                && !redirects.iter().any(|r| contains_cmdsubst(&r.target))
                && !env_assigns
                    .iter()
                    .any(|(_, value)| contains_cmdsubst(value)),
            "command substitution outside an assignment"
        );
        // `specs::inspect` runs in `validate`, after function calls
        // have been expanded and their arguments substituted.
        let tree = wrap_proc_subst(
            Sh::Simple {
                cmd,
                args,
                redirects,
                env_assigns,
                embedded_py: None,
            },
            subs,
        );
        // The substituted value is discarded, so each inner
        // program runs first, in order, exactly as Bash expands
        // the assignments before the command runs.
        Ok(cmdsubs.into_iter().fold(tree, |acc, inner| Sh::Seq {
            left: Box::new(inner),
            right: Box::new(acc),
        }))
    }

    /// Look at (without consuming) a function-definition header:
    /// `name ()` or `function name` / `function name ()`. Returns the
    /// name when the next tokens form one. A bare `name` with no `()`
    /// is an ordinary command word, and `function` without a following
    /// name stays an ordinary word, so neither is consumed here.
    fn function_name(&mut self) -> Result<Option<String>> {
        let mut rest = self.tokens.clone();
        let mut function_kw = false;
        if matches!(rest.front(), Some(Token::Word(Word::Lit(s))) if s == "function") {
            rest.pop_front();
            function_kw = true;
        }
        let Some(Token::Word(Word::Lit(name))) = rest.pop_front() else {
            return Ok(None);
        };
        // The lexer folds `name()` into one word when the name is a
        // bare identifier, so the header is usually a single word
        // ending in `()`. A spaced `name ()` leaves the two operators
        // as separate tokens, which is the same header.
        if name.ends_with("()") {
            let bare = &name[..name.len() - 2];
            if !identifier(bare) || bare == "function" {
                return Ok(None);
            }
            self.tokens = rest;
            return Ok(Some(bare.to_owned()));
        }
        if !identifier(&name) || name == "function" {
            return Ok(None);
        }
        let has_parens = matches!(rest.front(), Some(Token::Op("(")))
            && matches!(rest.get(1), Some(Token::Op(")")));
        if has_parens {
            rest.pop_front();
            rest.pop_front();
        }
        if function_kw || has_parens {
            self.tokens = rest;
            return Ok(Some(name));
        }
        Ok(None)
    }

    /// Parse a function body after its header. As in Bash, it is one
    /// compound command: `{ …; }`, `( … )`, `if`, `for`, `select`,
    /// `while`, `until` or `case`. A `|` after it does not belong to the body.
    fn function_body(&mut self) -> Result<Sh> {
        // A function body runs wherever it is called, not in the
        // loop that happens to hold its definition, so a `break`
        // in it does not steer that loop.
        let saved = self.loop_depth;
        self.loop_depth = 0;
        self.func_depth += 1;
        let result = self.function_body_inner();
        self.func_depth -= 1;
        self.loop_depth = saved;
        result
    }

    fn function_body_inner(&mut self) -> Result<Sh> {
        let compound = match self.tokens.front() {
            Some(Token::Op(op)) => *op == "{" || *op == "(",
            Some(Token::Word(Word::Lit(s))) => {
                ["if", "for", "select", "while", "until", "case"].contains(&s.as_str())
            }
            _ => false,
        };
        ensure!(compound, "expected function body");
        self.command()
    }

    /// Run the `specs::inspect` gate on every simple command of an
    /// expanded tree. Parsing defers it because a call's arguments
    /// can turn a body word into a literal (or not), and a call's
    /// name is only known to be a function once its definition has
    /// been seen; the decision is made on the final words, so a
    /// command that is not a modeled tool stays opaque here exactly
    /// as it would outside a function.
    /// An assign-default writes its target when the value is unset
    /// (or empty under `:`). The checker tracks no bindings, so a
    /// write to a loop variable, `IFS`, a special variable or a
    /// name the program's arithmetic reads would let a later word
    /// decide from a value the tree does not keep, exactly as for
    /// an assignment prefix. Every word position that can hold an
    /// assign-default goes through this check, not only the words
    /// of a simple command: a `for` list is evaluated before the
    /// body runs, so `${x:=...}` there would change a binding the
    /// loop itself keeps.
    fn check_assign_defaults<'a>(&self, words: impl Iterator<Item = &'a Word>) -> Result<()> {
        for word in words {
            for target in assign_targets(word) {
                ensure!(
                    !self.loop_names.iter().any(|n| n == &target),
                    "assign-default of a loop variable or IFS"
                );
                ensure!(
                    !special_variable(&target) && !arith_names(&self.arith).any(|n| n == target),
                    "assign-default of a variable that arithmetic, Bash or a tool uses"
                );
            }
        }
        Ok(())
    }

    fn validate(&self, sh: Sh) -> Result<Sh> {
        match sh {
            Sh::Simple {
                cmd,
                args,
                redirects,
                env_assigns,
                embedded_py: _,
            } => {
                self.check_assign_defaults(
                    std::iter::once(&cmd)
                        .chain(args.iter())
                        .chain(redirects.iter().map(|r| &r.target))
                        .chain(env_assigns.iter().map(|(_, v)| v)),
                )?;
                // `python3 -` reads its program from stdin, so a
                // heredoc on the command is the program: parse its
                // body with the Python frontend, exactly as a
                // `python3 -c` source. Any other stdin source, or a
                // heredoc on another command, falls through to the
                // ordinary gate below.
                if cmd.literal()? == "python3" && args.len() == 1 && args[0].literal()? == "-" {
                    let heredocs: Vec<&Redir> =
                        redirects.iter().filter(|r| r.kind == "heredoc").collect();
                    let stdin_conflict = redirects
                        .iter()
                        .any(|r| r.kind == "in" || r.kind == "herestring");
                    if heredocs.len() == 1 && !stdin_conflict {
                        let Word::Lit(body) = &heredocs[0].target else {
                            bail!("unsupported heredoc body")
                        };
                        let py = super::py_parse::parse(body);
                        if let Some(reason) = py.rejection() {
                            bail!("embedded Python: {reason}")
                        }
                        return Ok(Sh::Simple {
                            cmd,
                            args,
                            redirects,
                            env_assigns,
                            embedded_py: Some(py),
                        });
                    }
                }
                let embedded_py = specs::inspect(cmd.literal()?, &args)?;
                for (name, value) in &env_assigns {
                    ensure!(
                        !special_variable(name),
                        "assignment to a variable that Bash or a tool reads"
                    );
                    // Arithmetic evaluates the text of a value, and a
                    // subscript in it can run a command.
                    ensure!(
                        !arith_names(&self.arith).any(|n| n == name)
                            || matches!(value, Word::Lit(s)
                                if !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())),
                        "arithmetic with a variable that is not an integer"
                    );
                }
                // A statement of only assignments became `true`. It
                // changes the loop variable for later commands, but
                // the tree keeps the loop value.
                ensure!(
                    cmd.literal()? != "true"
                        || !env_assigns
                            .iter()
                            .any(|(name, _)| self.loop_names.contains(name)),
                    "assignment to a loop variable or IFS"
                );
                // `read` and `mapfile` store their input in these variables.
                if ["read", "mapfile", "readarray"].contains(&cmd.literal()?) {
                    for arg in &args {
                        let name = arg.literal()?;
                        ensure!(
                            !self.loop_names.iter().any(|n| n == name),
                            "read of a loop variable or IFS"
                        );
                        ensure!(
                            !special_variable(name) && !arith_names(&self.arith).any(|n| n == name),
                            "read of a variable that arithmetic, Bash or a tool uses"
                        );
                    }
                }
                // `printf -v NAME` stores its output in `NAME`, and
                // `printf -vNAME` spells the same binding without a
                // separate word. The checker decides no path from a
                // binding of an ordinary name, so that form stays
                // accepted, but a target that a loop, arithmetic,
                // Bash or a tool reads is refused, as for `read`
                // and `getopts`. A dynamic first word cannot reach
                // here: `specs` refuses a non-literal first word.
                if cmd.literal()? == "printf" {
                    let mut bound: Option<&str> = None;
                    if let Some(first) = args.first() {
                        let first = first.literal()?;
                        if first == "-v" {
                            let Some(word) = args.get(1) else {
                                bail!("printf -v without a name")
                            };
                            // A dynamic name could expand to a
                            // loop variable or a special variable,
                            // so it stays opaque.
                            bound = Some(word.literal()?);
                        } else if let Some(name) =
                            first.strip_prefix("-v").filter(|n| !n.is_empty())
                        {
                            bound = Some(name);
                        }
                    }
                    if let Some(name) = bound {
                        ensure!(identifier(name), "printf -v of a non-identifier name");
                        ensure!(
                            !self.loop_names.iter().any(|n| n == name),
                            "printf -v of a loop variable or IFS"
                        );
                        ensure!(
                            !special_variable(name) && !arith_names(&self.arith).any(|n| n == name),
                            "printf -v of a variable that arithmetic, Bash or a tool uses"
                        );
                    }
                }
                // `getopts` binds its last argument and `OPTIND`,
                // which the tree also keeps for loop variables,
                // functions and arithmetic, so a binding of one of
                // them is refused. The checker gates `OPTARG` too,
                // which is special, so the name itself is checked
                // against the same list as the other bindings.
                if cmd.literal()? == "getopts" {
                    let Some(name_word) = args.last() else {
                        bail!("getopts without a bound name");
                    };
                    let name = name_word.literal()?;
                    ensure!(
                        !self.loop_names.iter().any(|n| n == name)
                            && !self.functions.iter().any(|n| n == name),
                        "getopts binding of a loop variable or a function"
                    );
                    ensure!(
                        !special_variable(name) && !arith_names(&self.arith).any(|n| n == name),
                        "getopts binding of a variable that arithmetic, Bash or a tool uses"
                    );
                }
                // A declaration binds these variables, which the
                // tree still tracks for loop variables and functions,
                // so a declaration of one of them is refused. The
                // gate in `decl_ok` only saw the literal words. A
                // listing form only prints in-memory state, so its
                // operands bind nothing and the gate does not apply.
                let decl_listing = args
                    .iter()
                    .take_while(|a| {
                        a.literal()
                            .is_ok_and(|w| w.starts_with('-') && w != "-" && !w.starts_with('+'))
                    })
                    .any(|a| {
                        a.literal().is_ok_and(|w| {
                            w[1..].chars().any(|c| matches!(c, 'p' | 'P' | 'f' | 'F'))
                        })
                    });
                if !decl_listing
                    && ["export", "declare", "local", "readonly", "typeset"]
                        .contains(&cmd.literal()?)
                {
                    for arg in &args {
                        let word = arg.literal()?;
                        if word.starts_with('-') || word.starts_with('+') {
                            continue;
                        }
                        let name = word.split_once('=').map_or(word, |(n, _)| n);
                        ensure!(
                            !self.loop_names.iter().any(|n| n == name),
                            "declaration of a loop variable or IFS"
                        );
                        ensure!(
                            !self.functions.iter().any(|n| n == name)
                                && !special_variable(name)
                                && !arith_names(&self.arith).any(|n| n == name),
                            "declaration of a function or a variable that arithmetic, Bash or a tool uses"
                        );
                    }
                }
                // `unset` removes a loop variable, or a function if
                // there is no variable with the name. The tree keeps
                // the loop value and the function body, so refuse both.
                if cmd.literal()? == "unset" {
                    for arg in &args {
                        let name = arg.literal()?;
                        ensure!(
                            !self.loop_names.iter().any(|n| n == name)
                                && !self.functions.iter().any(|n| n == name),
                            "unset of a loop variable, IFS or a function"
                        );
                        ensure!(
                            !special_variable(name),
                            "unset of a variable that Bash or a tool reads"
                        );
                    }
                }
                // A positional parameter that survives expansion was
                // never bound: either it was a call argument (the
                // call itself was not expanded, or the parameter was
                // `$1` passed on as an argument) or it sits outside
                // any function body. It stays opaque, since the shell
                // would expand it to a distinct string.
                ensure!(
                    !has_positional(&cmd, &args, &redirects, &env_assigns),
                    "unbound positional parameter"
                );
                Ok(Sh::Simple {
                    cmd,
                    args,
                    redirects,
                    env_assigns,
                    embedded_py,
                })
            }
            Sh::Pipe { left, right } => Ok(Sh::Pipe {
                left: Box::new(self.validate(*left)?),
                right: Box::new(self.validate(*right)?),
            }),
            Sh::Neg { child } => Ok(Sh::Neg {
                child: Box::new(self.validate(*child)?),
            }),
            Sh::Subshell { child } => Ok(Sh::Subshell {
                child: Box::new(self.validate(*child)?),
            }),
            Sh::Seq { left, right } => Ok(Sh::Seq {
                left: Box::new(self.validate(*left)?),
                right: Box::new(self.validate(*right)?),
            }),
            Sh::And { left, right } => Ok(Sh::And {
                left: Box::new(self.validate(*left)?),
                right: Box::new(self.validate(*right)?),
            }),
            Sh::Or { left, right } => Ok(Sh::Or {
                left: Box::new(self.validate(*left)?),
                right: Box::new(self.validate(*right)?),
            }),
            Sh::ForIn { var, items, body } => {
                // The list is evaluated once, before the body, and
                // an assign-default in it writes a binding the
                // checker does not track, exactly as in a simple
                // command's words.
                self.check_assign_defaults(items.iter())?;
                // Each command stores its last argument in `_`. An empty
                // name leaves every use of it unbound.
                let var = if var == "_" { String::new() } else { var };
                ensure!(
                    !special_variable(&var),
                    "loop over a variable that Bash or a tool uses"
                );
                // The inner loop leaves its last item in the variable,
                // but the tree keeps the item of the outer loop.
                ensure!(
                    var.is_empty() || !binds(&body, &var),
                    "nested loops with the same variable"
                );
                Ok(Sh::ForIn {
                    var,
                    items,
                    body: Box::new(self.validate(*body)?),
                })
            }
            Sh::IfElse {
                cond,
                then_branch,
                else_branch,
            } => Ok(Sh::IfElse {
                cond: Box::new(self.validate(*cond)?),
                then_branch: Box::new(self.validate(*then_branch)?),
                else_branch: Box::new(self.validate(*else_branch)?),
            }),
            Sh::WhileDo { cond, body } => Ok(Sh::WhileDo {
                cond: Box::new(self.validate(*cond)?),
                body: Box::new(self.validate(*body)?),
            }),
            Sh::FuncDef { .. } => bail!("unexpanded function definition"),
            Sh::Opaque { reason } => Ok(Sh::Opaque { reason }),
        }
    }

    /// Expand a whole program. A definition counts only where Bash
    /// always runs it, in the main shell and before every later
    /// command: on the left side of `;`, `&&` and `||`. It becomes
    /// the inert `true` command, and its body is recorded for the
    /// calls that follow. `expand` refuses a definition anywhere else.
    fn define(&self, sh: Sh, seen: &mut Vec<(String, Sh)>) -> Result<Sh> {
        match sh {
            Sh::FuncDef { name, body } => {
                ensure!(
                    !seen.iter().any(|(n, _)| *n == name),
                    "duplicate function definition"
                );
                // The parser generates the first two commands, and it
                // replaces `let` before it looks for a function.
                ensure!(
                    name != "test" && name != "true" && name != "let",
                    "unsupported function name"
                );
                seen.push((name, *body));
                Ok(Sh::Simple {
                    cmd: Word::Lit("true".to_owned()),
                    args: Vec::new(),
                    redirects: Vec::new(),
                    env_assigns: Vec::new(),
                    embedded_py: None,
                })
            }
            Sh::Seq { left, right } => Ok(Sh::Seq {
                left: Box::new(self.define(*left, seen)?),
                right: Box::new(self.define(*right, seen)?),
            }),
            Sh::And { left, right } => Ok(Sh::And {
                left: Box::new(self.define(*left, seen)?),
                right: Box::new(self.expand(*right, 0, seen)?),
            }),
            Sh::Or { left, right } => Ok(Sh::Or {
                left: Box::new(self.define(*left, seen)?),
                right: Box::new(self.expand(*right, 0, seen)?),
            }),
            other => self.expand(other, 0, seen),
        }
    }

    /// Expand the function calls in a tree: a call becomes the body
    /// with its arguments substituted, which is expanded in turn.
    /// Recursion stops at the depth limit and stays opaque.
    fn expand(&self, sh: Sh, depth: usize, seen: &[(String, Sh)]) -> Result<Sh> {
        ensure!(depth <= 8, "function expansion too deep");
        match sh {
            Sh::FuncDef { .. } => bail!("conditional function definition"),
            Sh::Simple {
                cmd,
                args,
                redirects,
                env_assigns,
                embedded_py,
            } => {
                let body = match &cmd {
                    Word::Lit(name) => seen.iter().find(|(n, _)| n == name).map(|(_, b)| b.clone()),
                    _ => None,
                };
                if let Some(body) = body {
                    ensure!(
                        env_assigns.is_empty() && redirects.is_empty(),
                        "redirection or assignment on a function call"
                    );
                    let substituted = substitute_tree(body, &args)?;
                    // The arguments are in place, so a later `$1` would keep
                    // its old value.
                    ensure!(!shifts(&substituted), "shift in a function");
                    return self.expand(substituted, depth + 1, seen);
                }
                Ok(Sh::Simple {
                    cmd,
                    args,
                    redirects,
                    env_assigns,
                    embedded_py,
                })
            }
            Sh::Pipe { left, right } => Ok(Sh::Pipe {
                left: Box::new(self.expand(*left, depth, seen)?),
                right: Box::new(self.expand(*right, depth, seen)?),
            }),
            Sh::Neg { child } => Ok(Sh::Neg {
                child: Box::new(self.expand(*child, depth, seen)?),
            }),
            Sh::Subshell { child } => Ok(Sh::Subshell {
                child: Box::new(self.expand(*child, depth, seen)?),
            }),
            Sh::Seq { left, right } => Ok(Sh::Seq {
                left: Box::new(self.expand(*left, depth, seen)?),
                right: Box::new(self.expand(*right, depth, seen)?),
            }),
            Sh::And { left, right } => Ok(Sh::And {
                left: Box::new(self.expand(*left, depth, seen)?),
                right: Box::new(self.expand(*right, depth, seen)?),
            }),
            Sh::Or { left, right } => Ok(Sh::Or {
                left: Box::new(self.expand(*left, depth, seen)?),
                right: Box::new(self.expand(*right, depth, seen)?),
            }),
            Sh::ForIn { var, items, body } => Ok(Sh::ForIn {
                var,
                items,
                body: Box::new(self.expand(*body, depth, seen)?),
            }),
            Sh::IfElse {
                cond,
                then_branch,
                else_branch,
            } => Ok(Sh::IfElse {
                cond: Box::new(self.expand(*cond, depth, seen)?),
                then_branch: Box::new(self.expand(*then_branch, depth, seen)?),
                else_branch: Box::new(self.expand(*else_branch, depth, seen)?),
            }),
            Sh::WhileDo { cond, body } => Ok(Sh::WhileDo {
                cond: Box::new(self.expand(*cond, depth, seen)?),
                body: Box::new(self.expand(*body, depth, seen)?),
            }),
            Sh::Opaque { reason } => Ok(Sh::Opaque { reason }),
        }
    }
}

/// Whether any word of a simple command is a positional parameter
/// (`$1`..`$9` or `$0`).
fn has_positional(cmd: &Word, args: &[Word], redirects: &[Redir], envs: &[(String, Word)]) -> bool {
    contains_positional(cmd)
        || args.iter().any(contains_positional)
        || redirects.iter().any(|r| contains_positional(&r.target))
        || envs.iter().any(|(_, v)| contains_positional(v))
}

/// Whether any word in `w` is a positional parameter (`$1`..`$9`,
/// `$0`, `$@` or `$*`). A `CmdSubst` word never reaches here.
/// `$0`, `$@` or `$*`).
fn contains_positional(w: &Word) -> bool {
    // A `CmdSubst` word is resolved before any tree reaches
    // substitution, so it never carries a positional parameter.
    match w {
        Word::Var(name) => name.len() == 1 && name.as_bytes()[0].is_ascii_digit(),
        Word::All | Word::Star => true,
        Word::Split(word) => contains_positional(word),
        Word::Concat(parts) => parts.iter().any(contains_positional),
        Word::Default { replacement, .. } => contains_positional(replacement),
        Word::Assign { replacement, .. } => contains_positional(replacement),
        Word::Error { message, .. } => contains_positional(message),
        Word::Subst { replacement, .. } => contains_positional(replacement),
        _ => false,
    }
}

/// Substitute the positional parameters of a function body. Each
/// parameter word is replaced by the corresponding call argument;
/// other variable names pass through unchanged. A missing argument or
/// a `$0` stays opaque, since the shell would expand it to a distinct
/// string. A positional parameter inside a concatenation is replaced
/// in place, so `prefix$1suffix` becomes a concatenation of the
/// literal pieces and the argument word. A whole-word `$@` splices
/// every argument in place, and `"$*"` joins them into one word.
/// Whether `w` is a standalone word in a position that can take a
/// spliced list. `$@` splices to zero or more words, so it is only
/// meaningful as a whole argument, redirect target, assignment value
/// or command word, never inside a concatenation. `"$*"` joins into
/// one word, so it may appear inside a concatenation.
fn splices(w: &Word) -> bool {
    matches!(w, Word::All)
}

fn substitute(word: &Word, args: &[Word]) -> Result<Word> {
    match word {
        Word::All => bail!("$@ must be a whole word"),
        Word::Star => {
            // `"$*"` joins every parameter into one word, with the
            // first character of `IFS` between them. That is a space,
            // because a program that changes `IFS` is refused. Zero
            // arguments give one empty word, and one argument is the
            // word itself.
            if args.is_empty() {
                return Ok(Word::Lit(String::new()));
            }
            if args.len() == 1 {
                return Ok(args[0].clone());
            }
            let mut parts = vec![args[0].clone()];
            for arg in &args[1..] {
                parts.push(Word::Lit(" ".to_owned()));
                parts.push(arg.clone());
            }
            Ok(Word::Concat(parts))
        }
        Word::Var(name) if name.len() == 1 && name.as_bytes()[0].is_ascii_digit() => {
            let n = (name.as_bytes()[0] - b'0') as usize;
            ensure!(n >= 1, "unsupported positional parameter");
            args.get(n - 1)
                .cloned()
                .ok_or_else(|| anyhow::anyhow!("missing function argument"))
        }
        Word::Var(_) => Ok(word.clone()),
        Word::Split(word) => substitute(word, args)?.split(),
        // A trim, length, substring, case conversion or indirect
        // expansion takes a variable name and literal bounds, never
        // a parameter.
        // A `CmdSubst` word is resolved before any tree reaches
        // substitution, so it never appears here.
        Word::CmdSubst(_) => bail!("unresolved command substitution"),
        Word::Lit(_)
        | Word::Glob(_)
        | Word::Trim { .. }
        | Word::Length { .. }
        | Word::Sub { .. }
        | Word::Case { .. }
        | Word::Indirect { .. } => Ok(word.clone()),
        Word::Default {
            name,
            use_default,
            colon,
            replacement,
        } => Ok(Word::Default {
            name: name.clone(),
            use_default: *use_default,
            colon: *colon,
            replacement: Box::new(substitute(replacement, args)?),
        }),
        Word::Assign {
            name,
            colon,
            replacement,
        } => Ok(Word::Assign {
            name: name.clone(),
            colon: *colon,
            replacement: Box::new(substitute(replacement, args)?),
        }),
        Word::Error {
            name,
            colon,
            message,
        } => Ok(Word::Error {
            name: name.clone(),
            colon: *colon,
            message: Box::new(substitute(message, args)?),
        }),
        Word::Subst {
            name,
            all,
            pattern,
            replacement,
        } => Ok(Word::Subst {
            name: name.clone(),
            all: *all,
            pattern: pattern.clone(),
            replacement: Box::new(substitute(replacement, args)?),
        }),
        Word::Concat(parts) => {
            let mut out: Vec<Word> = Vec::with_capacity(parts.len());
            for part in parts {
                ensure!(!splices(part), "$@ must be a whole word");
                match substitute(part, args)? {
                    Word::Concat(inner) => out.extend(inner),
                    other => out.push(other),
                }
            }
            Ok(Word::Concat(out))
        }
    }
}

/// Substitute one word position, splicing a whole-word `$@` into
/// zero or more words in place. Any other word becomes one word.
fn substitute_one(word: &Word, args: &[Word]) -> Result<Vec<Word>> {
    if matches!(word, Word::All) {
        return Ok(args.to_vec());
    }
    if matches!(word, Word::Split(inner) if matches!(**inner, Word::All)) {
        return args.iter().cloned().map(Word::split).collect();
    }
    Ok(vec![substitute(word, args)?])
}

/// Whether the value of a word depends on the variable `var`.
fn mentions(word: &Word, var: &str) -> bool {
    match word {
        // A `CmdSubst` word is resolved before any tree reaches
        // substitution, so it never mentions a variable.
        Word::Lit(_) | Word::Glob(_) | Word::All | Word::Star | Word::CmdSubst(_) => false,
        Word::Var(name)
        | Word::Trim { name, .. }
        | Word::Length { name }
        | Word::Sub { name, .. }
        | Word::Case { name, .. }
        | Word::Indirect { name } => name == var,
        Word::Split(word) => mentions(word, var),
        Word::Concat(parts) => parts.iter().any(|part| mentions(part, var)),
        Word::Default {
            name, replacement, ..
        } => name == var || mentions(replacement, var),
        Word::Assign {
            name, replacement, ..
        } => name == var || mentions(replacement, var),
        Word::Error { name, message, .. } => name == var || mentions(message, var),
        Word::Subst {
            name, replacement, ..
        } => name == var || mentions(replacement, var),
    }
}

fn substitute_tree(sh: Sh, args: &[Word]) -> Result<Sh> {
    match sh {
        Sh::Simple {
            cmd,
            args: a,
            redirects,
            env_assigns,
            embedded_py,
        } => {
            // `embedded_py` is always `None` here: parsing defers
            // `specs::inspect` to `validate`, after expansion.
            // A whole-word `$@` splices to zero or more words, so
            // the command word, arguments, redirect targets and
            // assignment values each take a list. Exactly one
            // word must survive as the command word, and exactly
            // one as each redirect target or assignment value;
            // Bash cannot run a spliced command or open a spliced
            // target, so those stay opaque.
            let mut cmds = substitute_one(&cmd, args)?;
            ensure!(cmds.len() == 1, "$@ must name one command");
            let cmd = cmds.remove(0);
            let mut new_args = Vec::new();
            for a in &a {
                new_args.extend(substitute_one(a, args)?);
            }
            let mut new_redirects = Vec::with_capacity(redirects.len());
            for r in &redirects {
                let mut targets = substitute_one(&r.target, args)?;
                ensure!(targets.len() == 1, "$@ must name one redirect target");
                new_redirects.push(Redir {
                    kind: r.kind,
                    target: targets.remove(0),
                });
            }
            let mut new_envs = Vec::with_capacity(env_assigns.len());
            for (name, val) in &env_assigns {
                // An assignment value never word-splits, so a
                // whole-word `$@` joins like `$*` here.
                let mut values = if matches!(val, Word::All) {
                    Ok(vec![substitute(&Word::Star, args)?])
                } else {
                    substitute_one(val, args)
                }?;
                ensure!(values.len() == 1, "$@ must name one assignment value");
                new_envs.push((name.clone(), values.remove(0)));
            }
            Ok(Sh::Simple {
                cmd,
                args: new_args,
                redirects: new_redirects,
                env_assigns: new_envs,
                embedded_py,
            })
        }
        Sh::Pipe { left, right } => Ok(Sh::Pipe {
            left: Box::new(substitute_tree(*left, args)?),
            right: Box::new(substitute_tree(*right, args)?),
        }),
        Sh::Neg { child } => Ok(Sh::Neg {
            child: Box::new(substitute_tree(*child, args)?),
        }),
        Sh::Subshell { child } => Ok(Sh::Subshell {
            child: Box::new(substitute_tree(*child, args)?),
        }),
        Sh::Seq { left, right } => Ok(Sh::Seq {
            left: Box::new(substitute_tree(*left, args)?),
            right: Box::new(substitute_tree(*right, args)?),
        }),
        Sh::And { left, right } => Ok(Sh::And {
            left: Box::new(substitute_tree(*left, args)?),
            right: Box::new(substitute_tree(*right, args)?),
        }),
        Sh::Or { left, right } => Ok(Sh::Or {
            left: Box::new(substitute_tree(*left, args)?),
            right: Box::new(substitute_tree(*right, args)?),
        }),
        Sh::ForIn { var, items, body } => {
            // Bash expands an argument before the loop binds `var`.
            ensure!(
                !args.iter().any(|arg| mentions(arg, &var)),
                "function argument uses a loop variable of the body"
            );
            let mut new_items = Vec::new();
            for item in &items {
                new_items.extend(substitute_one(item, args)?);
            }
            Ok(Sh::ForIn {
                var,
                items: new_items,
                body: Box::new(substitute_tree(*body, args)?),
            })
        }
        Sh::IfElse {
            cond,
            then_branch,
            else_branch,
        } => Ok(Sh::IfElse {
            cond: Box::new(substitute_tree(*cond, args)?),
            then_branch: Box::new(substitute_tree(*then_branch, args)?),
            else_branch: Box::new(substitute_tree(*else_branch, args)?),
        }),
        Sh::WhileDo { cond, body } => Ok(Sh::WhileDo {
            cond: Box::new(substitute_tree(*cond, args)?),
            body: Box::new(substitute_tree(*body, args)?),
        }),
        Sh::FuncDef { .. } => bail!("nested function definition"),
        Sh::Opaque { reason } => Ok(Sh::Opaque { reason }),
    }
}
