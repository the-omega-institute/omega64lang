use crate::Result;
use crate::policy::{self, Role};
use regex::bytes::Regex;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::io::{BufRead, BufReader};
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::path::Path;

#[derive(PartialEq, Eq, Debug)]
pub struct Invocation {
    pub path: OsString,
    pub argv: Vec<OsString>,
}

pub struct Commands {
    pub driver: Invocation,
    pub linker: Invocation,
    pub launchers: Vec<OsString>,
    pub rust_driver: OsString,
}

fn unique<T: PartialEq>(items: &mut Vec<T>, value: T) {
    if !items.contains(&value) {
        items.push(value);
    }
}

#[derive(Debug)]
pub struct Cardinality<T> {
    pub items: Vec<T>,
    pub role: &'static str,
}

impl<T: std::fmt::Debug> std::fmt::Display for Cardinality<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "expected one {} from the proof trace, observed {:?}",
            self.role, self.items
        )
    }
}
impl<T: std::fmt::Debug> std::error::Error for Cardinality<T> {}

fn one<T: std::fmt::Debug + 'static>(mut items: Vec<T>, role: &'static str) -> Result<T> {
    if !policy::exactly_one(items.len()) {
        return Err(Box::new(Cardinality { items, role }));
    }
    Ok(items.remove(0))
}

fn decode(bytes: &[u8]) -> Result<OsString> {
    let value = policy::decode_escapes(bytes).ok_or("invalid strace hex escape")?;
    Ok(OsString::from_vec(value))
}

pub fn commands(output: &Path, marker: &OsStr) -> Result<Commands> {
    let string = r#""((?:\\x[0-9a-f]{2})*)""#;
    let exec = Regex::new(&format!(
        r"(?-u)^execve\({string}, \[([^]]*)\], .+\)\s+= (.+)$"
    ))?;
    let open = Regex::new(&format!(
        r"(?-u)^openat\(AT_FDCWD, {string}, .+\)\s+= (.+)$"
    ))?;
    let argument = Regex::new(string)?;
    let rust_library = Regex::new(r"(?-u)^librustc_driver-[^/]+\.so$")?;
    let mut wrapped = OsString::from("-Wl,");
    wrapped.push(marker);
    let mut traces = Vec::new();
    for entry in fs::read_dir(output)? {
        let entry = entry?;
        if entry.file_name().as_bytes().starts_with(b"trace.") {
            traces.push(entry.path());
        }
    }
    traces.sort();
    let (mut drivers, mut linkers, mut launchers, mut rust_drivers) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    for trace in traces {
        for line in BufReader::new(fs::File::open(trace)?).split(b'\n') {
            let line = line?;
            let line = line.strip_suffix(b"\r").unwrap_or(&line);
            if let Some(hit) = open.captures(line) {
                let path = decode(&hit[1])?;
                if policy::descriptor(&hit[2])
                    && Path::new(&path)
                        .file_name()
                        .is_some_and(|s| rust_library.is_match(s.as_bytes()))
                {
                    unique(&mut rust_drivers, path);
                }
            } else if let Some(hit) = exec.captures(line) {
                let path = decode(&hit[1])?;
                let argv = argument
                    .captures_iter(&hit[2])
                    .map(|arg| decode(&arg[1]))
                    .collect::<Result<Vec<_>>>()?;
                let file = Path::new(&path);
                let helper = file.file_name() == Some(OsStr::new("collect2"))
                    || file.parent().and_then(Path::file_name) == Some(OsStr::new("gcc-ld"));
                let role = policy::execution_role(
                    &hit[3] == b"0",
                    argv.contains(&wrapped),
                    argv.iter().any(|arg| arg == marker),
                    helper,
                );
                match role {
                    Role::Driver => unique(&mut drivers, Invocation { path, argv }),
                    Role::Linker => unique(&mut linkers, Invocation { path, argv }),
                    Role::Launcher => unique(&mut launchers, path),
                    Role::Ignore => (),
                }
            }
        }
    }
    Ok(Commands {
        driver: one(drivers, "compiler driver")?,
        linker: one(linkers, "linker")?,
        launchers,
        rust_driver: one(rust_drivers, "Rust compiler driver library")?,
    })
}

/// Split the first GNU dependency rule using the quoting behavior of shlex.split
/// (comments off, no expansion, and only quote/backslash escaped in double quotes).
pub fn prerequisites(text: &str) -> Result<Vec<String>> {
    let joined = text.replace("\\\n", " ");
    let rule = joined
        .lines()
        .next()
        .ok_or("missing linker dependency rule")?;
    let (_, rhs) = rule
        .split_once(':')
        .ok_or("missing colon in linker dependency rule")?;
    let mut items = Vec::new();
    let mut current = String::new();
    let mut quote = None;
    let mut started = false;
    let mut chars = rhs.chars();
    while let Some(ch) = chars.next() {
        if quote.is_none() && [' ', '\t', '\r', '\n'].contains(&ch) {
            if started {
                unique(&mut items, std::mem::take(&mut current));
            }
            started = false;
            continue;
        }
        started = true;
        match (quote, ch) {
            (None, '\'' | '"') => quote = Some(ch),
            (Some(q), c) if q == c => quote = None,
            (None | Some('"'), '\\') => {
                let next = chars.next().ok_or("No escaped character")?;
                if quote.is_some() && next != '"' && next != '\\' {
                    current.push('\\');
                }
                current.push(next);
            }
            _ => current.push(ch),
        }
    }
    if quote.is_some() {
        return Err("No closing quotation".into());
    }
    if started {
        unique(&mut items, current);
    }
    if items.is_empty() {
        return Err("the linker reported no prerequisites".into());
    }
    Ok(items)
}
