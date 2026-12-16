use crate::{Result, policy, trace};
use serde::{Serialize, Serializer};
use sha2::{Digest, Sha256};
use std::collections::VecDeque;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::io;
use std::os::unix::ffi::OsStrExt;
use std::path::{Component, Path, PathBuf};

/// Python's filesystem codec used surrogateescape for bytes outside UTF-8.
/// Preserve those bytes in the JSON path and argv fields as escaped surrogates.
pub struct Name(pub OsString);
impl Serialize for Name {
    fn serialize<S: Serializer>(&self, serializer: S) -> std::result::Result<S::Ok, S::Error> {
        if let Some(text) = self.0.to_str() {
            return serializer.serialize_str(text);
        }
        use serde::ser::Error;
        use std::fmt::Write;
        let mut raw = String::from("\"");
        for chunk in self.0.as_bytes().utf8_chunks() {
            let good = serde_json::to_string(chunk.valid()).map_err(S::Error::custom)?;
            raw.push_str(&good[1..good.len() - 1]);
            for byte in chunk.invalid() {
                write!(raw, "\\udc{byte:02x}").map_err(S::Error::custom)?;
            }
        }
        raw.push('"');
        serde_json::value::RawValue::from_string(raw)
            .map_err(S::Error::custom)?
            .serialize(serializer)
    }
}

#[derive(Serialize)]
pub struct Link {
    path: Name,
    target: Name,
}

#[derive(Serialize)]
pub struct Identity {
    pub path: Name,
    pub(crate) links: Vec<Link>,
    pub(crate) resolved: Name,
    pub(crate) length: u64,
    pub sha256: String,
}

fn parts(path: &Path) -> VecDeque<OsString> {
    path.components()
        .filter_map(|part| match part {
            Component::Normal(s) => Some(s.to_owned()),
            Component::ParentDir => Some(OsString::from("..")),
            _ => None,
        })
        .collect()
}

pub fn resolve(name: &OsStr) -> io::Result<(PathBuf, Vec<Link>)> {
    let abs = std::env::current_dir()?.join(name);
    let mut pending = parts(&abs);
    let mut terminal = PathBuf::from("/");
    let mut links = Vec::new();
    while let Some(component) = pending.pop_front() {
        if component == ".." {
            terminal.pop();
            continue;
        }
        let entry = terminal.join(component);
        if entry.is_symlink() {
            let target = fs::read_link(&entry)?;
            if target.is_absolute() {
                terminal = PathBuf::from("/");
            }
            for part in parts(&target).into_iter().rev() {
                pending.push_front(part);
            }
            links.push(Link {
                path: Name(entry.into()),
                target: Name(target.into()),
            });
            if links.len() > 40 {
                return Err(io::Error::other(format!("too many symlinks for {name:?}")));
            }
        } else {
            terminal = entry;
        }
    }
    Ok((terminal, links))
}

pub fn identity(name: &OsStr) -> io::Result<Identity> {
    let (terminal, links) = resolve(name)?;
    let metadata = fs::metadata(&terminal)?;
    if !metadata.is_file() {
        return Err(io::Error::other(format!(
            "expected a regular file at {}",
            terminal.display()
        )));
    }
    let mut hash = digest_io::IoWrapper(Sha256::new());
    io::copy(&mut fs::File::open(&terminal)?, &mut hash)?;
    Ok(Identity {
        path: Name(name.to_owned()),
        links,
        resolved: Name(terminal.into()),
        length: metadata.len(),
        sha256: hex::encode(hash.0.finalize()),
    })
}

#[derive(Serialize)]
#[serde(untagged)]
pub enum Input {
    Present(Identity),
    Removed { path: String, state: &'static str },
}

pub fn linker_inputs(depfile: &Path, stage: &Path) -> Result<Vec<Input>> {
    let mut inputs = Vec::new();
    for name in trace::prerequisites(&fs::read_to_string(depfile)?)? {
        match identity(OsStr::new(&name)) {
            Ok(found) => inputs.push(Input::Present(found)),
            Err(error) => {
                let abs = std::env::current_dir()?.join(&name);
                if !policy::retained_missing(
                    error.kind() == io::ErrorKind::NotFound,
                    abs.starts_with(stage),
                ) {
                    return Err(error.into());
                }
                inputs.push(Input::Removed {
                    path: name,
                    state: "temporary input removed after compilation",
                });
            }
        }
    }
    Ok(inputs)
}
