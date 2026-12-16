use super::public_case::same_bytes;
use vstd::prelude::*;

verus! {

pub enum Platform { Linux, Macos, Unsupported }

pub fn platform(os: &[u8], arch: &[u8]) -> (p: Platform)
    ensures
        (p is Linux) == (os@ == vstd::utf8::encode_utf8("Linux"@) && arch@ == vstd::utf8::encode_utf8("x86_64"@)),
        (p is Macos) == (os@ == vstd::utf8::encode_utf8("Darwin"@) && arch@ == vstd::utf8::encode_utf8("arm64"@)),
        (p is Unsupported) == (!(p is Linux) && !(p is Macos)),
{
    proof {
        reveal_strlit("Linux");
        reveal_strlit("Darwin");
        vstd::utf8::encode_utf8_decode_utf8("Linux"@);
        vstd::utf8::encode_utf8_decode_utf8("Darwin"@);
    }
    if same_bytes(os, "Linux".as_bytes()) && same_bytes(arch, "x86_64".as_bytes()) { Platform::Linux }
    else if same_bytes(os, "Darwin".as_bytes()) && same_bytes(arch, "arm64".as_bytes()) { Platform::Macos }
    else { Platform::Unsupported }
}

pub fn valid_name(name: &[u8]) -> (ok: bool)
    ensures ok == (name.len() != 0 && name@ != vstd::utf8::encode_utf8("."@) && name@ != vstd::utf8::encode_utf8(".."@)
        && forall|i: int| 0 <= i < name.len() ==> name@[i] != 47u8),
{
    if name.is_empty() || same_bytes(name, ".".as_bytes()) || same_bytes(name, "..".as_bytes()) { return false; }
    let mut i = 0;
    while i < name.len()
        invariant i <= name.len(), forall|j: int| 0 <= j < i ==> name@[j] != 47u8,
        decreases name.len() - i,
    {
        if name[i] == 47u8 { return false; }
        i += 1;
    }
    true
}

pub struct Mode {
    pub hosted: bool,
    pub standalone: bool,
    pub installed: bool,
    pub actions: bool,
}

pub fn mode(actions: &[u8], job: &[u8], first: Option<&[u8]>) -> (m: Mode)
    ensures
        m.actions == (actions@ == vstd::utf8::encode_utf8("true"@)),
        m.hosted == (m.actions && first is None),
        m.standalone == (m.actions && job@ == vstd::utf8::encode_utf8("standalone"@)),
        m.installed == (first is Some && first->Some_0@ == vstd::utf8::encode_utf8("--installed"@)),
{
    let on_actions = same_bytes(actions, "true".as_bytes());
    let installed = match first { Some(value) => same_bytes(value, "--installed".as_bytes()), None => false };
    Mode { actions: on_actions, hosted: on_actions && first.is_none(),
        standalone: on_actions && same_bytes(job, "standalone".as_bytes()), installed }
}

pub fn should_link(selected_length: &[u8]) -> (link: bool)
    ensures link == (selected_length@ != vstd::utf8::encode_utf8("0"@)),
{ !same_bytes(selected_length, "0".as_bytes()) }

pub fn occupied(exists: bool, symlink: bool) -> (refuse: bool)
    ensures refuse == (exists && !symlink),
{ exists && !symlink }

pub struct Linked { pub ci: bool, pub runner: bool }

impl Linked {
    pub fn record(&mut self, name: &[u8])
        ensures
            final(self).ci == (old(self).ci || name@ == vstd::utf8::encode_utf8("chrono-ci"@)),
            final(self).runner == (old(self).runner || name@ == vstd::utf8::encode_utf8("chrono-harness"@)),
    {
        self.ci = self.ci || same_bytes(name, "chrono-ci".as_bytes());
        self.runner = self.runner || same_bytes(name, "chrono-harness".as_bytes());
    }

    pub fn generate(&self, mode: &Mode) -> (generate: bool)
        ensures generate == (!mode.actions && mode.installed && self.ci && self.runner),
    { !mode.actions && mode.installed && self.ci && self.runner }
}
}
