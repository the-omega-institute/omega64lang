use crate::public_case::same_bytes;
use vstd::prelude::*;

verus! {

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Mode { Compare, Write, Observe, Invalid }

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Step { Compile, Test, Build, Observe, Setup, Mise, Host, Compare, CopySetup, CopyMise, CopyHost, Done, Reject, Failed }

pub fn mode(value: &[u8]) -> (mode: Mode)
    ensures
        (mode is Compare) == (value.len() == 0),
        (mode is Write) == (value@ == vstd::utf8::encode_utf8("--write"@)),
        (mode is Observe) == (value@ == vstd::utf8::encode_utf8("--observe-linux"@)),
        (mode is Invalid) == (!(mode is Compare) && !(mode is Write) && !(mode is Observe)),
{
    proof {
        reveal_strlit("--write"); reveal_strlit("--observe-linux");
        vstd::utf8::encode_utf8_decode_utf8("--write"@);
        vstd::utf8::encode_utf8_decode_utf8("--observe-linux"@);
    }
    let write = same_bytes(value, "--write".as_bytes());
    let observe = same_bytes(value, "--observe-linux".as_bytes());
    if write { Mode::Write }
    else if observe { Mode::Observe }
    else if value.len() == 0 { Mode::Compare }
    else { Mode::Invalid }
}

pub fn first(mode: Mode) -> (step: Step)
    ensures step == match mode {
        Mode::Observe => Step::Test, Mode::Invalid => Step::Reject,
        Mode::Compare | Mode::Write => Step::Compile,
    },
{
    match mode { Mode::Observe => Step::Test, Mode::Invalid => Step::Reject, _ => Step::Compile }
}

pub fn next(mode: Mode, step: Step, succeeded: bool) -> (following: Step)
    ensures
        !succeeded ==> following == Step::Failed,
        succeeded ==> following == match step {
            Step::Test => Step::Build, Step::Build => Step::Observe,
            Step::Observe | Step::Compile => Step::Setup, Step::Setup => Step::Mise,
            Step::Mise => Step::Host, Step::Host => if mode == Mode::Write { Step::CopySetup } else { Step::Compare },
            Step::CopySetup => Step::CopyMise, Step::CopyMise => Step::CopyHost,
            Step::Compare | Step::CopyHost | Step::Done => Step::Done, Step::Reject | Step::Failed => Step::Failed,
        },
{
    if !succeeded { return Step::Failed; }
    match step {
        Step::Test => Step::Build, Step::Build => Step::Observe,
        Step::Observe | Step::Compile => Step::Setup, Step::Setup => Step::Mise,
        Step::Mise => Step::Host, Step::Host => match mode { Mode::Write => Step::CopySetup, _ => Step::Compare },
        Step::CopySetup => Step::CopyMise, Step::CopyMise => Step::CopyHost,
        Step::Compare | Step::CopyHost | Step::Done => Step::Done,
        Step::Reject | Step::Failed => Step::Failed,
    }
}
}
