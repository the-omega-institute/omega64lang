//! Canonical user functions and v2 node records consumed by the self audit.
//! Ghost prefixes retain the PC of an omitted statement as well as live lines.
use alloc::vec::Vec;
use crate::business_render::{append, write_decimal};
use crate::control::Reach;
use crate::procedure::{Function, Kind};
#[cfg(verus_keep_ghost)]
use crate::{business_render::decimal, procedure::Instruction};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub mod flow;
pub mod statement;

pub const USER_FUNCTIONS: &[u8; 22] = b"// o64 user functions\n";

#[derive(Debug)]
pub enum RenderFault {
    Empty,
    Frame(usize, Kind),
    Text(usize),
    ArtifactLimit,
    RustLimit,
}

#[cfg(verus_keep_ghost)]
verus! {
pub struct Output {
    pub rust: Seq<u8>,
    pub nodes: Seq<u8>,
}

pub struct Cursor {
    pub out: Output,
    pub blocks: Seq<Reach>,
    pub live: bool,
}

pub open spec fn header(id: usize, f: Function) -> Seq<u8> {
    b"fn f"@ + decimal(id as u64) + b"(h:&mut H){\nlet mut r=[0u64;"@
        + decimal(f.slots as u64) + b"];\n"@
}

pub open spec fn pops(args: usize, n: nat) -> Seq<u8>
    decreases n,
{
    if n == 0 { Seq::empty() }
    else { pops(args, (n-1) as nat) + b"r["@ + decimal((args-n) as u64) + b"]=h.take();\n"@ }
}

pub open spec fn open_function(prev: Output, id: usize, f: Function) -> Cursor {
    Cursor {
        out: Output {
            rust: prev.rust + header(id, f) + pops(f.args, f.args as nat),
            nodes: prev.nodes + decimal(f.pos as u64) + b" fn "@ + decimal(id as u64)
                + b" "@ + decimal(f.args as u64) + b" "@ + decimal(f.slots as u64) + b"\n"@,
        },
        blocks: Seq::empty(),
        live: true,
    }
}

pub open spec fn line(prev: Cursor, ins: Instruction, bytes: Seq<u8>, emit: bool, next: Cursor) -> bool {
    &&& flow::step(prev.blocks, prev.live, ins.kind, next.blocks, emit, next.live)
    &&& statement::valid(ins, bytes)
    &&& next.out.rust == prev.out.rust + statement::rust_line(ins, bytes, emit)
    &&& next.out.nodes == prev.out.nodes + statement::node_line(ins)
}

pub open spec fn body(code: Seq<Instruction>, bytes: Seq<u8>, start: Cursor, n: nat, end: Cursor) -> bool
    decreases n,
{
    if n == 0 { start == end }
    else {
        n <= code.len() && exists |prev: Cursor, emit: bool|
            #[trigger] line(prev, code[n-1], bytes, emit, end)
                && body(code, bytes, start, (n-1) as nat, prev)
    }
}

pub open spec fn function(prev: Output, id: usize, f: Function, bytes: Seq<u8>, end: Output) -> bool {
    exists |c: Cursor| #[trigger] body(f.code@, bytes, open_function(prev, id, f), f.code@.len(), c)
        && c.out == end
}

pub open spec fn functions(fs: Seq<Function>, bytes: Seq<u8>, n: nat, out: Output) -> bool
    decreases n,
{
    if n == 0 {
        out.rust == USER_FUNCTIONS@ && out.nodes.len() == 0
    } else {
        n <= fs.len() && exists |prev: Output|
            #[trigger] function(prev, (n-1) as usize, fs[n-1], bytes, out)
                && functions(fs, bytes, (n-1) as nat, prev)
    }
}

pub open spec fn entry(count: nat) -> Seq<u8> {
    b"fn main(){run(f"@ + decimal((count-1) as u64) + b");}\n"@
}

pub open spec fn encoded(fs: Seq<Function>, bytes: Seq<u8>, rust: Seq<u8>, nodes: Seq<u8>) -> bool {
    fs.len() > 0 && exists |out: Output| #[trigger] functions(fs, bytes, fs.len(), out)
        && rust == out.rust + entry(fs.len()) && nodes == out.nodes
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures open_function(Output { rust: old(rust)@, nodes: old(nodes)@ }, id, *f).out
        == (Output { rust: final(rust)@, nodes: final(nodes)@ }),
))]
fn begin(rust: &mut Vec<u8>, nodes: &mut Vec<u8>, id: usize, f: &Function) {
    write_decimal(nodes, f.pos as u64);
    append(nodes, b" fn ");
    write_decimal(nodes, id as u64);
    append(nodes, b" ");
    write_decimal(nodes, f.args as u64);
    append(nodes, b" ");
    write_decimal(nodes, f.slots as u64);
    append(nodes, b"\n");
    append(rust, b"fn f");
    write_decimal(rust, id as u64);
    append(rust, b"(h:&mut H){\nlet mut r=[0u64;");
    write_decimal(rust, f.slots as u64);
    append(rust, b"];\n");
    let mut slot = f.args;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant slot <= f.args,
            rust@ == old(rust)@ + header(id, *f) + pops(f.args, (f.args-slot) as nat),
        decreases slot,
    ))]
    while slot > 0 {
        slot -= 1;
        append(rust, b"r[");
        write_decimal(rust, slot as u64);
        append(rust, b"]=h.take();\n");
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result.is_ok() ==> function(Output { rust: old(rust)@, nodes: old(nodes)@ },
        id, *f, bytes@, Output { rust: final(rust)@, nodes: final(nodes)@ }),
))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn render_function(rust: &mut Vec<u8>, nodes: &mut Vec<u8>, id: usize, f: &Function,
    bytes: &[u8], limit: usize) -> Result<(), RenderFault> {
    begin(rust, nodes, id, f);
    let mut blocks = Vec::<Reach>::new();
    let mut live = true;
    let mut pc = 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost start = open_function(Output { rust: old(rust)@, nodes: old(nodes)@ }, id, *f);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant pc <= f.code.len(),
            body(f.code@, bytes@, start, pc as nat, Cursor {
                out: Output { rust: rust@, nodes: nodes@ }, blocks: blocks@, live }),
        decreases f.code.len() - pc,
    ))]
    while pc < f.code.len() {
        let ins = f.code[pc];
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost prev = Cursor { out: Output { rust: rust@, nodes: nodes@ }, blocks: blocks@, live };
        }
        let Some((emit, next)) = flow::advance(&mut blocks, live, ins.kind) else {
            return Err(RenderFault::Frame(ins.pos, ins.kind));
        };
        if !statement::emit(rust, nodes, ins, bytes, emit) {
            return Err(RenderFault::Text(ins.pos));
        }
        if rust.len() > limit || nodes.len() > limit {
            return Err(RenderFault::ArtifactLimit);
        }
        live = next;
        #[cfg(verus_keep_ghost)]
        proof! {
            let after = Cursor { out: Output { rust: rust@, nodes: nodes@ }, blocks: blocks@, live };
            assert(line(prev, ins, bytes@, emit, after));
            assert(body(f.code@, bytes@, start, pc as nat, prev));
            assert(f.code@[(pc as int)] == ins);
            assert(body(f.code@, bytes@, start, pc as nat + 1, after)) by {
                reveal(body);
                assert((pc as nat + 1 - 1) as int == pc as int);
                assert(line(prev, f.code@[pc as int], bytes@, emit, after));
            }
        }
        pc += 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures match result {
        Ok((rust, nodes)) => encoded(program@, bytes@, rust@, nodes@)
            && rust@.len() <= limit && nodes@.len() <= limit,
        Err(_) => true,
    },
))]
pub fn render(program: &[Function], bytes: &[u8], limit: usize)
    -> Result<(Vec<u8>, Vec<u8>), RenderFault>
{
    if program.is_empty() { return Err(RenderFault::Empty); }
    let mut rust = Vec::new();
    append(&mut rust, USER_FUNCTIONS);
    let mut nodes = Vec::new();
    let mut id = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant id <= program.len(), program.len() > 0,
            functions(program@, bytes@, id as nat, Output { rust: rust@, nodes: nodes@ }),
            nodes@.len() <= limit,
        decreases program.len() - id,
    ))]
    while id < program.len() {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost prev = Output { rust: rust@, nodes: nodes@ }; }
        if let Err(e) = render_function(&mut rust, &mut nodes, id, &program[id], bytes, limit) {
            return Err(e);
        }
        if nodes.len() > limit { return Err(RenderFault::ArtifactLimit); }
        #[cfg(verus_keep_ghost)]
        proof! {
            let out = Output { rust: rust@, nodes: nodes@ };
            assert(function(prev, id, program@[id as int], bytes@, out));
            assert(functions(program@, bytes@, id as nat, prev));
            assert(functions(program@, bytes@, id as nat + 1, out)) by {
                reveal(functions);
                assert(id < program.len());
                assert(id as nat + 1 <= program@.len());
                assert(id as nat + 1 > 0);
                assert((id as nat + 1 - 1) as int == id as int);
                assert((id as nat + 1 - 1) as usize == id);
                assert(program@[(id as nat + 1 - 1) as int] == program@[id as int]);
                assert(function(prev, id, program@[id as int], bytes@, out));
                assert(functions(program@, bytes@, id as nat, prev));
            }
        }
        id += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost before = Output { rust: rust@, nodes: nodes@ }; }
    append(&mut rust, b"fn main(){run(f");
    write_decimal(&mut rust, (program.len()-1) as u64);
    append(&mut rust, b");}\n");
    if rust.len() > limit { return Err(RenderFault::RustLimit); }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(functions(program@, bytes@, program@.len(), before));
        assert(rust@ == before.rust + entry(program@.len()));
        assert(encoded(program@, bytes@, rust@, nodes@));
    }
    Ok((rust, nodes))
}

pub enum BindingFault {
    Render(RenderFault),
    Nodes(Vec<u8>),
    Rust(Vec<u8>),
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures match result {
        Ok(()) => encoded(program@, bytes@, rust@, nodes@) && rust.len() <= limit && nodes.len() <= limit,
        Err(BindingFault::Nodes(expected)) => expected@ != nodes@,
        Err(BindingFault::Rust(expected)) => expected@ != rust@ && encoded(program@, bytes@, expected@, nodes@),
        Err(BindingFault::Render(_)) => true,
    },
))]
pub fn check(program: &[Function], bytes: &[u8], limit: usize, rust: &[u8], nodes: &[u8])
    -> Result<(), BindingFault>
{
    use crate::audit_rules::first_difference;
    let (user, records) = match render(program, bytes, limit) {
        Ok(pair) => pair,
        Err(e) => return Err(BindingFault::Render(e)),
    };
    if first_difference(&records, nodes).is_some() {
        return Err(BindingFault::Nodes(records));
    }
    if first_difference(&user, rust).is_some() {
        return Err(BindingFault::Rust(user));
    }
    Ok(())
}
