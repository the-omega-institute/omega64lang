//! Canonical user functions and v2 node records consumed by the self audit.
//! Ghost prefixes retain the PC of an omitted statement as well as live lines.
use alloc::string::String;
use alloc::vec::Vec;
use crate::audit_rules::{RuntimeMark, scan_runtime_markers};
use crate::business_render::{append, write_decimal};
use crate::control::Reach;
use crate::procedure::{Function, Kind};
#[cfg(verus_keep_ghost)]
use crate::{business_render::decimal, procedure::Instruction};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::assert_seqs_equal;
#[cfg(verus_keep_ghost)]
use vstd::utf8::encode_utf8;

pub mod flow;
pub mod statement;
#[cfg(verus_keep_ghost)]
mod buffers;
#[cfg(verus_keep_ghost)]
pub use buffers::{HStateProjection, erased_step, erased_file_step, erased_prefix, erased_root, audited_erasure, saved_replay_erasure};
#[cfg(verus_keep_ghost)]
use buffers::{prove_audited_erasure, prove_saved_replay_erasure};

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
    else { pops(args, (n-1) as nat)
        + crate::control::local_statement(crate::control::Local::Set((args-n) as usize)) }
}

/// k counts the completed takes, in execution order. Decimal slot
/// numbers have variable width, so use the encoded prefix for the cut.
#[verifier::spinoff_prover]
proof fn take_span(args: usize, n: nat, k: nat)
    requires k < n <= args,
    ensures ({
        let lo = pops(args, k).len() as int;
        let hi = pops(args, k+1).len() as int;
        &&& lo < hi <= pops(args, n).len()
        &&& pops(args, n).subrange(lo, hi)
            == crate::control::local_statement(crate::control::Local::Set((args-1-k) as usize))
    }),
    decreases n,
{
    let lo = pops(args, k).len() as int;
    let hi = pops(args, k+1).len() as int;
    let old = pops(args, (n-1) as nat);
    let text = pops(args, n);
    reveal(pops);
    if n == k+1 {
        let slot = (args-1-k) as usize;
        let row = crate::control::local_statement(crate::control::Local::Set(slot));
        assert(text == old + row);
        assert_seqs_equal!(text.subrange(lo, hi), row);
    } else {
        take_span(args, (n-1) as nat, k);
        assert_seqs_equal!(text.subrange(lo, hi), old.subrange(lo, hi));
    }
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

/// These positions refer to the two byte slices compared by check.
/// Each PC owns a node interval, even when its Rust interval is empty.
pub struct Positions {
    pub before: Output,
    pub at: Seq<Cursor>,
    pub emit: Seq<bool>,
}

pub open spec fn prefix(part: Output, files: Output) -> bool {
    &&& part.rust.len() <= files.rust.len()
    &&& part.nodes.len() <= files.nodes.len()
    &&& files.rust.take(part.rust.len() as int) == part.rust
    &&& files.nodes.take(part.nodes.len() as int) == part.nodes
}

proof fn cut(a: Output, b: Output, files: Output, rs: Seq<u8>, ns: Seq<u8>)
    requires b.rust == a.rust + rs, b.nodes == a.nodes + ns, prefix(b, files),
    ensures prefix(a, files),
        files.rust.subrange(a.rust.len() as int, b.rust.len() as int) == rs,
        files.nodes.subrange(a.nodes.len() as int, b.nodes.len() as int) == ns,
{
    assert_seqs_equal!(files.rust.take(a.rust.len() as int), a.rust);
    assert_seqs_equal!(files.nodes.take(a.nodes.len() as int), a.nodes);
    assert_seqs_equal!(files.rust.subrange(a.rust.len() as int, b.rust.len() as int), rs, i => {
        assert(b.rust[a.rust.len()+i] == rs[i]);
        assert(files.rust.take(b.rust.len() as int)[a.rust.len()+i] == rs[i]);
    });
    assert_seqs_equal!(files.nodes.subrange(a.nodes.len() as int, b.nodes.len() as int), ns, i => {
        assert(b.nodes[a.nodes.len()+i] == ns[i]);
        assert(files.nodes.take(b.nodes.len() as int)[a.nodes.len()+i] == ns[i]);
    });
}

pub open spec fn interval(a: Cursor, ins: Instruction, bytes: Seq<u8>, emit: bool,
    b: Cursor, files: Output) -> bool {
    &&& line(a, ins, bytes, emit, b)
    &&& prefix(a.out, files) && prefix(b.out, files)
    &&& a.out.nodes.len() < b.out.nodes.len()
    &&& a.out.rust.len() <= b.out.rust.len()
    &&& !emit ==> a.out.rust.len() == b.out.rust.len()
    &&& files.rust.subrange(a.out.rust.len() as int, b.out.rust.len() as int)
        == statement::rust_line(ins, bytes, emit)
    &&& files.nodes.subrange(a.out.nodes.len() as int, b.out.nodes.len() as int)
        == statement::node_line(ins)
}

impl Positions {
    pub open spec fn lines(self, code: Seq<Instruction>, bytes: Seq<u8>, n: nat, files: Output) -> bool {
        &&& self.at.len() == n+1 && self.emit.len() == n
        &&& forall |i: int| 0 <= i < n ==> #[trigger] interval(
            self.at[i], code[i], bytes, self.emit[i], self.at[i+1], files)
    }

    pub open spec fn located(self, fs: Seq<Function>, bytes: Seq<u8>, id: usize, files: Output) -> bool {
        let f = fs[id as int];
        let opened = open_function(self.before, id, f);
        &&& functions(fs, bytes, id as nat, self.before)
        &&& self.lines(f.code@, bytes, f.code@.len(), files)
        &&& self.at[0] == opened
        &&& prefix(self.before, files)
        &&& prefix(opened.out, files)
        &&& files.rust.subrange(self.before.rust.len() as int, opened.out.rust.len() as int)
            == header(id, f) + pops(f.args, f.args as nat)
    }
}

/// Reconstruct consecutive boundaries from one encoding derivation, walking
/// backwards so every prefix is known to be part of the accepted files.
#[verifier::spinoff_prover]
proof fn rows(before: Output, code: Seq<Instruction>, bytes: Seq<u8>, start: Cursor, n: nat,
    end: Cursor, files: Output) -> (p: Positions)
    requires n <= code.len(), body(code, bytes, start, n, end), prefix(end.out, files),
    ensures p.before == before, p.lines(code, bytes, n, files),
        p.at[0] == start, p.at[n as int] == end, prefix(start.out, files),
    decreases n,
{
    if n == 0 {
        Positions { before, at: seq![start], emit: Seq::empty() }
    } else {
        let ins = code[n-1];
        let (prev, emit) = choose |prev: Cursor, emit: bool|
            #[trigger] line(prev, ins, bytes, emit, end) && body(code, bytes, start, (n-1) as nat, prev);
        cut(prev.out, end.out, files, statement::rust_line(ins, bytes, emit), statement::node_line(ins));
        assert(statement::node_line(ins).len() > 0);
        assert(interval(prev, ins, bytes, emit, end, files));
        let q = rows(before, code, bytes, start, (n-1) as nat, prev, files);
        let p = Positions { before, at: q.at.push(end), emit: q.emit.push(emit) };
        assert forall |i: int| 0 <= i < n implies #[trigger] interval(
            p.at[i], code[i], bytes, p.emit[i], p.at[i+1], files) by {
            if i < n-1 {
                assert(interval(q.at[i], code[i], bytes, q.emit[i], q.at[i+1], files));
            }
        }
        p
    }
}

#[verifier::spinoff_prover]
proof fn locate(fs: Seq<Function>, bytes: Seq<u8>, n: nat, part: Output, files: Output, id: usize)
    -> (p: Positions)
    requires id < n <= fs.len(), fs.len() <= usize::MAX, functions(fs, bytes, n, part), prefix(part, files),
    ensures p.located(fs, bytes, id, files),
    decreases n,
{
    let k = (n-1) as usize;
    let f = fs[n-1];
    let before = choose |a: Output| #[trigger] function(a, k, f, bytes, part)
        && functions(fs, bytes, (n-1) as nat, a);
    let start = open_function(before, k, f);
    let last = choose |c: Cursor| #[trigger] body(f.code@, bytes, start, f.code@.len(), c)
        && c.out == part;
    let p = rows(before, f.code@, bytes, start, f.code@.len(), last, files);
    let fields = decimal(f.pos as u64) + b" fn "@ + decimal(k as u64)
        + b" "@ + decimal(f.args as u64) + b" "@ + decimal(f.slots as u64) + b"\n"@;
    assert_seqs_equal!(start.out.rust, before.rust + (header(k, f) + pops(f.args, f.args as nat)));
    assert_seqs_equal!(start.out.nodes, before.nodes + fields);
    cut(before, start.out, files, header(k, f) + pops(f.args, f.args as nat), fields);
    if id == k { p } else { locate(fs, bytes, (n-1) as nat, before, files, id) }
}

pub open spec fn has_positions(fs: Seq<Function>, bytes: Seq<u8>, files: Output, id: usize) -> bool {
    exists |p: Positions| #[trigger] p.located(fs, bytes, id, files)
}

pub open spec fn indexed(fs: Seq<Function>, bytes: Seq<u8>, files: Output) -> bool {
    forall |id: usize| id < fs.len() ==> #[trigger] has_positions(fs, bytes, files, id)
}

// Index the function named by the actual generated main on the same split
// accepted by the runtime checker.
#[verifier::spinoff_prover]
proof fn indexed_root(fs: Seq<Function>, bytes: Seq<u8>, files: Output, id: usize)
    requires id + 1 == fs.len() <= usize::MAX, indexed(fs, bytes, files),
        encoded(fs, bytes, files.rust, files.nodes),
    ensures has_positions(fs, bytes, files, id),
        files.rust.skip(files.rust.len() - entry(fs.len()).len())
            == b"fn main(){run(f"@ + decimal(id as u64) + b");}\n"@,
{
    assert(has_positions(fs, bytes, files, id));
    let part = choose |out: Output| #[trigger] functions(fs, bytes, fs.len(), out)
        && files.rust == out.rust + entry(fs.len()) && files.nodes == out.nodes;
    assert(files.rust.len() - entry(fs.len()).len() == part.rust.len());
    assert_seqs_equal!(files.rust.skip(part.rust.len() as int), entry(fs.len()));
}

proof fn index_files(fs: Seq<Function>, bytes: Seq<u8>, files: Output)
    requires encoded(fs, bytes, files.rust, files.nodes), fs.len() <= usize::MAX,
    ensures indexed(fs, bytes, files),
{
    let part = choose |out: Output| #[trigger] functions(fs, bytes, fs.len(), out)
        && files.rust == out.rust + entry(fs.len()) && files.nodes == out.nodes;
    assert_seqs_equal!(files.rust.take(files.rust.len() as int), files.rust);
    assert_seqs_equal!(files.nodes.take(files.nodes.len() as int), files.nodes);
    cut(part, files, files, entry(fs.len()), Seq::empty());
    assert forall |id: usize| id < fs.len() implies
        #[trigger] has_positions(fs, bytes, files, id) by {
        let p = locate(fs, bytes, fs.len(), part, files, id);
        assert(p.located(fs, bytes, id, files));
    }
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
        append(rust, crate::control::LOCAL_SET);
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
        Ok(()) => encoded(program@, bytes@, rust@, nodes@) && rust.len() <= limit && nodes.len() <= limit
            && indexed(program@, bytes@, Output { rust: rust@, nodes: nodes@ }),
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
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(program.len() <= usize::MAX);
        index_files(program@, bytes@, Output { rust: rust@, nodes: nodes@ });
    }
    Ok(())
}
#[cfg(verus_keep_ghost)]
use crate::front_guard::{DrivePath, RowFrame, RowPoint, Stopped, drive_delivered, record_prefix, record_run, vm_trace};
#[cfg(verus_keep_ghost)]
use crate::control::{LocalFault, local_slot_ok, physical_local, values};
#[cfg(verus_keep_ghost)]
use crate::procedure::{self, DataFault, Operation, PRIMITIVES, ReplayState};
#[cfg(verus_keep_ghost)]
use crate::scalar_closure::ReplaySegment;
use crate::procedure::{ReplayStart, StartFault};
use crate::front_guard::{DriveFault, ReplayObserver};
use crate::scalar_closure::Seal;

#[cfg(verus_keep_ghost)]
verus! {
/// A suspended PC denotes the call itself, not its successor. Its
/// visibility must survive each intervening step in the child.
spec fn visible(fs: Seq<Function>, bytes: Seq<u8>, files: Output, a: RowFrame) -> bool {
    let pc = a.vm.frame.pc as int;
    &&& a.id < fs.len() && pc < fs[a.id as int].code@.len()
    &&& exists |p: Positions| #[trigger] p.located(fs, bytes, a.id, files) && p.at[pc].live
}

spec fn suspended(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    frames: Seq<RowFrame>, callee: usize) -> bool
    decreases frames.len(),
{
    frames.len() == 0 || (visible(fs, bytes, files, frames.last())
        && frames.last().kind(fs) == Kind::Call(callee)
        && suspended(fs, bytes, files, frames.drop_last(), frames.last().id))
}

proof fn entry_visible(fs: Seq<Function>, bytes: Seq<u8>, files: Output, a: RowFrame)
    requires indexed(fs, bytes, files), a.id < fs.len(), a.vm.frame.pc == 0,
        fs[a.id as int].code@.len() > 0,
    ensures visible(fs, bytes, files, a),
{
    assert(has_positions(fs, bytes, files, a.id));
    let p = choose |p: Positions| #[trigger] p.located(fs, bytes, a.id, files);
    assert(p.at[0].live);
}

#[verifier::spinoff_prover]
proof fn advance_visible(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    a: RowFrame, ready: crate::procedure::ReplayState, b: RowFrame)
    requires crate::procedure::valid_program(fs, crate::procedure::PRIMITIVES@),
        visible(fs, bytes, files, a), a.id == b.id,
        b.vm.frame.pc < fs[b.id as int].code@.len(),
        ready.frame == a.vm.frame,
        !matches!(a.kind(fs), Kind::Return | Kind::Finish),
        crate::procedure::step_result::<()>(fs, a.id as int, ready, b.vm,
            Ok(crate::control::ReplayProgress::Moved)),
    ensures visible(fs, bytes, files, b),
{
    let id = a.id;
    let pc = a.vm.frame.pc as int;
    let dst = b.vm.frame.pc as int;
    let p = choose |p: Positions| #[trigger] p.located(fs, bytes, id, files) && p.at[pc].live;
    assert(crate::procedure::valid_function(fs, crate::procedure::PRIMITIVES@, id as int));
    assert(flow::edge(a.kind(fs), pc, dst)) by {
        match a.kind(fs) {
            Kind::If(_) | Kind::Else(_) | Kind::Break(_) | Kind::End(Some(_)) => {},
            _ => {},
        }
    }
    flow::follow(p, fs, bytes, files, id, pc, dst);
}

#[verifier::spinoff_prover]
proof fn stack_visible(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    v: Seq<RowPoint>, i: nat)
    requires indexed(fs, bytes, files), crate::front_guard::vm_prefix(fs, bytes, v),
        i < v.len(), vm_trace(fs, v, (v.len()-1) as nat).from_entry(fs, bytes),
    ensures visible(fs, bytes, files, v[i as int].active),
        suspended(fs, bytes, files, v[i as int].callers, v[i as int].active.id),
        v[0].heaps.len() <= v[i as int].heaps.len(),
    decreases i,
{
    let r = vm_trace(fs, v, (v.len()-1) as nat);
    let z = v[i as int];
    let b = z.active;
    assert(i < r.points.len());
    r.bounded_execution(fs, bytes, i);
    assert(r.points[i as int] == z);
    assert(b.id < fs.len() && b.vm.frame.pc < fs[b.id as int].code@.len());
    if i == 0 {
        entry_visible(fs, bytes, files, b);
        return;
    }
    stack_visible(fs, bytes, files, v, (i-1) as nat);
    let j = i-1;
    let q = v[j];
    let a = q.active;
    assert(v[j].vm_step(fs, bytes, v[j+1]));
    assert(q.vm_step(fs, bytes, z));
    match a.kind(fs) {
        Kind::Call(_) => {
            entry_visible(fs, bytes, files, b);
            assert(ext_equal(z.callers.drop_last(), q.callers));
            assert(z.callers.last() == a);
        },
        Kind::Return | Kind::Finish => {
            let p = q.callers.last();
            assert(visible(fs, bytes, files, p));
            let ready = crate::procedure::ReplayState { frame: p.vm.frame, ..a.vm };
            advance_visible(fs, bytes, files, p, ready, b);
        },
        Kind::Local(_) | Kind::Text { .. } | Kind::Op(_) => {
            let ready = choose |s: crate::procedure::ReplayState| #[trigger] q.data_done(fs, bytes, z, s)
                && crate::procedure::step_result::<()>(fs, a.id as int, s, b.vm,
                    Ok(crate::control::ReplayProgress::Moved));
            advance_visible(fs, bytes, files, a, ready, b);
        },
        _ => advance_visible(fs, bytes, files, a, a.vm, b),
    }
}

proof fn nonempty_statement(ins: Instruction, bytes: Seq<u8>)
    ensures statement::rust_line(ins, bytes, true).len() > 0,
{
    match ins.kind {
        Kind::Local(op) => { match op {
            crate::control::Local::Get(_) => {},
            crate::control::Local::Set(_) => {},
            crate::control::Local::Push(_) => {},
        } },
        _ => {},
    }
}

/// The user statements act on one physical stack. The source frame base
/// is used only to prove that take never removes a caller's word.
pub open spec fn local_effect(fs: Seq<Function>, q: RowPoint, r: RowPoint) -> bool {
    let a = q.active;
    let b = r.active;
    let x = a.vm;
    if let Kind::Local(op) = a.kind(fs) {
        &&& local_slot_ok(op, a.slots.len())
        &&& op is Set ==> x.frame.base < x.stack.len()
        &&& b.vm.frame.pc == x.frame.pc + 1 && b.vm.fuel + 1 == x.fuel
        &&& physical_local(op, values(x.stack), values(a.slots), x.fuel)
            == (values(b.vm.stack), values(b.slots), Ok(()))
        &&& r.heaps == q.heaps && r.files == q.files && r.callers == q.callers
    } else { true }
}

#[verifier::spinoff_prover]
proof fn prove_local(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath, i: int)
    requires 0 <= i < path.v.len()-1, path.seg.len() == path.v.len(),
        path.v[i].active.id < fs.len(),
        path.v[i].active.vm.frame.pc < fs[path.v[i].active.id as int].code@.len(),
        path.v[i].record_step(fs, bytes, path.v[i+1], &path.seg[i], &path.seg[i+1]),
    ensures local_effect(fs, path.v[i], path.v[i+1]),
{
    let q = path.v[i];
    let r = path.v[i+1];
    let a = q.active;
    let b = r.active;
    let x = a.vm;
    if let Kind::Local(op) = a.kind(fs) {
        let ready = q.dispatch_input(fs, r);
        assert(crate::procedure::intrinsic_result(Kind::Local(op), crate::procedure::REPLAY_MODE,
            x.frame.base, x.stack, a.slots, x.fuel, ready.stack, b.slots, ready.fuel, Ok(())));
        assert(crate::control::local_status(op, a.slots.len(), x.frame.base,
            x.stack.len(), x.fuel) == Ok(()));
        crate::control::local_correspondence(op, op, x.stack, a.slots, x.frame.base, x.fuel);
    }
}

/// A rejected local attempt in an actual frame stops at tick, before any
/// mutation. There is no committed edge from that PC.
pub open spec fn local_stop(fs: Seq<Function>, path: DrivePath, end: Stopped, fault: DriveFault) -> bool {
    let q = path.v.last();
    let a = q.active;
    let x = a.vm;
    if let Kind::Local(op) = a.kind(fs) {
        &&& local_slot_ok(op, a.slots.len())
        &&& x.fuel == 0 && end.fuel == 0
        &&& end.stack == x.stack && end.heap == q.heaps.last()
        &&& end.files == q.files && end.segment == path.seg.last()
        &&& physical_local(op, values(x.stack), values(a.slots), x.fuel)
            == (values(end.stack), values(a.slots), Err(LocalFault::Fuel))
        &&& fault == DriveFault::Data(a.id, fs[a.id as int].code@[x.frame.pc as int].pos,
            Operation::Intrinsic(Err(DataFault::Local(LocalFault::Fuel))))
    } else { true }
}

#[verifier::spinoff_prover]
proof fn prove_local_stop(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    end: Stopped, fault: DriveFault)
    requires path.failed(fs, bytes, end, fault),
    ensures local_stop(fs, path, end, fault),
{
    let q = path.v.last();
    let a = q.active;
    let x = a.vm;
    let code = fs[a.id as int].code@;
    let ins = code[x.frame.pc as int];
    if let Kind::Local(op) = ins.kind {
        assert(crate::procedure::fetched(code, x.frame, x.stack.len() as int, Ok((ins, ins.depth))));
        path.start.active_fetch(fs, bytes, path.budget, path.v, path.seg, Ok((ins, ins.depth)));
        assert(local_slot_ok(op, a.slots.len()));
        match fault {
            DriveFault::Data(_, _, Operation::Intrinsic(out)) => {
                assert(out.is_err());
                path.start.local_fetch(fs, bytes, path.budget, path.v, path.seg, ins,
                    ins.depth, op, end.stack, a.slots, end.fuel, out);
                assert(x.fuel == 0);
            },
            _ => { assert(false); },
        }
    }
}

/// At entry the local array is zeroed. After k successful takes only
/// the last k argument slots have been written, from right to left.
pub open spec fn entry_slots(f: Function, stack: Seq<u64>, k: nat) -> Seq<u64> {
    Seq::new(f.slots as nat, |j: int|
        if f.args-k <= j < f.args { stack[stack.len()-f.args+j] } else { 0u64 })
}

pub open spec fn entry_take(f: Function, stack: Seq<u64>, fuel: usize, k: nat,
    rust: Seq<u8>, start: int) -> bool {
    let slot = (f.args-1-k) as usize;
    let op = crate::control::Local::Set(slot);
    let lo = start + pops(f.args, k).len();
    let hi = start + pops(f.args, k+1).len();
    let s = stack.take(stack.len()-k);
    let v = entry_slots(f, stack, k);
    let left = (fuel-k) as usize;
    &&& k < f.args && k <= fuel && k < stack.len()
    &&& left+k == fuel && slot < f.slots
    &&& 0 <= lo < hi <= rust.len()
    &&& rust.subrange(lo, hi) == crate::control::local_statement(op)
    &&& if k < fuel {
        &&& entry_slots(f, stack, k+1)[slot as int] == stack[stack.len()-1-k]
        &&& physical_local(op, s, v, left)
            == (stack.take(stack.len()-1-k), entry_slots(f, stack, k+1), Ok(()))
    } else {
        physical_local(op, s, v, left) == (s, v, Err(LocalFault::Fuel))
    }
}

#[verifier::spinoff_prover]
proof fn entry_step(p: Positions, fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    id: usize, stack: Seq<u64>, fuel: usize, k: nat)
    requires id < fs.len(), p.located(fs, bytes, id, files),
        fs[id as int].args <= fs[id as int].slots, fs[id as int].args <= stack.len(),
        k < fs[id as int].args, k <= fuel,
    ensures entry_take(fs[id as int], stack, fuel, k, files.rust,
        p.before.rust.len() + header(id, fs[id as int]).len() as int),
{
    let f = fs[id as int];
    let all = pops(f.args, f.args as nat);
    let before = p.before.rust;
    let head = header(id, f);
    let start = before.len() + head.len() as int;
    let full = open_function(p.before, id, f).out.rust;
    take_span(f.args, f.args as nat, k);
    let lo = pops(f.args, k).len() as int;
    let hi = pops(f.args, k+1).len() as int;
    assert_seqs_equal!(files.rust.subrange(start+lo, start+hi), all.subrange(lo, hi), j => {
        assert(files.rust.take(full.len() as int)[start+lo+j] == full[start+lo+j]);
        assert(full[start+lo+j] == all[lo+j]);
    });
    let s = stack.take(stack.len()-k);
    let slot = f.args-1-k;
    if k < fuel {
        assert(s.last() == stack[stack.len()-1-k]);
        assert_seqs_equal!(s.drop_last(), stack.take(stack.len()-1-k));
        assert_seqs_equal!(entry_slots(f, stack, k).update(slot, s.last()),
            entry_slots(f, stack, k+1), j => {
                if j == slot { assert(stack.len()-f.args+j == stack.len()-1-k); }
            });
    }
}

pub open spec fn entry_prefix(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    id: usize, a: crate::procedure::ReplayState) -> bool {
    let f = fs[id as int];
    let s = values(a.stack);
    &&& a.frame.base + f.args <= s.len()
    &&& entry_slots(f, s, 0) == Seq::new(f.slots as nat, |_: int| 0u64)
    &&& exists |p: Positions| #[trigger] p.located(fs, bytes, id, files)
        && forall |k:nat| k < f.args && k <= a.fuel ==>
            #[trigger] entry_take(f, s, a.fuel, k, files.rust,
                p.before.rust.len() + header(id, f).len() as int)
}

#[verifier::spinoff_prover]
proof fn entry_prefix_proof(fs: Seq<Function>, bytes: Seq<u8>, files: Output, id: usize,
    a: crate::procedure::ReplayState)
    requires indexed(fs, bytes, files), id < fs.len(), fs[id as int].args <= fs[id as int].slots,
        a.frame.base + fs[id as int].args <= a.stack.len(),
    ensures entry_prefix(fs, bytes, files, id, a),
{
    let f = fs[id as int];
    let s = values(a.stack);
    assert(has_positions(fs, bytes, files, id));
    let p = choose |p: Positions| #[trigger] p.located(fs, bytes, id, files);
    assert_seqs_equal!(entry_slots(f, s, 0), Seq::new(f.slots as nat, |_: int| 0u64));
    assert forall |k:nat| k < f.args && k <= a.fuel implies
        #[trigger] entry_take(f, s, a.fuel, k, files.rust,
            p.before.rust.len() + header(id, f).len() as int) by {
        entry_step(p, fs, bytes, files, id, s, a.fuel, k);
    }
}


/// The successful call edge consumes exactly the paid prefix and initializes
/// the callee slots from the caller stack.
pub open spec fn entry_done(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    q: RowPoint, r: RowPoint) -> bool {
    let a = q.active;
    if let Kind::Call(id) = a.kind(fs) {
        let f = fs[id as int];
        let s = values(a.vm.stack);
        &&& entry_prefix(fs, bytes, files, id, a.vm)
        &&& r.active.id == id && r.active.vm.frame.pc == 0
        &&& r.active.vm.fuel + f.args == a.vm.fuel
        &&& values(r.active.vm.stack) == s.take(s.len()-f.args)
        &&& values(r.active.slots) == entry_slots(f, s, f.args as nat)
    } else { true }
}

#[verifier::spinoff_prover]
proof fn entry_done_proof(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    q: RowPoint, r: RowPoint)
    requires indexed(fs, bytes, files),
        crate::procedure::valid_program(fs, crate::procedure::PRIMITIVES@),
        flow::action(fs, q, r),
    ensures entry_done(fs, bytes, files, q, r),
{
    let a = q.active;
    if let Kind::Call(id) = a.kind(fs) {
        let f = fs[id as int];
        let s = values(a.vm.stack);
        assert(id < fs.len());
        assert(crate::procedure::valid_function(fs, crate::procedure::PRIMITIVES@, id as int));
        assert(f.args <= f.slots);
        assert(a.vm.frame.base + f.args <= a.vm.stack.len());
        entry_prefix_proof(fs, bytes, files, id, a.vm);
        let base = r.active.vm.frame.base as int;
        assert(base + f.args == s.len());
        let args = s.skip(base);
        let zeros = Seq::new((f.slots-f.args) as nat, |_: int| 0u64);
        assert(values(r.active.slots) == args + zeros);
        assert_seqs_equal!(values(r.active.slots), entry_slots(f, s, f.args as nat), j => {
            if j < f.args { assert((args+zeros)[j] == s[base+j]); }
            else { assert((args+zeros)[j] == 0u64); }
        });
    }
}

// The ordinary main-to-render call uses the indexed callee's four takes.
#[verifier::spinoff_prover]
pub(crate) proof fn indexed_ordinary_main_call(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    v: Seq<RowPoint>, main: usize, render: usize)
    requires indexed(fs, bytes, files), crate::front_guard::vm_prefix(fs, bytes, v),
        116 < v.len(), v[0].active.id == main, v[115].active.id == main,
        main < fs.len(), 22 < fs[main as int].code@.len(),
        v[115].active.vm.frame.pc == 22 && v[115].active.kind(fs) == Kind::Call(render),
        render < fs.len(), fs[render as int].args == 4,
        values(v[115].active.vm.stack) == seq![1u64, 6u64, 7u64, 41u64],
    ensures entry_done(fs, bytes, files, v[115], v[116]),
        values(v[116].active.slots).take(4) == seq![1u64, 6u64, 7u64, 41u64],
        v[116].callers == v[115].callers.push(v[115].active),
{
    let q = v[115];
    let r = v[116];
    crate::front_guard::RowTrace::launch_vm_step(fs, bytes, v, 115);
    flow::prove_action(fs, bytes, q, r);
    entry_done_proof(fs, bytes, files, q, r);
    let slots = values(r.active.slots);
    let args = values(q.active.vm.stack);
    assert_seqs_equal!(slots.take(4), args, i => {
        assert(slots[i] == entry_slots(fs[render as int], args, 4)[i]);
        assert(slots[i] == args[i]);
    });
}

/// Frame rejection precedes every take. Exhaustion stops exactly at k=fuel
/// in the located prefix, before writing that slot or touching the caller.
pub open spec fn entry_stop(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    path: DrivePath, end: Stopped, fault: DriveFault) -> bool {
    let q = path.v.last();
    let a = q.active.vm;
    let s = values(a.stack);
    if let Kind::Call(id) = q.active.kind(fs) {
        let f = fs[id as int];
        let pos = fs[q.active.id as int].code@[a.frame.pc as int].pos;
        &&& end.heap == q.heaps.last() && end.files == q.files && end.segment == path.seg.last()
        &&& if crate::control::shared_call_allowed(q.active.id, id, f.args,
            a.frame.depth, a.frame.base, a.stack.len()) {
            &&& fault == DriveFault::Enter(q.active.id, pos, Some(crate::control::Fault::Fuel))
            &&& a.fuel < f.args && end.fuel == 0 && a.frame.base < end.stack.len()
            &&& values(end.stack) == s.take(s.len()-a.fuel)
            &&& entry_prefix(fs, bytes, files, id, a)
        } else {
            &&& fault == DriveFault::Enter(q.active.id, pos, Some(crate::control::Fault::Stack))
            &&& end.stack == a.stack && end.fuel == a.fuel
        }
    } else { true }
}

#[verifier::spinoff_prover]
proof fn entry_stop_proof(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    path: DrivePath, end: Stopped, fault: DriveFault)
    requires indexed(fs, bytes, files), path.failed(fs, bytes, end, fault),
    ensures entry_stop(fs, bytes, files, path, end, fault),
{
    let q = path.v.last();
    let a = q.active.vm;
    if let Kind::Call(id) = q.active.kind(fs) {
        let f = fs[id as int];
        match fault {
            DriveFault::Enter(_, _, Some(crate::control::Fault::Fuel)) => {
                assert(id < fs.len());
                assert(crate::procedure::valid_function(fs, crate::procedure::PRIMITIVES@, id as int));
                entry_prefix_proof(fs, bytes, files, id, a);
                let s = values(a.stack);
                assert_seqs_equal!(values(end.stack), s.take(s.len()-a.fuel));
            },
            DriveFault::Enter(_, _, Some(crate::control::Fault::Stack)) => {
                assert_seqs_equal!(end.stack, a.stack);
            },
            _ => { assert(false); },
        }
    }
}

/// A failed output push can spend a tick without publishing a word.
/// A fuel refusal, unlike a full stack, does not pay for the push.
pub open spec fn output_charged(op: Operation) -> bool {
    match op {
        Operation::Buffer(r) => r == Err(DataFault::Output(crate::control::Fault::Stack)),
        Operation::Numeric(r) => r.0 == Err(DataFault::Output(crate::control::Fault::Stack)),
        Operation::Raw(r) => r.0 == Err(DataFault::Output(crate::control::Fault::Stack)),
        Operation::Intrinsic(r) => r == Err(DataFault::Output(crate::control::Fault::Stack)),
        _ => false,
    }
}

pub open spec fn paid_suffix(a: crate::procedure::ReplayState, end: Stopped,
    dispatch: bool, output: bool) -> bool {
    let removed = a.stack.len() - end.stack.len();
    &&& a.frame.base <= end.stack.len() <= a.stack.len()
    &&& end.stack == a.stack.take(end.stack.len() as int)
    &&& end.fuel + removed + (if dispatch && a.fuel > 0 { 1int } else { 0int })
        + (if output { 1int } else { 0int }) == a.fuel
}

/// A guarded right operand may reject before the left pop. Use the
/// interpreter's actual status instead of assuming that every pop ran.
#[verifier::spinoff_prover]
proof fn stopped_args<E>(a: crate::procedure::ReplayState, end: Stopped,
    i: usize, take: usize, buffers: usize, result: Result<(), DataFault<E>>)
    requires
        take <= 4, matches!(i, 17 | 20 | 24) ==> take == 2,
        a.frame.base + take <= a.stack.len(),
        ({
            let status = crate::procedure::argument_status::<E>(i, take, buffers,
                a.frame.base, a.stack, a.fuel);
            &&& status.0.is_err() ==> result == status.0
            &&& end.stack == a.stack.take(a.stack.len() - status.1)
            &&& end.fuel + status.2 == a.fuel
        }),
    ensures paid_suffix(a, end, true, false),
        crate::procedure::argument_status::<E>(i, take, buffers, a.frame.base,
            a.stack, a.fuel).0.is_err() ==> result != Err(DataFault::Output(crate::control::Fault::Stack)),
{
    let status = crate::procedure::argument_status::<E>(i, take, buffers,
        a.frame.base, a.stack, a.fuel);
    assert(status.1 <= take);
    assert(end.stack.len() + status.1 == a.stack.len());
}

#[verifier::spinoff_prover]
proof fn stopped_before_host<E>(a: crate::procedure::ReplayState, end: Stopped,
    i: usize, buffers: usize, result: Result<(), DataFault<E>>)
    requires i < crate::procedure::PRIMITIVES@.len(),
        crate::procedure::PRIMITIVES@[i as int].1 <= 4,
        matches!(i, 17 | 20 | 24) ==> crate::procedure::PRIMITIVES@[i as int].1 == 2,
        a.frame.base + crate::procedure::PRIMITIVES@[i as int].1 <= a.stack.len(),
        crate::procedure::rejected(Kind::Op(i), crate::procedure::PRIMITIVES@,
            buffers, a.frame.base, a.stack, a.fuel, result, end.stack, end.fuel),
    ensures paid_suffix(a, end, true, false),
        result != Err(DataFault::Output(crate::control::Fault::Stack)),
{
    stopped_args(a, end, i, crate::procedure::PRIMITIVES@[i as int].1, buffers, result);
}

/// For operations that produce a row, an output refusal is strictly
/// later than argument collection and the production of its receipt.
pub open spec fn event_stop<E, R>(fuel: usize, charge: int, end: Stopped,
    seg: &ReplaySegment, result: Result<(), DataFault<E>>, receipt: Option<R>) -> bool {
    &&& fuel < charge ==> end.segment == *seg && receipt.is_none()
        && result == Err(DataFault::Take(crate::control::Fault::Fuel))
    &&& result == Err(DataFault::Output(crate::control::Fault::Fuel)) ==>
        fuel == charge && end.fuel == 0 && receipt.is_some()
    &&& result == Err(DataFault::Output(crate::control::Fault::Stack)) ==>
        fuel > charge && receipt.is_some()
}

#[verifier::spinoff_prover]
proof fn stopped_numeric(a: ReplayState, end: Stopped, seg: &ReplaySegment,
    i: usize, r: procedure::NumericStatus)
    requires i <= 11, a.frame.base + 2 <= a.stack.len(), r.0.is_err(),
        procedure::numeric_instruction(i, seg, &end.segment, a.frame.base, a.stack, end.stack,
            a.fuel, end.fuel, r),
    ensures paid_suffix(a, end, true, output_charged(Operation::Numeric(r))),
        event_stop(a.fuel, 3, end, seg, r.0, r.1),
{
    crate::audit_rules::numeric_row(i);
    if procedure::can_invoke(Kind::Op(i), PRIMITIVES@, 0, a.frame.base, a.stack, a.fuel) {
        let receipt = choose |x: crate::scalar_closure::expansion::Receipt|
            #[trigger] procedure::numeric_completion(i, seg, &end.segment, a.stack,
                end.stack, a.fuel, end.fuel, x, r);
        assert(end.stack == a.stack.take(a.stack.len()-2));
    } else {
        stopped_before_host(a, end, i, 0, r.0);
    }
}

#[verifier::spinoff_prover]
proof fn stopped_raw(a: ReplayState, end: Stopped, seg: &ReplaySegment,
    i: usize, r: procedure::RawStatus)
    requires matches!(i, 25 | 26), a.frame.base + 4 <= a.stack.len(), r.0.is_err(),
        procedure::raw_instruction(Kind::Op(i), seg, &end.segment, a.frame.base,
            a.stack, end.stack, a.fuel, end.fuel, r),
    ensures paid_suffix(a, end, true, output_charged(Operation::Raw(r))),
        event_stop(a.fuel, 5, end, seg, r.0, r.1),
{
    crate::audit_rules::raw_rows();
    let kind = Kind::Op(i);
    if procedure::can_invoke(kind, PRIMITIVES@, 0, a.frame.base, a.stack, a.fuel) {
        let receipt = choose |x| #[trigger] procedure::raw_completion(kind, seg, &end.segment,
            a.stack, end.stack, a.fuel, end.fuel, x, r);
        assert(end.stack == a.stack.take(a.stack.len()-4));
    } else {
        stopped_before_host(a, end, i, 0, r.0);
    }
}

#[verifier::spinoff_prover]
proof fn stopped_buffer(a: ReplayState, end: Stopped, kind: Kind, bytes: Seq<u8>,
    h: &crate::buffer_rules::ReplayHeap, r: Result<(), DataFault<procedure::BufferFault>>)
    requires procedure::buffer_kind(kind), r.is_err(),
        a.frame.base + procedure::data_cost(kind, PRIMITIVES@).unwrap().0 <= a.stack.len(),
        procedure::buffer_transition(kind, bytes, h, &end.heap, a.frame.base, a.stack, end.stack,
            a.fuel, end.fuel, r),
    ensures paid_suffix(a, end, kind is Op, output_charged(Operation::Buffer(r))),
        !procedure::can_invoke(kind, PRIMITIVES@, h.words().len() as usize,
            a.frame.base, a.stack, a.fuel) ==> end.heap == *h,
{
    procedure::buffer_arity(kind);
    let count = h.words().len() as usize;
    let cost = procedure::data_cost(kind, PRIMITIVES@).unwrap();
    if procedure::can_invoke(kind, PRIMITIVES@, count, a.frame.base, a.stack, a.fuel) {
        let result = choose |x: procedure::BufferResult| #[trigger]
            procedure::buffer_completion(kind, bytes, h, &end.heap, a.stack, end.stack,
                a.fuel, end.fuel, x, r);
        assert(end.stack == a.stack.take(a.stack.len()-cost.0));
        assert(cost.2 - cost.1 == cost.0 + (if kind is Op { 1int } else { 0int }));
    } else if let Kind::Op(i) = kind {
        crate::audit_rules::buffer_rows();
        stopped_before_host(a, end, i, count, r);
    }
}

/// No rejected primitive publishes a result or a file. A heap allocation
/// or a recorded event may already exist when the output tick is refused.
pub open spec fn primitive_stop(k: Kind, q: RowPoint, seg: &ReplaySegment,
    end: Stopped, op: Operation) -> bool {
    let a = q.active.vm;
    let h = q.heaps.last();
    &&& !op.completed()
    &&& end.files == q.files
    &&& paid_suffix(a, end, k is Op, output_charged(op))
    &&& (!procedure::buffer_kind(k) || !procedure::can_invoke(k, PRIMITIVES@,
        h.words().len() as usize, a.frame.base, a.stack, a.fuel)) ==> end.heap == h
    &&& match op {
        Operation::Numeric(r) => event_stop(a.fuel, 3, end, seg, r.0, r.1),
        Operation::Raw(r) => event_stop(a.fuel, 5, end, seg, r.0, r.1),
        _ => end.segment == *seg,
    }
}

#[verifier::spinoff_prover]
proof fn stopped_data(k: Kind, q: RowPoint, bytes: Seq<u8>, seg: &ReplaySegment,
    end: Stopped, op: Operation)
    requires
        matches!(k, Kind::Op(_) | Kind::Text { .. }), q.heaps.len() > 0,
        !op.completed(),
        procedure::data_cost(k, PRIMITIVES@).is_some(),
        q.active.vm.frame.base + procedure::data_cost(k, PRIMITIVES@).unwrap().0
            <= q.active.vm.stack.len(),
        procedure::operation_result(k, procedure::REPLAY_MODE, bytes, q.active.vm.frame.base,
            &q.heaps.last(), &end.heap, seg, &end.segment, q.files, end.files,
            q.active.vm.stack, end.stack, q.active.slots, q.active.slots,
            q.active.vm.fuel, end.fuel, op),
    ensures primitive_stop(k, q, seg, end, op),
{
    let a = q.active.vm;
    let h = q.heaps.last();
    match op {
        Operation::Buffer(r) => {
            stopped_buffer(a, end, k, bytes, &h, r);
        },
        Operation::Numeric(r) => if let Kind::Op(i) = k {
            crate::audit_rules::numeric_row(i);
            stopped_numeric(a, end, seg, i, r);
        },
        Operation::Raw(r) => if let Kind::Op(i) = k {
            crate::audit_rules::raw_rows();
            stopped_raw(a, end, seg, i, r);
        },
        Operation::Save(r) => {
            crate::audit_rules::save_row();
            assert(end.files == q.files);
            stopped_args(a, end, 24, 2, h.words().len() as usize, r);
        },
        Operation::Fail(e) => {
            crate::audit_rules::fail_row();
            stopped_args(a, end, 23, 1, 0, Err(e));
        },
        Operation::Intrinsic(r) => {
            crate::audit_rules::drop_row();
            crate::audit_rules::mode_row();
            if k == Kind::Op(22) {
                stopped_args(a, end, 22, 1, 0, r);
                assert(!output_charged(op));
            } else {
                assert(k == Kind::Op(27));
                assert_seqs_equal!(end.stack, a.stack);
                assert_seqs_equal!(end.stack, a.stack.take(end.stack.len() as int));
                assert(end.fuel + (if a.fuel > 0 { 1int } else { 0int })
                    + (if output_charged(op) { 1int } else { 0int }) == a.fuel);
            }
        },
    }
    assert(end.files == q.files);
    assert(paid_suffix(a, end, k is Op, output_charged(op)));
}

/// An unpaid If/Loop leaves the stack and active segment intact. A seal
/// failure consumes the condition before the interpreter can move the PC.
pub open spec fn branch_stop(k: Kind, a: ReplayState, seg: &ReplaySegment, end: Stopped,
    result: Result<crate::control::ReplayProgress<crate::control::ReplayWord>,
        crate::scalar_closure::SealFault>) -> bool {
    &&& matches!(k, Kind::If(_) | Kind::Loop)
    &&& if a.fuel == 0 {
        &&& end.stack == a.stack && end.fuel == 0 && end.segment == *seg
        &&& result == Ok(crate::control::ReplayProgress::Fuel)
    } else {
        &&& k is If && a.frame.base < a.stack.len() && end.stack == a.stack.drop_last()
        &&& end.fuel + 1 == a.fuel
        &&& match result {
            Err(e) => crate::scalar_closure::expansion::transition(seg, &end.segment,
                crate::scalar_closure::expansion::Expansion::Condition(a.stack.last()), Err(e)),
            _ => false,
        }
    }
}

#[verifier::spinoff_prover]
proof fn stopped_branch(k: Kind, a: ReplayState, seg: &ReplaySegment, end: Stopped, len: usize,
    result: Result<crate::control::ReplayProgress<crate::control::ReplayWord>,
        crate::scalar_closure::SealFault>)
    requires matches!(k, Kind::If(_) | Kind::Loop),
        result.is_err() || result == Ok(crate::control::ReplayProgress::Fuel),
        procedure::recorded_dispatch(a.stack, a.frame, len, a.fuel, k, end.stack,
            a.frame, end.fuel, seg, &end.segment, (result, None)),
    ensures branch_stop(k, a, seg, end, result),
{
    if a.fuel > 0 {
        assert(k is If);
        assert(a.frame.base < a.stack.len());
        assert(result.is_err());
    }
}

/// Observation of the generated H::op on two available words. The first
/// three ticks dispatch and take right, then left. Only a defined result
/// can reach the output tick. Codes 0, 1 and 4 denote success, exhausted
/// fuel and division by zero in the runtime observation, respectively.
pub open spec fn physical_binary(i: usize, s: Seq<u64>, fuel: u64,
    t: Seq<u64>, left: u64, fault: u8) -> bool {
    let n = s.len();
    let zero = (i == 3 || i == 4) && s.last() == 0;
    &&& i < 12 && 2 <= n <= 16384
    &&& if fuel < 3 {
        let taken = if fuel == 2 { 1int } else { 0int };
        fault == 1 && left == 0 && ext_equal(t, s.take(n-taken))
    } else if zero || fuel == 3 {
        fault == (if zero { 4u8 } else { 1u8 }) && left + 3 == fuel
            && ext_equal(t, s.take(n-2))
    } else {
        &&& fault == 0 && left + 4 == fuel
        &&& ext_equal(t, s.take(n-2).push(t.last()))
        &&& crate::audit_rules::word_result(i, s[n-2], s[n-1], t.last())
    }
}

#[verifier::spinoff_prover]
pub proof fn binary_unique(i: usize, s: Seq<u64>, fuel: u64,
    t: Seq<u64>, left: u64, fault: u8, u: Seq<u64>, other: u64, code: u8)
    requires physical_binary(i, s, fuel, t, left, fault),
        physical_binary(i, s, fuel, u, other, code),
    ensures t == u, left == other, fault == code,
{
    if fault == 0 {
        assert(t.last() == u.last());
    }
}

#[verifier::spinoff_prover]
proof fn binary_success(i: usize, fs: Seq<Function>, q: RowPoint, r: RowPoint)
    requires i < 12, q.active.kind(fs) == Kind::Op(i), word_action(fs, q, r),
        q.active.vm.stack.len() <= 16384,
    ensures q.active.vm.frame.base + 2 <= q.active.vm.stack.len(),
        physical_binary(i, values(q.active.vm.stack), q.active.vm.fuel as u64,
            values(r.active.vm.stack), r.active.vm.fuel as u64, 0),
{
    crate::audit_rules::numeric_row(i);
}

/// Sealing a proof segment can fail before the host evaluates the word.
/// This outcome belongs to replay alone and must retain the old segment.
pub open spec fn binary_refusal(i: usize, a: ReplayState, seg: &ReplaySegment,
    end: Stopped, r: procedure::NumericStatus) -> bool {
    let s = values(a.stack);
    let t = values(end.stack);
    let f = a.fuel as u64;
    let left = end.fuel as u64;
    match r.0 {
        Err(DataFault::Host(procedure::NumericFault::Seal(_))) =>
            r.1.is_none() && end.segment == *seg && end.fuel + 3 == a.fuel
                && end.stack == a.stack.take(a.stack.len()-2),
        Err(DataFault::Host(procedure::NumericFault::Undefined(j))) =>
            i == j && r.1.is_some() && physical_binary(i, s, f, t, left, 4),
        Err(DataFault::Take(crate::control::Fault::Fuel)) =>
            f < 3 && r.1.is_none() && physical_binary(i, s, f, t, left, 1),
        Err(DataFault::Output(crate::control::Fault::Fuel)) =>
            f == 3 && r.1.is_some() && physical_binary(i, s, f, t, left, 1),
        _ => false,
    }
}

#[verifier::spinoff_prover]
proof fn binary_failure(i: usize, a: ReplayState, seg: &ReplaySegment,
    end: Stopped, r: procedure::NumericStatus)
    requires i < 12, a.frame.base + 2 <= a.stack.len() <= 16384, r.0.is_err(),
        procedure::numeric_instruction(i, seg, &end.segment, a.frame.base,
            a.stack, end.stack, a.fuel, end.fuel, r),
    ensures binary_refusal(i, a, seg, end, r),
{
    crate::audit_rules::numeric_row(i);
    let n = a.stack.len();
    if procedure::can_invoke(Kind::Op(i), PRIMITIVES@, 0, a.frame.base, a.stack, a.fuel) {
        let receipt = choose |x: crate::scalar_closure::expansion::Receipt|
            #[trigger] procedure::numeric_completion(i, seg, &end.segment, a.stack,
                end.stack, a.fuel, end.fuel, x, r);
        assert(end.stack == a.stack.take(n-2));
        assert_seqs_equal!(values(end.stack), values(a.stack).take(n-2));
        match receipt {
            Err(_) => {},
            Ok((_, None)) => { assert((i == 3 || i == 4) && a.stack.last().value == 0); },
            Ok((_, Some(_))) => { assert(a.fuel == 3); },
        }
    } else {
        assert(a.fuel < 3);
        let taken = if a.fuel == 2 { 1int } else { 0int };
        assert(end.stack == a.stack.take(n-taken));
        assert_seqs_equal!(values(end.stack), values(a.stack).take(n-taken));
    }
}

pub open spec fn binary_move(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    q: RowPoint, r: RowPoint) -> bool {
    let a = q.active.vm;
    let b = r.active.vm;
    match q.active.kind(fs) {
        Kind::Op(i) if i < 12 => binary_site(fs, bytes, files, q, i)
            && physical_binary(i, values(a.stack), a.fuel as u64, values(b.stack), b.fuel as u64, 0),
        _ => true,
    }
}

/// This is the interval of the fetched statement, not an occurrence of
/// the same decimal opcode elsewhere in the generated file.
pub open spec fn binary_site(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    q: RowPoint, i: usize) -> bool {
    let a = q.active;
    let pc = a.vm.frame.pc as int;
    &&& a.id < fs.len() && pc < fs[a.id as int].code@.len()
    &&& a.kind(fs) == Kind::Op(i) && i < 12
    &&& a.vm.frame.base + 2 <= a.vm.stack.len() <= 16384
    &&& exists |p: Positions| #[trigger] p.located(fs, bytes, a.id, files)
        && p.at[pc].live && p.emit[pc]
        && interval(p.at[pc], fs[a.id as int].code@[pc], bytes, true, p.at[pc+1], files)
        && files.rust.subrange(p.at[pc].out.rust.len() as int, p.at[pc+1].out.rust.len() as int)
            == b"h.op("@ + decimal(i as u64) + b");\n"@
}

#[verifier::spinoff_prover]
proof fn binary_position(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    path: DrivePath, at: int, i: usize)
    requires 0 <= at < path.v.len(), visit(fs, bytes, files, path, at),
        path.start.initial(fs, bytes, path.budget), path.start.starts(fs, path.v, path.seg),
        i < 12, path.v[at].active.kind(fs) == Kind::Op(i),
        path.v[at].active.vm.frame.base + 2 <= path.v[at].active.vm.stack.len(),
    ensures binary_site(fs, bytes, files, path.v[at], i),
{
    let a = path.v[at].active;
    let pc = a.vm.frame.pc as int;
    let code = fs[a.id as int].code@;
    let p = choose |p: Positions| #[trigger] p.located(fs, bytes, a.id, files)
        && p.at[pc].live && p.emit[pc]
        && p.at[pc].out.rust.len() < p.at[pc+1].out.rust.len()
        && interval(p.at[pc], code[pc], bytes, p.emit[pc], p.at[pc+1], files);
    assert(statement::rust_line(code[pc], bytes, true) == b"h.op("@ + decimal(i as u64) + b");\n"@);
}

/// Apply to any successful edge of the path in audited or rejected.
#[verifier::spinoff_prover]
proof fn binary_edge(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    path: DrivePath, at: int, i: usize)
    requires 0 <= at < path.v.len()-1, visit(fs, bytes, files, path, at),
        path.start.initial(fs, bytes, path.budget), path.start.starts(fs, path.v, path.seg),
        i < 12, path.v[at].active.kind(fs) == Kind::Op(i),
    ensures binary_site(fs, bytes, files, path.v[at], i),
        ({
            let a = path.v[at].active.vm;
            let b = path.v[at+1].active.vm;
            physical_binary(i, values(a.stack), a.fuel as u64, values(b.stack), b.fuel as u64, 0)
        }),
{
    assert(visit(fs, bytes, files, path, at));
    let q = path.v[at];
    let r = path.v[at+1];
    assert(word_action(fs, q, r));
    binary_success(i, fs, q, r);
    binary_position(fs, bytes, files, path, at, i);
}

/// The stopped instruction is still at the last fetched PC. Its frame
/// depth, unlike a physical Vec length, excludes the caller's words.
#[verifier::spinoff_prover]
proof fn binary_stop(fs: Seq<Function>, bytes: Seq<u8>, files: Output, path: DrivePath,
    end: Stopped, id: usize, pos: usize, op: Operation, i: usize)
    requires path.failed(fs, bytes, end, DriveFault::Data(id, pos, op)),
        projected(fs, bytes, files, path), i < 12, path.v.last().active.kind(fs) == Kind::Op(i),
    ensures binary_site(fs, bytes, files, path.v.last(), i),
        match op {
            Operation::Numeric(r) => binary_refusal(i, path.v.last().active.vm, &path.seg.last(), end, r),
            _ => false,
        },
{
    let a = path.v.last().active;
    let pc = a.vm.frame.pc as int;
    let at = path.v.len()-1;
    assert(visit(fs, bytes, files, path, at));
    assert(procedure::valid_function(fs, PRIMITIVES@, a.id as int));
    assert(procedure::valid_row(fs, PRIMITIVES@, a.id as int, pc));
    crate::audit_rules::numeric_row(i);
    binary_position(fs, bytes, files, path, at, i);
    if let Operation::Numeric(r) = op {
        binary_failure(i, a.vm, &path.seg.last(), end, r);
    } else {
        assert(false);
    }
}

/// Physical values for non-buffer primitives in bootstrap mode. Index 23
/// always fails, so it cannot occur on a successful edge.
pub open spec fn word_action(fs: Seq<Function>, q: RowPoint, r: RowPoint) -> bool {
    let a = q.active;
    let b = r.active;
    let s = values(a.vm.stack);
    let t = values(b.vm.stack);
    let n = s.len();
    let base = a.vm.frame.base;
    let paid = a.vm.fuel as int - b.vm.fuel;
    let k = a.kind(fs);
    match k {
        Kind::Op(i) if !crate::procedure::buffer_kind(k) => {
            &&& q.heaps == r.heaps
            &&& match i {
                0..=11 => {
                    &&& base + 2 <= n && paid == 4
                    &&& t == s.take(n-2).push(t.last())
                    &&& crate::audit_rules::word_result(i, s[n-2], s[n-1], t.last())
                },
                22 => base < n && paid == 2 && t == s.drop_last(),
                24 => {
                    &&& base + 2 <= n && paid == 3 && t == s.take(n-2)
                    &&& q.heaps.len() > 0 && 0 < s.last() < q.heaps.last().words().len()
                    &&& exists |file: crate::procedure::SavedFile| #[trigger] q.saved_file(r, file)
                        && crate::procedure::save_plan(&q.heaps.last(), s[n-2], s.last(),
                            crate::procedure::ARTIFACT_LIMIT, q.files.present())
                            == Ok((file.nodes, file.bytes@))
                        && q.files.at(file.nodes).is_none() && r.files == q.files.insert(file)
                },
                25 | 26 => {
                    let op = s[n-4];
                    let x = s[n-3];
                    let y = s[n-2];
                    let z = s[n-1];
                    &&& base + 4 <= n && paid == 6
                    &&& t == s.take(n-4).push(t.last())
                    &&& if !crate::business_graph::row_domain(op, x, y, z) { t.last() == 0 }
                        else if i == 26 { t.last() == 1 }
                        else { crate::business_graph::replay_accepts(op, x, y, z, t.last()) }
                },
                27 => paid == 2 && t == s.push(3),
                _ => false,
            }
        },
        _ => true,
    }
}

#[verifier::spinoff_prover]
proof fn saved_words(q: RowPoint, r: RowPoint)
    requires q.heaps.len() > 0, crate::procedure::save_commit(
        &q.heaps.last(), q.active.vm.frame.base, q.active.vm.stack, q.active.vm.fuel,
        crate::procedure::ARTIFACT_LIMIT, q.files, r.active.vm.stack, r.active.vm.fuel, r.files, Ok(())),
    ensures ({
        let s = values(q.active.vm.stack);
        &&& 0 < s.last() < q.heaps.last().words().len()
        &&& exists |file: crate::procedure::SavedFile| #[trigger] q.saved_file(r, file)
            && crate::procedure::save_plan(&q.heaps.last(), s[s.len()-2], s.last(),
                crate::procedure::ARTIFACT_LIMIT, q.files.present())
                == Ok((file.nodes, file.bytes@))
            && q.files.at(file.nodes).is_none() && r.files == q.files.insert(file)
    }),
{
    let a = q.active.vm;
    let b = r.active.vm;
    let f = choose |file: crate::procedure::SavedFile| #[trigger] crate::procedure::save_transition(
        &q.heaps.last(), a.frame.base, a.stack, a.fuel, crate::procedure::ARTIFACT_LIMIT,
        q.files.present(), b.stack, b.fuel, Ok(file))
        && q.files.at(file.nodes).is_none() && r.files == q.files.insert(file);
    assert(q.saved_file(r, f));
    assert(values(a.stack).last() == a.stack.last().value);
}

pub open spec fn primitive(fs: Seq<Function>, q: RowPoint, r: RowPoint) -> bool {
    let a = q.active;
    let b = r.active;
    let k = a.kind(fs);
    matches!(k, Kind::Op(_) | Kind::Text { .. }) ==> {
        &&& a.id == b.id && q.callers == r.callers && a.slots == b.slots
        &&& b.vm.frame.pc == a.vm.frame.pc + 1
        &&& b.vm.frame.base == a.vm.frame.base && b.vm.frame.depth == a.vm.frame.depth
        &&& k != Kind::Op(24) ==> q.files == r.files
        &&& word_action(fs, q, r)
    }
}

#[verifier::spinoff_prover]
proof fn prove_primitive(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath, i: int)
    requires 0 <= i < path.v.len()-1, path.seg.len() == path.v.len(),
        path.v[i].active.id < fs.len(),
        path.v[i].active.vm.frame.pc < fs[path.v[i].active.id as int].code@.len(),
        path.v[i].vm_step(fs, bytes, path.v[i+1]),
        path.v[i].record_answer(fs, path.v[i+1], &path.seg[i], &path.seg[i+1]),
    ensures primitive(fs, path.v[i], path.v[i+1]),
{
    let q = path.v[i];
    let r = path.v[i+1];
    let a = q.active;
    let b = r.active;
    let k = a.kind(fs);
    if !matches!(k, Kind::Op(_) | Kind::Text { .. }) { return; }
    let ready = choose |x: crate::procedure::ReplayState| #[trigger] q.data_done(fs, bytes, r, x)
        && crate::procedure::step_result::<()>(fs, a.id as int, x, b.vm,
            Ok(crate::control::ReplayProgress::Moved));
    assert(ready.frame == a.vm.frame);
    assert(ready.fuel == b.vm.fuel && ready.stack == b.vm.stack);
    if crate::procedure::buffer_kind(k) { return; }
    let s = values(a.vm.stack);
    let t = values(b.vm.stack);
    let n = s.len();
    assert(crate::procedure::result_stack(k, a.vm.stack, b.vm.stack));
    match k {
        Kind::Op(j) if j <= 11 => {
            crate::audit_rules::numeric_row(j);
            assert_seqs_equal!(t, s.take(n-2).push(t.last()));
        },
        Kind::Op(22) => {
            crate::audit_rules::drop_row();
            assert_seqs_equal!(t, s.drop_last());
        },
        Kind::Op(24) => {
            crate::audit_rules::save_row();
            saved_words(q, r);
            assert_seqs_equal!(t, s.take(n-2));
        },
        Kind::Op(25 | 26) => {
            crate::audit_rules::raw_rows();
            assert_seqs_equal!(t, s.take(n-4).push(t.last()));
        },
        Kind::Op(27) => {
            crate::audit_rules::mode_row();
            assert_seqs_equal!(t, s.push(3u64));
        },
        _ => { assert(false); },
    }
}

/// Count successful departures from loop headers. The boundary at n is
/// fetched, but it has not paid for any operation in this prefix.
pub open spec fn loop_payments(fs: Seq<Function>, v: Seq<RowPoint>, n: nat) -> nat
    recommends n < v.len(),
    decreases n,
{
    if n == 0 { 0 } else {
        loop_payments(fs, v, (n-1) as nat)
            + (if v[n-1].active.kind(fs) == Kind::Loop { 1nat } else { 0nat })
    }
}

proof fn loop_cost(fs: Seq<Function>, v: Seq<RowPoint>, n: nat)
    requires n < v.len(),
    ensures loop_payments(fs, v, n) <= crate::front_guard::vm_spent(fs, v, n),
    decreases n,
{
    if n > 0 {
        loop_cost(fs, v, (n-1) as nat);
        if v[n-1].active.kind(fs) == Kind::Loop {
            assert(v[n-1].active.vm_ticks(fs) == 1);
        }
    }
}

pub open spec fn prefix_bound(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath, n: nat) -> bool {
    let v = path.v;
    let a = v[0].active.vm;
    let q = v[n as int];
    let b = q.active.vm;
    let spent = crate::front_guard::vm_spent(fs, v, n);
    &&& n <= vm_trace(fs, v, (v.len()-1) as nat).edge_limit(fs)
    &&& b.frame.depth == a.frame.depth + q.callers.len() <= 128
    &&& a.frame.base <= b.frame.base <= a.frame.base + 127*q.callers.len()
    &&& b.frame.base <= b.stack.len() <= b.frame.base + 128
    &&& b.fuel + spent == a.fuel && loop_payments(fs, v, n) <= spent
    &&& path.start.initial(fs, bytes, path.budget) && path.start.starts(fs, v, path.seg) ==> {
        &&& b.frame.depth == q.callers.len()+1 && b.stack.len() <= 16384
        &&& 3 + spent + b.fuel == path.budget
    }
}

#[verifier::spinoff_prover]
proof fn loop_prefix(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath, n: nat)
    requires crate::front_guard::vm_prefix(fs, bytes, path.v), n < path.v.len(),
    ensures prefix_bound(fs, bytes, path, n),
{
    let v = path.v;
    crate::front_guard::vm_project(fs, bytes, v, n);
    let r = vm_trace(fs, v, n);
    r.bounded_execution(fs, bytes, n);
    assert(r.points[n as int] == v[n as int]);
    let all = vm_trace(fs, v, (v.len()-1) as nat);
    assert(r.points[0] == v[0] && all.points[0] == v[0]);
    assert(r.edge_limit(fs) == all.edge_limit(fs));
    loop_cost(fs, v, n);
}

/// Both the byte range and the control edge use the instruction actually
/// fetched in this frame. Neither the caller nor the host supplies a PC.
pub open spec fn visit(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    path: DrivePath, i: int) -> bool {
    let a = path.v[i].active;
    let pc = a.vm.frame.pc as int;
    let code = fs[a.id as int].code@;
    &&& a.id < fs.len() && pc < code.len()
    &&& prefix_bound(fs, bytes, path, i as nat)
    &&& path.start.starts(fs, path.v, path.seg) ==> path.v[i].heaps.len() > 0
    &&& crate::procedure::targets(code, pc, crate::procedure::delimiters(code, pc+1))
    &&& path.v[i].callers.len() > 0 ==> {
        let caller = path.v[i].callers.last();
        &&& caller.id < fs.len() && caller.vm.frame.pc < fs[caller.id as int].code@.len()
        &&& caller.kind(fs) == Kind::Call(a.id)
    }
    &&& exists |p: Positions| #[trigger] p.located(fs, bytes, a.id, files)
        && p.at[pc].live && p.emit[pc]
        && p.at[pc].out.rust.len() < p.at[pc+1].out.rust.len()
        && interval(p.at[pc], code[pc], bytes, p.emit[pc], p.at[pc+1], files)
    &&& i+1 < path.v.len() ==> {
        let q = path.v[i];
        let r = path.v[i+1];
        &&& q.vm_step(fs, bytes, r)
        &&& local_effect(fs, q, r)
        &&& flow::action(fs, q, r)
        &&& entry_done(fs, bytes, files, q, r)
        &&& primitive(fs, q, r)
        &&& statement::buffer_action(fs, bytes, q, r)
        &&& q.record_answer(fs, r, &path.seg[i], &path.seg[i+1])
        &&& match code[pc].kind {
            Kind::End(Some(head)) => {
                &&& head < pc && r.active.id == a.id && r.active.vm.frame.pc == head
                &&& r.active.kind(fs) == Kind::Loop && r.active.vm.fuel == a.vm.fuel
                &&& loop_payments(fs, path.v, (i+1) as nat) == loop_payments(fs, path.v, i as nat)
            },
            Kind::Loop => {
                &&& r.active.vm.fuel + 1 == a.vm.fuel
                &&& loop_payments(fs, path.v, (i+1) as nat) == loop_payments(fs, path.v, i as nat)+1
            },
            Kind::If(dst) => {
                let truth = a.vm.stack.last().value != 0;
                &&& r.active.vm.frame.pc as int == if truth { pc+1 } else { dst as int }
                &&& r.active.vm.stack == a.vm.stack.drop_last()
                &&& exists |status: crate::procedure::DispatchStatus|
                    #[trigger] a.recorded_control(fs, r.active.vm, &path.seg[i], &path.seg[i+1], status)
                    && status.0 == Ok(crate::control::ReplayProgress::Moved)
            },
            _ => true,
        }
    }
}

pub open spec fn projected(fs: Seq<Function>, bytes: Seq<u8>, files: Output, path: DrivePath) -> bool {
    &&& forall |i: int| 0 <= i < path.v.len() ==> #[trigger] visit(fs, bytes, files, path, i)
    &&& path.start.initial(fs, bytes, path.budget) && path.start.starts(fs, path.v, path.seg) ==>
        forall |i: int| 0 <= i < path.v.len()-1 ==>
            #[trigger] binary_move(fs, bytes, files, path.v[i], path.v[i+1])
}

#[verifier::spinoff_prover]
pub proof fn project(fs: Seq<Function>, bytes: Seq<u8>, files: Output, path: DrivePath)
    requires indexed(fs, bytes, files), record_run(fs, bytes, path.v, path.seg),
    ensures projected(fs, bytes, files, path),
{
    let v = path.v;
    let s = path.seg;
    record_prefix(fs, bytes, v, s);
    let r = vm_trace(fs, v, (v.len()-1) as nat);
    assert forall |i: int| 0 <= i < v.len() implies #[trigger] visit(fs, bytes, files, path, i) by {
        loop_prefix(fs, bytes, path, i as nat);
        r.bounded_execution(fs, bytes, i as nat);
        assert(r.points[i] == v[i]);
        let a = v[i].active;
        let id = a.id;
        let pc = a.vm.frame.pc as int;
        let code = fs[id as int].code@;
        assert(id < fs.len() && 0 <= pc < code.len());
        assert(crate::procedure::valid_function(fs, crate::procedure::PRIMITIVES@, id as int));
        assert(crate::procedure::valid_row(fs, crate::procedure::PRIMITIVES@, id as int, pc));
        stack_visible(fs, bytes, files, v, i as nat);
        let p = choose |p: Positions| #[trigger] p.located(fs, bytes, id, files) && p.at[pc].live;
        flow::emitted(p, fs, bytes, files, id, pc);
        nonempty_statement(code[pc], bytes);
        assert(interval(p.at[pc], code[pc], bytes, p.emit[pc], p.at[pc+1], files));
        if i+1 < v.len() {
            assert(v[i].vm_step(fs, bytes, v[i+1]));
            assert(v[i].record_step(fs, bytes, v[i+1], &s[i], &s[i+1]));
            prove_local(fs, bytes, path, i);
            flow::prove_action(fs, bytes, v[i], v[i+1]);
            if let Kind::End(Some(head)) = code[pc].kind {
                assert(code[head as int].kind == Kind::Loop);
                assert(v[i+1].active.kind(fs) == Kind::Loop);
            }
            entry_done_proof(fs, bytes, files, v[i], v[i+1]);
            prove_primitive(fs, bytes, path, i);
            statement::prove_buffer(fs, bytes, v[i], v[i+1]);
            assert(v[i].record_answer(fs, v[i+1], &s[i], &s[i+1]));
        }
    }
    if path.start.initial(fs, bytes, path.budget) && path.start.starts(fs, v, s) {
        assert forall |i: int| 0 <= i < v.len()-1 implies
            #[trigger] binary_move(fs, bytes, files, v[i], v[i+1]) by {
            if let Kind::Op(j) = v[i].active.kind(fs) {
                if j < 12 { binary_edge(fs, bytes, files, path, i, j); }
            }
        }
    }
}

/// Every rejection inside a frame refers to the last fetched, visible
/// instruction of this exact trace. Root completion is handled separately
/// by drive_failed because there is no failing instruction in that case.
pub open spec fn instruction_stop(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    path: DrivePath, end: Stopped, fault: DriveFault) -> bool {
    let q = path.v.last();
    let a = q.active.vm;
    let k = q.active.kind(fs);
    let pos = fs[q.active.id as int].code@[a.frame.pc as int].pos;
    let seg = path.seg.last();
    &&& path.v.len() > 0 && visit(fs, bytes, files, path, path.v.len()-1)
    &&& end.files == q.files
    &&& local_stop(fs, path, end, fault)
    &&& entry_stop(fs, bytes, files, path, end, fault)
    &&& bootstrap_fault(fs, bytes, files, path, end, fault)
    &&& match fault {
        DriveFault::Data(id, at, op) => {
            &&& id == q.active.id && at == pos
            &&& if k is Local {
                paid_suffix(a, end, false, false)
            } else {
                &&& matches!(k, Kind::Op(_) | Kind::Text { .. })
                &&& primitive_stop(k, q, &seg, end, op)
                &&& match k {
                    Kind::Op(i) if i < 12 => binary_site(fs, bytes, files, q, i) && match op {
                        Operation::Numeric(r) => binary_refusal(i, a, &seg, end, r),
                        _ => false,
                    },
                    _ => true,
                }
            }
        },
        DriveFault::Control(id, at, kind, _, result) => {
            &&& id == q.active.id && at == pos && kind == k
            &&& end.heap == q.heaps.last()
            &&& branch_stop(k, a, &seg, end, result)
            &&& paid_suffix(a, end, false, false)
        },
        DriveFault::Enter(id, at, Some(_)) => {
            &&& id == q.active.id && at == pos && k is Call
            &&& paid_suffix(a, end, false, false)
        },
        _ => false,
    }
}

#[verifier::spinoff_prover]
proof fn stopped_instruction(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    path: DrivePath, end: Stopped, fault: DriveFault)
    requires indexed(fs, bytes, files), path.failed(fs, bytes, end, fault),
        projected(fs, bytes, files, path),
    ensures instruction_stop(fs, bytes, files, path, end, fault),
{
    let q = path.v.last();
    let a = q.active.vm;
    let id = q.active.id;
    let code = fs[id as int].code@;
    let pc = a.frame.pc as int;
    let k = q.active.kind(fs);
    assert(path.v.len() > 0);
    assert(visit(fs, bytes, files, path, path.v.len()-1));
    assert(procedure::valid_function(fs, PRIMITIVES@, id as int));
    assert(procedure::valid_row(fs, PRIMITIVES@, id as int, pc));
    prove_local_stop(fs, bytes, path, end, fault);
    entry_stop_proof(fs, bytes, files, path, end, fault);
    bootstrap_stopped(fs, bytes, files, path, end, fault);
    match fault {
        DriveFault::Data(_, _, op) => {
            if let Kind::Op(i) = k {
                if i < 12 { binary_stop(fs, bytes, files, path, end, id, code[pc].pos, op, i); }
            }
            if k is Local {
                assert_seqs_equal!(end.stack, a.stack.take(end.stack.len() as int));
            } else {
                stopped_data(k, q, bytes, &path.seg.last(), end, op);
            }
        },
        DriveFault::Control(_, _, _, _, result) => {
            stopped_branch(k, a, &path.seg.last(), end, code.len() as usize, result);
            assert_seqs_equal!(end.stack, a.stack.take(end.stack.len() as int));
        },
        DriveFault::Enter(_, _, Some(_)) => {
            assert_seqs_equal!(end.stack, a.stack.take(end.stack.len() as int));
        },
        _ => { assert(false); },
    }
}

/// Shape of the self-compilation branch, independent of the path taken.
/// The call target and the location of the other arm come from the graph.
pub open spec fn bootstrap_branch(fs: Seq<Function>, child: usize, handle: u64) -> bool {
    let c = fs.last().code@;
    &&& fs.len() > 0 && child < fs.len() && fs[child as int].args == 1
    &&& c.len() >= 7
    &&& c[0].kind == Kind::Op(27) && c[1].kind == Kind::Local(crate::control::Local::Push(3))
    &&& c[2].kind == Kind::Op(10) && c[3].kind is If
    &&& c[4].kind == Kind::Local(crate::control::Local::Push(handle))
    &&& c[5].kind == Kind::Call(child) && c[6].kind == Kind::Return
}

pub open spec fn bootstrap_prefix(p: DrivePath, i: int, paid: int) -> bool {
    let q = p.v[i];
    let a = q.active;
    &&& 0 <= i < p.v.len() && a.id == p.start.id && a.vm.frame.pc == i
    &&& a.slots == p.v[0].active.slots && q.callers.len() == 0
    &&& q.heaps == p.v[0].heaps && q.files == p.v[0].files
    &&& a.vm.frame.base == 0 && a.vm.frame.depth == 1
    &&& a.vm.fuel + paid == p.start.fuel
}

/// The first state in the callee already paid for its parameter.
/// The invocation, not a later identical call, still occupies the parent PC.
pub open spec fn bootstrap_entry(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    p: DrivePath, child: usize, handle: u64) -> bool {
    let v = p.v;
    let q = v[6];
    let w = q.active;
    let s = p.seg[3];
    let test = v[3].active.vm.stack.last();
    let arg = crate::control::ReplayWord { value: handle, origin: None };
    &&& bootstrap_prefix(p, 0, 0) && bootstrap_prefix(p, 1, 2) && bootstrap_prefix(p, 2, 3)
    &&& bootstrap_prefix(p, 3, 7) && bootstrap_prefix(p, 4, 8) && bootstrap_prefix(p, 5, 9)
    &&& values(v[1].active.vm.stack) == seq![3u64]
    &&& values(v[2].active.vm.stack) == seq![3u64, 3u64]
    &&& v[3].active.vm.stack == seq![test] && test.value == 1
    &&& s.nodes().len() > 0
    &&& test == crate::scalar_closure::expansion::tagged(s.number(), s.nodes().len()-1, 1)
    &&& p.seg[4].goals().len() > 0 && p.seg[4].goals().last().out == 1
    &&& p.seg[0] == p.seg[2] && p.seg[4] == p.seg[5] && p.seg[5] == p.seg[6]
    &&& v[4].active.vm.stack.len() == 0 && v[5].active.vm.stack == seq![arg]
    &&& 6 < v.len() && w.id == child && w.vm.frame.pc == 0
    &&& w.vm.frame.base == 0 && w.vm.frame.depth == 2 && w.vm.stack.len() == 0
    &&& w.vm.fuel + 10 == p.start.fuel && w.vm.fuel + 13 == p.budget
    &&& w.slots.len() == fs[child as int].slots && w.slots.len() >= 1 && w.slots[0] == arg
    &&& q.callers == seq![v[5].active] && q.heaps == v[0].heaps && q.files == v[0].files
    &&& handle == 1 ==> q.heaps.last().words()[w.slots[0].value as int]@
        == Seq::new(bytes.len(), |i: int| bytes[i] as u64)
    &&& q.heaps.last().words().len() == 4
    &&& handle == 2 ==> q.heaps.last().words()[w.slots[0].value as int]@.len() == 0
    &&& entry_done(fs, bytes, files, v[5], q) && visit(fs, bytes, files, p, 6)
}

/// Only a completed edge has a successor and an execution record.
#[verifier::spinoff_prover]
proof fn bootstrap_step(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    p: DrivePath, i: int, paid: int)
    requires record_run(fs, bytes, p.v, p.seg), projected(fs, bytes, files, p),
        i+1 < p.v.len(), bootstrap_prefix(p, i, paid),
        p.v[i].active.kind(fs) != Kind::Return, p.v[i].active.kind(fs) != Kind::Finish,
    ensures
        p.v[i].record_answer(fs, p.v[i+1], &p.seg[i], &p.seg[i+1]),
        ({
            let a = p.v[i].active;
            let b = p.v[i+1].active;
            let x = a.vm.stack;
            let y = b.vm.stack;
            match a.kind(fs) {
                Kind::Local(crate::control::Local::Push(n)) =>
                    bootstrap_prefix(p, i+1, paid+1)
                    && y == x.push(crate::control::ReplayWord { value: n, origin: None }),
                Kind::Op(27) => bootstrap_prefix(p, i+1, paid+2)
                    && y == x.push(crate::control::ReplayWord { value: 3, origin: None }),
                Kind::Op(10) => bootstrap_prefix(p, i+1, paid+4)
                    && x.len() >= 2 && y.len()+1 == x.len()
                    && y.last().value == (if x[x.len()-2].value == x.last().value { 1u64 } else { 0u64 }),
                Kind::If(_) => x.last().value != 0 ==> bootstrap_prefix(p, i+1, paid+1)
                    && y == x.drop_last(),
                _ => true,
            }
        }),
{
    let q = p.v[i];
    let r = p.v[i+1];
    let a = q.active;
    let b = r.active;
    assert(visit(fs, bytes, files, p, i));
    assert(q.record_step(fs, bytes, r, &p.seg[i], &p.seg[i+1]));
    if let Kind::Local(op) = a.kind(fs) {
        let ready = q.dispatch_input(fs, r);
        assert(procedure::intrinsic_result(Kind::Local(op), procedure::REPLAY_MODE,
            a.vm.frame.base, a.vm.stack, a.slots, a.vm.fuel, ready.stack, b.slots, ready.fuel, Ok(())));
    }
    if a.kind(fs) == Kind::Op(10) {
        crate::audit_rules::numeric_row(10);
        let s = values(a.vm.stack);
        let t = values(b.vm.stack);
        assert(t == s.take(s.len()-2).push(t.last()));
        assert(t.last() == b.vm.stack.last().value);
    }
}

#[verifier::spinoff_prover]
proof fn bootstrap_enter(fs: Seq<Function>, bytes: Seq<u8>, files: Output, p: DrivePath,
    child: usize, handle: u64)
    requires p.start.initial(fs, bytes, p.budget), p.start.starts(fs, p.v, p.seg),
        record_run(fs, bytes, p.v, p.seg), projected(fs, bytes, files, p),
        bootstrap_branch(fs, child, handle),
    ensures bootstrap_head(p, handle),
        matches!(p.v.last().active.kind(fs), Kind::Return | Kind::Finish) ==> 6 < p.v.len(),
        6 < p.v.len() ==> bootstrap_entry(fs, bytes, files, p, child, handle),
{
    let v = p.v;
    let id = p.start.id;
    assert(bootstrap_prefix(p, 0, 0));
    assert(v[0].active.kind(fs) == Kind::Op(27));
    if v.len() == 1 { return; }
    bootstrap_step(fs, bytes, files, p, 0, 0);
    assert_seqs_equal!(values(v[1].active.vm.stack), seq![3u64]);
    assert(v[1].active.kind(fs) == Kind::Local(crate::control::Local::Push(3)));
    if v.len() == 2 { return; }
    bootstrap_step(fs, bytes, files, p, 1, 2);
    assert_seqs_equal!(values(v[2].active.vm.stack), seq![3u64, 3u64]);
    assert(v[2].active.kind(fs) == Kind::Op(10));
    if v.len() == 3 { return; }
    bootstrap_step(fs, bytes, files, p, 2, 3);
    let test = v[3].active.vm.stack.last();
    assert(test.value == 1);
    assert(v[3].active.kind(fs) is If);
    if v.len() == 4 { return; }
    bootstrap_step(fs, bytes, files, p, 3, 7);
    assert(v[4].active.kind(fs) == Kind::Local(crate::control::Local::Push(handle)));
    if v.len() == 5 { return; }
    bootstrap_step(fs, bytes, files, p, 4, 8);
    assert(v[5].active.kind(fs) == Kind::Call(child));
    assert_seqs_equal!(v[5].active.vm.stack, seq![crate::control::ReplayWord {value: handle, origin: None}]);
    if v.len() == 6 { return; }
    bootstrap_step(fs, bytes, files, p, 5, 9);
    assert(visit(fs, bytes, files, p, 5));
    assert(visit(fs, bytes, files, p, 6));
    assert(v[5].call(fs, v[6]));
    let w = v[6].active;
    assert(procedure::entered(fs, id, child, v[5].active.vm, w.vm, w.slots));
    assert(procedure::valid_function(fs, PRIMITIVES@, child as int));
    assert(w.slots.len() >= 1);
    assert(w.vm.frame.base == 0);
    assert(w.slots[0] == v[5].active.vm.stack[0]);
    assert_seqs_equal!(v[3].active.vm.stack, seq![test]);
    assert_seqs_equal!(v[6].callers, seq![v[5].active]);
}

/// A successful call by the root may have arbitrary nested calls.
/// Its matching continuation is the final return, not an inner return.
pub open spec fn bootstrap_return(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    p: DrivePath) -> bool {
    forall |child: usize, handle: u64| #[trigger] bootstrap_branch(fs, child, handle) ==> {
        let n = p.v.len()-1;
        &&& bootstrap_entry(fs, bytes, files, p, child, handle)
        &&& flow::paired(fs, p, 5, n)
        &&& p.v[n].active.vm.frame.pc == 6 && p.v[n].active.kind(fs) == Kind::Return
        &&& p.v[n-1].active.id == child && p.v[n-1].active.vm.stack == p.v[n].active.vm.stack
        &&& p.v[n-1].active.vm.fuel == p.v[n].active.vm.fuel
    }
}

#[verifier::spinoff_prover]
proof fn bootstrap_complete(fs: Seq<Function>, bytes: Seq<u8>, files: Output, p: DrivePath)
    requires p.start.initial(fs, bytes, p.budget), p.start.starts(fs, p.v, p.seg),
        record_run(fs, bytes, p.v, p.seg), projected(fs, bytes, files, p),
        p.v.last().callers.len() == 0,
        matches!(p.v.last().active.kind(fs), Kind::Return | Kind::Finish),
    ensures bootstrap_return(fs, bytes, files, p),
{
    let v = p.v;
    let n = v.len()-1;
    assert forall |child: usize, handle: u64| #[trigger] bootstrap_branch(fs, child, handle) implies
        bootstrap_entry(fs, bytes, files, p, child, handle) && flow::paired(fs, p, 5, n)
        && v[n].active.vm.frame.pc == 6 && v[n].active.kind(fs) == Kind::Return
        && v[n-1].active.id == child && v[n-1].active.vm.stack == v[n].active.vm.stack
        && v[n-1].active.vm.fuel == v[n].active.vm.fuel by {
        bootstrap_enter(fs, bytes, files, p, child, handle);
        assert(v[5].active.kind(fs) == Kind::Call(child));
        let j = flow::match_call(fs, bytes, files, p, 5);
        assert(v[j].active.kind(fs) == Kind::Return);
        if j < n {
            assert(visit(fs, bytes, files, p, j));
            assert(v[j].resume(fs, v[j+1]));
            assert(false);
        }
    }
}

/// The root returns one word. A nonzero word takes precedence over
/// sealing, even when execution already produced both requested files.
pub open spec fn root_outcome(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    path: DrivePath, end: ReplayStart, result: Result<Option<Seal>, procedure::FinishFault>) -> bool {
    let last = path.v.last();
    let a = last.active;
    let n = path.v.len()-1;
    let s = path.seg.last();
    let word = a.vm.stack[0].value;
    &&& path.start.initial(fs, bytes, path.budget) && path.start.starts(fs, path.v, path.seg)
    &&& record_run(fs, bytes, path.v, path.seg) && projected(fs, bytes, files, path)
    &&& visit(fs, bytes, files, path, n)
    &&& bootstrap_return(fs, bytes, files, path)
    &&& a.id == path.start.id && a.id == end.id && last.callers.len() == 0
    &&& matches!(a.kind(fs), Kind::Return | Kind::Finish)
    &&& a.vm.frame == end.frame && a.vm.frame.base == 0 && a.vm.frame.depth == 1
    &&& a.vm.stack.len() == 1 && end.stack@ == a.vm.stack && end.fuel == a.vm.fuel
    &&& last.files == end.files.view() && last.heaps.len() > 0 && last.heaps.last() == end.heap
    &&& 3 + crate::front_guard::vm_spent(fs, path.v, n as nat) + end.fuel == path.budget
    &&& procedure::completed(end.stack@, &s, &end.segment, result)
    &&& match result {
        Ok(seal) => word == 0 && (seal.is_some() == (s.nodes().len() > 0)),
        Err(procedure::FinishFault::Nonzero(value)) =>
            value == word && word != 0 && s == end.segment,
        Err(procedure::FinishFault::Seal(e)) =>
            word == 0 && s.nodes().len() > 0 && s.sealed(&end.segment, Err(e)),
        Err(procedure::FinishFault::Stack) => false,
    }
}

#[verifier::spinoff_prover]
proof fn prove_root_outcome(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    path: DrivePath, end: ReplayStart, result: Result<Option<Seal>, procedure::FinishFault>)
    requires
        indexed(fs, bytes, files), record_run(fs, bytes, path.v, path.seg),
        path.start.initial(fs, bytes, path.budget), path.start.starts(fs, path.v, path.seg),
        path.v.last().callers.len() == 0,
        path.v.last().active.id == end.id, end.id == path.start.id,
        matches!(path.v.last().active.kind(fs), Kind::Return | Kind::Finish),
        path.v.last().active.vm.frame == end.frame, path.v.last().active.vm.stack == end.stack@,
        end.stack@.len() == 1, path.v.last().active.vm.fuel == end.fuel,
        path.v.last().files == end.files.view(), path.v.last().heaps.len() > 0,
        path.v.last().heaps.last() == end.heap,
        procedure::completed(end.stack@, &path.seg.last(), &end.segment, result),
    ensures root_outcome(fs, bytes, files, path, end, result),
{
    project(fs, bytes, files, path);
    let n = path.v.len()-1;
    assert(visit(fs, bytes, files, path, n));
    assert(prefix_bound(fs, bytes, path, n as nat));
    bootstrap_complete(fs, bytes, files, path);
}

/// This is the part of the mode-3 prefix actually reached. No successor
/// is required at the faulting instruction.
pub open spec fn bootstrap_head(p: DrivePath, handle: u64) -> bool {
    let v = p.v;
    &&& bootstrap_prefix(p, 0, 0)
    &&& 1 < v.len() ==> bootstrap_prefix(p, 1, 2) && values(v[1].active.vm.stack) == seq![3u64]
    &&& 2 < v.len() ==> bootstrap_prefix(p, 2, 3) && values(v[2].active.vm.stack) == seq![3u64, 3u64]
    &&& 3 < v.len() ==> bootstrap_prefix(p, 3, 7)
        && v[3].active.vm.stack.len() == 1 && v[3].active.vm.stack.last().value == 1
    &&& 4 < v.len() ==> bootstrap_prefix(p, 4, 8) && v[4].active.vm.stack.len() == 0
    &&& 5 < v.len() ==> bootstrap_prefix(p, 5, 9)
        && v[5].active.vm.stack == seq![crate::control::ReplayWord { value: handle, origin: None }]
}

/// An instruction fault cannot follow the root's return. Once its first
/// call has started the root must still be saved at the point of failure.
pub open spec fn bootstrap_fault(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    p: DrivePath, end: Stopped, fault: DriveFault) -> bool {
    forall |child: usize, handle: u64| #[trigger] bootstrap_branch(fs, child, handle)
        ==> fault_at_call(fs, bytes, files, p, end, fault, child, handle)
}

pub open spec fn fault_at_call(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    p: DrivePath, end: Stopped, fault: DriveFault, child: usize, handle: u64) -> bool {
    let v = p.v;
    let q = v.last();
    let n = v.len()-1;
    &&& bootstrap_head(p, handle)
    &&& if n < 6 {
        &&& q.callers.len() == 0 && q.active.id == p.start.id && q.active.vm.frame.pc == n
        &&& n == 5 ==> {
            &&& fault == DriveFault::Enter(p.start.id, fs.last().code@[5].pos,
                Some(crate::control::Fault::Fuel))
            &&& p.budget == 12 && q.active.vm.fuel == 0 && end.fuel == 0
            &&& end.stack == q.active.vm.stack && end.stack.len() == 1
            &&& end.stack[0].value == handle && end.stack[0].origin is None
            &&& end.heap == p.start.heap && end.files == p.start.files.view()
            &&& end.segment == p.seg[5]
        }
    } else {
        &&& bootstrap_entry(fs, bytes, files, p, child, handle)
        &&& forall |i: int| 6 <= i <= n ==> {
            &&& (#[trigger] v[i]).callers.len() > 0
            &&& v[i].callers[0] == v[5].active
        }
    }
}

/// The mode-3 root returns immediately after its call. Popping its last
/// saved frame would therefore end the run, not lead to an instruction fault.
#[verifier::spinoff_prover]
proof fn pending_root(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    p: DrivePath, end: Stopped, fault: DriveFault, child: usize, handle: u64, i: int)
    requires p.failed(fs, bytes, end, fault), projected(fs, bytes, files, p),
        bootstrap_branch(fs, child, handle), bootstrap_entry(fs, bytes, files, p, child, handle),
        6 <= i < p.v.len(),
    ensures p.v[i].callers.len() > 0, p.v[i].callers[0] == p.v[5].active,
    decreases i,
{
    let v = p.v;
    if i == 6 { return; }
    pending_root(fs, bytes, files, p, end, fault, child, handle, i-1);
    let q = v[i-1];
    let r = v[i];
    let root = v[5].active;
    assert(visit(fs, bytes, files, p, i-1));
    match q.active.kind(fs) {
        Kind::Call(_) => { assert(r.callers == q.callers.push(q.active)); },
        Kind::Return | Kind::Finish => {
            assert(r.callers == q.callers.drop_last());
            if q.callers.len() == 1 {
                assert(q.callers.last() == root);
                assert(root.kind(fs) == Kind::Call(child));
                assert(r.active.vm.frame.pc == 6 && r.active.id == p.start.id);
                assert(r.active.kind(fs) == Kind::Return);
                if i+1 < v.len() {
                    assert(visit(fs, bytes, files, p, i));
                    assert(r.resume(fs, v[i+1]));
                } else {
                    assert(r == v.last());
                    match fault {
                        DriveFault::Enter(_, _, Some(_)) => {},
                        DriveFault::Data(_, _, _) => {},
                        DriveFault::Control(_, _, _, _, _) => {},
                        _ => {},
                    }
                }
                assert(false);
            }
        },
        _ => { assert(q.callers == r.callers); },
    }
}

#[verifier::spinoff_prover]
proof fn bootstrap_stopped(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    p: DrivePath, end: Stopped, fault: DriveFault)
    requires p.failed(fs, bytes, end, fault), projected(fs, bytes, files, p),
        entry_stop(fs, bytes, files, p, end, fault),
    ensures bootstrap_fault(fs, bytes, files, p, end, fault),
{
    let v = p.v;
    let n = v.len()-1;
    let q = v.last();
    assert forall |child: usize, handle: u64| #[trigger] bootstrap_branch(fs, child, handle)
        implies fault_at_call(fs, bytes, files, p, end, fault, child, handle) by {
        bootstrap_enter(fs, bytes, files, p, child, handle);
        if n < 6 {
            assert(0 <= n);
            assert(q.callers.len() == 0 && q.active.vm.frame.pc == n);
            if n == 5 {
                let a = q.active.vm;
                assert(q.active.kind(fs) == Kind::Call(child));
                assert(child < p.start.id);
                assert(crate::control::shared_call_allowed(p.start.id, child, 1,
                    a.frame.depth, a.frame.base, a.stack.len()));
                assert(a.fuel < 1);
                assert_seqs_equal!(end.stack, a.stack);
            }
        } else {
            assert forall |i: int| 6 <= i <= n implies {
                &&& (#[trigger] v[i]).callers.len() > 0
                &&& v[i].callers[0] == v[5].active
            } by {
                pending_root(fs, bytes, files, p, end, fault, child, handle, i);
            }
        }
    }
}

/// Consume the very witness returned by drive_failed. The active frame
/// in a nested instruction error differs from the restored root frame.
pub open spec fn failed_outcome(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    start: ReplayStart, end: ReplayStart, budget: usize, fault: DriveFault, before: Option<usize>) -> bool {
    let state = Stopped { stack: end.stack@, fuel: end.fuel, heap: end.heap,
        segment: end.segment, files: end.files.view() };
    match fault {
        DriveFault::Finish(f) => before.is_none() && exists |p: DrivePath|
            #[trigger] root_outcome(fs, bytes, files, p, end, Err(f))
            && p.start == start && p.budget == budget,
        _ => exists |p: DrivePath| #[trigger] p.failed(fs, bytes, state, fault)
            && before == Some(p.v.last().active.vm.fuel)
            && p.start == start && p.budget == budget
            && projected(fs, bytes, files, p)
            && instruction_stop(fs, bytes, files, p, state, fault),
    }
}

#[verifier::spinoff_prover]
proof fn prove_failed_outcome(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    start: ReplayStart, end: ReplayStart, budget: usize, fault: DriveFault, before: Option<usize>)
    requires indexed(fs, bytes, files),
        crate::front_guard::drive_failed_at(&start, &end, fs, bytes, budget, fault, before),
    ensures failed_outcome(fs, bytes, files, start, end, budget, fault, before),
{
    let state = Stopped { stack: end.stack@, fuel: end.fuel, heap: end.heap,
        segment: end.segment, files: end.files.view() };
    if let DriveFault::Finish(f) = fault {
        let p = choose |p: DrivePath| {
            let q = p.v.last();
            &&& p.start == start && p.budget == budget
            &&& start.initial(fs, bytes, budget) && start.starts(fs, p.v, p.seg)
            &&& #[trigger] record_run(fs, bytes, p.v, p.seg)
            &&& q.callers.len() == 0 && q.active.id == end.id
            &&& matches!(q.active.kind(fs), Kind::Return | Kind::Finish)
            &&& q.active.vm.frame == end.frame && q.active.vm.stack == end.stack@
            &&& end.stack@.len() == 1 && q.active.vm.fuel == end.fuel
            &&& q.files == end.files.view() && q.heaps.len() > 0 && q.heaps.last() == end.heap
            &&& procedure::completed(end.stack@, &p.seg.last(), &end.segment, Err(f))
        };
        prove_root_outcome(fs, bytes, files, p, end, Err(f));
    } else {
        let p = choose |p: DrivePath| #[trigger] p.failed(fs, bytes, state, fault)
            && p.start == start && p.budget == budget
            && before == Some(p.v.last().active.vm.fuel);
        project(fs, bytes, files, p);
        stopped_instruction(fs, bytes, files, p, state, fault);
    }
}

pub open spec fn audited(fs: Seq<Function>, bytes: Seq<u8>, rust: Seq<u8>, split: usize,
    nodes: Seq<u8>, budget: usize, root: ReplayStart, seal: Option<Seal>) -> bool {
    let files = Output { rust: rust.skip(split as int), nodes };
    &&& split <= rust.len()
    &&& root.files.view().rust == Some(rust) && root.files.view().nodes == Some(nodes)
    &&& encoded(fs, bytes, files.rust, files.nodes) && indexed(fs, bytes, files)
    &&& exists |path: DrivePath| #[trigger] drive_delivered(path, &root, fs, bytes, seal)
        && path.budget == budget && root_outcome(fs, bytes, files, path, root, Ok(seal))
}
}

pub enum AuditError {
    Marker,
    Binding(BindingFault),
    Start(StartFault),
    Drive(DriveFault, crate::buffer_rules::ReplayHeap, usize, Option<usize>),
    Files(crate::procedure::ReplayOutputs),
}

#[cfg(verus_keep_ghost)]
verus! {
pub enum SavedDiscrepancy {
    RustMissing,
    RustBytes,
    NodesMissing,
    NodesBytes,
}

/// The first discrepancy in the order used by the file audit.
pub open spec fn first_saved_discrepancy(saved: crate::procedure::ReplayFiles,
    rust: Seq<u8>, nodes: Seq<u8>) -> Option<SavedDiscrepancy> {
    if saved.rust.is_none() {
        Some(SavedDiscrepancy::RustMissing)
    } else if saved.rust != Some(rust) {
        Some(SavedDiscrepancy::RustBytes)
    } else if saved.nodes.is_none() {
        Some(SavedDiscrepancy::NodesMissing)
    } else if saved.nodes != Some(nodes) {
        Some(SavedDiscrepancy::NodesBytes)
    } else {
        None
    }
}

/// Projection applies to the actual prefix in drive_failed, including the
/// last fetched instruction. A failed attempt does not append an edge.
pub open spec fn rejected(fs: Seq<Function>, bytes: Seq<u8>, rust: Seq<u8>, split: usize,
    nodes: Seq<u8>, budget: usize, error: AuditError) -> bool {
    let files = Output { rust: rust.skip(split as int), nodes };
    let bound = encoded(fs, bytes, files.rust, files.nodes) && indexed(fs, bytes, files);
    &&& (error is Marker) == (split > rust.len())
    &&& match error {
        AuditError::Marker => true,
        AuditError::Binding(e) => match e {
            BindingFault::Nodes(expected) => expected@ != nodes,
            BindingFault::Rust(expected) => expected@ != files.rust && encoded(fs, bytes, expected@, nodes),
            BindingFault::Render(_) => true,
        },
        AuditError::Start(e) => bound && match e {
            StartFault::Control(id, pc) => id < fs.len() && pc <= fs[id as int].code@.len(),
            StartFault::Heap(fault) => crate::procedure::valid_program(fs, crate::procedure::PRIMITIVES@)
                && fault == crate::buffer_rules::HeapFault::Cells
                && bytes.len() > crate::buffer_rules::MEMORY_BYTES / crate::buffer_rules::WORD_BYTES,
            StartFault::Fuel => crate::procedure::valid_program(fs, crate::procedure::PRIMITIVES@)
                && budget < 3
                && bytes.len() <= crate::buffer_rules::MEMORY_BYTES / crate::buffer_rules::WORD_BYTES,
        },
        AuditError::Drive(fault, heap, number, before) => {
            &&& bound
            &&& exists |start: ReplayStart, end: ReplayStart|
                #[trigger] crate::front_guard::drive_failed_at(&start, &end, fs, bytes, budget, fault, before)
                && start.initial(fs, bytes, budget) && end.heap == heap && end.segment.number() == number
                && failed_outcome(fs, bytes, files, start, end, budget, fault, before)
            &&& forall |path: DrivePath| #[trigger] record_run(fs, bytes, path.v, path.seg)
                ==> projected(fs, bytes, files, path)
            &&& forall |path: DrivePath, end: Stopped| #[trigger] path.failed(fs, bytes, end, fault)
                ==> instruction_stop(fs, bytes, files, path, end, fault)
        },
        AuditError::Files(saved) => {
            &&& bound
            &&& saved.view().rust != Some(rust) || saved.view().nodes != Some(nodes)
            &&& exists |path: DrivePath, end: ReplayStart, seal: Option<Seal>|
                #[trigger] drive_delivered(path, &end, fs, bytes, seal)
                && path.budget == budget && root_outcome(fs, bytes, files, path, end, Ok(seal))
                && end.files == saved
        },
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
#[verifier::spinoff_prover]
proof fn project_failed_audit(fs: Seq<Function>, bytes: Seq<u8>, rust: Seq<u8>,
    split: usize, nodes: Seq<u8>, budget: usize, start: ReplayStart, end: ReplayStart,
    fault: DriveFault, before: Option<usize>)
    requires split <= rust.len(),
        encoded(fs, bytes, rust.skip(split as int), nodes),
        indexed(fs, bytes, Output { rust: rust.skip(split as int), nodes }),
        start.initial(fs, bytes, budget),
        crate::front_guard::drive_failed_at(&start, &end, fs, bytes, budget, fault, before),
    ensures rejected(fs, bytes, rust, split, nodes, budget,
        AuditError::Drive(fault, end.heap, end.segment.number(), before)),
{
    let files = Output { rust: rust.skip(split as int), nodes };
    prove_failed_outcome(fs, bytes, files, start, end, budget, fault, before);
    assert forall |path: DrivePath| #[trigger] record_run(fs, bytes, path.v, path.seg)
        implies projected(fs, bytes, files, path) by {
        project(fs, bytes, files, path);
    }
    assert forall |path: DrivePath, state: Stopped| #[trigger] path.failed(fs, bytes, state, fault)
        implies instruction_stop(fs, bytes, files, path, state, fault) by {
        stopped_instruction(fs, bytes, files, path, state, fault);
    }
}
}

/// Accept the original two artifacts only after the same decoded program
/// has executed to completion and saved both files, including the prelude.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures match out {
        Ok((root, seal)) => audited(fs@, bytes@, rust@, split, nodes@, budget, root, seal),
        Err(e) => rejected(fs@, bytes@, rust@, split, nodes@, budget, e),
    }
))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
pub fn audit<O: ReplayObserver>(fs: &[Function], bytes: &[u8], limit: usize, rust: &[u8],
    split: usize, nodes: &[u8], budget: usize, observe: &mut O)
    -> Result<(ReplayStart, Option<Seal>), AuditError>
{
    use crate::audit_rules::first_difference;
    if split > rust.len() { return Err(AuditError::Marker); }
    let user = &rust[split..];
    if let Err(e) = check(fs, bytes, limit, user, nodes) {
        return Err(AuditError::Binding(e));
    }
    let mut root = match crate::procedure::begin_replay(fs, bytes, budget) {
        Ok(r) => r,
        Err(e) => return Err(AuditError::Start(e)),
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = root; }
    let seal = match crate::front_guard::drive_replay_with_fault_fuel(fs, bytes, budget, &mut root, observe) {
        Ok(s) => s,
        Err((e, before)) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                project_failed_audit(fs@, bytes@, rust@, split, nodes@, budget, start, root, e, before);
            }
            return Err(AuditError::Drive(e, root.heap, root.segment.ordinal(), before));
        },
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        let path = choose |path: DrivePath| #[trigger] drive_delivered(path, &root, fs@, bytes@, seal)
            && path.start == start && path.budget == budget;
        prove_root_outcome(fs@, bytes@, Output { rust: user@, nodes: nodes@ }, path, root, Ok(seal));
    }
    let Some(ref r) = root.files.rust else { return Err(AuditError::Files(root.files)); };
    if first_difference(r, rust).is_some() { return Err(AuditError::Files(root.files)); }
    let Some(ref n) = root.files.nodes else { return Err(AuditError::Files(root.files)); };
    if first_difference(n, nodes).is_some() { return Err(AuditError::Files(root.files)); }
    Ok((root, seal))
}

pub enum RuntimeAuditError<E> {
    Core(AuditError),
    Runtime(E),
    Run(RuntimeRun, usize),
}

/// The run bytes produced after checking the earlier runtime sections.
pub struct RuntimeRun {
    pub line: usize,
    pub start: usize,
    pub bytes: Vec<u8>,
}

#[cfg(verus_keep_ghost)]
verus! {
/// Bind the compared methods, publication and launch to the same prefix
/// which will subsequently be compared with the returned run.
pub open spec fn prepared_runtime_sections(
    prefix: Seq<u8>, run: RuntimeRun, marks: Seq<crate::audit_rules::RuntimeMark>,
    methods: Seq<String>, publication: Seq<u8>, launch: Seq<u8>,
) -> bool {
    let publish_start = crate::audit_rules::runtime_method_boundary(prefix, marks, 14);
    let launch_start = publish_start + publication.len();
    &&& crate::audit_rules::checked_marks(prefix, marks)
    &&& marks.len() == 19 && methods.len() == 14
    &&& forall |i: int| 0 <= i < 14 ==>
        #[trigger] crate::audit_rules::runtime_method_matched(prefix, marks, methods, i)
    &&& 0 <= publish_start <= launch_start <= run.start <= prefix.len()
    &&& prefix.subrange(publish_start, launch_start) == publication
    &&& prefix.subrange(launch_start, run.start as int) == launch
}

/// Connect the selected section bytes to the host projections that supplied them.
#[verifier::prophetic]
pub open spec fn runtime_prepared<'a, E, A, P>(
    prefix: Seq<u8>, run: RuntimeRun, approve: A, project: P,
) -> bool
where
    A: FnOnce(&'a [u8], (usize, usize), &[RuntimeMark]) -> Result<[String; 14], E>,
    P: FnOnce() -> Result<(String, String), E>,
{
    exists |input: &'a [u8], reference: (usize, usize), marks: &[RuntimeMark],
            methods: [String; 14], startup: (String, String)|
        #[trigger] approve.ensures((input, reference, marks), Ok(methods))
        && #[trigger] project.ensures((), Ok(startup))
        && input@ == prefix
        && prepared_runtime_sections(prefix, run, marks@, methods@,
            encode_utf8(startup.0@), encode_utf8(startup.1@))
        && crate::audit_rules::native_entry_projected(encode_utf8(startup.1@), run.bytes@)
}

/// Identify the original constructor projection on the startup sections
/// compared in this prefix.
#[verifier::prophetic]
#[verifier::opaque]
pub open spec fn runtime_constructor_projected<E, P, F>(
    prefix: Seq<u8>, run: RuntimeRun, project: P, make_run: F,
) -> bool
where
    P: FnOnce() -> Result<(String, String), E>,
    F: FnOnce(usize, &str, &str) -> Result<(usize, Vec<u8>), E>,
{
    exists |marks: Seq<RuntimeMark>, startup: (String, String), publication: &str, launch: &str| {
        let publish_start = crate::audit_rules::runtime_method_boundary(prefix, marks, 14);
        let launch_start = publish_start + encode_utf8(publication@).len();
        &&& crate::audit_rules::checked_marks(prefix, marks) && marks.len() == 19
        &&& #[trigger] project.ensures((), Ok(startup))
        &&& publication@ == startup.0@ && launch@ == startup.1@
        &&& 0 <= publish_start <= launch_start <= run.start <= prefix.len()
        &&& prefix.subrange(publish_start, launch_start) == encode_utf8(publication@)
        &&& prefix.subrange(launch_start, run.start as int) == encode_utf8(launch@)
        &&& #[trigger] make_run.ensures((marks[18].line, publication, launch), Ok((run.line, run.bytes)))
    }
}

// Use the renderer's first live instruction interval rather than a
// second spelling of the generated Op27 line.
pub open spec fn native_first_op27_source(
    fs: Seq<Function>, bytes: Seq<u8>, rust: Seq<u8>, split: usize, nodes: Seq<u8>, id: usize,
) -> bool {
    let files = Output { rust: rust.skip(split as int), nodes };
    let f = fs[id as int];
    &&& id < fs.len() && split <= rust.len()
    &&& exists |p: Positions| {
        &&& #[trigger] p.located(fs, bytes, id, files)
        &&& f.args == 0 && f.code@.len() > 0 && f.code@[0].kind == Kind::Op(27) ==> {
            let head = split as int + p.before.rust.len();
            let pc0 = split as int + p.at[0].out.rust.len();
            let pc1 = split as int + p.at[1].out.rust.len();
            &&& split <= head < pc0 < pc1 <= rust.len()
            &&& p.at[0].live && p.emit[0]
            &&& rust.subrange(head, pc0) == header(id, f)
            &&& rust.subrange(pc0, pc1) == statement::rust_line(f.code@[0], bytes, true)
        }
    }
}

#[verifier::spinoff_prover]
proof fn prove_native_first_op27_source(
    fs: Seq<Function>, bytes: Seq<u8>, rust: Seq<u8>, split: usize, nodes: Seq<u8>, id: usize,
)
    requires id < fs.len(), split <= rust.len(),
        has_positions(fs, bytes, Output { rust: rust.skip(split as int), nodes }, id),
    ensures native_first_op27_source(fs, bytes, rust, split, nodes, id),
{
    let files = Output { rust: rust.skip(split as int), nodes };
    let p = choose |p: Positions| #[trigger] p.located(fs, bytes, id, files);
    let f = fs[id as int];
    if f.args == 0 && f.code@.len() > 0 && f.code@[0].kind == Kind::Op(27) {
        let first = p.at[0];
        let next = p.at[1];
        let head = p.before.rust.len() as int;
        let pc0 = first.out.rust.len() as int;
        let pc1 = next.out.rust.len() as int;
        let op = f.code@[0];
        assert(pops(0, 0) == Seq::<u8>::empty());
        assert(first.out.rust == p.before.rust + header(id, f));
        assert(first.live);
        assert(interval(first, op, bytes, p.emit[0], next, files));
        assert(flow::step(first.blocks, first.live, op.kind, next.blocks, p.emit[0], next.live));
        assert(p.emit[0]);
        let text = statement::rust_line(op, bytes, true);
        assert(next.out.rust == first.out.rust + text);
        assert(header(id, f).len() > 0 && text.len() > 0);
        assert(0 <= head < pc0 < pc1 <= files.rust.len());
        assert(files.rust.subrange(head, pc0) == header(id, f));
        assert(files.rust.subrange(pc0, pc1) == text);
        assert_seqs_equal!(rust.subrange(split + head, split + pc0), files.rust.subrange(head, pc0));
        assert_seqs_equal!(rust.subrange(split + pc0, split + pc1), files.rust.subrange(pc0, pc1));
    }
    assert(native_first_op27_source(fs, bytes, rust, split, nodes, id));
}

/// The original run projection, its two call lines in the audited Rust
/// artifact, and the indexed root named by that artifact's main.
#[verifier::prophetic]
#[verifier::opaque]
pub open spec fn audited_native_entry<'a, E, A, P>(
    fs: Seq<Function>, bytes: Seq<u8>, rust: Seq<u8>, split: usize, nodes: Seq<u8>,
    id: usize, run: RuntimeRun, approve: A, project: P,
) -> bool
where
    A: FnOnce(&'a [u8], (usize, usize), &[RuntimeMark]) -> Result<[String; 14], E>,
    P: FnOnce() -> Result<(String, String), E>,
{
    use crate::audit_rules::{native_entry_shape, runtime_method_boundary, ENTRY_CALL, LAUNCH_CALL};
    use vstd::string::StringSliceAdditionalSpecFns;

    let prefix = rust.take(split as int);
    let files = Output { rust: rust.skip(split as int), nodes };
    let main = entry((id + 1) as nat);
    &&& run.start <= split <= rust.len()
    &&& rust.subrange(run.start as int, split as int) == run.bytes@
    &&& id + 1 == fs.len() && native_first_op27_source(fs, bytes, rust, split, nodes, id)
    &&& main.len() <= files.rust.len() && rust.skip(rust.len() - main.len()) == main
    &&& exists |input: &'a [u8], reference: (usize, usize), marks: &[RuntimeMark],
        methods: [String; 14], startup: (String, String), calls: (usize, usize)| {
        let publication = encode_utf8(startup.0@);
        let launch = encode_utf8(startup.1@);
        let begin = runtime_method_boundary(prefix, marks@, 14) + publication.len();
        let entry_at = begin + calls.0;
        let launch_at = run.start + calls.1;
        let entry_line = ENTRY_CALL.spec_bytes();
        let launch_line = LAUNCH_CALL.spec_bytes();
        &&& #[trigger] approve.ensures((input, reference, marks), Ok(methods))
        &&& #[trigger] project.ensures((), Ok(startup))
        &&& input@ == prefix
        &&& prepared_runtime_sections(prefix, run, marks@, methods@, publication, launch)
        &&& 0 <= begin <= run.start
        &&& rust.subrange(begin, run.start as int) == launch
        &&& #[trigger] native_entry_shape(encode_utf8(startup.1@), run.bytes@, calls.0 as int, calls.1 as int)
        &&& rust.subrange(entry_at, entry_at + entry_line.len()) == entry_line
        &&& rust.subrange(launch_at, launch_at + launch_line.len()) == launch_line
    }
}

// Lift the exact bytes of a section's checked line to the artifact.
proof fn native_entry_line_in_artifact(rust: Seq<u8>, begin: int, end: int, line: Seq<u8>, at: int)
    requires 0 <= begin <= end <= rust.len(),
        crate::audit_rules::runtime_line_at(rust.subrange(begin, end), line, at),
    ensures rust.subrange(begin + at, begin + at + line.len()) == line,
{
    let section = rust.subrange(begin, end);
    assert(rust.subrange(begin + at, begin + at + line.len()) =~= section.subrange(at, at + line.len()));
}

#[verifier::spinoff_prover]
proof fn native_entry_indexed_tail(
    fs: Seq<Function>, bytes: Seq<u8>, rust: Seq<u8>, split: usize, nodes: Seq<u8>,
    budget: usize, root: ReplayStart, seal: Option<Seal>,
)
    requires fs.len() <= usize::MAX, audited(fs, bytes, rust, split, nodes, budget, root, seal),
    ensures ({
        let main = entry((root.id + 1) as nat);
        &&& root.id + 1 == fs.len()
        &&& has_positions(fs, bytes, Output { rust: rust.skip(split as int), nodes }, root.id)
        &&& main.len() <= rust.len() - split
        &&& rust.skip(rust.len() - main.len()) == main
    }),
{
    let files = Output { rust: rust.skip(split as int), nodes };
    let path = choose |path: DrivePath| #[trigger] drive_delivered(path, &root, fs, bytes, seal)
        && path.budget == budget && root_outcome(fs, bytes, files, path, root, Ok(seal));
    assert(path.start.initial(fs, bytes, path.budget) && path.start.id == root.id);
    indexed_root(fs, bytes, files, root.id);
    let main = entry(fs.len());
    let part = choose |p: Output| #[trigger] functions(fs, bytes, fs.len(), p)
        && files.rust == p.rust + main && files.nodes == p.nodes;
    assert(files.rust.len() == part.rust.len() + main.len());
    assert(main.len() <= files.rust.len());
    assert(files.rust.skip(files.rust.len() - main.len()) =~= rust.skip(rust.len() - main.len()));
}

#[verifier::spinoff_prover]
proof fn prove_audited_native_entry<'a, E, A, P>(
    fs: Seq<Function>, bytes: Seq<u8>, rust: Seq<u8>, split: usize, nodes: Seq<u8>,
    budget: usize, root: ReplayStart, seal: Option<Seal>, run: RuntimeRun, approve: A, project: P,
)
where
    A: FnOnce(&'a [u8], (usize, usize), &[RuntimeMark]) -> Result<[String; 14], E>,
    P: FnOnce() -> Result<(String, String), E>,
    requires fs.len() <= usize::MAX, audited(fs, bytes, rust, split, nodes, budget, root, seal),
        runtime_prepared(rust.take(split as int), run, approve, project), run.start <= split,
        rust.subrange(run.start as int, split as int) == run.bytes@,
    ensures audited_native_entry(fs, bytes, rust, split, nodes, root.id, run, approve, project),
{
    use crate::audit_rules::{native_entry_projected, native_entry_shape, runtime_method_boundary, ENTRY_CALL, LAUNCH_CALL};
    use vstd::string::StringSliceAdditionalSpecFns;

    native_entry_indexed_tail(fs, bytes, rust, split, nodes, budget, root, seal);
    prove_native_first_op27_source(fs, bytes, rust, split, nodes, root.id);
    let prefix = rust.take(split as int);
    let (input, reference, marks, methods, startup) = choose |
        input: &'a [u8], reference: (usize, usize), marks: &[RuntimeMark],
        methods: [String; 14], startup: (String, String)|
        #[trigger] approve.ensures((input, reference, marks), Ok(methods))
        && #[trigger] project.ensures((), Ok(startup))
        && input@ == prefix
        && prepared_runtime_sections(prefix, run, marks@, methods@,
            encode_utf8(startup.0@), encode_utf8(startup.1@))
        && native_entry_projected(encode_utf8(startup.1@), run.bytes@);
    let publication = encode_utf8(startup.0@);
    let launch = encode_utf8(startup.1@);
    let begin = runtime_method_boundary(prefix, marks@, 14) + publication.len();
    let calls = choose |pair: (usize, usize)| #[trigger]
        native_entry_shape(launch, run.bytes@, pair.0 as int, pair.1 as int);
    assert(rust.subrange(begin, run.start as int) =~= prefix.subrange(begin, run.start as int));
    native_entry_line_in_artifact(rust, begin, run.start as int, ENTRY_CALL.spec_bytes(), calls.0 as int);
    native_entry_line_in_artifact(rust, run.start as int, split as int, LAUNCH_CALL.spec_bytes(), calls.1 as int);
    reveal(audited_native_entry);
    assert(audited_native_entry(fs, bytes, rust, split, nodes, root.id, run, approve, project));
}


#[verifier::spinoff_prover]
proof fn audited_native_entry_witness<'a, E, A, P>(
    fs: Seq<Function>, bytes: Seq<u8>, rust: Seq<u8>, split: usize, nodes: Seq<u8>,
    budget: usize, root: ReplayStart, seal: Option<Seal>, run: RuntimeRun, approve: A, project: P,
)
where
    A: FnOnce(&'a [u8], (usize, usize), &[RuntimeMark]) -> Result<[String; 14], E>,
    P: FnOnce() -> Result<(String, String), E>,
    requires fs.len() <= usize::MAX, audited(fs, bytes, rust, split, nodes, budget, root, seal),
        runtime_prepared(rust.take(split as int), run, approve, project),
        run.start <= split && rust.subrange(run.start as int, split as int) == run.bytes@,
    ensures audited_native_entry(fs, bytes, rust, split, nodes, root.id, run, approve, project),
        audited_native_load_sites(rust, split, run, approve, project),
{
    prove_audited_native_entry(fs, bytes, rust, split, nodes, budget, root, seal, run, approve, project);
    prove_audited_native_load_sites(fs, bytes, rust, split, nodes, root.id, run, approve, project);
}


// The scalar fields are copied by the constructor projection. Require
// their actual initialization as well as the already checked run shape.
pub open spec fn ordinary_native_run_bytes() -> Seq<u8> {
    crate::business_runtime::projected_run_bytes(crate::business_runtime::ordinary_constructor_body())
}

pub open spec fn ordinary_native_initial() -> HStateProjection {
    HStateProjection {
        mode: 0, table: 0, fault: 0, fuel: 0, memory: 0, budget: 0,
        heap: seq![Seq::<u64>::empty()], stack: Seq::empty(),
        files: crate::procedure::ReplayFiles { rust: None, nodes: None },
        bytes: (Seq::empty(), Seq::empty()), pending: Seq::empty(), name: Seq::empty(),
    }
}

pub open spec fn native_read_projection(
    before: HStateProjection, dst: int, bytes: Seq<u8>,
) -> HStateProjection {
    HStateProjection {
        heap: before.heap.update(dst, before.heap[dst] + Seq::new(bytes.len(), |i: int| bytes[i] as u64)),
        memory: (before.memory as int - 8 * bytes.len()) as u64,
        ..before
    }
}

pub open spec fn native_read_appended(
    before: HStateProjection, after: HStateProjection, dst: int, bytes: Seq<u8>,
) -> bool {
    &&& before.fault == 0 && bytes.len() <= 524288
    &&& 0 < dst < before.heap.len() && 8 * bytes.len() <= before.memory
    &&& after == native_read_projection(before, dst, bytes)
}

pub open spec fn ordinary_native_source_open() -> HStateProjection {
    HStateProjection {
        fuel: 499_999_997, memory: 256_000_000, budget: 50_331_648,
        heap: seq![Seq::<u64>::empty(), Seq::<u64>::empty()],
        ..ordinary_native_initial()
    }
}

pub open spec fn ordinary_native_ready_after_reads(table_after: HStateProjection) -> HStateProjection {
    let empty = Seq::<u64>::empty();
    HStateProjection { heap: table_after.heap.push(empty).push(empty).push(empty), ..table_after }
}

// The two successful reads preserve the borrow. The source gets the
// fresh handle 1. The next fresh handle is also the table's destination;
// only after both reads return does launch make the three empty handles.
#[verifier::opaque]
pub open spec fn ordinary_native_load_states(source: Seq<u8>, table: Seq<u8>)
    -> (HStateProjection, HStateProjection, HStateProjection, HStateProjection)
{
    let empty = Seq::<u64>::empty();
    let read_source = native_read_projection(ordinary_native_source_open(), 1, source);
    let opening_table = HStateProjection { heap: read_source.heap.push(empty), ..read_source };
    let read_table = native_read_projection(opening_table, 2, table);
    (ordinary_native_initial(), read_source, read_table, ordinary_native_ready_after_reads(read_table))
}

// This is the state effect of the already selected mode-zero branch on
// two successful bounded Read returns. Compiler source bytes are absent
// from the state effect.
#[verifier::spinoff_prover]
pub proof fn ordinary_native_load_state_effect(source: Seq<u8>, table: Seq<u8>)
    requires source.len() <= 524288, table.len() <= 524288,
    ensures ({
        let (init, first, second, entry) = ordinary_native_load_states(source, table);
        let empty = Seq::<u64>::empty();
        let source_words = Seq::new(source.len(), |i: int| source[i] as u64);
        let table_words = Seq::new(table.len(), |i: int| table[i] as u64);
        &&& init == ordinary_native_initial()
        &&& first == (HStateProjection {
            fuel: 499_999_997, budget: 50_331_648, heap: seq![empty, source_words],
            memory: (256_000_000 - 8 * source.len()) as u64, ..init
        })
        &&& second == (HStateProjection {
            heap: first.heap.push(table_words),
            memory: (256_000_000 - 8 * (source.len() + table.len())) as u64, ..first
        })
        &&& entry == (HStateProjection { heap: second.heap.push(empty).push(empty).push(empty), ..second })
        &&& entry.heap == seq![empty, source_words, table_words, empty, empty, empty]
        &&& 8 * source.len() <= 256_000_000 && 8 * table.len() <= first.memory
    }),
{
    reveal(ordinary_native_load_states);
    let (init, first, second, entry) = ordinary_native_load_states(source, table);
    let empty = Seq::<u64>::empty();
    let source_words = Seq::new(source.len(), |i: int| source[i] as u64);
    let table_words = Seq::new(table.len(), |i: int| table[i] as u64);
    assert(first.heap =~= seq![empty, source_words]);
    assert(second.heap =~= first.heap.push(table_words));
    assert(entry.heap =~= seq![empty, source_words, table_words, empty, empty, empty]);
}

/// The startup code slices approved by the original production audit.
#[verifier::prophetic]
#[verifier::opaque]
pub open spec fn audited_native_load_sites<'a, E, A, P>(
    rust: Seq<u8>, split: usize, run: RuntimeRun, approve: A, project: P,
) -> bool
where
    A: FnOnce(&'a [u8], (usize, usize), &[RuntimeMark]) -> Result<[String; 14], E>,
    P: FnOnce() -> Result<(String, String), E>,
{
    let prefix = rust.take(split as int);
    exists |input: &'a [u8], reference: (usize, usize), marks: &[RuntimeMark],
            methods: [String; 14], startup: (String, String), ranges: Seq<(int, int)>, parts: Seq<Seq<u8>>| {
            &&& #[trigger] approve.ensures((input, reference, marks), Ok(methods))
            &&& #[trigger] project.ensures((), Ok(startup))
            &&& input@ == prefix
            &&& prepared_runtime_sections(prefix, run, marks@, methods@,
                encode_utf8(startup.0@), encode_utf8(startup.1@))
            &&& crate::audit_rules::native_entry_projected(encode_utf8(startup.1@), run.bytes@)
            &&& ranges.len() == 7 && parts.len() == 7
            &&& #[trigger] ranges[6] == (run.start as int, split as int)
            &&& parts[6] == run.bytes@
            &&& ranges[5].1 == run.start
            &&& (forall |i: int| 0 <= i < 7 ==> ({
                let (begin, end) = #[trigger] ranges[i];
                0 <= begin <= end <= split && rust.subrange(begin, end) == parts[i]
            }))
            &&& (forall |i: int| 0 <= i < 5 ==> ({
                let (begin, end) = #[trigger] ranges[i];
                &&& begin == crate::audit_rules::runtime_method_boundary(prefix, marks@, i+1)
                &&& end == crate::audit_rules::runtime_method_boundary(prefix, marks@, i+2)
                &&& parts[i] == encode_utf8(methods[i+1]@)
            }))
            &&& ranges[5].0 == crate::audit_rules::runtime_method_boundary(prefix, marks@, 14)
                + encode_utf8(startup.0@).len()
            &&& #[trigger] parts[5] == encode_utf8(startup.1@)
        }
}

// Keep the five methods through read_into and both call bodies in the artifact that was
// checked. This proof does not run the constructor or a reader.
#[verifier::spinoff_prover]
proof fn prove_audited_native_load_sites<'a, E, A, P>(
    fs: Seq<Function>, compiler: Seq<u8>, rust: Seq<u8>, split: usize, nodes: Seq<u8>,
    id: usize, run: RuntimeRun, approve: A, project: P,
)
where
    A: FnOnce(&'a [u8], (usize, usize), &[RuntimeMark]) -> Result<[String; 14], E>,
    P: FnOnce() -> Result<(String, String), E>,
    requires audited_native_entry(fs, compiler, rust, split, nodes, id, run, approve, project),
    ensures audited_native_load_sites(rust, split, run, approve, project),
{
    use crate::audit_rules::{native_entry_shape, runtime_method_boundary, runtime_method_matched};
    use vstd::string::StringSliceAdditionalSpecFns;

    reveal(audited_native_entry);
    let prefix = rust.take(split as int);
    let (input, reference, marks, methods, startup, calls) = choose |
        input: &'a [u8], reference: (usize, usize), marks: &[RuntimeMark],
        methods: [String; 14], startup: (String, String), calls: (usize, usize)| {
        let publication = encode_utf8(startup.0@);
        let launch = encode_utf8(startup.1@);
        let begin = runtime_method_boundary(prefix, marks@, 14) + publication.len();
        let entry_at = begin + calls.0;
        let launch_at = run.start + calls.1;
        let entry_line = crate::audit_rules::ENTRY_CALL.spec_bytes();
        let launch_line = crate::audit_rules::LAUNCH_CALL.spec_bytes();
        &&& #[trigger] approve.ensures((input, reference, marks), Ok(methods))
        &&& #[trigger] project.ensures((), Ok(startup))
        &&& input@ == prefix
        &&& prepared_runtime_sections(prefix, run, marks@, methods@, publication, launch)
        &&& 0 <= begin <= run.start && rust.subrange(begin, run.start as int) == launch
        &&& #[trigger] native_entry_shape(encode_utf8(startup.1@), run.bytes@, calls.0 as int, calls.1 as int)
        &&& rust.subrange(entry_at, entry_at + entry_line.len()) == entry_line
        &&& rust.subrange(launch_at, launch_at + launch_line.len()) == launch_line
    };
    let launch = runtime_method_boundary(prefix, marks@, 14) + encode_utf8(startup.0@).len();
    let ranges = Seq::new(7, |i: int| {
        if i < 5 {
            (runtime_method_boundary(prefix, marks@, i+1), runtime_method_boundary(prefix, marks@, i+2))
        } else if i == 5 { (launch, run.start as int) }
        else { (run.start as int, split as int) }
    });
    let parts = Seq::new(7, |i: int| if i < 5 { encode_utf8(methods[i+1]@) }
        else if i == 5 { encode_utf8(startup.1@) } else { run.bytes@ });
    assert forall |i: int| 0 <= i < 7 implies ({
        let (begin, end) = #[trigger] ranges[i];
        0 <= begin <= end <= split && rust.subrange(begin, end) == parts[i]
    }) by {
        if i < 5 {
            assert(runtime_method_matched(prefix, marks@, methods@, i+1));
            let (begin, end) = ranges[i];
            assert(rust.subrange(begin, end) =~= prefix.subrange(begin, end));
        }
    }
    assert(ranges[5] == (launch, run.start as int) && ranges[6] == (run.start as int, split as int));
    assert(parts[5] == encode_utf8(startup.1@) && parts[6] == run.bytes@);
    assert(crate::audit_rules::native_entry_projected(encode_utf8(startup.1@), run.bytes@));
    reveal(audited_native_load_sites);
    assert(audited_native_load_sites(rust, split, run, approve, project));
}

// Couple the fixed constructor to the successful ordinary load
// calculation. Invoking the checked sections on one borrow remains
// the host step.
#[verifier::spinoff_prover]
pub proof fn audited_ordinary_native_load<'a, E, A, P>(
    fs: Seq<Function>, compiler: Seq<u8>, rust: Seq<u8>, split: usize, nodes: Seq<u8>,
    id: usize, run: RuntimeRun, approve: A, project: P, source: Seq<u8>, table: Seq<u8>,
)
where
    A: FnOnce(&'a [u8], (usize, usize), &[RuntimeMark]) -> Result<[String; 14], E>,
    P: FnOnce() -> Result<(String, String), E>,
    requires audited_native_entry(fs, compiler, rust, split, nodes, id, run, approve, project),
        run.bytes@ == ordinary_native_run_bytes(),
        source.len() <= 524288, table.len() <= 524288,
    ensures audited_native_load_sites(rust, split, run, approve, project), ({
        let (init, first, second, entry) = ordinary_native_load_states(source, table);
        let source_words = Seq::new(source.len(), |i: int| source[i] as u64);
        let table_words = Seq::new(table.len(), |i: int| table[i] as u64);
        &&& init == ordinary_native_initial()
        &&& first.heap == seq![Seq::<u64>::empty(), source_words]
        &&& second.heap == first.heap.push(table_words)
        &&& entry.heap == second.heap.push(Seq::empty()).push(Seq::empty()).push(Seq::empty())
        &&& entry.fuel == 499_999_997 && entry.budget == 50_331_648
        &&& entry.memory as int + 8 * (source.len() + table.len()) == 256_000_000
    }),
{
    prove_audited_native_load_sites(fs, compiler, rust, split, nodes, id, run, approve, project);
    ordinary_native_load_state_effect(source, table);
}

/// Bind the actual run to the checked prefix of this particular artifact.
pub open spec fn runtime_run_matches(rust: Seq<u8>, split: usize, prefix: Seq<u8>, run: RuntimeRun) -> bool {
    &&& split <= rust.len() && prefix == rust.take(split as int)
    &&& run.start <= split && rust.subrange(run.start as int, split as int) == run.bytes@
}

/// The host call and final comparison must agree on a single prefix and run.
/// Keep the call's arguments in its success predicate, including captured
/// inputs when the caller uses the concrete runtime preparation function.
#[verifier::prophetic]
pub open spec fn runtime_checked_by<'a, E, Args, C: FnWithRequiresEnsures<Args, Result<RuntimeRun, E>>>(
    rust: Seq<u8>, split: usize, check: C, arguments: spec_fn(&'a [u8]) -> Args,
    prepared: spec_fn(Seq<u8>, RuntimeRun) -> bool,
) -> bool {
    exists |prefix: &'a [u8], run: RuntimeRun| #[trigger] check.ensures(arguments(prefix), Ok(run))
        && runtime_run_matches(rust, split, prefix@, run)
        && prepared(prefix@, run)
}

proof fn checked_runtime_witness<'a, E, Args, C: FnWithRequiresEnsures<Args, Result<RuntimeRun, E>>>(
    rust: Seq<u8>, split: usize, check: C, arguments: spec_fn(&'a [u8]) -> Args,
    prepared: spec_fn(Seq<u8>, RuntimeRun) -> bool, prefix: &'a [u8], run: RuntimeRun,
)
    requires check.ensures(arguments(prefix), Ok(run)),
        runtime_run_matches(rust, split, prefix@, run), prepared(prefix@, run),
    ensures runtime_checked_by(rust, split, check, arguments, prepared),
{
}

/// The single-argument callback used by the base audit and from_audit.
/// A caller can require additional preparation facts about the same run.
#[verifier::prophetic]
pub open spec fn runtime_checked_with<'a, E, C: FnOnce(&'a [u8]) -> Result<RuntimeRun, E>>(
    rust: Seq<u8>, split: usize, check: C, prepared: spec_fn(Seq<u8>, RuntimeRun) -> bool,
) -> bool {
    runtime_checked_by(rust, split, check, |prefix: &'a [u8]| (prefix,), prepared)
}

/// The base audit accepts host callbacks that only prepare the run suffix.
#[verifier::prophetic]
pub open spec fn runtime_checked<'a, E, C: FnOnce(&'a [u8]) -> Result<RuntimeRun, E>>(
    rust: Seq<u8>, split: usize, check: C,
) -> bool {
    runtime_checked_with(rust, split, check, |_, _| true)
}
}

/// Compare the run at the original cursor, through the end of this prefix.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures match result {
        Ok(()) => run.start <= prefix.len()
            && prefix@.subrange(run.start as int, prefix.len() as int) == run.bytes@,
        Err(first) => first <= run.bytes.len()
            && (run.start <= prefix.len() ==> first <= prefix.len() - run.start),
    },
))]
pub fn compare_runtime_run(prefix: &[u8], run: &RuntimeRun) -> Result<(), usize> {
    if run.start > prefix.len() {
        return Err(0);
    }
    crate::audit_rules::compare_next(prefix, run.start, prefix.len(), &run.bytes)?;
    Ok(())
}

/// Check both groups of sections before producing the run used by the audit.
/// The host supplies expected projections and the original diagnostic line.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires crate::audit_rules::checked_marks(prefix@, marks@),
        project.requires(()),
        forall |line: usize, publication: &str, launch: &str|
            #[trigger] make_run.requires((line, publication, launch)),
    ensures match out {
        Ok(run) => {
            &&& exists |text: (String, String)| #[trigger] project.ensures((), Ok(text))
                && prepared_runtime_sections(prefix@, run, marks@, methods@,
                    encode_utf8(text.0@), encode_utf8(text.1@))
                && crate::audit_rules::native_entry_projected(encode_utf8(text.1@), run.bytes@)
            &&& runtime_constructor_projected(prefix@, run, project, make_run)
        },
        Err(_) => true,
    },
))]
fn prepare_runtime_sections<E, P, F>(
    prefix: &[u8], marks: &[RuntimeMark], methods: &[String; 14],
    project: P, make_run: F,
) -> Result<RuntimeRun, RuntimeSectionFault<E>>
where
    P: FnOnce() -> Result<(String, String), E>,
    F: FnOnce(usize, &str, &str) -> Result<(usize, Vec<u8>), E>,
{
    let publish = match crate::audit_rules::compare_runtime_methods(prefix, marks, methods) {
        Ok(publish) => publish,
        Err(e) => return Err(RuntimeSectionFault::Method(e)),
    };
    let publish_marker = "fn publish(&mut self,)->u64{\n".as_bytes();
    if marks.len() != 19 || prefix.len() - publish < publish_marker.len()
        || crate::audit_rules::first_difference(
            publish_marker, &prefix[publish..publish + publish_marker.len()],
        ).is_some()
    {
        return Err(RuntimeSectionFault::PublishBoundary(publish));
    }
    let result = project();
    let (publication, launch) = match result {
        Ok(text) => text,
        Err(e) => return Err(RuntimeSectionFault::Projection(e)),
    };
    let start = match crate::audit_rules::compare_launch_sections(
        prefix, publish, publication.as_str().as_bytes(), launch.as_str().as_bytes(),
    ) {
        Ok(start) => start,
        Err(error) => return Err(RuntimeSectionFault::Launch { publish, publication, launch, error }),
    };
    let publication_text = publication.as_str();
    let launch_text = launch.as_str();
    let (line, bytes) = match make_run(marks[18].line, publication_text, launch_text) {
        Ok(out) => out,
        Err(e) => return Err(RuntimeSectionFault::Projection(e)),
    };
    let run = RuntimeRun { line, start, bytes };
    let Some(_entry) = crate::audit_rules::native_entry_offsets(launch.as_str().as_bytes(), &run.bytes) else {
        // The successful preparation is compared by the joint audit. On
        // this early failure, report its original suffix discrepancy first.
        return match compare_runtime_run(prefix, &run) {
            Ok(()) => Err(RuntimeSectionFault::EntryProjection),
            Err(first) => Err(RuntimeSectionFault::Run(run, first)),
        };
    };
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        assert(project.ensures((), Ok((publication, launch))));
        assert(prepared_runtime_sections(prefix@, run, marks@, methods@,
            encode_utf8(publication@), encode_utf8(launch@)));
        assert(crate::audit_rules::native_entry_shape(
            encode_utf8(launch@), run.bytes@, _entry.0 as int, _entry.1 as int));
        assert(crate::audit_rules::native_entry_projected(encode_utf8(launch@), run.bytes@));
        assert(make_run.ensures((marks[18].line, publication_text, launch_text), Ok((line, run.bytes))));
        reveal(runtime_constructor_projected);
        assert(runtime_constructor_projected(prefix@, run, project, make_run));
    }
    Ok(run)
}

pub enum RuntimeSectionFault<E> {
    Method(crate::audit_rules::RuntimeMethodFault),
    PublishBoundary(usize),
    Launch {
        publish: usize,
        publication: String,
        launch: String,
        error: crate::audit_rules::LaunchSectionFault,
    },
    Projection(E),
    EntryProjection,
    Run(RuntimeRun, usize),
}

pub enum RuntimePreparationFault<E> {
    Reference(E),
    Markers(usize),
    Approval(E),
    Sections(RuntimeSectionFault<E>, Vec<RuntimeMark>, [String; 14]),
}

#[cfg(verus_keep_ghost)]
verus! {
#[verifier::prophetic]
pub open spec fn prepared_run<'a, E, A, P, F>(
    prefix: Seq<u8>, run: RuntimeRun, approve: A, project: P, make_run: F,
) -> bool
where
    A: FnOnce(&'a [u8], (usize, usize), &[RuntimeMark]) -> Result<[String; 14], E>,
    P: FnOnce() -> Result<(String, String), E>,
    F: FnOnce(usize, &str, &str) -> Result<(usize, Vec<u8>), E>,
{
    runtime_prepared(prefix, run, approve, project)
        && runtime_constructor_projected(prefix, run, project, make_run)
}
}

/// Prepare the original runtime on the exact slice supplied by the audit.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires read_reference.requires((prefix,)),
        forall |reference: (usize, usize), marks: &[RuntimeMark]|
            #[trigger] approve.requires((prefix, reference, marks)),
        project.requires(()),
        forall |line: usize, publication: &str, launch: &str|
            #[trigger] make_run.requires((line, publication, launch)),
    ensures match out {
        Ok(run) => prepared_run(prefix@, run, approve, project, make_run),
        Err(_) => true,
    },
))]
pub fn prepare_runtime<'a, E, N, A, P, F>(
    prefix: &'a [u8], read_reference: N, approve: A, project: P, make_run: F,
) -> Result<RuntimeRun, RuntimePreparationFault<E>>
where
    N: FnOnce(&'a [u8]) -> Result<(usize, usize), E>,
    A: FnOnce(&'a [u8], (usize, usize), &[RuntimeMark]) -> Result<[String; 14], E>,
    P: FnOnce() -> Result<(String, String), E>,
    F: FnOnce(usize, &str, &str) -> Result<(usize, Vec<u8>), E>,
{
    let reference = match read_reference(prefix) {
        Ok(value) => value,
        Err(error) => return Err(RuntimePreparationFault::Reference(error)),
    };
    let marks = match scan_runtime_markers(prefix) {
        Ok(value) => value,
        Err(first) => return Err(RuntimePreparationFault::Markers(first)),
    };
    let marked = marks.as_slice();
    let methods = match approve(prefix, reference, marked) {
        Ok(value) => value,
        Err(error) => return Err(RuntimePreparationFault::Approval(error)),
    };
    match prepare_runtime_sections(prefix, marked, &methods, project, make_run) {
        Ok(run) => {
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                assert(approve.ensures((prefix, reference, marked), Ok(methods)));
                assert(runtime_prepared(prefix@, run, approve, project));
            }
            Ok(run)
        },
        Err(error) => Err(RuntimePreparationFault::Sections(error, marks, methods)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures match out {
        Ok((root, seal)) => audited(fs@, bytes@, rust@, split, nodes@, budget, root, seal),
        Err(e) => {
            &&& rejected(fs@, bytes@, rust@, split, nodes@, budget, e)
            &&& if let AuditError::Files(saved) = &e {
                bytes@.len() <= 524288 && budget == 500000000 ==>
                    saved_replay_erasure(fs@, bytes@, rust@, split, nodes@, budget, saved.view())
            } else { true }
        },
    },
))]
fn audit_before_runtime<O: ReplayObserver>(
    fs: &[Function], bytes: &[u8], limit: usize, rust: &[u8], split: usize, nodes: &[u8],
    budget: usize, observe: &mut O,
) -> Result<(ReplayStart, Option<Seal>), AuditError> {
    let out = audit(fs, bytes, limit, rust, split, nodes, budget, observe);
    #[cfg(verus_keep_ghost)]
    proof! {
        if bytes@.len() <= 524288 && budget == 500000000 {
            if let Err(AuditError::Files(saved)) = &out {
                prove_saved_replay_erasure(fs@, bytes@, rust@, split, nodes@, *saved);
            }
        }
    }
    out
}

/// Prepare the runtime and compare its final run on the core audit's split.
/// A core rejection takes priority over any runtime discrepancy.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires forall |prefix: &'a [u8]| #[trigger] check_runtime.requires((prefix,)),
    ensures match out {
        Ok((root, seal)) => {
            &&& audited(fs@, bytes@, rust@, split, nodes@, budget, root, seal)
            &&& runtime_checked(rust@, split, check_runtime)
            &&& forall |prepared: spec_fn(Seq<u8>, RuntimeRun) -> bool|
                (forall |prefix: &'a [u8], run: RuntimeRun|
                    #[trigger] check_runtime.ensures((prefix,), Ok(run)) ==> prepared(prefix@, run))
                ==> #[trigger] runtime_checked_with(rust@, split, check_runtime, prepared)
            &&& bytes@.len() <= 524288 && budget == 500000000 ==>
                audited_erasure(fs@, bytes@, rust@, split, nodes@, budget, root, seal)
        },
        Err(RuntimeAuditError::Core(e)) => {
            &&& rejected(fs@, bytes@, rust@, split, nodes@, budget, e)
            &&& if let AuditError::Files(saved) = &e {
                bytes@.len() <= 524288 && budget == 500000000 ==>
                    saved_replay_erasure(fs@, bytes@, rust@, split, nodes@, budget, saved.view())
            } else { true }
        },
        Err(RuntimeAuditError::Runtime(_)) => true,
        Err(RuntimeAuditError::Run(_, _)) => true,
    },
))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
pub fn audit_with_runtime<'a, O: ReplayObserver, E, C: FnOnce(&'a [u8]) -> Result<RuntimeRun, E>>(
    fs: &[Function], bytes: &[u8], limit: usize, rust: &'a [u8], split: usize, nodes: &[u8],
    budget: usize, observe: &mut O, check_runtime: C,
) -> Result<(ReplayStart, Option<Seal>), RuntimeAuditError<E>> {
    let (root, seal) = match audit_before_runtime(fs, bytes, limit, rust, split, nodes, budget, observe) {
        Ok(result) => result,
        Err(e) => return Err(RuntimeAuditError::Core(e)),
    };
    let prefix = &rust[..split];
    let checked = check_runtime(prefix);
    match checked {
        Ok(run) => {
            if let Err(first) = compare_runtime_run(prefix, &run) {
                return Err(RuntimeAuditError::Run(run, first));
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(prefix@ == rust@.take(split as int));
                assert_seqs_equal!(
                    prefix@.subrange(run.start as int, prefix.len() as int),
                    rust@.subrange(run.start as int, split as int)
                );
                assert(check_runtime.ensures((prefix,), Ok(run)));
                let arguments = |input: &'a [u8]| (input,);
                checked_runtime_witness(rust@, split, check_runtime, arguments, |_, _| true, prefix, run);
                assert(runtime_checked(rust@, split, check_runtime));
                assert forall |prepared: spec_fn(Seq<u8>, RuntimeRun) -> bool|
                    (forall |input: &'a [u8], candidate: RuntimeRun|
                        #[trigger] check_runtime.ensures((input,), Ok(candidate))
                        ==> prepared(input@, candidate))
                    implies #[trigger] runtime_checked_with(rust@, split, check_runtime, prepared) by {
                    assert(prepared(prefix@, run));
                    checked_runtime_witness(rust@, split, check_runtime, arguments, prepared, prefix, run);
                    assert(runtime_checked_with(rust@, split, check_runtime, prepared));
                }
                if bytes@.len() <= 524288 && budget == 500000000 {
                    prove_audited_erasure(fs@, bytes@, rust@, split, nodes@, root, seal);
                }
            }
            Ok((root, seal))
        },
        Err(e) => Err(RuntimeAuditError::Runtime(e)),
    }
}

/// Audit a bootstrap whose approved runtime projections come from the host.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires forall |prefix: &'a [u8]| #[trigger] read_reference.requires((prefix,)),
        forall |prefix: &'a [u8], reference: (usize, usize), marks: &[RuntimeMark]|
            #[trigger] approve.requires((prefix, reference, marks)),
        project.requires(()),
        forall |line: usize, publication: &str, launch: &str|
            #[trigger] make_run.requires((line, publication, launch)),
    ensures match out {
        Ok((root, seal)) => {
            &&& audited(fs@, bytes@, rust@, split, nodes@, budget, root, seal)
            &&& split <= rust.len()
            &&& runtime_checked_by(rust@, split, prepare_runtime::<E, N, A, P, F>,
                |prefix: &'a [u8]| (prefix, read_reference, approve, project, make_run),
                |prefix: Seq<u8>, run: RuntimeRun| prepared_run(prefix, run, approve, project, make_run)
                && audited_native_entry(fs@, bytes@, rust@, split, nodes@, root.id, run, approve, project)
                && audited_native_load_sites(rust@, split, run, approve, project))
            &&& bytes@.len() <= 524288 && budget == 500000000 ==>
                audited_erasure(fs@, bytes@, rust@, split, nodes@, budget, root, seal)
        },
        Err(RuntimeAuditError::Core(e)) => {
            &&& rejected(fs@, bytes@, rust@, split, nodes@, budget, e)
            &&& if let AuditError::Files(saved) = &e {
                bytes@.len() <= 524288 && budget == 500000000 ==>
                    saved_replay_erasure(fs@, bytes@, rust@, split, nodes@, budget, saved.view())
            } else { true }
        },
        Err(_) => true,
    },
))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
pub fn audit_with_runtime_projections<'a, O: ReplayObserver, E, N, A, P, F>(
    fs: &[Function], bytes: &[u8], limit: usize, rust: &'a [u8], split: usize, nodes: &[u8],
    budget: usize, observe: &mut O, read_reference: N, approve: A, project: P, make_run: F,
) -> Result<(ReplayStart, Option<Seal>), RuntimeAuditError<RuntimePreparationFault<E>>>
where
    N: FnOnce(&'a [u8]) -> Result<(usize, usize), E>,
    A: FnOnce(&'a [u8], (usize, usize), &[RuntimeMark]) -> Result<[String; 14], E> + Copy,
    P: FnOnce() -> Result<(String, String), E> + Copy,
    F: FnOnce(usize, &str, &str) -> Result<(usize, Vec<u8>), E>,
{
    let (root, seal) = match audit_before_runtime(fs, bytes, limit, rust, split, nodes, budget, observe) {
        Ok(result) => result,
        Err(e) => return Err(RuntimeAuditError::Core(e)),
    };
    let prefix = &rust[..split];
    let prepare = prepare_runtime::<E, N, A, P, F>;
    let run = match prepare(prefix, read_reference, approve, project, make_run) {
        Ok(run) => run,
        Err(RuntimePreparationFault::Sections(RuntimeSectionFault::Run(run, first), _, _)) =>
            return Err(RuntimeAuditError::Run(run, first)),
        Err(e) => return Err(RuntimeAuditError::Runtime(e)),
    };
    if let Err(first) = compare_runtime_run(prefix, &run) {
        return Err(RuntimeAuditError::Run(run, first));
    }
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        assert(prefix@ == rust@.take(split as int));
        assert(ext_equal(
            rust@.subrange(run.start as int, split as int),
            prefix@.subrange(run.start as int, prefix.len() as int),
        ));
        assert(runtime_run_matches(rust@, split, prefix@, run));
        assert(prepare.ensures((prefix, read_reference, approve, project, make_run), Ok(run)));
        assert(fs.len() <= usize::MAX);
        audited_native_entry_witness(fs@, bytes@, rust@, split, nodes@, budget, root, seal, run, approve, project);
        let arguments = |input: &'a [u8]| (input, read_reference, approve, project, make_run);
        let prepared = |input: Seq<u8>, candidate: RuntimeRun|
            prepared_run(input, candidate, approve, project, make_run)
            && audited_native_entry(fs@, bytes@, rust@, split, nodes@, root.id, candidate, approve, project)
            && audited_native_load_sites(rust@, split, candidate, approve, project);
        assert(prepare.ensures(arguments(prefix), Ok(run)));
        assert(prepared(prefix@, run));
        checked_runtime_witness(rust@, split, prepare, arguments, prepared, prefix, run);
        if bytes@.len() <= 524288 && budget == 500000000 {
            prove_audited_erasure(fs@, bytes@, rust@, split, nodes@, root, seal);
        }
    }
    Ok((root, seal))
}
