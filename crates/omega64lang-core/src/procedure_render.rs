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
#[cfg(verus_keep_ghost)]
use vstd::assert_seqs_equal;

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
use crate::procedure::{DataFault, Operation};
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

/// Both the byte range and the control edge use the instruction actually
/// fetched in this frame. Neither the caller nor the host supplies a PC.
pub open spec fn visit(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    path: DrivePath, i: int) -> bool {
    let a = path.v[i].active;
    let pc = a.vm.frame.pc as int;
    let code = fs[a.id as int].code@;
    &&& a.id < fs.len() && pc < code.len()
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
    forall |i: int| 0 <= i < path.v.len() ==> #[trigger] visit(fs, bytes, files, path, i)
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
            entry_done_proof(fs, bytes, files, v[i], v[i+1]);
            prove_primitive(fs, bytes, path, i);
            statement::prove_buffer(fs, bytes, v[i], v[i+1]);
            assert(v[i].record_answer(fs, v[i+1], &s[i], &s[i+1]));
        }
    }
}

pub open spec fn audited(fs: Seq<Function>, bytes: Seq<u8>, rust: Seq<u8>, split: usize,
    nodes: Seq<u8>, budget: usize, root: ReplayStart, seal: Option<Seal>) -> bool {
    let files = Output { rust: rust.skip(split as int), nodes };
    &&& split <= rust.len()
    &&& root.files.view().rust == Some(rust) && root.files.view().nodes == Some(nodes)
    &&& encoded(fs, bytes, files.rust, files.nodes) && indexed(fs, bytes, files)
    &&& exists |path: DrivePath| #[trigger] drive_delivered(path, &root, fs, bytes, seal)
        && path.budget == budget && projected(fs, bytes, files, path)
}
}

pub enum AuditError {
    Marker,
    Binding(BindingFault),
    Start(StartFault),
    Drive(DriveFault, crate::buffer_rules::ReplayHeap, usize),
    Files(crate::procedure::ReplayOutputs),
}

#[cfg(verus_keep_ghost)]
verus! {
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
        AuditError::Drive(fault, heap, number) => {
            &&& bound
            &&& exists |start: ReplayStart, end: ReplayStart|
                #[trigger] crate::front_guard::drive_failed(&start, &end, fs, bytes, budget, fault)
                && start.initial(fs, bytes, budget) && end.heap == heap && end.segment.number() == number
            &&& forall |path: DrivePath| #[trigger] record_run(fs, bytes, path.v, path.seg)
                ==> projected(fs, bytes, files, path)
            &&& forall |path: DrivePath, end: Stopped| #[trigger] path.failed(fs, bytes, end, fault)
                ==> local_stop(fs, path, end, fault) && entry_stop(fs, bytes, files, path, end, fault)
        },
        AuditError::Files(saved) => {
            &&& bound
            &&& saved.view().rust != Some(rust) || saved.view().nodes != Some(nodes)
            &&& exists |path: DrivePath, end: ReplayStart, seal: Option<Seal>|
                #[trigger] drive_delivered(path, &end, fs, bytes, seal)
                && path.budget == budget && projected(fs, bytes, files, path) && end.files == saved
        },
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
    let seal = match crate::front_guard::drive_replay(fs, bytes, budget, &mut root, observe) {
        Ok(s) => s,
        Err(e) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                let files = Output { rust: user@, nodes: nodes@ };
                assert forall |path: DrivePath| #[trigger] record_run(fs@, bytes@, path.v, path.seg)
                    implies projected(fs@, bytes@, files, path) by {
                    project(fs@, bytes@, files, path);
                }
                assert(crate::front_guard::drive_failed(&start, &root, fs@, bytes@, budget, e));
                assert forall |path: DrivePath, end: Stopped| #[trigger] path.failed(fs@, bytes@, end, e)
                    implies local_stop(fs@, path, end, e) && entry_stop(fs@, bytes@, files, path, end, e) by {
                    prove_local_stop(fs@, bytes@, path, end, e);
                    entry_stop_proof(fs@, bytes@, files, path, end, e);
                }
            }
            return Err(AuditError::Drive(e, root.heap, root.segment.ordinal()));
        },
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        let path = choose |path: DrivePath| #[trigger] drive_delivered(path, &root, fs@, bytes@, seal)
            && path.start == start && path.budget == budget;
        project(fs@, bytes@, Output { rust: user@, nodes: nodes@ }, path);
    }
    let Some(ref r) = root.files.rust else { return Err(AuditError::Files(root.files)); };
    if first_difference(r, rust).is_some() { return Err(AuditError::Files(root.files)); }
    let Some(ref n) = root.files.nodes else { return Err(AuditError::Files(root.files)); };
    if first_difference(n, nodes).is_some() { return Err(AuditError::Files(root.files)); }
    Ok((root, seal))
}
