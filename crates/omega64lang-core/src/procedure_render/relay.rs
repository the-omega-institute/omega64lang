//! Run self-hosting methods from the root. Live frames decide when to
//! return. A rejected instruction before that point has a separate prefix.
use super::*;
verus! {
// The numeric result uses the operands of this exact statement.
#[verifier::spinoff_prover]
fn number(h:&mut H,i:usize,Ghost(fs):Ghost<Seq<Function>>,Ghost(bytes):Ghost<Seq<u8>>,
        Ghost(files):Ghost<Output>,Ghost(path):Ghost<DrivePath>,Ghost(at):Ghost<int>)
    requires route(fs,bytes,files,path),0<=at<path.v.len()-1,state_linked(old(h),path.v[at]),
        i<12,path.v[at].active.kind(fs)==Kind::Op(i),
    ensures state_linked(final(h),path.v[at+1]),
        render::binary_site(fs,bytes,files,path.v[at],i),
        h_projection(final(h)) == stack_fuel_projection(h_projection(old(h)), path.v[at+1]),
{
    let ghost q=path.v[at];
    let ghost r=path.v[at+1];
    let ghost a=q.active.vm;
    let ghost b=r.active.vm;
    proof {
        render::project(fs,bytes,files,path);
        assert(visit(fs,bytes,files,path,at));
        assert(render::binary_move(fs,bytes,files,q,r));
        assert(render::binary_site(fs,bytes,files,q,i));
        assert(q.heaps==r.heaps);
        assert(h.stack@.len()==a.stack.len());
    }
    let _=h.op(i as u64);
    proof {
        render::binary_unique(i,values(a.stack),a.fuel as u64,
            h.stack@,h.fuel,h.fault,values(b.stack),b.fuel as u64,0);
        assert(old(h).env(h) && h.heap@ == old(h).heap@);
    }
}

// A text literal allocates the exact slice selected by the fetched instruction.
#[verifier::spinoff_prover]
fn text(h:&mut H,bytes:&[u8],start:usize,stop:usize,Ghost(fs):Ghost<Seq<Function>>,
        Ghost(files):Ghost<Output>,Ghost(path):Ghost<DrivePath>,Ghost(at):Ghost<int>)
    requires route(fs,bytes@,files,path),0<=at<path.v.len()-1,state_linked(old(h),path.v[at]),
        bytes@.len()<=524288,path.v[at].active.kind(fs)==(Kind::Text{start,end:stop}),
    ensures state_linked(final(h),path.v[at+1]),
        h_projection(final(h)) == buffer_projection(h_projection(old(h)), path.v[at+1]),
{
    let ghost q=path.v[at];
    let ghost r=path.v[at+1];
    let ghost a=q.active.vm;
    let ghost b=r.active.vm;
    proof {
        render::project(fs,bytes@,files,path);
        assert(visit(fs,bytes@,files,path,at));
        live_prefix_bound(fs,bytes@,files,path,at);
        assert(statement::buffer_action(fs,bytes@,q,r));
        let k=Kind::Text{start,end:stop};
        procedure::buffer_arity(k);
        assert(a.frame.base<=a.stack.len());
        let ready=choose |u:ReplayState| #[trigger] q.data_done(fs,bytes@,r,u)
            && procedure::step_result::<()>(fs,q.active.id as int,u,b,Ok(ReplayProgress::Moved));
        assert(ext_equal(b.stack,ready.stack)&&b.fuel==ready.fuel);
        assert(procedure::buffer_transition(k,bytes@,&q.heaps.last(),&r.heaps.last(),
            a.frame.base,a.stack,b.stack,a.fuel,b.fuel,Ok(())));
        valid(h,&q.heaps.last(),a.stack,a.fuel);
    }
    let _=h.text(&bytes[start..stop]);
    proof {
        literal::text_join(old(h),h,&q.heaps.last(),&r.heaps.last(),a.stack,b.stack,
            bytes@,start,stop,a.frame.base,a.fuel,b.fuel,Ok(()));
        buffer_projection_matches(old(h), h, q, r);
    }
}
}

mod control_relay {
use super::*;
use crate::control::Local;
verus! {
// The generated prologue pops from right to left. The same slot values
// are already fixed by entry_done, so there is no second local array.
#[verifier::spinoff_prover]
fn arguments(h:&mut H,n:usize,Ghost(slots):Ghost<Seq<ReplayWord>>)
    requires old(h).fault==0,n<=old(h).fuel,n<=old(h).stack@.len(),n<=slots.len(),
        forall |i:int| 0<=i<n ==> #[trigger] slots[i].value==old(h).stack@[old(h).stack@.len()-n+i],
    ensures old(h).env(final(h)),final(h).heap==old(h).heap,
        final(h).fault==0,final(h).fuel+n==old(h).fuel,
        final(h).stack@==old(h).stack@.take(old(h).stack@.len()-n),
{
    let ghost s=old(h).stack@;
    let mut k=n;
    assert(ext_equal(s,s.take(s.len() as int)));
    while k>0
        invariant
            k<=n,n<=s.len(),n<=slots.len(),n<=old(h).fuel,
            forall |i:int| 0<=i<n ==> #[trigger] slots[i].value==s[s.len()-n+i],
            old(h).env(h),h.heap==old(h).heap,h.fault==0,
            h.fuel+n==old(h).fuel+k,h.stack@==s.take(s.len()-n+k),
        decreases k,
    {
        let x=h.take();
        k-=1;
        assert(x==slots[k as int].value);
        assert(ext_equal(h.stack@,s.take(s.len()-n+k)));
    }
}

#[verifier::spinoff_prover]
pub(super) fn step(h:&mut H,fs:&[Function],id:usize,pc:usize,local:u64,
        Ghost(bytes):Ghost<Seq<u8>>,Ghost(files):Ghost<Output>,
        Ghost(path):Ghost<DrivePath>,Ghost(at):Ghost<int>)
    requires route(fs@,bytes,files,path),0<=at<path.v.len()-1,state_linked(old(h),path.v[at]),
        id==path.v[at].active.id,pc==path.v[at].active.vm.frame.pc,
        operand(path.v[at].active.kind(fs@),values(path.v[at].active.slots),local),
        !(path.v[at].active.kind(fs@) is Op),!(path.v[at].active.kind(fs@) is Text),
    ensures state_linked(final(h),path.v[at+1]),
        h_projection(final(h)) == stack_fuel_projection(h_projection(old(h)), path.v[at+1]),
{
    let ghost q=path.v[at];
    let ghost r=path.v[at+1];
    let ghost a=q.active;
    let ghost b=r.active;
    proof {
        render::project(fs@,bytes,files,path);
        assert(visit(fs@,bytes,files,path,at));
        assert(render::flow::action(fs@,q,r));
    }
    match fs[id].code[pc].kind {
        Kind::Local(op) => {
            assert(render::local_effect(fs@,q,r));
            match op {
                Local::Push(v) => { let _=h.p(v); },
                Local::Get(i) => { let _=h.p(local); },
                Local::Set(i) => {
                    let v=h.take();
                    assert(b.slots[i as int].value==v);
                },
            }
        },
        Kind::If(dst) => {
            let v=h.take();
            assert(b.vm.frame.pc as int==if v!=0 {pc+1} else {dst as int});
        },
        Kind::Loop => { let _=h.tick(); },
        Kind::Call(target) => {
            proof {
                assert(render::entry_done(fs@,bytes,files,q,r));
                assert(procedure::valid_function(fs@,PRIMITIVES@,target as int));
                let n=fs@[target as int].args;
                assert forall |i:int| 0<=i<n implies
                    #[trigger] b.slots[i].value==old(h).stack@[old(h).stack@.len()-n+i] by {
                    assert(values(b.slots)[i]==b.slots[i].value);
                }
            }
            arguments(h,fs[target].args,Ghost(b.slots));
        },
        Kind::Return | Kind::Finish => {
            assert(q.callers.last().kind(fs@)==Kind::Call(a.id));
            assert(b.vm.frame.pc==q.callers.last().vm.frame.pc+1);
        },
        Kind::End(_) | Kind::Break(_) | Kind::Else(_) => {},
        _ => { assert(false); },
    }
    assert(q.heaps==r.heaps && q.files==r.files);
    assert(h.fuel==b.vm.fuel && h.stack@==values(b.vm.stack));
    assert(old(h).env(h) && h.heap == old(h).heap);
}
}
}

// Successful data instructions use one mutable H. The recording itself
// rules out fail (23). Save (24) changes the output map and its allowance;
// every other instruction preserves both, even when it changes memory.
mod data_relay {
use super::*;
verus! {
#[verifier::spinoff_prover]
pub(super) fn step(h:&mut H,i:usize,Ghost(fs):Ghost<Seq<Function>>,Ghost(bytes):Ghost<Seq<u8>>,
        Ghost(files):Ghost<Output>,Ghost(path):Ghost<DrivePath>,Ghost(at):Ghost<int>)
    requires route(fs,bytes,files,path),0<=at<path.v.len()-1,state_linked(old(h),path.v[at]),
        path.v[at].active.kind(fs)==Kind::Op(i),12<=i<=27,
    ensures
        i!=23,site(fs,bytes,files,path.v[at],i),state_linked(final(h),path.v[at+1]),
        i!=24 ==> final(h).files==old(h).files && final(h).budget==old(h).budget,
        i==24 ==> final(h).budget<=old(h).budget && final(h).files.view()!=old(h).files.view(),
        i == 24 ==>
            h_projection(final(h)) == save_projection(h_projection(old(h)), path.v[at], path.v[at+1]),
        projects_buffer_op(i) ==>
            h_projection(final(h)) == buffer_projection(h_projection(old(h)), path.v[at+1]),
        i == 25 || i == 26 ==>
            h_projection(final(h)) == stack_fuel_projection(h_projection(old(h)), path.v[at+1]),
{
    if i==24 {
        save::edge(h,i,Ghost(fs),Ghost(bytes),Ghost(files),Ghost(path),Ghost(at));
        proof { save_projection_matches(old(h), h, path.v[at], path.v[at+1]); }
    } else if i==25 || i==26 {
        proof { assert(path.v[at].record_step(fs,bytes,path.v[at+1],&path.seg[at],&path.seg[at+1])); }
        raw::edge(h,i,Ghost(fs),Ghost(bytes),Ghost(files),Ghost(path),Ghost(at));
        assert(old(h).env(h) && h.heap == old(h).heap);
    } else {
        proof {
            if i==23 {
                let q=path.v[at];
                let r=path.v[at+1];
                assert(q.record_step(fs,bytes,r,&path.seg[at],&path.seg[at+1]));
                assert(q.vm_step(fs,bytes,r));
                assert(false);
            }
        }
        edge(h,i,Ghost(fs),Ghost(bytes),Ghost(files),Ghost(path),Ghost(at));
        proof { buffer_projection_matches(old(h), h, path.v[at], path.v[at+1]); }
    }
}
}
}

use crate::procedure::ReplayStart;
use crate::scalar_closure::{ReplaySegment, Seal};

// Evaluate the local operand before the cursor moves. No row table or
// slot snapshot is passed to the machine by the observer.
struct Fetch {
    id:usize,
    pc:usize,
    local:u64,
}

verus! {
spec fn operand(kind:Kind,slots:Seq<u64>,x:u64)->bool {
    match kind {
        Kind::Local(crate::control::Local::Get(i)) => i<slots.len() && x==slots[i as int],
        _ => true,
    }
}

spec fn at_row(fs:Seq<Function>,row:&Fetch,q:RowPoint)->bool {
    &&& row.id==q.active.id && row.pc==q.active.vm.frame.pc
    &&& operand(q.active.kind(fs),values(q.active.slots),row.local)
}

fn fetch(c:&cursor::Cursor,fs:&[Function],Ghost(q):Ghost<RowPoint>)->(row:Fetch)
    requires cursor::tracks(c,q),q.active.id<fs.len(),
        q.active.vm.frame.pc<fs[q.active.id as int].code@.len(),
        ({let k=q.active.kind(fs@); if let Kind::Local(crate::control::Local::Get(i))=k {
            i<q.active.slots.len()
        } else {true}}),
    ensures at_row(fs@,&row,q),
{
    let id=c.live.id;
    let pc=c.live.pc;
    let local=match fs[id].code[pc].kind {
        Kind::Local(crate::control::Local::Get(i))=>c.live.slots[i],
        _=>0,
    };
    Fetch{id,pc,local}
}

// A successful dispatch only advances the PC. Its data snapshot has the
// same shape as a refused attempt, including any newly recorded segment.
spec fn snapshot(q: RowPoint, segment: ReplaySegment) -> Stopped {
    Stopped { heap: q.heaps.last(), segment, files: q.files,
        stack: q.active.vm.stack, fuel: q.active.vm.fuel }
}

spec fn operation(q: RowPoint, k: Kind, bytes: Seq<u8>, s: &ReplaySegment,
    end: Stopped, op: Operation) -> bool {
    let a = q.active.vm;
    procedure::operation_result(k, procedure::REPLAY_MODE, bytes, a.frame.base,
        &q.heaps.last(), &end.heap, s, &end.segment, q.files, end.files,
        a.stack, end.stack, q.active.slots, q.active.slots, a.fuel, end.fuel, op)
}

// Physical execution has no segment sealer. A replay seal can leave
// a successful physical push one tick ahead of the replay snapshot.
spec fn op_seal(op: Operation) -> bool {
    matches!(op, Operation::Numeric((Err(DataFault::Host(procedure::NumericFault::Seal(_))), _)))
        || raw::seal(op)
}

spec fn observed_op(q: RowPoint, i: usize, bytes: Seq<u8>,
    s: &ReplaySegment, end: Stopped, op: Operation, before: &H, h: &H) -> bool {
    &&& state_linked(before,q)
    &&& operation(q,Kind::Op(i),bytes,s,end,op)
    &&& h.files.view() == end.files && matched(h,&end.heap)
    &&& (op.completed() ==> h.fault == 0 && save::valid_files(end.files,h.budget))
    &&& if !op.completed() && h.fault == 0 {
        &&& op_seal(op)
        &&& h.fuel + 1 == end.fuel
        &&& h.stack@.len() == end.stack.len() + 1
        &&& h.stack@.drop_last() == values(end.stack)
    } else {
        same(h,&end.heap,end.stack,end.fuel)
    }
}

spec fn op_site(fs: Seq<Function>, bytes: Seq<u8>, files: Output, q: RowPoint, i: usize) -> bool {
    if i < 12 { render::binary_site(fs,bytes,files,q,i) } else { site(fs,bytes,files,q,i) }
}

// Each edge relates its replay result to the two adjacent H snapshots.
spec fn completed_at(fs: Seq<Function>, bytes: Seq<u8>, files: Output, path: DrivePath,
    at: int, before: &H, after: &H) -> bool {
    let q = path.v[at];
    &&& state_linked(before,q)
    &&& state_linked(after,path.v[at+1])
    &&& h_projection(after) == projected_successor(q.active.kind(fs),q,path.v[at+1],h_projection(before))
    &&& if let Kind::Op(i) = q.active.kind(fs) {
        &&& op_site(fs,bytes,files,q,i)
        &&& exists |op: Operation| #[trigger] observed_op(q,i,bytes,&path.seg[at],
            snapshot(path.v[at+1],path.seg[at+1]),op,before,after) && op.completed()
    } else {
        true
    }
}

#[verifier::spinoff_prover]
proof fn completed_projection_at(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    path: DrivePath, at: int, before: &H, after: &H)
    requires 0 <= at < path.v.len()-1,
        path.v[at].active.kind(fs) == Kind::Op(24),
        completed_at(fs,bytes,files,path,at,before,after),
    ensures h_projection(after) ==
        save_projection(h_projection(before), path.v[at], path.v[at+1]),
{}

spec fn completed_prefix(fs: Seq<Function>, bytes: Seq<u8>, files: Output, path: DrivePath,
    through: int, states: Seq<H>) -> bool {
    &&& 0 <= through < path.v.len()
    &&& states.len() == through + 1
    &&& states[0].boot_loaded(bytes)
    &&& state_linked(&states[0],path.v[0])
    &&& h_projection(&states[0]) == root_projection(&path.start,bytes)
    &&& forall |at: int| 0 <= at < through ==>
        #[trigger] completed_at(fs,bytes,files,path,at,&states[at],&states[at+1])
}

// Recover the actual operation from the recorded edge. Numeric and raw
// receipts come from the segment transition, never from the bare H word.
#[verifier::spinoff_prover]
proof fn completed_op(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath, at: int, i: usize)
    -> (op: Operation)
    requires 0 <= at < path.v.len()-1, record_run(fs,bytes,path.v,path.seg),
        path.v[at].active.kind(fs) == Kind::Op(i), i <= 27,
        path.v[at].heaps.len() > 0, path.v[at].heaps.last().valid(),
        path.v[at].vm_step(fs,bytes,path.v[at+1]),
        path.v[at].active.slots == path.v[at+1].active.slots,
    ensures op.completed(), i != 23,
        operation(path.v[at],Kind::Op(i),bytes,&path.seg[at],
            snapshot(path.v[at+1],path.seg[at+1]),op),
{
    let q = path.v[at];
    let r = path.v[at+1];
    let a = q.active.vm;
    let b = r.active.vm;
    let k = Kind::Op(i);
    let s = &path.seg[at];
    let t = &path.seg[at+1];
    assert(q.record_step(fs,bytes,r,s,t));
    assert(t.shaped());
    if i < 12 {
        let status = choose |status: procedure::NumericStatus|
            #[trigger] procedure::numeric_instruction(i,s,t,a.frame.base,a.stack,b.stack,
                a.fuel,b.fuel,status) && status.0.is_ok();
        Operation::Numeric(status)
    } else if i == 25 || i == 26 {
        let status = choose |status: procedure::RawStatus|
            #[trigger] procedure::raw_instruction(k,s,t,a.frame.base,a.stack,b.stack,
                a.fuel,b.fuel,status) && status.0.is_ok();
        Operation::Raw(status)
    } else if i == 22 || i == 27 {
        Operation::Intrinsic(Ok(()))
    } else {
        assert(i != 23);
        let u = choose |u: ReplayState| #[trigger] q.data_done(fs,bytes,r,u)
            && procedure::step_result::<()>(fs,q.active.id as int,u,b,Ok(ReplayProgress::Moved));
        assert(u.frame == a.frame && u.stack == b.stack && u.fuel == b.fuel);
        if i == 24 { Operation::Save(Ok(())) } else { Operation::Buffer(Ok(())) }
    }
}

#[verifier::spinoff_prover]
fn advance(h:&mut H,fs:&[Function],bytes:&[u8],row:&Fetch,
        Ghost(files):Ghost<Output>,Ghost(path):Ghost<DrivePath>,Ghost(at):Ghost<int>)
    requires route(fs@,bytes@,files,path),bytes@.len()<=524288,
        0<=at<path.v.len()-1,at_row(fs@,row,path.v[at]),state_linked(old(h),path.v[at]),
    ensures state_linked(final(h),path.v[at+1]),
        visit(fs@,bytes@,files,path,at),
        path.v[at].record_answer(fs@,path.v[at+1],&path.seg[at],&path.seg[at+1]),
        completed_at(fs@,bytes@,files,path,at,old(h),final(h)),
        match path.v[at].active.kind(fs@) {
            Kind::Op(i) => i < 12 || i == 25 || i == 26,
            Kind::Text { .. } => false,
            _ => true,
        } ==> h_projection(final(h)) == stack_fuel_projection(h_projection(old(h)), path.v[at+1]),
        match path.v[at].active.kind(fs@) {
            Kind::Op(i) => projects_buffer_op(i),
            Kind::Text { .. } => true,
            _ => false,
        } ==> h_projection(final(h)) == buffer_projection(h_projection(old(h)), path.v[at+1]),
        path.v[at].active.kind(fs@) == Kind::Op(24) ==>
            h_projection(final(h)) == save_projection(h_projection(old(h)), path.v[at], path.v[at+1]),
{
    let ghost q = path.v[at];
    let ghost r = path.v[at+1];
    let ghost before = *h;
    proof {
        render::project(fs@,bytes@,files,path);
        assert(visit(fs@,bytes@,files,path,at));
        assert(procedure::valid_function(fs@,PRIMITIVES@,row.id as int));
        assert(procedure::valid_row(fs@,PRIMITIVES@,row.id as int,row.pc as int));
    }
    match fs[row.id].code[row.pc].kind {
        Kind::Op(i) if i<12 =>
            number(h,i,Ghost(fs@),Ghost(bytes@),Ghost(files),Ghost(path),Ghost(at)),
        Kind::Op(i) =>
            data_relay::step(h,i,Ghost(fs@),Ghost(bytes@),Ghost(files),Ghost(path),Ghost(at)),
        Kind::Text{start,end} =>
            text(h,bytes,start,end,Ghost(fs@),Ghost(files),Ghost(path),Ghost(at)),
        _ => control_relay::step(h,fs,row.id,row.pc,row.local,
            Ghost(bytes@),Ghost(files),Ghost(path),Ghost(at)),
    }
    proof {
        assert(h_projection(h) == projected_successor(q.active.kind(fs@),q,r,h_projection(&before)));
        if let Kind::Op(i) = q.active.kind(fs@) {
            let op = completed_op(fs@,bytes@,path,at,i);
            assert(observed_op(q,i,bytes@,&path.seg[at],snapshot(r,path.seg[at+1]),op,&before,h));
        }
        assert(completed_at(fs@,bytes@,files,path,at,&before,h));
    }
}

spec fn returned(fs:Seq<Function>,path:DrivePath)->bool {
    let q=path.v.last();
    &&& q.callers.len()==0
    &&& matches!(q.active.kind(fs),Kind::Return|Kind::Finish)
}

// A call at the depth limit cannot extend the trace, including when it
// has no arguments and so would have zero price.
spec fn terminal_attempt(fs:Seq<Function>,q:RowPoint)->bool {
    q.active.vm_ticks(fs)>0 || (q.active.kind(fs) is Call && q.callers.len()==127)
}

spec fn endpoint_matches(fs:Seq<Function>,path:DrivePath,before:Option<usize>)->bool {
    let q=path.v.last();
    match before {
        None=>returned(fs,path),
        Some(fuel)=>q.active.vm.fuel==fuel && terminal_attempt(fs,q),
    }
}

#[verifier::spinoff_prover]
proof fn spent_monotone(fs:Seq<Function>,v:Seq<RowPoint>,i:nat,j:nat)
    requires i<=j<v.len(),
    ensures crate::front_guard::vm_spent(fs,v,i)<=crate::front_guard::vm_spent(fs,v,j),
    decreases j-i,
{
    if i<j {
        spent_monotone(fs,v,i,(j-1) as nat);
        assert(crate::front_guard::vm_spent(fs,v,j)
            ==crate::front_guard::vm_spent(fs,v,(j-1) as nat)+v[j-1].active.vm_ticks(fs));
    }
}

#[verifier::spinoff_prover]
fn reached_endpoint(fs:&[Function],c:&cursor::Cursor,h:&H,before:Option<usize>,
        Ghost(bytes):Ghost<Seq<u8>>,Ghost(files):Ghost<Output>,
        Ghost(path):Ghost<DrivePath>,Ghost(i):Ghost<int>)->(done:bool)
    requires route(fs@,bytes,files,path),render::projected(fs@,bytes,files,path),
        0<=i<path.v.len(),visit(fs@,bytes,files,path,i),
        cursor::tracks(c,path.v[i]),state_linked(h,path.v[i]),endpoint_matches(fs@,path,before),
    ensures done==(i+1==path.v.len()),
{
    let ghost q=path.v[i];
    let k=fs[c.live.id].code[c.live.pc].kind;
    proof {
        assert(k==q.active.kind(fs@));
        assert(procedure::valid_function(fs@,PRIMITIVES@,c.live.id as int));
        assert(procedure::valid_row(fs@,PRIMITIVES@,c.live.id as int,c.live.pc as int));
        if i+1<path.v.len() {
            let r=path.v[i+1];
            assert(render::flow::action(fs@,q,r));
            if before.is_some() {
                let end=path.v.len()-1;
                assert(visit(fs@,bytes,files,path,end));
                assert(crate::front_guard::vm_spent(fs@,path.v,(i+1) as nat)
                    ==crate::front_guard::vm_spent(fs@,path.v,i as nat)+q.active.vm_ticks(fs@));
                spent_monotone(fs@,path.v,(i+1) as nat,end as nat);
                if let Kind::Call(callee)=k {
                    assert(q.call(fs@,r));
                    assert(procedure::entered(fs@,q.active.id,callee,q.active.vm,r.active.vm,r.active.slots));
                    assert(q.active.vm.frame.depth<128);
                    assert(q.active.vm.frame.depth==1+q.callers.len());
                }
                assert(q.active.vm.fuel==before.unwrap() ==> !terminal_attempt(fs@,q));
            }
        } else {
            assert(q==path.v.last());
        }
    }
    match before {
        None=>c.held.is_empty() && matches!(k,Kind::Return|Kind::Finish),
        Some(fuel)=> {
            let can_fail_here=match k {
                Kind::Call(id)=>fs[id].args>0 || c.held.len()==127,
                Kind::Loop|Kind::If(_)|Kind::Local(_)|Kind::Text{..}|Kind::Op(_)=>true,
                _=>false,
            };
            assert(can_fail_here==terminal_attempt(fs@,q));
            h.fuel==fuel as u64 && can_fail_here
        },
    }
}

// Erasable field views for the boot and state_linked checks.
pub struct HStateProjection {
    pub mode: u64,
    pub table: u64,
    pub fault: u8,
    pub heap: Seq<Seq<u64>>,
    pub stack: Seq<u64>,
    pub fuel: u64,
    pub memory: u64,
    pub files: procedure::ReplayFiles,
    pub budget: u64,
    pub bytes: (Seq<u8>, Seq<u8>),
    pub pending: Seq<u8>,
    pub name: Seq<u8>,
}

pub closed spec fn root_projection(root: &ReplayStart, source: Seq<u8>) -> HStateProjection {
    HStateProjection {
        mode: 3, table: 0, fault: 0,
        heap: Seq::new(root.heap.words().len(), |i: int| root.heap.words()[i]@),
        stack: values(root.stack@), fuel: root.fuel as u64,
        memory: (256000000 - 8 * source.len()) as u64,
        files: root.files.view(), budget: 50331648,
        bytes: (Seq::empty(), Seq::empty()), pending: Seq::empty(), name: Seq::empty(),
    }
}

pub(in super::super) closed spec fn h_projection(h: &H) -> HStateProjection {
    HStateProjection {
        mode: h.mode, table: h.table, fault: h.fault,
        heap: Seq::new(h.heap@.len(), |i: int| h.heap@[i]@),
        stack: h.stack@, fuel: h.fuel, memory: h.memory,
        files: h.files.view(), budget: h.budget,
        bytes: (h.bytes@[0]@, h.bytes@[1]@), pending: h.pending@, name: h.name@,
    }
}

pub(in super::super) proof fn ordinary_read_point(h: &H, point: HStateProjection)
    requires
        h.launch_clear(), h.mode == 0, h.table == 0, h.fault == 0,
        h.fuel == 499_999_997, h.budget == 50_331_648,
        point == (HStateProjection {
            heap: h.words(), memory: h.memory, ..render::ordinary_native_source_open()
        }),
    ensures h_projection(h) == point,
{
    let actual = h_projection(h);
    assert(actual.stack =~= point.stack);
    assert(actual.bytes.0 =~= point.bytes.0 && actual.bytes.1 =~= point.bytes.1);
    assert(actual.name =~= point.name && actual.pending =~= point.pending);
}

#[verifier::spinoff_prover]
pub(in super::super) proof fn project_read_append(
    before: &H, after: &H, dst: u64, data: Seq<u8>,
)
    requires before.fault == 0, after.fault == 0, 0 < dst < before.heap@.len(),
        before.read_result(after, dst, false, data),
    ensures render::native_read_appended(h_projection(before), h_projection(after), dst as int, data),
{
    let start = h_projection(before);
    let end = h_projection(after);
    let expected = render::native_read_projection(start, dst as int, data);
    vstd::assert_seqs_equal!(end.heap, expected.heap, i => {
        if i == dst {
            assert(end.heap[i] =~= start.heap[i] + Seq::new(data.len(), |j: int| data[j] as u64));
        } else {
            assert(after.heap@[i] == before.heap@[i]);
        }
    });
    assert(end == expected);
}

pub(in super::super) open spec fn ordinary_entry_projection(h: &H,
    source: Seq<u8>, table: Seq<u8>, p: HStateProjection) -> bool {
    &&& p == h_projection(h)
    &&& p.mode == 0 && p.table == 0 && p.fault == 0
    &&& p.stack.len() == 0 && p.files == (procedure::ReplayFiles { rust: None, nodes: None })
    &&& p.bytes.0.len() == 0 && p.bytes.1.len() == 0 && p.pending.len() == 0 && p.name.len() == 0
    &&& p.fuel == 499_999_997 && p.budget == 50_331_648
    &&& source.len() <= 524288 && table.len() <= 524288
    &&& p.memory as int + 8 * (source.len() + table.len()) == 256_000_000
    &&& p.heap.len() == 6 && p.heap[0].len() == 0
    &&& p.heap[1] == Seq::new(source.len(), |i: int| source[i] as u64)
    &&& p.heap[2] == Seq::new(table.len(), |i: int| table[i] as u64)
    &&& p.heap[3].len() == 0 && p.heap[4].len() == 0 && p.heap[5].len() == 0
}

pub(in super::super) proof fn project_ordinary_entry(h: &H,
    source: Seq<u8>, table: Seq<u8>, p: HStateProjection)
    requires h.ordinary_loaded(source, table), p == h_projection(h),
    ensures ordinary_entry_projection(h, source, table, p),
{
    assert(p.heap[1] == h.heap@[1]@ && p.heap[2] == h.heap@[2]@);
}

// The successful branch of H::read_mode, expressed on erased state.
pub(in super::super) open spec fn read_mode_projection(p: HStateProjection) -> HStateProjection {
    HStateProjection { stack: p.stack.push(p.mode), fuel: (p.fuel - 2) as u64, ..p }
}

pub(super) proof fn stack_fuel_only(before: &H, after: &H)
    requires before.env(after), before.heap@ == after.heap@, before.fault == after.fault,
    ensures h_projection(after) == (HStateProjection {
        stack: after.stack@, fuel: after.fuel, ..h_projection(before)
    }),
{
    let p = h_projection(before);
    let q = h_projection(after);
    vstd::assert_seqs_equal!(q.heap, p.heap, i => {
        assert(after.heap@[i] == before.heap@[i]);
    });
}

// The ordinary literal allocates one new word buffer. Unlike a mode-3
// replay, this step starts from the already loaded six-slot receiver.
pub(super) proof fn ordinary_names_projection(before: &H, after: &H, literal: Seq<u8>)
    requires before.fault == 0, before.text_result(literal, after), after.fault == 0,
    ensures h_projection(after) == (HStateProjection {
        heap: h_projection(before).heap.push(Seq::new(literal.len(), |i: int| literal[i] as u64)),
        memory: after.memory, stack: after.stack@, fuel: after.fuel, ..h_projection(before)
    }),
{
    let p = h_projection(before);
    let q = h_projection(after);
    let cells = Seq::new(literal.len(), |i: int| literal[i] as u64);
    vstd::assert_seqs_equal!(q.heap, p.heap.push(cells), i => {
        if i < p.heap.len() { assert(after.heap@[i] == before.heap@[i]); }
    });
}

pub(super) proof fn ordinary_table_projection(before: &H, after: &H)
    requires before.env(after), before.empty_added(after), before.fault == after.fault,
    ensures h_projection(before).stack == before.stack@,
        h_projection(after) == (HStateProjection {
        heap: h_projection(before).heap.push(Seq::empty()),
        stack: after.stack@, fuel: after.fuel, ..h_projection(before)
    }),
{
    let p = h_projection(before);
    let q = h_projection(after);
    vstd::assert_seqs_equal!(q.heap, p.heap.push(Seq::<u64>::empty()), i => {
        if i < p.heap.len() { assert(after.heap@[i] == before.heap@[i]); }
        else { assert(q.heap[i] =~= Seq::<u64>::empty()); }
    });
}

pub(super) proof fn read_mode_projection_agrees(before: &H, after: &H)
    requires before.fault == 0, before.fuel >= 2, before.stack@.len() < 16384,
        before.read_mode(after),
    ensures h_projection(after) == read_mode_projection(h_projection(before)),
{
    let p = h_projection(before);
    let q = h_projection(after);
    assert(before.env(after) && before.heap@ == after.heap@);
    vstd::assert_seqs_equal!(q.heap, p.heap, i => {
        assert(after.heap@[i] == before.heap@[i]);
    });
}

pub(super) proof fn read_mode_projection_result(before: &H) -> (out: (HStateProjection, HStateProjection))
    requires before.fault == 0, before.fuel >= 2, before.stack@.len() < 16384,
    ensures out.0 == h_projection(before),
        out.0.stack == before.stack@ && out.0.mode == before.mode && out.0.fault == before.fault
            && out.0.fuel == before.fuel,
        out.1 == read_mode_projection(out.0),
        forall |after: &H| #[trigger] before.read_mode(after) ==> h_projection(after) == out.1,
{
    let p = h_projection(before);
    let next = read_mode_projection(p);
    assert forall |after: &H| #[trigger] before.read_mode(after) implies h_projection(after) == next by {
        read_mode_projection_agrees(before, after);
    }
    (p, next)
}

// Handle 1 is a word buffer in both ordinary launch and self replay.
// Its successful Len determines the erased successor from the input alone.
pub(super) open spec fn source_len_projection(p: HStateProjection) -> HStateProjection {
    HStateProjection {
        stack: p.stack.drop_last().push(p.heap[1].len() as u64),
        fuel: (p.fuel - 3) as u64,
        ..p
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn source_len_projection_matches(before: &H, after: &H)
    requires before.fault == 0, 0 < before.stack@.len(),
        before.stack@.last() == 1, 1 < before.heap@.len(),
        before.ordinary_len_read(after)
            || (before.ready() && before.ran(after, 13) && after.fault == 0),
    ensures h_projection(after) == source_len_projection(h_projection(before)),
        after.stack@ == before.stack@.drop_last().push(before.heap@[1]@.len() as u64),
        after.fuel as int + 3 == before.fuel,
{
    let p = h_projection(before);
    let q = h_projection(after);
    if before.ordinary_len_read(after) {
        assert(before.view_cells(1) == before.heap@[1]@);
    } else {
        let stack = before.stack@;
        assert(arity(13u64) == 1);
        assert(stack.take(stack.len() - 1) =~= stack.drop_last());
    }
    assert(before.env(after) && after.heap@ == before.heap@);
    assert(q.heap =~= p.heap) by {
        assert forall |i: int| 0 <= i < p.heap.len() implies
            #[trigger] q.heap[i] == p.heap[i] by {
            assert(after.heap@[i] == before.heap@[i]);
        }
    }
    assert(p.heap[1] == before.heap@[1]@);
    assert(after.fault == before.fault && after.fuel as int + 3 == before.fuel);
    assert(after.stack@ == before.stack@.drop_last().push(before.heap@[1]@.len() as u64));
    assert(q == source_len_projection(p));
}

pub closed spec fn boot_projection_loaded(p: &HStateProjection, source: Seq<u8>) -> bool {
    &&& p.mode == 3 && p.table == 0 && p.fault == 0
    &&& p.stack.len() == 0 && p.files == (procedure::ReplayFiles { rust: None, nodes: None })
    &&& p.bytes.0.len() == 0 && p.bytes.1.len() == 0
    &&& p.pending.len() == 0 && p.name.len() == 0
    &&& p.budget == 50331648 && p.fuel == 499999997
    &&& source.len() <= 524288 && p.memory as int + 8 * source.len() == 256000000
    &&& p.heap.len() == 4 && p.heap[0].len() == 0
    &&& p.heap[1] == Seq::new(source.len(), |i: int| source[i] as u64)
    &&& p.heap[2].len() == 0 && p.heap[3].len() == 0
}

pub closed spec fn projection_linked(p: &HStateProjection, q: RowPoint) -> bool {
    let m = q.heaps.last();
    &&& p.mode == 3 && p.table == 0 && p.fault == 0
    &&& m.valid() && p.heap.len() == m.words().len()
    &&& forall |i: int| 0 <= i < m.words().len() ==> #[trigger] p.heap[i] == m.words()[i]@
    &&& p.memory as int + 8 * m.used() == 256000000
    &&& values(q.active.vm.stack) == p.stack && p.fuel == q.active.vm.fuel
    &&& p.files == q.files && save::valid_files(q.files, p.budget)
}

proof fn h_projection_linked(h: &H, q: RowPoint)
    requires state_linked(h,q),
    ensures projection_linked(&h_projection(h),q),
{
    let p = h_projection(h);
    let words = q.heaps.last().words();
    assert forall |i: int| 0 <= i < words.len() implies
        #[trigger] p.heap[i] == words[i]@ by {
        assert(h.heap@[i]@ == words[i]@);
    };
}

// Row points carry the new stack and fuel. The other H fields come from
// the incoming projection, including the buffers the replay does not record.
pub(super) open spec fn stack_fuel_projection(p: HStateProjection, next: RowPoint) -> HStateProjection {
    HStateProjection { stack: values(next.active.vm.stack), fuel: next.active.vm.fuel as u64, ..p }
}

spec fn local_fuel_projection(p: HStateProjection) -> HStateProjection {
    HStateProjection { fault: 1, ..p }
}

spec fn local_fuel_refusal(fs: Seq<Function>, path: DrivePath, end: Stopped,
    fault: DriveFault, p: HStateProjection) -> bool {
    let next = local_fuel_projection(p);
    &&& path.v.last().active.kind(fs) is Local
    &&& render::local_stop(fs,path,end,fault)
    &&& projection_linked(&p,path.v.last())
    &&& p.fuel == 0
    &&& next.stack == values(end.stack) && next.fuel == end.fuel
    &&& next.files == end.files && save::valid_files(end.files,next.budget)
    &&& 3 + crate::front_guard::vm_spent(fs,path.v,(path.v.len()-1) as nat)
        + (p.fuel - next.fuel) + next.fuel == path.budget
}

proof fn local_fuel_projection_link(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    end: Stopped, fault: DriveFault, p: HStateProjection)
    requires path.failed(fs,bytes,end,fault), path.v.last().active.kind(fs) is Local,
        render::local_stop(fs,path,end,fault), projection_linked(&p,path.v.last()),
    ensures local_fuel_refusal(fs,path,end,fault,p),
{}

spec fn raw_take_fuel(op: Operation) -> bool {
    matches!(op, Operation::Raw((Err(DataFault::Take(Fault::Fuel)), _)))
}

spec fn raw_take_projection(p: HStateProjection) -> HStateProjection {
    HStateProjection { fault: 1, fuel: 0, stack: p.stack.take(p.stack.len()-raw::popped(p.fuel)), ..p }
}

spec fn raw_take_refusal(fs: Seq<Function>, path: DrivePath, end: Stopped,
    op: Operation, p: HStateProjection) -> bool {
    let q = path.v.last();
    let a = q.active.vm;
    let k = q.active.kind(fs);
    let next = raw_take_projection(p);
    &&& matches!(k, Kind::Op(25 | 26)) && projection_linked(&p,q)
    &&& op == Operation::Raw((Err(DataFault::Take(Fault::Fuel)),None))
    &&& a.frame.base + 4 <= p.stack.len() && p.fuel < 5
    &&& end.segment == path.seg.last() && end.heap == q.heaps.last()
    &&& end.stack == a.stack.take(a.stack.len()-raw::popped(p.fuel))
    &&& next.stack == values(end.stack) && next.fuel == end.fuel
    &&& next.files == end.files && save::valid_files(end.files,next.budget)
    &&& 3 + crate::front_guard::vm_spent(fs,path.v,(path.v.len()-1) as nat)
        + (p.fuel - next.fuel) + next.fuel == path.budget
}

#[verifier::spinoff_prover]
proof fn raw_take_projection_link(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    end: Stopped, id: usize, pos: usize, i: usize, op: Operation, before: &H, after: &H)
    requires raw_take_fuel(op), path.failed(fs,bytes,end,DriveFault::Data(id,pos,op)),
        path.v.len() > 0, i == 25 || i == 26, path.v.last().active.kind(fs) == Kind::Op(i),
        procedure::valid_row(fs,PRIMITIVES@,path.v.last().active.id as int,
            path.v.last().active.vm.frame.pc as int),
        state_linked(before,path.v.last()), before.changed(after,i as u64),
    ensures raw_take_refusal(fs,path,end,op,h_projection(before)),
        h_projection(after) == raw_take_projection(h_projection(before)),
{
    let q = path.v.last();
    let a = q.active.vm;
    let k = Kind::Op(i);
    let seg = path.seg.last();
    h_projection_linked(before,q);
    crate::audit_rules::raw_rows();
    assert(a.frame.base+4 <= a.stack.len());
    if let Operation::Raw(status) = op {
        assert(procedure::raw_instruction(k,&seg,&end.segment,a.frame.base,
            a.stack,end.stack,a.fuel,end.fuel,status));
        if a.fuel >= 5 {
            let r = choose |r| #[trigger] procedure::raw_completion(k,&seg,&end.segment,
                a.stack,end.stack,a.fuel,end.fuel,r,status);
            assert(false);
        }
        let n = a.stack.len()-raw::popped(before.fuel);
        assert(end.stack == a.stack.take(n) && end.fuel == 0);
        vstd::assert_seqs_equal!(values(end.stack), values(a.stack).take(n));
    }
}

spec fn raw_output_fuel(op: Operation) -> bool {
    matches!(op, Operation::Raw((Err(DataFault::Output(Fault::Fuel)), _)))
}

spec fn raw_output_projection(p: HStateProjection) -> HStateProjection {
    HStateProjection { fault: 1, fuel: 0, stack: p.stack.take(p.stack.len()-4), ..p }
}

spec fn raw_output_refusal(fs: Seq<Function>, path: DrivePath, end: Stopped,
    fault: DriveFault, p: HStateProjection) -> bool {
    let q = path.v.last();
    let a = q.active.vm;
    let k = q.active.kind(fs);
    let next = raw_output_projection(p);
    &&& projection_linked(&p,q)
    &&& match fault {
        DriveFault::Data(id,pos,Operation::Raw(status)) => {
            &&& matches!(k, Kind::Op(25 | 26))
            &&& id == q.active.id && pos == fs[id as int].code@[a.frame.pc as int].pos
            &&& status.0 == Err(DataFault::Output(Fault::Fuel)) && status.1.is_some()
            &&& procedure::raw_instruction(k,&path.seg.last(),&end.segment,a.frame.base,
                a.stack,end.stack,a.fuel,end.fuel,status)
        },
        _ => false,
    }
    &&& p.stack.len() >= 4 && p.fuel == 5
    &&& next.stack == values(end.stack) && next.fuel == end.fuel
    &&& end.heap == q.heaps.last()
    &&& next.files == end.files && save::valid_files(end.files,next.budget)
    &&& 3 + crate::front_guard::vm_spent(fs,path.v,(path.v.len()-1) as nat)
        + (p.fuel - next.fuel) + next.fuel == path.budget
}

#[verifier::spinoff_prover]
proof fn raw_output_projection_link(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    path: DrivePath, end: Stopped, id: usize, pos: usize, op: Operation, p: HStateProjection)
    requires matches!(path.v.last().active.kind(fs), Kind::Op(25 | 26)),
        raw_output_fuel(op), projection_linked(&p,path.v.last()),
        path.failed(fs,bytes,end,DriveFault::Data(id,pos,op)),
        render::instruction_stop(fs,bytes,files,path,end,DriveFault::Data(id,pos,op)),
    ensures raw_output_refusal(fs,path,end,DriveFault::Data(id,pos,op),p),
{
    let a = path.v.last().active.vm;
    assert(a.fuel == 5 && end.fuel == 0);
    assert(render::paid_suffix(a,end,true,false));
    assert(end.stack == a.stack.take(a.stack.len()-4));
    vstd::assert_seqs_equal!(values(end.stack), values(a.stack).take(a.stack.len()-4));
}

// The rejected replay seal has no result word. The already executed raw
// instruction supplies the word when the physical push can pay its tick.
spec fn raw_seal_projection(p: HStateProjection, i: usize) -> HStateProjection {
    if p.fuel == 5 {
        raw_output_projection(p)
    } else {
        let w = choose |w: u64| #[trigger] raw::accepts(i as u64,p.stack,w);
        HStateProjection { fault: 0, fuel: (p.fuel-6) as u64,
            stack: p.stack.take(p.stack.len()-4).push(w), ..p }
    }
}

proof fn raw_seal_word_unique(i: usize, s: Seq<u64>, a: u64, b: u64)
    requires i == 25 || i == 26, s.len() >= 4,
        raw::accepts(i as u64,s,a), raw::accepts(i as u64,s,b),
    ensures a == b,
{
    let k = s[s.len()-4];
    let x = s[s.len()-3];
    let y = s[s.len()-2];
    let z = s.last();
    if i == 25 && crate::business_graph::row_domain(k,x,y,z) {
        crate::business_graph::result_unique(crate::business_graph::io(k,x,y,z,a),
            crate::business_graph::io(k,x,y,z,b));
    }
}

spec fn raw_seal_refusal(fs: Seq<Function>, path: DrivePath, end: Stopped,
    op: Operation, p: HStateProjection, next: HStateProjection) -> bool {
    let q = path.v.last();
    let a = q.active.vm;
    let s = a.stack;
    let n = s.len()-4;
    let seg = path.seg.last();
    let k = q.active.kind(fs);
    let pop = p.stack.take(p.stack.len()-4);
    &&& projection_linked(&p,q) && s.len() >= 4
    &&& end.heap == q.heaps.last() && end.files == p.files && end.segment == seg
    &&& end.stack == s.take(n) && values(end.stack) == pop && end.fuel + 5 == p.fuel
    &&& match op {
        Operation::Raw((Err(DataFault::Host(bad)), None)) =>
            matches!(k, Kind::Op(25 | 26))
            && procedure::raw_completion(k,&seg,&end.segment,s,end.stack,a.fuel,end.fuel,
                Err(bad),(Err(DataFault::Host(bad)),None)),
        _ => false,
    }
    &&& if p.fuel == 5 {
        next == raw_output_projection(p)
    } else {
        let w = next.stack.last();
        &&& p.fuel >= 6
        &&& if k == Kind::Op(26) { w == 1 } else { raw::accepts(25,p.stack,w) }
    }
    &&& next == raw_seal_projection(p, if k == Kind::Op(25) {25} else {26})
    &&& 3 + crate::front_guard::vm_spent(fs,path.v,(path.v.len()-1) as nat)
        + (p.fuel - next.fuel) + next.fuel == path.budget
}

#[verifier::spinoff_prover]
proof fn raw_seal_projection_link(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    end: Stopped, id: usize, pos: usize, i: usize, op: Operation, before: &H, after: &H)
    requires raw::seal(op), path.failed(fs,bytes,end,DriveFault::Data(id,pos,op)),
        path.v.len() > 0, i == 25 || i == 26, path.v.last().active.kind(fs) == Kind::Op(i),
        procedure::valid_row(fs,PRIMITIVES@,path.v.last().active.id as int,
            path.v.last().active.vm.frame.pc as int),
        state_linked(before,path.v.last()), before.changed(after,i as u64), end.fuel + 5 == before.fuel,
    ensures raw_seal_refusal(fs,path,end,op,h_projection(before),h_projection(after)),
{
    let q = path.v.last();
    let a = q.active.vm;
    let s = a.stack;
    let seg = path.seg.last();
    let k = Kind::Op(i);
    let n = s.len()-4;
    h_projection_linked(before,q);
    crate::audit_rules::raw_rows();
    assert(a.frame.base+4 <= s.len());
    assert(procedure::can_invoke(k,PRIMITIVES@,0,a.frame.base,s,a.fuel));
    if let Operation::Raw(status) = op {
        let r = choose |r| #[trigger] procedure::raw_completion(k,&seg,&end.segment,
            s,end.stack,a.fuel,end.fuel,r,status);
        assert(r.is_err());
        assert(end.stack == s.take(n));
        vstd::assert_seqs_equal!(values(end.stack), values(s).take(n));
        if before.fuel > 5 {
            assert(crate::business_graph::row_domain(s[n].value,s[n+1].value,s[n+2].value,s[n+3].value));
            assert(before.stack@[n] == s[n].value && before.stack@[n+1] == s[n+1].value
                && before.stack@[n+2] == s[n+2].value && before.stack@.last() == s[n+3].value);
            let t = after.stack@.last();
            let p = h_projection(before);
            assert(raw::accepts(i as u64,p.stack,t));
            let w = choose |w: u64| #[trigger] raw::accepts(i as u64,p.stack,w);
            raw_seal_word_unique(i,p.stack,t,w);
            assert(h_projection(after) == raw_seal_projection(p,i));
        }
    }
}

spec fn first_nonbyte_at(cells: Seq<u64>, at: int) -> bool {
    &&& 0 <= at < cells.len() && cells[at] > 255
    &&& forall |j: int| 0 <= j < at ==> #[trigger] cells[j] <= 255
}

spec fn save_nonbyte_projection(p: HStateProjection) -> HStateProjection {
    let cells = p.heap[p.stack.last() as int];
    let at = choose |at: int| first_nonbyte_at(cells,at);
    HStateProjection {
        fault: 5, fuel: (p.fuel-3) as u64, stack: p.stack.take(p.stack.len()-2),
        budget: (p.budget-cells.len()) as u64, pending: byte_values(cells.take(at)),
        name: byte_values(p.heap[p.stack[p.stack.len()-2] as int]), ..p
    }
}

spec fn save_nonbyte_refusal(fs: Seq<Function>, path: DrivePath, end: Stopped,
    p: HStateProjection) -> bool {
    let q = path.v.last();
    let a = q.active.vm;
    let cells = p.heap[p.stack.last() as int];
    let next = save_nonbyte_projection(p);
    &&& q.active.kind(fs) == Kind::Op(24) && projection_linked(&p,q)
    &&& p.stack.len() >= 2 && p.fuel >= 3
    &&& save::boot(p.heap[p.stack[p.stack.len()-2] as int])
    &&& end.heap == q.heaps.last() && end.segment == path.seg.last() && next.files == end.files
    &&& next.stack == values(end.stack) && next.fuel == end.fuel
    &&& packed(cells,next.pending,5)
    &&& next.budget + cells.len() + save::size_of_msg(end.files.rust)
        + save::size_of_msg(end.files.nodes) == 50331648
    &&& 3 + crate::front_guard::vm_spent(fs,path.v,(path.v.len()-1) as nat)
        + (p.fuel - next.fuel) + next.fuel == path.budget
}

#[verifier::spinoff_prover]
proof fn save_nonbyte_projection_link(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    end: Stopped, id: usize, pos: usize, op: Operation, before: &H, after: &H)
    requires save::nonbyte(op), path.failed(fs,bytes,end,DriveFault::Data(id,pos,op)),
        path.v.len() > 0, path.v.last().active.kind(fs) == Kind::Op(24),
        procedure::valid_row(fs,PRIMITIVES@,path.v.last().active.id as int,
            path.v.last().active.vm.frame.pc as int),
        usize::BITS == 64,
        state_linked(before,path.v.last()), before.stored(after), after.fault == 5,
        same(after,&end.heap,end.stack,end.fuel),
        save::name_scope(&path.v.last().heaps.last(),path.v.last().active.vm.stack,op),
    ensures save_nonbyte_refusal(fs,path,end,h_projection(before)),
        h_projection(after) == save_nonbyte_projection(h_projection(before)),
{
    let q = path.v.last();
    let p = h_projection(before);
    let s = q.active.vm.stack;
    let m = q.heaps.last();
    let d = before.stack@.last();
    let k = before.stack@[before.stack@.len()-2];
    h_projection_linked(before,q);
    crate::audit_rules::save_row();
    assert(q.active.vm.frame.base+2 <= s.len());
    assert(before.fuel >= 3 && before.good(d) && before.good(k) && before.filed(after,d,k));
    assert(d == s.last().value && k == s[s.len()-2].value);
    let cells = p.heap[d as int];
    assert(cells == before.heap@[d as int]@ && p.heap[k as int] == m.words()[k as int]@);
    assert(packed(cells,after.pending@,5));
    correspondence(cells,after.pending@,5);
    let cut = after.pending@.len() as int;
    assert(first_nonbyte_at(cells,cut));
    let at = choose |at: int| first_nonbyte_at(cells,at);
    assert(at == cut) by {
        if at < cut {
            assert(cells[at] <= 255);
        } else if cut < at {
            assert(cells[cut] <= 255);
        }
    };
    assert(procedure::argument_status::<procedure::SaveFault>(24,2,m.words().len() as usize,
       q.active.vm.frame.base,s,q.active.vm.fuel).0.is_ok());
    assert(procedure::save_plan(&m,k,d,procedure::ARTIFACT_LIMIT,q.files.present()) ==
        Err(DataFault::Host(procedure::SaveFault::NonByte)));
    assert(procedure::byte_cells(m.words()[k as int]@));
    assert(save::boot(p.heap[k as int]));
    assert(h_projection(after) == save_nonbyte_projection(p));
}

spec fn projects_buffer_op(i: usize) -> bool {
    12 <= i <= 22 || i == 27
}

// Buffer operations may replace a heap version and its charged-cell count.
// Both come from the same successor that supplies the stack and fuel.
spec fn buffer_projection(p: HStateProjection, r: RowPoint) -> HStateProjection {
    let m = r.heaps.last();
    HStateProjection {
        heap: Seq::new(m.words().len(), |i: int| m.words()[i]@),
        memory: (256000000 - 8 * m.used()) as u64,
        ..stack_fuel_projection(p, r)
    }
}

proof fn buffer_projection_matches(before: &H, after: &H, q: RowPoint, r: RowPoint)
    requires input(before, q), input(after, r),
        before.files == after.files, before.budget == after.budget,
        before.bytes == after.bytes, before.pending == after.pending, before.name == after.name,
    ensures h_projection(after) == buffer_projection(h_projection(before), r),
{
    let actual = h_projection(after);
    let expected = buffer_projection(h_projection(before), r);
    assert(actual.heap =~= expected.heap) by {
        assert forall |i: int| 0 <= i < actual.heap.len() implies
            #[trigger] actual.heap[i] == expected.heap[i] by {
            assert(after.heap@[i]@ == r.heaps.last().words()[i]@);
        };
    };
}

proof fn buffer_projection_link(p: HStateProjection, q: RowPoint, r: RowPoint)
    requires projection_linked(&p, q), r.heaps.last().valid(), r.files == q.files,
    ensures projection_linked(&buffer_projection(p, r), r),
{
    crate::buffer_rules::replay_limits();
    let m = r.heaps.last();
    let next = buffer_projection(p, r);
    assert forall |i: int| 0 <= i < m.words().len() implies
        #[trigger] next.heap[i] == m.words()[i]@ by {};
}

spec fn save_projection(p: HStateProjection, q: RowPoint, r: RowPoint) -> HStateProjection {
    let s = q.active.vm.stack;
    let key = s[s.len()-2].value as int;
    HStateProjection {
        files: r.files, budget: save::available(r.files) as u64,
        name: procedure::byte_values(q.heaps.last().words()[key]@), pending: Seq::empty(),
        ..stack_fuel_projection(p, r)
    }
}

proof fn save_projection_matches(before: &H, after: &H, q: RowPoint, r: RowPoint)
    requires state_linked(before, q), state_linked(after, r), before.stored(after),
        q.active.vm.stack.len() >= 2,
    ensures h_projection(after) == save_projection(h_projection(before), q, r),
{
    let s = q.active.vm.stack;
    let key = s[s.len()-2].value;
    assert(before.stack@[before.stack@.len()-2] == key);
    assert(before.good(key));
    assert(before.heap@[key as int]@ == q.heaps.last().words()[key as int]@);
    assert(after.pending@ =~= Seq::<u8>::empty());
}

#[verifier::spinoff_prover]
proof fn save_projection_link(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    path: DrivePath, at: int, p: HStateProjection)
    requires route(fs,bytes,files,path), 0 <= at < path.v.len()-1,
        path.v[at].active.kind(fs) == Kind::Op(24), projection_linked(&p, path.v[at]),
    ensures ({
        let q = path.v[at];
        let r = path.v[at+1];
        let next = save_projection(p, q, r);
        let payload = procedure::byte_values(q.heaps.last().words()[q.active.vm.stack.last().value as int]@);
        let nodes = next.name == procedure::NODES_NAME@;
        &&& projection_linked(&next, r)
        &&& nodes || next.name == procedure::RUST_NAME@
        &&& p.files.at(nodes).is_none()
        &&& next.files == save::next_files(p.files, nodes, payload)
        &&& next.budget + payload.len() == p.budget
        &&& next.pending.len() == 0
        &&& next.stack == p.stack.take(p.stack.len()-2)
        &&& next.fuel + 3 == p.fuel
        &&& path.seg[at] == path.seg[at+1]
    }),
{
    let q = path.v[at];
    let r = path.v[at+1];
    render::project(fs,bytes,files,path);
    assert(visit(fs,bytes,files,path,at));
    assert(render::word_action(fs,q,r));
    assert(q.record_answer(fs,r,&path.seg[at],&path.seg[at+1]));
    save::add_one(fs,q,r);
    assert(save::valid_files(r.files, save::available(r.files) as u64));
}

#[verifier::spinoff_prover]
proof fn text_projection_link(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    path: DrivePath, at: int, start: usize, end: usize, p: HStateProjection)
    requires route(fs,bytes,files,path), 0 <= at < path.v.len()-1,
        path.v[at].active.kind(fs) == (Kind::Text { start, end }),
        projection_linked(&p, path.v[at]),
    ensures ({
        let r = path.v[at+1];
        let next = buffer_projection(p, r);
        let payload = Seq::new((end - start) as nat, |i: int| bytes[start + i] as u64);
        &&& start <= end <= bytes.len()
        &&& projection_linked(&next, r)
        &&& next.heap == p.heap.push(payload)
        &&& next.memory + 8 * payload.len() == p.memory
        &&& next.stack == p.stack.push(p.heap.len() as u64)
        &&& next.fuel + 1 == p.fuel
        &&& path.seg[at] == path.seg[at+1]
    }),
{
    let q = path.v[at];
    let r = path.v[at+1];
    let next = buffer_projection(p, r);
    let heap = q.heaps.last();
    let after = r.heaps.last();
    let payload = Seq::new((end - start) as nat, |i: int| bytes[start + i] as u64);
    render::project(fs,bytes,files,path);
    assert(visit(fs,bytes,files,path,at));
    assert(statement::buffer_action(fs,bytes,q,r));
    assert(heap.added(&after,payload));
    buffer_projection_link(p,q,r);
    assert(next.heap =~= p.heap.push(payload)) by {
        assert forall |i: int| 0 <= i < next.heap.len() implies
            #[trigger] next.heap[i] == p.heap.push(payload)[i] by {
            if i < p.heap.len() {
                assert(after.words()[i] == heap.words()[i]);
                assert(p.heap[i] == heap.words()[i]@);
            }
        };
    };
}

#[verifier::spinoff_prover]
proof fn raw_projection_link(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    path: DrivePath, at: int, i: usize, p: HStateProjection) -> (op: Operation)
    requires route(fs,bytes,files,path), 0 <= at < path.v.len()-1,
        i == 25 || i == 26, path.v[at].active.kind(fs) == Kind::Op(i),
        projection_linked(&p, path.v[at]),
    ensures ({
        let r = path.v[at+1];
        let next = stack_fuel_projection(p, r);
        &&& projection_linked(&next, r)
        &&& p.stack.len() >= 4 && next.fuel + 6 == p.fuel
        &&& next.stack == p.stack.take(p.stack.len()-4).push(next.stack.last())
        &&& raw::accepts(i as u64, p.stack, next.stack.last())
    }),
        op is Raw, op.completed(),
        operation(path.v[at],Kind::Op(i),bytes,&path.seg[at],
            snapshot(path.v[at+1],path.seg[at+1]),op),
{
    let q = path.v[at];
    let r = path.v[at+1];
    let a = q.active.vm;
    let b = r.active.vm;
    let k = Kind::Op(i);
    render::project(fs,bytes,files,path);
    assert(visit(fs,bytes,files,path,at));
    assert(q.record_step(fs,bytes,r,&path.seg[at],&path.seg[at+1]));
    assert(q.record_answer(fs,r,&path.seg[at],&path.seg[at+1]));
    crate::audit_rules::raw_rows();
    let ready = choose |u: ReplayState| #[trigger] q.data_done(fs,bytes,r,u)
        && procedure::step_result::<()>(fs,q.active.id as int,u,b,Ok(ReplayProgress::Moved));
    assert(b.stack == ready.stack && b.fuel == ready.fuel);
    assert(b.stack == a.stack.take(a.stack.len()-4).push(b.stack.last()));
    vstd::assert_seqs_equal!(values(b.stack), values(a.stack).take(a.stack.len()-4).push(b.stack.last().value));
    completed_op(fs,bytes,path,at,i)
}

proof fn control_projection_link(fs: Seq<Function>, q: RowPoint, r: RowPoint, p: HStateProjection)
    requires projection_linked(&p, q),
        !(q.active.kind(fs) is Op), !(q.active.kind(fs) is Text),
        q.heaps == r.heaps, q.files == r.files,
        render::local_effect(fs, q, r), render::flow::action(fs, q, r),
    ensures projection_linked(&stack_fuel_projection(p, r), r), ({
        let next = stack_fuel_projection(p, r);
        match q.active.kind(fs) {
            Kind::Local(op) => next.fuel + 1 == p.fuel
                && crate::control::physical_local(op, p.stack, values(q.active.slots), q.active.vm.fuel)
                    == (next.stack, values(r.active.slots), Ok(())),
            Kind::Loop => next.stack == p.stack && next.fuel + 1 == p.fuel,
            Kind::End(_) | Kind::Break(_) | Kind::Else(_) => next == p,
            _ => true,
        }
    }),
{}

// The word update comes from the emitted instruction. Its provenance and
// seal/edge receipt come from the same recorded segment transition.
#[verifier::spinoff_prover]
proof fn numeric_projection_link(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    path: DrivePath, at: int, i: usize, p: HStateProjection) -> (op: Operation)
    requires route(fs,bytes,files,path), 0 <= at < path.v.len()-1,
        i < 12, path.v[at].active.kind(fs) == Kind::Op(i), projection_linked(&p, path.v[at]),
    ensures ({
        let next = stack_fuel_projection(p, path.v[at+1]);
        let n = p.stack.len();
        &&& projection_linked(&next, path.v[at+1])
        &&& render::physical_binary(i, p.stack, p.fuel, next.stack, next.fuel, 0)
        &&& next.fuel + 4 == p.fuel
        &&& i == 0 ==> next.stack.last() as int
            == (p.stack[n-2] as int + p.stack[n-1] as int) % 0x10000000000000000
    }),
        op is Numeric, op.completed(),
        operation(path.v[at],Kind::Op(i),bytes,&path.seg[at],
            snapshot(path.v[at+1],path.seg[at+1]),op),
{
    let q = path.v[at];
    let r = path.v[at+1];
    render::project(fs,bytes,files,path);
    assert(visit(fs,bytes,files,path,at));
    assert(render::binary_move(fs,bytes,files,q,r));
    assert(q.heaps == r.heaps && q.files == r.files);
    completed_op(fs,bytes,path,at,i)
}

proof fn replay_boot_projection(fs: Seq<Function>, root: &ReplayStart, source: Seq<u8>)
    requires source.len() <= 524288, root.initial(fs, source, 500000000),
    ensures boot_projection_loaded(&root_projection(root, source), source),
{}

#[verifier::spinoff_prover]
proof fn initial_h_projection(fs: Seq<Function>, source: Seq<u8>, path: DrivePath)
    -> (p: HStateProjection)
    requires source.len() <= 524288, path.budget == 500000000,
        path.start.initial(fs, source, path.budget), path.start.starts(fs, path.v, path.seg),
    ensures p == root_projection(&path.start, source),
        projection_linked(&p, path.v[0]), boot_projection_loaded(&p, source),
        path.v[0] == path.start.first_point(fs),
        p.heap[1] == Seq::new(source.len(), |i: int| source[i] as u64),
        p.fuel == path.start.fuel, p.fuel + 3 == path.budget,
{
    let root = &path.start;
    let q = path.v[0];
    let p = root_projection(root, source);
    replay_boot_projection(fs, root, source);
    assert(q == root.first_point(fs));
    assert(q.heaps.last() == root.heap);
    assert forall |i: int| 0 <= i < p.heap.len() implies
        #[trigger] p.heap[i] == root.heap.words()[i]@ by {};
    p
}

proof fn start_self_projection(fs: Seq<Function>, root: &ReplayStart, source: Seq<u8>, h: &H)
    requires source.len() <= 524288, root.initial(fs, source, 500000000),
        h.boot_loaded(source), h.ready(), same(h, &root.heap, root.stack@, root.fuel),
        h.files.view() == root.files.view(), h.budget == 50331648,
    ensures h_projection(h) == root_projection(root, source),
{
    let actual = h_projection(h);
    let expected = root_projection(root, source);
    assert(actual.heap =~= expected.heap) by {
        assert forall |i: int| 0 <= i < actual.heap.len() implies
            #[trigger] actual.heap[i] == expected.heap[i] by {
            assert(h.heap@[i]@ == root.heap.words()[i]@);
        };
    };
    assert(actual.bytes.0 =~= expected.bytes.0);
    assert(actual.bytes.1 =~= expected.bytes.1);
    assert(actual.pending =~= expected.pending);
    assert(actual.name =~= expected.name);
}

pub closed spec fn projected_successor(kind: Kind, q: RowPoint, r: RowPoint,
    before: HStateProjection) -> HStateProjection {
    match kind {
        Kind::Op(24) => save_projection(before,q,r),
        Kind::Text { .. } => buffer_projection(before,r),
        Kind::Op(i) if projects_buffer_op(i) => buffer_projection(before,r),
        _ => stack_fuel_projection(before,r),
    }
}

pub open spec fn erased_file_step(fs: Seq<Function>, path: DrivePath, at: int,
    before: HStateProjection, after: HStateProjection) -> bool {
    let q = path.v[at];
    let s = q.active.vm.stack;
    if q.active.kind(fs) == Kind::Op(24) {
        let data = s.last().value as int;
        let nodes = after.name == procedure::NODES_NAME@;
        let contents = procedure::byte_values(q.heaps.last().words()[data]@);
        &&& (nodes || after.name == procedure::RUST_NAME@)
        &&& before.files.at(nodes).is_none()
        &&& after.files.at(nodes) == Some(contents)
        &&& after.files.at(!nodes) == before.files.at(!nodes)
        &&& after.budget + contents.len() == before.budget
        &&& after.pending.len() == 0
    } else {
        after.files == before.files && after.budget == before.budget
    }
}

pub open spec fn erased_step(fs: Seq<Function>, path: DrivePath, at: int,
    before: HStateProjection, after: HStateProjection) -> bool {
    let q = path.v[at];
    let r = path.v[at+1];
    &&& projection_linked(&before,q) && projection_linked(&after,r)
    &&& before.files == q.files && after.files == r.files
    &&& before.fuel == q.active.vm.fuel && after.fuel == r.active.vm.fuel
    &&& q.record_answer(fs,r,&path.seg[at],&path.seg[at+1])
    &&& after == projected_successor(q.active.kind(fs),q,r,before)
    &&& erased_file_step(fs,path,at,before,after)
}

#[verifier::spinoff_prover]
proof fn completed_erased_step(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    path: DrivePath, at: int, before: &H, after: &H)
    requires route(fs,bytes,files,path), 0 <= at < path.v.len()-1,
        visit(fs,bytes,files,path,at), completed_at(fs,bytes,files,path,at,before,after),
    ensures erased_step(fs,path,at,h_projection(before),h_projection(after)),
{
    h_projection_linked(before,path.v[at]);
    h_projection_linked(after,path.v[at+1]);
    if path.v[at].active.kind(fs) == Kind::Op(24) {
        save_projection_link(fs,bytes,files,path,at,h_projection(before));
    }
}

pub open spec fn erased_prefix(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    through: int, states: Seq<HStateProjection>) -> bool {
    &&& 0 <= through < path.v.len() && states.len() == through + 1
    &&& states[0] == root_projection(&path.start,bytes)
    &&& boot_projection_loaded(&states[0],bytes)
    &&& projection_linked(&states.last(),path.v[through])
    &&& forall |at: int| 0 <= at < through ==>
        #[trigger] erased_step(fs,path,at,states[at],states[at+1])
}

#[verifier::spinoff_prover]
proof fn project_erased_step(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    path: DrivePath, at: int, before: HStateProjection) -> (after: HStateProjection)
    requires route(fs,bytes,files,path), 0 <= at < path.v.len()-1,
        visit(fs,bytes,files,path,at), projection_linked(&before,path.v[at]),
    ensures erased_step(fs,path,at,before,after),
        projection_linked(&after,path.v[at+1]),
{
    let q = path.v[at];
    let r = path.v[at+1];
    let k = q.active.kind(fs);
    let after = projected_successor(k,q,r,before);
    assert(q.vm_step(fs,bytes,r));
    if k == Kind::Op(24) {
        save_projection_link(fs,bytes,files,path,at,before);
    } else {
        assert(q.files == r.files);
        if matches!(k, Kind::Text { .. }) || matches!(k, Kind::Op(i) if projects_buffer_op(i)) {
            assert(r.heaps.last().valid());
            buffer_projection_link(before,q,r);
        } else {
            assert(q.heaps == r.heaps);
        }
    }
    after
}

#[verifier::spinoff_prover]
proof fn project_erased_prefix(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    path: DrivePath, through: nat) -> (states: Seq<HStateProjection>)
    requires bytes.len() <= 524288, path.budget == 500000000,
        route(fs,bytes,files,path), render::projected(fs,bytes,files,path), through < path.v.len(),
    ensures erased_prefix(fs,bytes,path,through as int,states),
    decreases through,
{
    if through == 0 {
        let start = initial_h_projection(fs,bytes,path);
        seq![start]
    } else {
        let at = through - 1;
        let earlier = project_erased_prefix(fs,bytes,files,path,at as nat);
        assert(visit(fs,bytes,files,path,at));
        let next = project_erased_step(fs,bytes,files,path,at,earlier.last());
        let states = earlier.push(next);
        assert forall |i: int| 0 <= i < through implies
            #[trigger] erased_step(fs,path,i,states[i],states[i+1]) by {
            if i < at {
                assert(erased_step(fs,path,i,earlier[i],earlier[i+1]));
            } else {
                assert(earlier[i] == earlier.last());
            }
        };
        states
    }
}

#[verifier::spinoff_prover]
proof fn erase_completed_prefix(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    path: DrivePath, through: int, states: Seq<H>)
    requires bytes.len() <= 524288, path.budget == 500000000,
        route(fs,bytes,files,path), completed_prefix(fs,bytes,files,path,through,states),
        render::projected(fs,bytes,files,path),
    ensures erased_prefix(fs,bytes,path,through,Seq::new(states.len(), |i: int| h_projection(&states[i]))),
{
    let erased = Seq::new(states.len(), |i: int| h_projection(&states[i]));
    if through > 0 {
        assert(completed_at(fs,bytes,files,path,through-1,&states[through-1],&states[through]));
    }
    assert(states.last() == states[through] && erased.last() == h_projection(&states[through]));
    h_projection_linked(&states[through],path.v[through]);
    replay_boot_projection(fs,&path.start,bytes);
    assert forall |i: int| 0 <= i < through implies
        #[trigger] erased_step(fs,path,i,erased[i],erased[i+1]) by {
        assert(completed_at(fs,bytes,files,path,i,&states[i],&states[i+1]));
        assert(visit(fs,bytes,files,path,i));
        completed_erased_step(fs,bytes,files,path,i,&states[i],&states[i+1]);
    };
}

// The runtime takes the failing attempt from the audit result. Witness
// indices exist only in this proof, including on zero-price returns.
#[verifier::spinoff_prover]
fn prefix(fs:&[Function],bytes:&[u8],before_fault:Option<usize>,Ghost(files):Ghost<Output>,
        Ghost(path):Ghost<DrivePath>)->(pair:(H,cursor::Cursor,Ghost<Seq<H>>))
    requires route(fs@,bytes@,files,path),bytes@.len()<=524288,path.budget==500000000,
        endpoint_matches(fs@,path,before_fault),
    ensures state_linked(&pair.0,path.v.last()),cursor::tracks(&pair.1,path.v.last()),
        3+crate::front_guard::vm_spent(fs@,path.v,(path.v.len()-1) as nat)+pair.0.fuel==path.budget,
        visit(fs@,bytes@,files,path,path.v.len()-1),
        completed_prefix(fs@,bytes@,files,path,path.v.len()-1,pair.2@),
        pair.2@.last() == pair.0,
{
    let mut machine=startup::start_self(fs,bytes,Ghost(path.start));
    let mut c=cursor::start(fs,Ghost(bytes@),Ghost(files),Ghost(path));
    let ghost mut i=0int;
    let ghost mut states=seq![machine];
    proof {
        let boot = initial_h_projection(fs@,bytes@,path);
        start_self_projection(fs@,&path.start,bytes@,&machine);
        assert(h_projection(&machine) == boot);
        assert(path.v[0]==path.start.first_point(fs@));
        assert(path.v[0].heaps.last()==path.start.heap);
        assert(state_linked(&machine,path.v[0]));
        render::project(fs@,bytes@,files,path);
    }
    loop
        invariant
            route(fs@,bytes@,files,path),bytes@.len()<=524288,path.budget==500000000,
            render::projected(fs@,bytes@,files,path),0<=i<path.v.len(),
            state_linked(&machine,path.v[i]),cursor::tracks(&c,path.v[i]),
            endpoint_matches(fs@,path,before_fault),
            completed_prefix(fs@,bytes@,files,path,i,states),states.last()==machine,
        decreases path.v.len()-i,
    {
        assert(visit(fs@,bytes@,files,path,i));
        let done=reached_endpoint(fs,&c,&machine,before_fault,Ghost(bytes@),Ghost(files),Ghost(path),Ghost(i));
        if done {
            assert(i==path.v.len()-1);
            return (machine,c,Ghost(states));
        }
        assert(render::local_effect(fs@,path.v[i],path.v[i+1]));
        let row=fetch(&c,fs,Ghost(path.v[i]));
        match fs[row.id].code[row.pc].kind {
            Kind::Call(_) | Kind::Return | Kind::Finish =>
                cursor::nested(&mut c,fs,&machine,Ghost(bytes@),Ghost(files),Ghost(path),Ghost(i)),
            _=>cursor::ordinary(&mut c,fs,&machine,Ghost(bytes@),Ghost(files),Ghost(path),Ghost(i)),
        }
        let ghost before=machine;
        advance(&mut machine,fs,bytes,&row,Ghost(files),Ghost(path),Ghost(i));
        proof {
            let next=states.push(machine);
            assert forall |at: int| 0 <= at < i + 1 implies
                #[trigger] completed_at(fs@,bytes@,files,path,at,&next[at],&next[at+1]) by {
                if at < i {
                    assert(completed_at(fs@,bytes@,files,path,at,&states[at],&states[at+1]));
                } else {
                    assert(states[i]==before);
                    assert(completed_at(fs@,bytes@,files,path,i,&before,&machine));
                }
            }
            states = next;
            i = i + 1;
        }
    }
}

spec fn root_return_projection(before: HStateProjection) -> HStateProjection {
    let pop = before.stack.len() == 1 && (before.files.rust.is_some() || before.files.nodes.is_some());
    let request = pop && before.stack[0] == 0;
    HStateProjection {
        fault: if request { 0 } else { 25 },
        stack: if pop { before.stack.drop_last() } else { before.stack },
        ..before
    }
}

proof fn root_return_projection_matches(before: &H, after: &H, request: bool)
    requires root_return(before,after,request),
    ensures h_projection(after) == root_return_projection(h_projection(before)),
{}

// The retained last replay row is the input of the generated root return.
// The replay seal belongs to root_outcome, and the return preserves the saved bytes.
pub closed spec fn erased_root(fs: Seq<Function>, bytes: Seq<u8>, files: Output, path: DrivePath,
    end: ReplayStart, seal: Option<Seal>, states: Seq<HStateProjection>, finish: HStateProjection) -> bool {
    let n = path.v.len()-1;
    &&& render::root_outcome(fs,bytes,files,path,end,Ok(seal))
    &&& erased_prefix(fs,bytes,path,n,states)
    &&& finish == root_return_projection(states.last())
    &&& finish.mode == 3 && finish.table == 0
    &&& finish.files == end.files.view() && save::valid_files(finish.files,finish.budget)
    &&& finish.fuel == end.fuel
    &&& finish.heap.len() == end.heap.words().len()
    &&& forall |i: int| 0 <= i < finish.heap.len() ==> #[trigger] finish.heap[i] == end.heap.words()[i]@
    &&& finish.memory as int + 8 * end.heap.used() == 256000000
    &&& 3 + crate::front_guard::vm_spent(fs,path.v,n as nat) + finish.fuel == path.budget
    &&& if finish.files.rust.is_some() || finish.files.nodes.is_some() {
        finish.fault == 0 && finish.stack.len() == 0
    } else {
        finish.fault == 25 && finish.stack == seq![0u64]
    }
}

#[verifier::spinoff_prover]
proof fn project_erased_root(fs: Seq<Function>, bytes: Seq<u8>, files: Output, path: DrivePath,
    end: ReplayStart, seal: Option<Seal>) -> (result: (Seq<HStateProjection>,HStateProjection))
    requires bytes.len() <= 524288, path.budget == 500000000,
        render::indexed(fs,bytes,files), render::root_outcome(fs,bytes,files,path,end,Ok(seal)),
    ensures erased_root(fs,bytes,files,path,end,seal,result.0,result.1),
{
    let n = path.v.len()-1;
    let states = project_erased_prefix(fs,bytes,files,path,n as nat);
    let finish = root_return_projection(states.last());
    assert(values(end.stack@) =~= seq![0u64]);
    (states,finish)
}

#[verifier::spinoff_prover]
proof fn erase_completed_root(fs: Seq<Function>, bytes: Seq<u8>, files: Output, path: DrivePath,
    end: ReplayStart, seal: Option<Seal>, states: Seq<H>, h: &H)
    requires bytes.len() <= 524288, path.budget == 500000000,
        render::indexed(fs,bytes,files), render::root_outcome(fs,bytes,files,path,end,Ok(seal)),
        completed_prefix(fs,bytes,files,path,path.v.len()-1,states),
        root_return(&states.last(),h,h.fault==0),
    ensures erased_root(fs,bytes,files,path,end,seal,
        Seq::new(states.len(), |i: int| h_projection(&states[i])),h_projection(h)),
{
    let n = path.v.len()-1;
    let projected = Seq::new(states.len(), |i: int| h_projection(&states[i]));
    erase_completed_prefix(fs,bytes,files,path,n,states);
    root_return_projection_matches(&states.last(),h,h.fault==0);
    assert(projected.last() == h_projection(&states.last()));
    assert(values(end.stack@) =~= seq![0u64]);
}

/// A fixed audit path determines each projection, including the root return.
#[verifier::spinoff_prover]
proof fn erased_prefix_agrees(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    through: int, a: Seq<HStateProjection>, b: Seq<HStateProjection>, i: int)
    requires erased_prefix(fs,bytes,path,through,a), erased_prefix(fs,bytes,path,through,b),
        0 <= i <= through,
    ensures a[i] == b[i],
    decreases i,
{
    if i > 0 {
        erased_prefix_agrees(fs,bytes,path,through,a,b,i-1);
        assert(erased_step(fs,path,i-1,a[i-1],a[i]));
        assert(erased_step(fs,path,i-1,b[i-1],b[i]));
    }
}

#[verifier::spinoff_prover]
proof fn erased_root_agrees(fs: Seq<Function>, bytes: Seq<u8>, files: Output, path: DrivePath,
    end: ReplayStart, seal: Option<Seal>, a: Seq<HStateProjection>, first: HStateProjection,
    b: Seq<HStateProjection>, second: HStateProjection)
    requires erased_root(fs,bytes,files,path,end,seal,a,first),
        erased_root(fs,bytes,files,path,end,seal,b,second),
    ensures first == second,
{
    reveal(erased_root);
    let n = path.v.len()-1;
    erased_prefix_agrees(fs,bytes,path,n,a,b,n);
    assert(a.last() == b.last());
}

/// The successful core audit has a mathematical execution on the same source
/// and artifacts, ending with a generated request to publish both full files.
pub open spec fn audited_erasure(fs: Seq<Function>, bytes: Seq<u8>, rust: Seq<u8>, split: usize,
    nodes: Seq<u8>, budget: usize, end: ReplayStart, seal: Option<Seal>) -> bool {
    let files = Output { rust: rust.skip(split as int), nodes };
    exists |path: DrivePath, states: Seq<HStateProjection>, finish: HStateProjection|
        #[trigger] erased_root(fs,bytes,files,path,end,seal,states,finish)
        && crate::front_guard::drive_delivered(path,&end,fs,bytes,seal)
        && erased_prefix(fs,bytes,path,path.v.len()-1,states)
        && path.budget == budget
        && (budget == 500000000 ==> path == audit_path(fs,bytes,rust,split,nodes,end,seal))
        && finish.fault == 0 && finish.stack.len() == 0
        && finish.files.rust == Some(rust) && finish.files.nodes == Some(nodes)
        && finish.budget + rust.len() + nodes.len() == 50331648
        && finish.fuel == end.fuel
}

#[verifier::spinoff_prover]
pub proof fn prove_audited_erasure(fs: Seq<Function>, bytes: Seq<u8>, rust: Seq<u8>, split: usize,
    nodes: Seq<u8>, end: ReplayStart, seal: Option<Seal>)
    requires bytes.len() <= 524288, render::audited(fs,bytes,rust,split,nodes,500000000,end,seal),
    ensures audited_erasure(fs,bytes,rust,split,nodes,500000000,end,seal),
{
    let path = audit_path(fs,bytes,rust,split,nodes,end,seal);
    let files = Output { rust: rust.skip(split as int), nodes };
    let (states,finish) = project_erased_root(fs,bytes,files,path,end,seal);
    assert(erased_root(fs,bytes,files,path,end,seal,states,finish));
}

/// An audit file discrepancy preserves the exact files already saved. A
/// generated request can still occur if either saved file is present.
pub open spec fn saved_replay_erasure(fs: Seq<Function>, bytes: Seq<u8>, rust: Seq<u8>, split: usize,
    nodes: Seq<u8>, budget: usize, saved: procedure::ReplayFiles) -> bool {
    let files = Output { rust: rust.skip(split as int), nodes };
    exists |path: DrivePath, end: ReplayStart, seal: Option<Seal>, states: Seq<HStateProjection>,
        finish: HStateProjection|
        #[trigger] erased_root(fs,bytes,files,path,end,seal,states,finish)
        && crate::front_guard::drive_delivered(path,&end,fs,bytes,seal)
        && erased_prefix(fs,bytes,path,path.v.len()-1,states)
        && path.budget == budget && finish.files == saved
        && render::first_saved_discrepancy(saved,rust,nodes).is_some()
        && (finish.fault == 0 <==> saved.rust.is_some() || saved.nodes.is_some())
}

spec fn root_return(before: &H, after: &H, request: bool) -> bool {
    let pop = before.stack@.len() == 1
        && (before.files.rust.is_some() || before.files.nodes.is_some());
    &&& before.env(after) && after.heap == before.heap && after.fuel == before.fuel
    &&& request == (pop && before.stack@[0] == 0)
    &&& after.fault == if request { 0u8 } else { 25u8 }
    &&& after.stack@ == if pop { before.stack@.drop_last() } else { before.stack@ }
}

// Use the actual successful audit witness and both complete outputs. The
// user suffix is located after the checked runtime, not a second program.
#[verifier::spinoff_prover]
fn complete(fs:&[Function],bytes:&[u8],end:&ReplayStart,
        Ghost(rust):Ghost<Seq<u8>>,Ghost(split):Ghost<usize>,Ghost(nodes):Ghost<Seq<u8>>,
        Ghost(path):Ghost<DrivePath>,Ghost(seal):Ghost<Option<Seal>>)->(machine:H)
    requires bytes@.len()<=524288,path.budget==500000000,
        split<=rust.len(),end.files.view().rust==Some(rust),end.files.view().nodes==Some(nodes),
        render::indexed(fs@,bytes@,Output{rust:rust.skip(split as int),nodes}),
        crate::front_guard::drive_delivered(path,end,fs@,bytes@,seal),
        render::root_outcome(fs@,bytes@,Output{rust:rust.skip(split as int),nodes},path,*end,Ok(seal)),
    ensures machine.fault==0,machine.mode==3,machine.stack@.len()==0,
        machine.files.view()==end.files.view(),machine.fuel==end.fuel,
        matched(&machine,&end.heap),machine.budget+rust.len()+nodes.len()==50331648,
        3+crate::front_guard::vm_spent(fs@,path.v,(path.v.len()-1) as nat)+machine.fuel==500000000,
        forall |states: Seq<HStateProjection>, finish: HStateProjection|
            #[trigger] erased_root(fs@,bytes@,Output{rust:rust.skip(split as int),nodes},path,*end,seal,states,finish)
            ==> finish == h_projection(&machine),
        exists |states: Seq<H>| #[trigger]
            completed_prefix(fs@,bytes@,Output{rust:rust.skip(split as int),nodes},path,path.v.len()-1,states)
            && root_return(&states.last(),&machine,true)
            && erased_root(fs@,bytes@,Output{rust:rust.skip(split as int),nodes},path,*end,seal,
                Seq::new(states.len(), |i: int| h_projection(&states[i])),h_projection(&machine)),
{
    let ghost files=Output{rust:rust.skip(split as int),nodes};
    let (mut h,_,Ghost(states))=prefix(fs,bytes,None,Ghost(files),Ghost(path));
    proof {
        assert(same(&h,&end.heap,end.stack@,end.fuel));
        assert(h.stack@[0]==end.stack@[0].value);
        assert(h.files.rust.is_some() && h.files.nodes.is_some());
    }
    let request=h.launch_self_return();
    assert(request);
    assert(root_return(&states.last(),&h,request));
    proof {
        erase_completed_root(fs@,bytes@,files,path,*end,seal,states,&h);
        let projected = Seq::new(states.len(), |i: int| h_projection(&states[i]));
        assert forall |s: Seq<HStateProjection>, finish: HStateProjection|
            #[trigger] erased_root(fs@,bytes@,files,path,*end,seal,s,finish)
            implies finish == h_projection(&h) by {
            erased_root_agrees(fs@,bytes@,files,path,*end,seal,projected,h_projection(&h),s,finish);
        }
    }
    h
}

// The audit fixes the witness. The running frame determines each operand.
pub closed spec fn audit_path(fs:Seq<Function>,bytes:Seq<u8>,rust:Seq<u8>,split:usize,
        nodes:Seq<u8>,end:ReplayStart,seal:Option<Seal>)->DrivePath
    recommends render::audited(fs,bytes,rust,split,nodes,500000000,end,seal),
{
    let files=Output{rust:rust.skip(split as int),nodes};
    choose |p:DrivePath| #[trigger] crate::front_guard::drive_delivered(p,&end,fs,bytes,seal)
        && p.budget==500000000 && render::root_outcome(fs,bytes,files,p,end,Ok(seal))
}

// Both audit entry points supply a successful preparation and comparison
// on the same complete file. Interpret the audit's selected path.
#[verifier::spinoff_prover]
fn from_audit<'a,E,Args,C:FnWithRequiresEnsures<Args,Result<render::RuntimeRun,E>>>(
        fs:&[Function],bytes:&[u8],end:&ReplayStart,
        Ghost(rust):Ghost<Seq<u8>>,Ghost(split):Ghost<usize>,Ghost(nodes):Ghost<Seq<u8>>,
        Ghost(seal):Ghost<Option<Seal>>,Ghost(check):Ghost<C>,
        Ghost(arguments):Ghost<spec_fn(&'a [u8])->Args>,
        Ghost(prepared):Ghost<spec_fn(Seq<u8>,render::RuntimeRun)->bool>)->(machine:H)
    requires bytes@.len()<=524288,
        render::audited(fs@,bytes@,rust,split,nodes,500000000,*end,seal),
        render::runtime_checked_by(rust,split,check,arguments,prepared),
    ensures
        render::runtime_checked_by(rust,split,check,arguments,prepared),
        machine.fault==0,machine.mode==3,machine.stack@.len()==0,
        machine.files.view().rust==Some(rust),machine.files.view().nodes==Some(nodes),
        matched(&machine,&end.heap),machine.fuel==end.fuel,
        machine.budget+rust.len()+nodes.len()==50331648,
        ({
            let path=audit_path(fs@,bytes@,rust,split,nodes,*end,seal);
            let files=Output{rust:rust.skip(split as int),nodes};
            &&& render::encoded(fs@,bytes@,files.rust,files.nodes)
            &&& render::indexed(fs@,bytes@,files)
            &&& exists |states: Seq<H>| #[trigger]
                completed_prefix(fs@,bytes@,files,path,path.v.len()-1,states)
                && root_return(&states.last(),&machine,true)
                && erased_root(fs@,bytes@,files,path,*end,seal,
                    Seq::new(states.len(), |i: int| h_projection(&states[i])),h_projection(&machine))
            &&& forall |states: Seq<HStateProjection>, finish: HStateProjection|
                #[trigger] erased_root(fs@,bytes@,files,path,*end,seal,states,finish)
                ==> finish == h_projection(&machine)
            &&& 3+crate::front_guard::vm_spent(fs@,path.v,(path.v.len()-1) as nat)+machine.fuel==500000000
        }),
{
    let ghost path=audit_path(fs@,bytes@,rust,split,nodes,*end,seal);
    complete(fs,bytes,end,Ghost(rust),Ghost(split),Ghost(nodes),Ghost(path),Ghost(seal))
}
}

// The last failed attempt is outside the prefix of successful edges.
pub use last::prove_saved_replay_erasure;
mod last {
use super::*;
verus! {
// A failed replay seal consumes the two operands before any physical
// result is pushed. The generated machine does not run a seal itself.
#[verifier::spinoff_prover]
fn numeric(h:&mut H,i:usize,Ghost(fs):Ghost<Seq<Function>>,Ghost(bytes):Ghost<Seq<u8>>,
        Ghost(files):Ghost<Output>,Ghost(path):Ghost<DrivePath>,Ghost(end):Ghost<Stopped>,
        Ghost(id):Ghost<usize>,Ghost(pos):Ghost<usize>,Ghost(op):Ghost<Operation>)
    requires route(fs,bytes,files,path),path.failed(fs,bytes,end,DriveFault::Data(id,pos,op)),
        render::instruction_stop(fs,bytes,files,path,end,DriveFault::Data(id,pos,op)),
        state_linked(old(h),path.v.last()),path.v.last().active.kind(fs)==Kind::Op(i),i<12,
    ensures render::binary_site(fs,bytes,files,path.v.last(),i),
        old(h).env(final(h)),final(h).files.view()==end.files,matched(final(h),&end.heap),
        !op_seal(op) ==> final(h).fault!=0,
        final(h).fault!=0 ==> same(final(h),&end.heap,end.stack,end.fuel),
        final(h).fault==0 ==> final(h).fuel+1==end.fuel &&
            final(h).stack@.drop_last()==values(end.stack),
        physical_binary(i,old(h).stack@,old(h).fuel,final(h).stack@,final(h).fuel,final(h).fault),
{
    let ghost q=path.v.last();
    let ghost a=q.active.vm;
    proof {
        assert(render::binary_site(fs,bytes,files,q,i));
        assert(h.stack@.len()==a.stack.len());
    }
    let _=h.op(i as u64);
    proof {
        let s=values(a.stack);
        let t=values(end.stack);
        assert(end.heap==q.heaps.last());
        if let Operation::Numeric(r)=op {
            assert(render::binary_refusal(i,a,&path.seg.last(),end,r));
            if op_seal(op) {
                assert(ext_equal(t,s.take(s.len()-2)));
                if h.fault==0 {assert(ext_equal(h.stack@.drop_last(),t));}
            } else {
                let code=if physical_binary(i,s,a.fuel as u64,t,end.fuel as u64,4) {4u8}else{1u8};
                render::binary_unique(i,s,a.fuel as u64,h.stack@,h.fuel,h.fault,t,end.fuel as u64,code);
            }
        } else {assert(false);}
    }
}

#[verifier::spinoff_prover]
fn literal_stop(h:&mut H,bytes:&[u8],start:usize,stop:usize,Ghost(fs):Ghost<Seq<Function>>,
        Ghost(files):Ghost<Output>,Ghost(path):Ghost<DrivePath>,Ghost(end):Ghost<Stopped>,
        Ghost(id):Ghost<usize>,Ghost(pos):Ghost<usize>,Ghost(op):Ghost<Operation>)
    requires route(fs,bytes@,files,path),path.failed(fs,bytes@,end,DriveFault::Data(id,pos,op)),
        render::instruction_stop(fs,bytes@,files,path,end,DriveFault::Data(id,pos,op)),
        state_linked(old(h),path.v.last()),bytes@.len()<=524288,
        path.v.last().active.kind(fs)==(Kind::Text{start,end:stop}),
    ensures final(h).fault!=0,same(final(h),&end.heap,end.stack,end.fuel),
        final(h).budget==old(h).budget, final(h).files.view()==end.files,
{
    let ghost q=path.v.last();
    let ghost a=q.active.vm;
    let ghost k=Kind::Text{start,end:stop};
    proof {
        let at=path.v.len()-1;
        let pc=a.frame.pc as int;
        assert(visit(fs,bytes@,files,path,at));
        let code=fs[id as int].code@;
        let p=choose |p:Positions| #[trigger] p.located(fs,bytes@,id,files)
            && p.at[pc].live && p.emit[pc]
            && p.at[pc].out.rust.len()<p.at[pc+1].out.rust.len()
            && interval(p.at[pc],code[pc],bytes@,p.emit[pc],p.at[pc+1],files);
        assert(statement::valid(code[pc],bytes@));
        live_prefix_bound(fs,bytes@,files,path,at);
        valid(h,&q.heaps.last(),a.stack,a.fuel);
    }
    let _=h.text(&bytes[start..stop]);
    proof {
        if let Operation::Buffer(ans)=op {
            assert(ans.is_err());
            assert(procedure::buffer_transition(k,bytes@,&q.heaps.last(),&end.heap,
                a.frame.base,a.stack,end.stack,a.fuel,end.fuel,ans));
            literal::text_join(old(h),h,&q.heaps.last(),&end.heap,a.stack,end.stack,
                bytes@,start,stop,a.frame.base,a.fuel,end.fuel,ans);
        } else {assert(false);}
    }
}
}

use crate::procedure::FinishFault;
use crate::procedure_render::AuditError;
verus! {
// Derive the terminal frame from the failed audit. An external sequence
// of observations cannot pick the endpoint or the drive witness.
spec fn ends(fs:Seq<Function>,bytes:Seq<u8>,files:Output,fault:DriveFault,
        heap:ReplayHeap,ordinal:usize,before:Option<usize>)->(ReplayStart,ReplayStart) {
    choose |start:ReplayStart,end:ReplayStart|
        #[trigger] crate::front_guard::drive_failed_at(&start,&end,fs,bytes,500000000,fault,before)
        && start.initial(fs,bytes,500000000) && end.heap==heap && end.segment.number()==ordinal
        && render::failed_outcome(fs,bytes,files,start,end,500000000,fault,before)
}
spec fn stopped(end:ReplayStart)->Stopped {
    Stopped{stack:end.stack@,fuel:end.fuel,heap:end.heap,segment:end.segment,files:end.files.view()}
}
spec fn witness(fs:Seq<Function>,bytes:Seq<u8>,files:Output,fault:DriveFault,
        start:ReplayStart,end:ReplayStart,before:Option<usize>)->DrivePath {
    match fault {
        DriveFault::Finish(f)=>choose |p:DrivePath|
            #[trigger] render::root_outcome(fs,bytes,files,p,end,Err(f))
            && p.start==start && p.budget==500000000,
        _=>choose |p:DrivePath| #[trigger] p.failed(fs,bytes,stopped(end),fault)
            && before==Some(p.v.last().active.vm.fuel)
            && p.start==start && p.budget==500000000
            && render::projected(fs,bytes,files,p)
            && render::instruction_stop(fs,bytes,files,p,stopped(end),fault),
    }
}

#[verifier::spinoff_prover]
proof fn selected(fs:Seq<Function>,bytes:Seq<u8>,rust:Seq<u8>,split:usize,nodes:Seq<u8>,
        fault:DriveFault,heap:ReplayHeap,ordinal:usize,before:Option<usize>)
    requires render::rejected(fs,bytes,rust,split,nodes,500000000,AuditError::Drive(fault,heap,ordinal,before)),
    ensures ({
        let files=Output{rust:rust.skip(split as int),nodes};
        let (start,end)=ends(fs,bytes,files,fault,heap,ordinal,before);
        let path=witness(fs,bytes,files,fault,start,end,before);
        &&& render::encoded(fs,bytes,files.rust,files.nodes)
        &&& route(fs,bytes,files,path) && path.start==start && path.budget==500000000
        &&& end.heap==heap && end.segment.number()==ordinal
        &&& match fault {
            DriveFault::Finish(f)=>before.is_none() && render::root_outcome(fs,bytes,files,path,end,Err(f)),
            _=>path.failed(fs,bytes,stopped(end),fault)
                && before==Some(path.v.last().active.vm.fuel)
                && render::instruction_stop(fs,bytes,files,path,stopped(end),fault),
        }
    }),
{
    let files=Output{rust:rust.skip(split as int),nodes};
    let (start,end)=ends(fs,bytes,files,fault,heap,ordinal,before);
    assert(render::failed_outcome(fs,bytes,files,start,end,500000000,fault,before));
    let p=witness(fs,bytes,files,fault,start,end,before);
    if let DriveFault::Finish(f)=fault {
        assert(render::root_outcome(fs,bytes,files,p,end,Err(f)));
    } else {
        assert(p.failed(fs,bytes,stopped(end),fault));
    }
}

// A nonzero return is visible to the generated machine. A seal failure
// can happen even when that machine requests publication.
#[verifier::spinoff_prover]
fn at_return(fs:&[Function],bytes:&[u8],initial:H,
        Ghost(files):Ghost<Output>,Ghost(path):Ghost<DrivePath>,Ghost(end):Ghost<ReplayStart>,
        Ghost(f):Ghost<FinishFault>)->(machine:H)
    requires bytes@.len()<=524288,path.budget==500000000,
        render::indexed(fs@,bytes@,files),render::root_outcome(fs@,bytes@,files,path,end,Err(f)),
        state_linked(&initial,path.v.last()),
    ensures matched(&machine,&end.heap),machine.fuel==end.fuel,
        machine.files.view()==end.files.view(),save::valid_files(end.files.view(),machine.budget),
        !(f is Stack), f is Nonzero ==> machine.fault==25,
        (machine.fault==0)==(f is Seal && (end.files.rust.is_some() || end.files.nodes.is_some())),
        machine.fault==0 ==> machine.stack@.len()==0,
        machine.fault==0 || machine.fault==25,
        root_return(&initial,&machine,machine.fault==0),
{
    let mut h=initial;
    proof {
        assert(same(&h,&end.heap,end.stack@,end.fuel));
        assert(h.stack@[0]==end.stack@[0].value);
    }
    let _=h.launch_self_return();
    assert(root_return(&initial,&h,h.fault==0));
    h
}
}
verus! {
spec fn save_name_rejected(q: RowPoint, fault: DriveFault) -> bool {
    match fault {
        DriveFault::Data(_, _, op) => !save::name_scope(&q.heaps.last(), q.active.vm.stack, op),
        _ => false,
    }
}

spec fn applicable(fs:Seq<Function>,path:DrivePath,fault:DriveFault)->bool {
    let q=path.v.last();
    match (q.active.kind(fs),fault) {
        (Kind::Op(i),DriveFault::Data(_,_,op))=>
            data_stop::allowed(q,i,op) || (i==24 && save_name_rejected(q,fault)),
        _=>true,
    }
}

spec fn seal_event(fault:DriveFault)->bool {
    match fault {
        DriveFault::Data(_,_,op)=>op_seal(op),
        _=>false,
    }
}

// A non-byte element is diagnosed after charging the attempted save.
// The measured length comes from the operand before the failing pop.
spec fn accounted(fs:Seq<Function>,q:RowPoint,h:&H)->bool {
    let k=q.active.vm.stack.last().value as int;
    let m=q.heaps.last().words();
    let bad_save=q.active.kind(fs)==Kind::Op(24) && h.fault==5;
    &&& bad_save ==> q.active.vm.stack.len()>=2 && 0<k<m.len()
    &&& h.budget+save::size_of_msg(q.files.rust)+save::size_of_msg(q.files.nodes)
        +(if bad_save {m[k]@.len() as int} else {0int})==50331648
}

// Use the fault and snapshot supplied by this execution, including the
// source position and any state committed before the refusal.
spec fn refused_at(fs: Seq<Function>, bytes: Seq<u8>, files: Output, path: DrivePath,
    end: Stopped, fault: DriveFault, before: &H, h: &H) -> bool {
    let q = path.v.last();
    &&& state_linked(before,q)
    &&& if let (Kind::Op(i), DriveFault::Data(id,pos,op)) = (q.active.kind(fs),fault) {
        &&& op_site(fs,bytes,files,q,i)
        &&& id == q.active.id && pos == fs[id as int].code@[q.active.vm.frame.pc as int].pos
        &&& !op.completed()
        &&& observed_op(q,i,bytes,&path.seg.last(),end,op,before,h)
        &&& if i < 12 {
            physical_binary(i,before.stack@,before.fuel,h.stack@,h.fuel,h.fault)
        } else if i == 24 {
            &&& save::refused(fs,bytes,files,path,end,id,pos,op,i,before,h)
            &&& save::nonbyte(op) ==> {
                &&& save_nonbyte_refusal(fs,path,end,h_projection(before))
                &&& h_projection(h) == save_nonbyte_projection(h_projection(before))
            }
        } else if i == 25 || i == 26 {
            &&& raw::refused(fs,bytes,files,path,end,id,pos,op,i,before,h)
            &&& raw_take_fuel(op) ==> {
                &&& raw_take_refusal(fs,path,end,op,h_projection(before))
                &&& h_projection(h) == raw_take_projection(h_projection(before))
            }
            &&& raw::seal(op) ==>
                raw_seal_refusal(fs,path,end,op,h_projection(before),h_projection(h))
            &&& raw_output_fuel(op) ==> {
                &&& raw_output_refusal(fs,path,end,fault,h_projection(before))
                &&& h_projection(h) == raw_output_projection(h_projection(before))
            }
        } else {
            refused(fs,bytes,files,path,end,id,pos,op,i,before,h)
        }
    } else if q.active.kind(fs) is Local {
        &&& local_fuel_refusal(fs,path,end,fault,h_projection(before))
        &&& h_projection(h) == local_fuel_projection(h_projection(before))
    } else { true }
}

// Replay can reject a segment after the operands are popped. When the
// generated operation succeeds it also spends a tick on its result.
spec fn compared_stop(h:&H,end:Stopped,fault:DriveFault)->bool {
    &&& h.files.view()==end.files
    &&& matched(h,&end.heap)
    &&& (control_stop::replay_only(fault) ==> h.fault==0)
    &&& (h.fault==0 ==> control_stop::replay_only(fault) || seal_event(fault))
    &&& if h.fault==0 && seal_event(fault) {
        &&& h.fuel+1==end.fuel && h.stack@.len()==end.stack.len()+1
        &&& h.stack@.drop_last()==values(end.stack)
    } else {
        same(h,&end.heap,end.stack,end.fuel)
    }
}

// Name validation can stop replay before there is a corresponding H operation.
// The returned H is the input state, and end records the paid replay attempt.
#[verifier::opaque]
spec fn instruction_refusal(fs: Seq<Function>, bytes: Seq<u8>, files: Output, path: DrivePath,
    end: Stopped, fault: DriveFault, before: &H, h: &H) -> bool {
    let q = path.v.last();
    let a = q.active.vm;
    let heap = q.heaps.last();
    let name = a.stack[a.stack.len() - 2].value;
    let data = a.stack.last().value;
    &&& state_linked(before, q)
    &&& accounted(fs, q, h)
    &&& if q.active.kind(fs) == Kind::Op(24) && save_name_rejected(q, fault) {
        &&& *h == *before
        &&& end.fuel + 3 == a.fuel && end.stack == a.stack.take(a.stack.len() - 2)
        &&& end.heap == heap && end.files == q.files && end.segment == path.seg.last()
        &&& match fault {
            DriveFault::Data(id, pos, Operation::Save(Err(DataFault::Host(reason)))) =>
                id == q.active.id && pos == fs[id as int].code@[a.frame.pc as int].pos
                    && save::replay_name_fault(&heap, name, reason)
                    && procedure::save_plan(&heap, name, data, procedure::ARTIFACT_LIMIT,
                        q.files.present()) == Err(DataFault::Host(reason)),
            _ => false,
        }
    } else {
        compared_stop(h, end, fault) && refused_at(fs, bytes, files, path, end, fault, before, h)
    }
}

#[verifier::spinoff_prover]
proof fn instruction_refusal_facts(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    path: DrivePath, end: Stopped, fault: DriveFault, before: &H, h: &H)
    requires path.v.len() > 0,
        instruction_refusal(fs,bytes,files,path,end,fault,before,h),
    ensures accounted(fs,path.v.last(),h),
        !(path.v.last().active.kind(fs) == Kind::Op(24) && save_name_rejected(path.v.last(),fault)) ==>
            compared_stop(h,end,fault) && refused_at(fs,bytes,files,path,end,fault,before,h),
        if let (Kind::Op(25 | 26), DriveFault::Data(_,_,op)) = (path.v.last().active.kind(fs),fault) {
            raw_take_fuel(op) ==> h.fault == 1
        } else { true },
{
    reveal(instruction_refusal);
    if let (Kind::Op(25 | 26), DriveFault::Data(_,_,op)) = (path.v.last().active.kind(fs),fault) {
        if raw_take_fuel(op) {
            assert(refused_at(fs,bytes,files,path,end,fault,before,h));
            assert(h_projection(h) == raw_take_projection(h_projection(before)));
        }
    }
}

#[verifier::spinoff_prover]
fn replay_save_name_rejected(h: &H, fault: &DriveFault, Ghost(q): Ghost<RowPoint>) -> (only: bool)
    requires state_linked(h, q), 2 <= q.active.vm.stack.len(),
    ensures only == save_name_rejected(q, *fault),
{
    use crate::procedure::SaveFault;
    match fault {
        DriveFault::Data(_, _, Operation::Save(Err(DataFault::Host(SaveFault::Name)))) => true,
        DriveFault::Data(_, _, Operation::Save(Err(DataFault::Host(SaveFault::NonByte)))) => {
            let name = h.stack[h.stack.len() - 2];
            if name == 0 || name >= h.heap.len() as u64 {
                return false;
            }
            assert(h.heap@[name as int]@ == q.heaps.last().words()[name as int]@);
            procedure::replay_bytes(&h.heap[name as usize]).is_none()
        },
        _ => false,
    }
}

#[verifier::spinoff_prover]
fn stop(fs:&[Function],bytes:&[u8],initial:H,c:cursor::Cursor,Ghost(files):Ghost<Output>,
        Ghost(path):Ghost<DrivePath>,Ghost(end):Ghost<Stopped>,refusal:&DriveFault)->(h:H)
    requires bytes@.len()<=524288,path.budget==500000000,
        path.failed(fs@,bytes@,end,*refusal),render::indexed(fs@,bytes@,files),
        render::instruction_stop(fs@,bytes@,files,path,end,*refusal),
        route(fs@,bytes@,files,path),state_linked(&initial,path.v.last()),
        cursor::tracks(&c,path.v.last()),
        applicable(fs@,path,*refusal),
    ensures instruction_refusal(fs@,bytes@,files,path,end,*refusal,&initial,&h),h.budget<=50331648,
        h.files.view()==end.files,
        h.budget+save::size_of_msg(end.files.rust)+save::size_of_msg(end.files.nodes)<=50331648,
        path.v.last().active.kind(fs@)!=Kind::Op(24) ==> save::valid_files(end.files,h.budget),
{
    reveal(instruction_refusal);
    let ghost fault=*refusal;
    let ghost q=path.v.last();
    let mut machine=initial;
    assert(render::local_stop(fs@,path,end,fault));
    let row=fetch(&c,fs,Ghost(q));
    let ghost before=machine;
    proof {
        assert(state_linked(&machine,q));
        assert(procedure::valid_function(fs@,PRIMITIVES@,row.id as int));
        assert(procedure::valid_row(fs@,PRIMITIVES@,row.id as int,row.pc as int));
    }
    let ghost pos=fs@[row.id as int].code@[row.pc as int].pos;
    let ghost op=match fault {DriveFault::Data(_,_,op)=>op,_=>Operation::Intrinsic(Ok(()))};
    match fs[row.id].code[row.pc].kind {
        Kind::Op(i) => {
            assert(fault==DriveFault::Data(row.id,pos,op));
            if i==24 {
                proof {
                    crate::audit_rules::save_row();
                    assert(2<=q.active.vm.stack.len());
                }
                if replay_save_name_rejected(&machine, refusal, Ghost(q)) {
                    proof {
                        if let DriveFault::Data(id,pos,Operation::Save(Err(DataFault::Host(reason)))) = fault {
                            save::replay_name_refusal(fs@,bytes@,path,end,id,pos,reason);
                        } else { assert(false); }
                    }
                    return machine;
                }
            }
            if i<12 {
                numeric(&mut machine,i,Ghost(fs@),Ghost(bytes@),Ghost(files),Ghost(path),
                    Ghost(end),Ghost(row.id),Ghost(pos),Ghost(op));
            } else {
                let _=data_stop::attempt(&mut machine,i,Ghost(fs@),Ghost(bytes@),Ghost(files),
                    Ghost(path),Ghost(end),Ghost(row.id),Ghost(pos),Ghost(op));
                if i!=24 {assert(machine.budget==before.budget);}
                if i==24 && machine.fault==5 {
                    let ghost k=q.active.vm.stack.last().value as int;
                    assert(before.stack@.last()==k);
                    assert(0<k<before.heap@.len());
                    assert(before.heap@[k]@==q.heaps.last().words()[k]@);
                }
            }
            proof {
                if (i == 25 || i == 26) && raw::seal(op) {
                    assert(before.changed(&machine,i as u64));
                    raw_seal_projection_link(fs@,bytes@,path,end,row.id,pos,i,op,&before,&machine);
                }
                if i == 24 && save::nonbyte(op) {
                    assert(machine.fault == 5);
                    assert(before.stored(&machine));
                    save_nonbyte_projection_link(fs@,bytes@,path,end,row.id,pos,op,&before,&machine);
                }
                if (i == 25 || i == 26) && raw_take_fuel(op) {
                    raw_take_projection_link(fs@,bytes@,path,end,row.id,pos,i,op,&before,&machine);
                    let p = h_projection(&before);
                    assert(h_projection(&machine) == (HStateProjection {
                        fault: 1, fuel: 0,
                        stack: p.stack.take(p.stack.len()-raw::popped(p.fuel)), ..p
                    }));
                }
                if (i == 25 || i == 26) && raw_output_fuel(op) {
                    h_projection_linked(&before,q);
                    raw_output_projection_link(fs@,bytes@,files,path,end,row.id,pos,op,h_projection(&before));
                }
                if machine.fault==0 {
                    assert(seal_event(fault));
                    assert(machine.stack@.len()==end.stack.len()+1);
                    assert(ext_equal(machine.stack@.drop_last(),values(end.stack)));
                }
                assert(observed_op(q,i,bytes@,&path.seg.last(),end,op,&before,&machine));
                assert(refused_at(fs@,bytes@,files,path,end,fault,&before,&machine));
            }
        },
        Kind::Text{start,end:limit} => {
            assert(fault==DriveFault::Data(row.id,pos,op));
            literal_stop(&mut machine,bytes,start,limit,Ghost(fs@),Ghost(files),Ghost(path),
                Ghost(end),Ghost(row.id),Ghost(pos),Ghost(op));
        },
        _=>{
            assert(c.held@.len()+1==q.active.vm.frame.depth);
            let d=c.held.len()+1;
            let _=control_stop::attempt(&mut machine,fs,&row,d,Ghost(bytes@),Ghost(files),
                Ghost(path),Ghost(end),Ghost(fault));
            proof {
                if q.active.kind(fs@) is Local {
                    h_projection_linked(&before,q);
                    local_fuel_projection_link(fs@,bytes@,path,end,fault,h_projection(&before));
                    assert(refused_at(fs@,bytes@,files,path,end,fault,&before,&machine));
                }
            }
        },
    }
    machine
}

#[verifier::spinoff_prover]
proof fn terminal_failure(fs:Seq<Function>,bytes:Seq<u8>,files:Output,path:DrivePath,
        end:Stopped,fault:DriveFault)
    requires route(fs,bytes,files,path),path.failed(fs,bytes,end,fault),
        render::instruction_stop(fs,bytes,files,path,end,fault),
    ensures terminal_attempt(fs,path.v.last()),
{
    let q=path.v.last();
    let a=q.active.vm;
    let id=q.active.id;
    let pc=a.frame.pc;
    let ins=fs[id as int].code@[pc as int];
    assert(visit(fs,bytes,files,path,path.v.len()-1));
    assert(procedure::valid_function(fs,PRIMITIVES@,id as int));
    assert(procedure::valid_row(fs,PRIMITIVES@,id as int,pc as int));
    match fault {
        DriveFault::Enter(_,_,Some(e)) => {
            assert(ins.kind is Call);
            let target=match ins.kind { Kind::Call(target)=>target, _=>0 };
            let n=fs[target as int].args;
            assert(procedure::valid_function(fs,PRIMITIVES@,target as int));
            assert(render::entry_stop(fs,bytes,files,path,end,fault));
            if e is Fuel {
                assert(a.fuel<n);
            } else {
                let next=procedure::Point{pc:(pc+1) as usize,
                    height:(ins.depth-n+1) as nat,truth:false};
                procedure::destination_arrived(fs,PRIMITIVES@,id as int,next);
                procedure::arrived_height(fs,PRIMITIVES@,id as int,next);
                assert(a.stack.len()==a.frame.base+ins.depth);
                assert(n<=ins.depth<=128 && ins.depth-n<128);
                assert(path.v[0].active.vm.frame.base==0);
                assert(a.frame.depth==q.callers.len()+1 && a.frame.depth<=128);
                assert(a.frame.base<=127*q.callers.len());
                assert(crate::control::shared_call_allowed(id,target,n,
                    a.frame.depth,a.frame.base,a.stack.len())==(a.frame.depth<128));
                assert(q.callers.len()==127);
            }
        },
        DriveFault::Data(_,_,_)=>{
            assert(matches!(ins.kind,Kind::Local(_)|Kind::Text{..}|Kind::Op(_)));
        },
        DriveFault::Control(_,_,_,_,_)=>{
            assert(matches!(ins.kind,Kind::If(_)|Kind::Loop));
        },
        _=>{assert(false);},
    }
}

#[verifier::spinoff_prover]
fn from_drive(fs:&[Function],bytes:&[u8],before_fault:Option<usize>,refusal:&DriveFault,
        Ghost(rust):Ghost<Seq<u8>>,Ghost(split):Ghost<usize>,Ghost(nodes):Ghost<Seq<u8>>,
        Ghost(heap):Ghost<ReplayHeap>,Ghost(ordinal):Ghost<usize>)
        ->(machine:H)
    requires bytes@.len()<=524288,
        render::rejected(fs@,bytes@,rust,split,nodes,500000000,AuditError::Drive(*refusal,heap,ordinal,before_fault)),
        ({let files=Output{rust:rust.skip(split as int),nodes};
            let fault=*refusal;
            let (start,end)=ends(fs@,bytes@,files,fault,heap,ordinal,before_fault);
            let path=witness(fs@,bytes@,files,fault,start,end,before_fault);
            (fault is Finish) || applicable(fs@,path,fault)}),
    ensures ({
        let files=Output{rust:rust.skip(split as int),nodes};
        let fault=*refusal;
        let (start,end)=ends(fs@,bytes@,files,fault,heap,ordinal,before_fault);
        let path=witness(fs@,bytes@,files,fault,start,end,before_fault);
        let q=path.v.last();
        let name_refusal=q.active.kind(fs@)==Kind::Op(24) && save_name_rejected(q,fault);
        &&& render::encoded(fs@,bytes@,files.rust,files.nodes)
        &&& end.heap==heap && end.segment.number()==ordinal
        &&& (exists |states: Seq<H>| #[trigger] completed_prefix(fs@,bytes@,files,path,path.v.len()-1,states)
            && if fault is Finish {
                root_return(&states.last(),&machine,machine.fault==0)
            } else {
                &&& instruction_refusal(fs@,bytes@,files,path,stopped(end),fault,&states.last(),&machine)
                &&& !name_refusal ==>
                    refused_at(fs@,bytes@,files,path,stopped(end),fault,&states.last(),&machine)
            })
        &&& machine.files.view()==end.files.view()
        &&& machine.budget+save::size_of_msg(end.files.view().rust)
            +save::size_of_msg(end.files.view().nodes)<=50331648
        &&& if let (Kind::Op(25 | 26), DriveFault::Data(_,_,op)) =
            (path.v.last().active.kind(fs@),fault) {
            raw_take_fuel(op) ==> {
                let a = path.v.last().active.vm;
                &&& before_fault == Some(a.fuel) && a.fuel < 5
                &&& op == Operation::Raw((Err(DataFault::Take(Fault::Fuel)),None))
                &&& end.segment == path.seg.last()
                &&& machine.fault == 1 && machine.fuel == 0
                &&& same(&machine,&end.heap,end.stack@,end.fuel)
                &&& save::valid_files(end.files.view(),machine.budget)
                &&& 3 + crate::front_guard::vm_spent(fs@,path.v,(path.v.len()-1) as nat)
                    + (a.fuel - machine.fuel) + machine.fuel == path.budget
            }
        } else { true }
        &&& match fault {
            DriveFault::Finish(f)=>render::root_outcome(fs@,bytes@,files,path,end,Err(f))
                && matched(&machine,&end.heap) && machine.fuel==end.fuel
                && save::valid_files(end.files.view(),machine.budget)
                && (machine.fault==0 <==> (f is Seal && (end.files.rust.is_some() || end.files.nodes.is_some())))
                && (machine.fault==0 || machine.fault==25),
            _=>{
                &&& path.failed(fs@,bytes@,stopped(end),fault)
                &&& render::instruction_stop(fs@,bytes@,files,path,stopped(end),fault)
                &&& accounted(fs@,q,&machine)
                &&& !name_refusal ==> compared_stop(&machine,stopped(end),fault)
            },
        }
    }),
{
    let ghost fault=*refusal;
    let ghost files=Output{rust:rust.skip(split as int),nodes};
    proof {selected(fs@,bytes@,rust,split,nodes,fault,heap,ordinal,before_fault);}
    let ghost (start,end)=ends(fs@,bytes@,files,fault,heap,ordinal,before_fault);
    let ghost path=witness(fs@,bytes@,files,fault,start,end,before_fault);
    proof {
        if !(fault is Finish) {
            terminal_failure(fs@,bytes@,files,path,stopped(end),fault);
        }
        assert(endpoint_matches(fs@,path,before_fault));
    }
    let (machine,c,Ghost(states))=prefix(fs,bytes,before_fault,Ghost(files),Ghost(path));
    let ghost q=path.v.last();
    let k=fs[c.live.id].code[c.live.pc].kind;
    let root=c.held.len()==0 && matches!(k,Kind::Return|Kind::Finish);
    proof {
        assert(k==q.active.kind(fs@));
        if !(fault is Finish) {
            assert(render::instruction_stop(fs@,bytes@,files,path,stopped(end),fault));
            assert(!(k is Return) && !(k is Finish));
        }
        assert(root==(fault is Finish));
        assert(states.last()==machine);
    }
    if root {
        let ghost f=match fault {DriveFault::Finish(f)=>f,_=>FinishFault::Stack};
        at_return(fs,bytes,machine,Ghost(files),Ghost(path),Ghost(end),Ghost(f))
    } else {
        let h = stop(fs,bytes,machine,c,Ghost(files),Ghost(path),Ghost(stopped(end)),refusal);
        proof {
            instruction_refusal_facts(fs@,bytes@,files,path,stopped(end),fault,&states.last(),&h);
            if let (Kind::Op(25 | 26), DriveFault::Data(_,_,op)) = (q.active.kind(fs@),fault) {
                if raw_take_fuel(op) {
                    let p = h_projection(&states.last());
                    assert(refused_at(fs@,bytes@,files,path,stopped(end),fault,&states.last(),&h));
                    assert(raw_take_refusal(fs@,path,stopped(end),op,p));
                    assert(h_projection(&h) == raw_take_projection(p));
                }
            }
        }
        h
    }
}
}

verus! {
// A files mismatch arises after the root returned zero. The runtime
// requests publication if it has either output. The receiver needs both
// complete outputs, including the runtime prelude.
spec fn saved_run(fs:Seq<Function>,bytes:Seq<u8>,files:Output,
        saved:procedure::ReplayOutputs)->(DrivePath,ReplayStart,Option<Seal>) {
    choose |path:DrivePath,end:ReplayStart,seal:Option<Seal>|
        #[trigger] crate::front_guard::drive_delivered(path,&end,fs,bytes,seal)
        && path.budget==500000000 && render::root_outcome(fs,bytes,files,path,end,Ok(seal))
        && end.files==saved
}

#[verifier::spinoff_prover]
pub proof fn prove_saved_replay_erasure(fs: Seq<Function>, bytes: Seq<u8>, rust: Seq<u8>, split: usize,
    nodes: Seq<u8>, saved: procedure::ReplayOutputs)
    requires bytes.len() <= 524288,
        render::rejected(fs,bytes,rust,split,nodes,500000000,AuditError::Files(saved)),
    ensures saved_replay_erasure(fs,bytes,rust,split,nodes,500000000,saved.view()),
{
    let files = Output { rust: rust.skip(split as int), nodes };
    let (path,end,seal) = saved_run(fs,bytes,files,saved);
    let (states,finish) = project_erased_root(fs,bytes,files,path,end,seal);
    assert(erased_root(fs,bytes,files,path,end,seal,states,finish));
}

#[verifier::spinoff_prover]
fn from_files(fs:&[Function],bytes:&[u8],
        Ghost(rust):Ghost<Seq<u8>>,Ghost(split):Ghost<usize>,Ghost(nodes):Ghost<Seq<u8>>,
        Ghost(saved):Ghost<procedure::ReplayOutputs>)->(machine:H)
    requires bytes@.len()<=524288,
        render::rejected(fs@,bytes@,rust,split,nodes,500000000,AuditError::Files(saved)),
    ensures
        machine.files.view()==saved.view(),
        machine.files.view().rust!=Some(rust) || machine.files.view().nodes!=Some(nodes),
        save::valid_files(saved.view(),machine.budget),
        machine.fault==0 || machine.fault==25,
        (machine.fault==0)==(saved.rust.is_some() || saved.nodes.is_some()),
        ({
            let files=Output{rust:rust.skip(split as int),nodes};
            let (path,end,seal)=saved_run(fs@,bytes@,files,saved);
            &&& render::root_outcome(fs@,bytes@,files,path,end,Ok(seal))
            &&& exists |states: Seq<H>| #[trigger]
                completed_prefix(fs@,bytes@,files,path,path.v.len()-1,states)
                && root_return(&states.last(),&machine,machine.fault==0)
                && erased_root(fs@,bytes@,files,path,end,seal,
                    Seq::new(states.len(), |i: int| h_projection(&states[i])),h_projection(&machine))
            &&& machine.fuel==end.fuel && matched(&machine,&end.heap)
            &&& 3+crate::front_guard::vm_spent(fs@,path.v,(path.v.len()-1) as nat)+machine.fuel==500000000
        }),
{
    let ghost files=Output{rust:rust.skip(split as int),nodes};
    let ghost (path,end,seal)=saved_run(fs@,bytes@,files,saved);
    assert(crate::front_guard::drive_delivered(path,&end,fs@,bytes@,seal));
    let (mut h,_,Ghost(states))=prefix(fs,bytes,None,Ghost(files),Ghost(path));
    proof {
        assert(same(&h,&end.heap,end.stack@,end.fuel));
        assert(h.stack@[0]==end.stack@[0].value);
    }
    let _=h.launch_self_return();
    assert(root_return(&states.last(),&h,h.fault==0));
    proof { erase_completed_root(fs@,bytes@,files,path,end,seal,states,&h); }
    h
}
}
}

mod control_stop {
use super::*;
use crate::control::Local;
verus! {
// Only replay bounds the call depth or seals the segment at a branch.
pub(super) open spec fn replay_only(fault:DriveFault)->bool {
    matches!(fault,DriveFault::Enter(_,_,Some(Fault::Stack)) |
        DriveFault::Control(_,_,Kind::If(_),_,Err(_)))
}

// Each successful take consumes the next argument on the right.
// The first unpaid take faults without undoing any of those removals.
#[verifier::spinoff_prover]
fn arguments(h:&mut H,n:usize)
    requires old(h).fault==0,old(h).fuel<n<=old(h).stack@.len(),
    ensures old(h).env(final(h)),final(h).heap==old(h).heap,
        final(h).fuel==0,final(h).fault==1,
        final(h).stack@==old(h).stack@.take(old(h).stack@.len()-old(h).fuel),
{
    let ghost s=old(h).stack@;
    let mut k=0usize;
    assert(ext_equal(s,s.take(s.len() as int)));
    while k<n
        invariant
            s==old(h).stack@,old(h).fuel<n<=s.len(),h.fuel+k==old(h).fuel,
            h.stack@==s.take(s.len()-k),old(h).env(h),
            h.heap==old(h).heap,h.fault==0,
        decreases n-k,
    {
        let word=h.take();
        if h.fault!=0 { return; }
        k+=1;
        assert(word==s[s.len()-k]);
        assert(ext_equal(h.stack@,s.take(s.len()-k)));
    }
}

#[verifier::spinoff_prover]
pub(super) fn attempt(h:&mut H,fs:&[Function],row:&Fetch,depth:usize,
        Ghost(bytes):Ghost<Seq<u8>>,Ghost(files):Ghost<Output>,
        Ghost(path):Ghost<DrivePath>,Ghost(end):Ghost<Stopped>,Ghost(fault):Ghost<DriveFault>)
        ->(runtime:bool)
    requires route(fs@,bytes,files,path),path.failed(fs@,bytes,end,fault),
        render::instruction_stop(fs@,bytes,files,path,end,fault),
        at_row(fs@,row,path.v.last()),state_linked(old(h),path.v.last()),
        depth==path.v.last().active.vm.frame.depth,
        !(path.v.last().active.kind(fs@) is Op),!(path.v.last().active.kind(fs@) is Text),
    ensures runtime==(final(h).fault!=0),!runtime==replay_only(fault),
        final(h).fault==if runtime {1u8} else {0u8},
        same(final(h),&end.heap,end.stack,end.fuel),
        final(h).files.view()==end.files,final(h).budget==old(h).budget,
        path.v.last().active.kind(fs@) is Local ==>
            h_projection(final(h)) == local_fuel_projection(h_projection(old(h))),
{
    let ghost q=path.v.last();
    let ghost a=q.active.vm;
    let ghost kind=q.active.kind(fs@);
    proof {
        assert(visit(fs@,bytes,files,path,path.v.len()-1));
        assert(procedure::valid_function(fs@,PRIMITIVES@,row.id as int));
        assert(procedure::valid_row(fs@,PRIMITIVES@,row.id as int,row.pc as int));
        match fault {
            DriveFault::Data(_,_,_) => { assert(kind is Local); },
            DriveFault::Control(_,_,_,_,result) => {
                assert(render::branch_stop(kind,a,&path.seg.last(),end,result));
            },
            DriveFault::Enter(_,_,Some(_)) => { assert(kind is Call); },
            _ => { assert(false); },
        }
        assert(q.heaps.last()==end.heap);
    }
    match fs[row.id].code[row.pc].kind {
        Kind::Local(op) => {
            assert(render::local_stop(fs@,path,end,fault));
            match op {
                Local::Set(_) => { let _=h.take(); },
                Local::Push(v) => { let _=h.p(v); },
                Local::Get(i) => { let _=h.p(row.local); },
            }
            assert(old(h).env(h) && h.heap == old(h).heap);
        },
        Kind::If(_) => {
            let v=h.take();
            proof {
                if a.fuel!=0 {
                    assert(v==a.stack.last().value);
                    assert(ext_equal(values(end.stack),values(a.stack).drop_last()));
                }
            }
        },
        Kind::Loop => { let _=h.tick(); },
        Kind::Call(target) => {
            proof {
                assert(render::entry_stop(fs@,bytes,files,path,end,fault));
                assert(procedure::valid_function(fs@,PRIMITIVES@,target as int));
                let n=fs@[target as int].args;
                let ins=fs@[row.id as int].code@[row.pc as int];
                assert(a.stack.len()==a.frame.base+ins.depth);
                assert(procedure::depth_rule(ins,n,1));
                // A valid call must also leave room for the returned word.
                let next=procedure::Point{pc:(row.pc+1) as usize,
                    height:(ins.depth-n+1) as nat,truth:false};
                procedure::destination_arrived(fs@,PRIMITIVES@,row.id as int,next);
                procedure::arrived_height(fs@,PRIMITIVES@,row.id as int,next);
                assert(n<=ins.depth<=128 && ins.depth-n<128);
                assert(path.v[0].active.vm.frame.base==0);
                assert(depth==q.callers.len()+1);
                assert(a.frame.base<=127*q.callers.len());
                assert(crate::control::shared_call_allowed(row.id,target,n,
                    depth,a.frame.base,a.stack.len())==(depth<128));
            }
            if depth<128 { arguments(h,fs[target].args); }
        },
        _ => { assert(false); },
    }
    h.fault!=0
}
}
}

// Last data operation after a verified prefix. Runtime status comes from
// the executed machine. A replay seal can fail independently of that status.
mod data_stop {
use super::*;
verus! {
pub(super) open spec fn allowed(q:RowPoint,i:usize,op:Operation)->bool {
    i==24 ==> usize::BITS==64 && save::name_scope(&q.heaps.last(),q.active.vm.stack,op)
}

#[verifier::spinoff_prover]
pub(super) fn attempt(h:&mut H,i:usize,Ghost(fs):Ghost<Seq<Function>>,Ghost(bytes):Ghost<Seq<u8>>,
        Ghost(files):Ghost<Output>,Ghost(path):Ghost<DrivePath>,Ghost(end):Ghost<Stopped>,
        Ghost(id):Ghost<usize>,Ghost(pos):Ghost<usize>,Ghost(op):Ghost<Operation>)->(runtime:bool)
    requires route(fs,bytes,files,path),path.failed(fs,bytes,end,DriveFault::Data(id,pos,op)),
        render::instruction_stop(fs,bytes,files,path,end,DriveFault::Data(id,pos,op)),
        state_linked(old(h),path.v.last()),path.v.last().active.kind(fs)==Kind::Op(i),
        12<=i<=27,allowed(path.v.last(),i,op),
    ensures
        site(fs,bytes,files,path.v.last(),i),
        runtime==(final(h).fault!=0),!op_seal(op) ==> runtime,
        i==24 && final(h).fault==5 ==> old(h).stack@.len()>=2
            && 0<old(h).stack@.last()<old(h).heap@.len(),
        matched(final(h),&end.heap),
        runtime ==> same(final(h),&end.heap,end.stack,end.fuel),
        final(h).files.view()==end.files,final(h).files==old(h).files,
        final(h).budget<=old(h).budget,
        final(h).budget+(if i==24 && final(h).fault==5 {
            old(h).heap@[old(h).stack@.last() as int]@.len() as int
        }else{0int})==old(h).budget,
        final(h).fuel<=end.fuel<=final(h).fuel+1,
        i == 24 && save::nonbyte(op) ==>
            old(h).stored(final(h)) && final(h).fault == 5,
        (i == 25 || i == 26) && (raw::seal(op) || raw_take_fuel(op)) ==>
            old(h).changed(final(h),i as u64),
        (i == 25 || i == 26) && raw_output_fuel(op) ==>
            h_projection(final(h)) == raw_output_projection(h_projection(old(h))),
        render::paid_suffix(path.v.last().active.vm,end,true,render::output_charged(op)),
        op_seal(op) ==> (i==25 || i==26) && end.segment==path.seg.last()
            && end.fuel+5==old(h).fuel && (runtime <==> old(h).fuel==5),
        !runtime ==> final(h).fuel+1==end.fuel
            && final(h).stack@==values(end.stack).push(final(h).stack@.last()),
        if i==24 {save::refused(fs,bytes,files,path,end,id,pos,op,i,old(h),final(h))}
        else if i==25 || i==26 {raw::refused(fs,bytes,files,path,end,id,pos,op,i,old(h),final(h))}
        else {refused(fs,bytes,files,path,end,id,pos,op,i,old(h),final(h))},
{
    if i==24 {
        save::stop_at(h,i,Ghost(fs),Ghost(bytes),Ghost(files),Ghost(path),Ghost(end),Ghost(id),Ghost(pos),Ghost(op));
    } else if i==25 || i==26 {
        raw::stop_at(h,i,Ghost(fs),Ghost(bytes),Ghost(files),Ghost(path),Ghost(end),Ghost(id),Ghost(pos),Ghost(op));
        proof {
            if raw_output_fuel(op) {
                assert(old(h).fuel == 5);
                assert(old(h).env(h) && old(h).heap == h.heap);
            }
        }
    } else {
        stop_at(h,i,Ghost(fs),Ghost(bytes),Ghost(files),Ghost(path),Ghost(end),Ghost(id),Ghost(pos),Ghost(op));
    }
    h.fault!=0
}
}
}

mod cursor {
use super::*;
use crate::front_guard::RowFrame;
use crate::control::Local;
pub(super) struct Live {
    pub(super) id:usize,
    pub(super) pc:usize,
    pub(super) slots:Vec<u64>,
}
pub(super) struct Cursor {
    pub(super) live:Live,
    pub(super) held:Vec<Live>,
}
verus! {
pub(super) open spec fn at(l:&Live,q:RowFrame)->bool {
    l.id==q.id && l.pc==q.vm.frame.pc && l.slots@==values(q.slots)
}
pub(super) open spec fn tracks(c:&Cursor,q:RowPoint)->bool {
    &&& at(&c.live,q.active)
    &&& c.held@.len()==q.callers.len()
    &&& forall |i:int| 0<=i<q.callers.len() ==> #[trigger] at(&c.held@[i],q.callers[i])
}
}
verus! {
// Read the operand before advance charges the instruction and pops it.
// Calls and returns have their own frame transitions.
#[verifier::spinoff_prover]
pub(super) fn ordinary(c:&mut Cursor,fs:&[Function],h:&H,Ghost(bytes):Ghost<Seq<u8>>,
        Ghost(files):Ghost<Output>,Ghost(path):Ghost<DrivePath>,Ghost(j):Ghost<int>)
    requires route(fs@,bytes,files,path),0<=j<path.v.len()-1,state_linked(h,path.v[j]),
        tracks(old(c),path.v[j]),
        ({let k=path.v[j].active.kind(fs@);!matches!(k,Kind::Call(_)|Kind::Return|Kind::Finish)}),
    ensures tracks(final(c),path.v[j+1]),final(c).held==old(c).held,
        final(c).live.id==old(c).live.id,
{
    let ghost q=path.v[j];
    let ghost r=path.v[j+1];
    proof {
        render::project(fs@,bytes,files,path);
        assert(visit(fs@,bytes,files,path,j));
        assert(render::flow::action(fs@,q,r));
        assert(render::local_effect(fs@,q,r));
        assert(render::primitive(fs@,q,r));
        assert(q.callers==r.callers && q.active.id==r.active.id);
    }
    let pc=c.live.pc;
    let k=fs[c.live.id].code[pc].kind;
    if let Kind::Local(Local::Set(slot))=k {
        c.live.slots.set(slot,h.stack[h.stack.len()-1]);
    }
    c.live.pc=match k {
        Kind::If(dst)=>if h.stack[h.stack.len()-1]==0 {dst} else {pc+1},
        Kind::End(Some(dst))|Kind::Break(dst)|Kind::Else(dst)=>dst,
        _=>pc+1,
    };
}
}

verus! {
// A saved frame points at the call itself. It resumes one instruction later.
fn restore(c:&mut Cursor)
    requires old(c).held@.len()>0,old(c).held@.last().pc<usize::MAX,
    ensures final(c).held@==old(c).held@.drop_last(),
        final(c).live.id==old(c).held@.last().id,
        final(c).live.slots==old(c).held@.last().slots,
        final(c).live.pc==old(c).held@.last().pc+1,
{
    c.live=c.held.pop().unwrap();
    c.live.pc+=1;
}

// Read the operand suffix before advance charges and pops the arguments.
// All non-argument slots start at zero, including on a zero-argument call.
#[verifier::spinoff_prover]
fn child_slots(f:&Function,s:&[u64])->(v:Vec<u64>)
    requires f.args<=f.slots<=64,f.args<=s.len(),
    ensures v@==render::entry_slots(*f,s@,f.args as nat),
{
    let mut v=Vec::new();
    let offset=s.len()-f.args;
    let ghost target=render::entry_slots(*f,s@,f.args as nat);
    while v.len()<f.slots
        invariant
            f.args<=f.slots<=64,f.args<=s.len(),offset+f.args==s.len(),
            target==render::entry_slots(*f,s@,f.args as nat),v.len()<=f.slots,
            forall |i:int| 0<=i<v.len() ==> #[trigger] v@[i]==target[i],
        decreases f.slots-v.len(),
    {
        let i=v.len();
        let x=if i<f.args {s[offset+i]} else {0u64};
        assert(x==target[i as int]);
        v.push(x);
    }
    assert(ext_equal(v@,target));
    v
}

#[verifier::spinoff_prover]
pub(super) fn nested(c:&mut Cursor,fs:&[Function],h:&H,
        Ghost(bytes):Ghost<Seq<u8>>,Ghost(files):Ghost<Output>,
        Ghost(path):Ghost<DrivePath>,Ghost(j):Ghost<int>)
    requires route(fs@,bytes,files,path),0<=j<path.v.len()-1,
        state_linked(h,path.v[j]),tracks(old(c),path.v[j]),
        (path.v[j].active.kind(fs@) is Call) || (path.v[j].active.kind(fs@) is Return)
            || (path.v[j].active.kind(fs@) is Finish),
    ensures tracks(final(c),path.v[j+1]),
{
    let ghost q=path.v[j];
    let ghost r=path.v[j+1];
    proof {
        render::project(fs@,bytes,files,path);
        assert(visit(fs@,bytes,files,path,j));
        assert(render::flow::action(fs@,q,r));
    }
    match fs[c.live.id].code[c.live.pc].kind {
        Kind::Call(id) => {
            proof {
                assert(procedure::valid_function(fs@,PRIMITIVES@,id as int));
                assert(render::entry_done(fs@,bytes,files,q,r));
            }
            let slots=child_slots(&fs[id],h.stack.as_slice());
            let mut saved=Live{id,pc:0,slots};
            core::mem::swap(&mut c.live,&mut saved);
            c.held.push(saved);
            proof {
                assert forall |i:int| 0<=i<r.callers.len() implies
                    #[trigger] at(&c.held@[i],r.callers[i]) by {
                    if i<q.callers.len() {
                        assert(at(&old(c).held@[i],q.callers[i]));
                    }
                }
            }
        },
        Kind::Return | Kind::Finish => {
            proof {
                assert(q.callers.last().kind(fs@)==Kind::Call(q.active.id));
                assert(at(&old(c).held@[q.callers.len()-1],q.callers.last()));
                assert(r.active.vm.frame.pc==q.callers.last().vm.frame.pc+1);
            }
            restore(c);
            proof {
                assert forall |i:int| 0<=i<r.callers.len() implies
                    #[trigger] at(&c.held@[i],r.callers[i]) by {
                    assert(at(&old(c).held@[i],q.callers[i]));
                }
            }
        },
        _ => { assert(false); },
    }
}
}
verus! {
// The last function is the self-mode entry. No argument or caller is
// supplied at startup. Only its declared local slots are visible.
#[verifier::spinoff_prover]
pub(super) fn start(fs:&[Function],Ghost(bytes):Ghost<Seq<u8>>,
        Ghost(files):Ghost<Output>,Ghost(path):Ghost<DrivePath>)->(c:Cursor)
    requires route(fs@,bytes,files,path),
    ensures tracks(&c,path.v[0]),c.held@.len()==0,
{
    let id=fs.len()-1;
    let n=fs[id].slots;
    assert(procedure::valid_function(fs@,PRIMITIVES@,id as int));
    let slots=child_slots(&fs[id],&[]);
    proof {
        let a=path.v[0].active;
        assert(path.v[0]==path.start.first_point(fs@));
        assert(a.slots.len()==n);
        assert forall |j:int| 0<=j<n implies #[trigger] values(a.slots)[j]==slots@[j] by {
            assert(a.slots[j]==path.start.slots@[j]);
            assert(a.slots[j].value==0);
            assert(slots@[j]==0);
        }
        assert(ext_equal(values(a.slots),slots@));
    }
    Cursor{live:Live{id,pc:0,slots},held:Vec::new()}
}
}
}
