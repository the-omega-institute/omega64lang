//! One mutable self-hosting machine along a recorded user path.
//! Each observation supplies only its function, PC and local words,
//! checked against the same replay. Operands, files and budgets are
//! produced by the executed H methods, never reset from the recording.
use super::*;
verus! {
// The numeric result uses the operands of this exact statement.
#[verifier::spinoff_prover]
fn number(h:&mut H,i:usize,Ghost(fs):Ghost<Seq<Function>>,Ghost(bytes):Ghost<Seq<u8>>,
        Ghost(files):Ghost<Output>,Ghost(path):Ghost<DrivePath>,Ghost(at):Ghost<int>)
    requires route(fs,bytes,files,path),0<=at<path.v.len()-1,state_linked(old(h),path.v[at]),
        i<12,path.v[at].active.kind(fs)==Kind::Op(i),
    ensures state_linked(final(h),path.v[at+1]),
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
    }
}

// A text literal allocates the exact slice selected by the fetched instruction.
#[verifier::spinoff_prover]
fn text(h:&mut H,bytes:&[u8],start:usize,stop:usize,Ghost(fs):Ghost<Seq<Function>>,
        Ghost(files):Ghost<Output>,Ghost(path):Ghost<DrivePath>,Ghost(at):Ghost<int>)
    requires route(fs,bytes@,files,path),0<=at<path.v.len()-1,state_linked(old(h),path.v[at]),
        bytes@.len()<=524288,path.v[at].active.kind(fs)==(Kind::Text{start,end:stop}),
    ensures state_linked(final(h),path.v[at+1]),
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
pub(super) fn step(h:&mut H,fs:&[Function],id:usize,pc:usize,slots:&[ReplayWord],
        Ghost(bytes):Ghost<Seq<u8>>,Ghost(files):Ghost<Output>,
        Ghost(path):Ghost<DrivePath>,Ghost(at):Ghost<int>)
    requires route(fs@,bytes,files,path),0<=at<path.v.len()-1,state_linked(old(h),path.v[at]),
        id==path.v[at].active.id,pc==path.v[at].active.vm.frame.pc,slots@==path.v[at].active.slots,
        !(path.v[at].active.kind(fs@) is Op),!(path.v[at].active.kind(fs@) is Text),
    ensures state_linked(final(h),path.v[at+1]),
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
                Local::Get(i) => { let _=h.p(slots[i].value); },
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
{
    if i==24 {
        save::edge(h,i,Ghost(fs),Ghost(bytes),Ghost(files),Ghost(path),Ghost(at));
    } else if i==25 || i==26 {
        proof { assert(path.v[at].record_step(fs,bytes,path.v[at+1],&path.seg[at],&path.seg[at+1])); }
        raw::edge(h,i,Ghost(fs),Ghost(bytes),Ghost(files),Ghost(path),Ghost(at));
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
    }
}
}
}

use crate::procedure::ReplayStart;
use crate::scalar_closure::Seal;

// Supplied control observations must be consecutive and belong to the
// original program. There is no supplied machine, stack, heap or output.
struct Fetch<'a> {
    id:usize,
    pc:usize,
    slots:&'a [ReplayWord],
}

verus! {
spec fn at_row(row:&Fetch,q:RowPoint)->bool {
    row.id==q.active.id && row.pc==q.active.vm.frame.pc && row.slots@==q.active.slots
}

#[verifier::spinoff_prover]
fn advance(h:&mut H,fs:&[Function],bytes:&[u8],row:&Fetch,
        Ghost(files):Ghost<Output>,Ghost(path):Ghost<DrivePath>,Ghost(at):Ghost<int>)
    requires route(fs@,bytes@,files,path),bytes@.len()<=524288,
        0<=at<path.v.len()-1,at_row(row,path.v[at]),state_linked(old(h),path.v[at]),
    ensures state_linked(final(h),path.v[at+1]),
        visit(fs@,bytes@,files,path,at),
        path.v[at].record_answer(fs@,path.v[at+1],&path.seg[at],&path.seg[at+1]),
{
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
        _ => control_relay::step(h,fs,row.id,row.pc,row.slots,
            Ghost(bytes@),Ghost(files),Ghost(path),Ghost(at)),
    }
}

spec fn follows(rows:Seq<Fetch>,path:DrivePath)->bool {
    &&& rows.len()<path.v.len()
    &&& forall |i:int| 0<=i<rows.len() ==> #[trigger] at_row(&rows[i],path.v[i])
}

// The last point is the boundary before the next instruction. A prefix
// ending in a caller or a callee is allowed. A failed attempt is not an edge.
#[verifier::spinoff_prover]
fn prefix(fs:&[Function],bytes:&[u8],rows:&[Fetch],Ghost(files):Ghost<Output>,
        Ghost(path):Ghost<DrivePath>)->(h:H)
    requires route(fs@,bytes@,files,path),bytes@.len()<=524288,path.budget==500000000,
        follows(rows@,path),
    ensures state_linked(&h,path.v[rows@.len() as int]),
        3+crate::front_guard::vm_spent(fs@,path.v,rows@.len())+h.fuel==path.budget,
        visit(fs@,bytes@,files,path,rows@.len() as int),
{
    let mut machine=startup::start_self(fs,bytes,Ghost(path.start));
    let mut i=0usize;
    proof {
        assert(path.v[0]==path.start.first_point(fs@));
        assert(path.v[0].heaps.last()==path.start.heap);
        assert(state_linked(&machine,path.v[0]));
    }
    while i<rows.len()
        invariant
            route(fs@,bytes@,files,path),bytes@.len()<=524288,path.budget==500000000,
            follows(rows@,path),i<=rows.len(),state_linked(&machine,path.v[i as int]),
        decreases rows.len()-i,
    {
        assert(at_row(&rows@[i as int],path.v[i as int]));
        advance(&mut machine,fs,bytes,&rows[i],Ghost(files),Ghost(path),Ghost(i as int));
        i+=1;
    }
    proof {
        render::project(fs@,bytes@,files,path);
        assert(visit(fs@,bytes@,files,path,i as int));
    }
    machine
}

// Use the actual successful audit witness and both complete outputs. The
// user suffix is located after the checked runtime, not a second program.
#[verifier::spinoff_prover]
fn complete(fs:&[Function],bytes:&[u8],rows:&[Fetch],end:&ReplayStart,
        Ghost(rust):Ghost<Seq<u8>>,Ghost(split):Ghost<usize>,Ghost(nodes):Ghost<Seq<u8>>,
        Ghost(path):Ghost<DrivePath>,Ghost(seal):Ghost<Option<Seal>>)->(machine:H)
    requires bytes@.len()<=524288,path.budget==500000000,
        follows(rows@,path),rows@.len()+1==path.v.len(),
        split<=rust.len(),end.files.view().rust==Some(rust),end.files.view().nodes==Some(nodes),
        render::indexed(fs@,bytes@,Output{rust:rust.skip(split as int),nodes}),
        crate::front_guard::drive_delivered(path,end,fs@,bytes@,seal),
        render::root_outcome(fs@,bytes@,Output{rust:rust.skip(split as int),nodes},path,*end,Ok(seal)),
    ensures machine.fault==0,machine.mode==3,machine.stack@.len()==0,
        machine.files.view()==end.files.view(),machine.fuel==end.fuel,
        matched(&machine,&end.heap),machine.budget+rust.len()+nodes.len()==50331648,
        3+crate::front_guard::vm_spent(fs@,path.v,rows@.len())+machine.fuel==500000000,
{
    let ghost files=Output{rust:rust.skip(split as int),nodes};
    let mut h=prefix(fs,bytes,rows,Ghost(files),Ghost(path));
    proof {
        assert(path.v[rows@.len() as int]==path.v.last());
        assert(same(&h,&end.heap,end.stack@,end.fuel));
        assert(h.stack@[0]==end.stack@[0].value);
        assert(h.files.rust.is_some() && h.files.nodes.is_some());
    }
    let request=h.launch_self_return();
    assert(request);
    h
}

// Choose from the audit alone. Observations are checked against this one
// witness, never used to select another path or supply a machine state.
spec fn audit_path(fs:Seq<Function>,bytes:Seq<u8>,rust:Seq<u8>,split:usize,
        nodes:Seq<u8>,end:ReplayStart,seal:Option<Seal>)->DrivePath
    recommends render::audited(fs,bytes,rust,split,nodes,500000000,end,seal),
{
    let files=Output{rust:rust.skip(split as int),nodes};
    choose |p:DrivePath| #[trigger] crate::front_guard::drive_delivered(p,&end,fs,bytes,seal)
        && p.budget==500000000 && render::root_outcome(fs,bytes,files,p,end,Ok(seal))
}

// The observer must still provide each function, PC and slots in order.
// Audit supplies the encoded user suffix, its index and the replay witness.
#[verifier::spinoff_prover]
fn from_audit(fs:&[Function],bytes:&[u8],rows:&[Fetch],end:&ReplayStart,
        Ghost(rust):Ghost<Seq<u8>>,Ghost(split):Ghost<usize>,Ghost(nodes):Ghost<Seq<u8>>,
        Ghost(seal):Ghost<Option<Seal>>)->(machine:H)
    requires bytes@.len()<=524288,
        render::audited(fs@,bytes@,rust,split,nodes,500000000,*end,seal),
        ({
            let path=audit_path(fs@,bytes@,rust,split,nodes,*end,seal);
            follows(rows@,path) && rows@.len()+1==path.v.len()
        }),
    ensures
        machine.fault==0,machine.mode==3,machine.stack@.len()==0,
        machine.files.view().rust==Some(rust),machine.files.view().nodes==Some(nodes),
        matched(&machine,&end.heap),machine.fuel==end.fuel,
        machine.budget+rust.len()+nodes.len()==50331648,
        ({
            let path=audit_path(fs@,bytes@,rust,split,nodes,*end,seal);
            let files=Output{rust:rust.skip(split as int),nodes};
            &&& render::encoded(fs@,bytes@,files.rust,files.nodes)
            &&& render::indexed(fs@,bytes@,files)
            &&& 3+crate::front_guard::vm_spent(fs@,path.v,rows@.len())+machine.fuel==500000000
        }),
{
    let ghost path=audit_path(fs@,bytes@,rust,split,nodes,*end,seal);
    complete(fs,bytes,rows,end,Ghost(rust),Ghost(split),Ghost(nodes),Ghost(path),Ghost(seal))
}
}
