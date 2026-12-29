//! Dispatch for eval and valid. The receiver alone can reject a segment seal.
use super::{H,input,site,same,from_point};
use vstd::prelude::*;
use alloc::vec::Vec;
use crate::control::{Fault,ReplayWord,values};
use crate::business_graph::{row_domain,replay_accepts};
use crate::procedure::{self,Kind,DataFault,raw_step,RawStatus,PRIMITIVES,Operation};
use crate::scalar_closure::{self,ReplaySegment,RawEvent,SealFault};
verus!{
pub(super) open spec fn accepts(i:u64,s:Seq<u64>,v:u64)->bool {
    let k=s[s.len()-4];
    let x=s[s.len()-3];
    let y=s[s.len()-2];
    let z=s.last();
    if !row_domain(k,x,y,z) {v==0}
    else if i==26 {v==1}
    else {replay_accepts(k,x,y,z,v)}
}
pub(super) open spec fn popped(f:u64)->int {
    if f<2 {0int}else if f<5 {f-1}else{4int}
}
}
impl H {
verus!{
pub(super) open spec fn changed(&self,e:&H,i:u64)->bool {
    let s=self.stack@;
    let n=s.len()-popped(self.fuel);
    &&& self.env(e) && e.heap==self.heap
    &&& e.fuel+(if self.fuel<6 {self.fuel as int}else{6int})==self.fuel
    &&& if self.fuel<6 {e.fault==1 && e.stack@==s.take(n)}
        else {e.fault==0 && e.stack@==s.take(n).push(e.stack@.last()) &&
            accepts(i,s,e.stack@.last())}
}
}
}
verus!{
spec fn frame(h:&H,s:Seq<ReplayWord>,f:usize,b:usize,i:usize)->bool {
    &&& h.fault==0 && h.fuel==f && h.stack@==values(s)
    &&& b+4<=s.len()<=16384 && (i==25 || i==26)
}
spec fn native_value(i:usize,s:Seq<ReplayWord>,v:u64)->bool {accepts(i as u64,values(s),v)}
spec fn sync(e:&H,t:Seq<ReplayWord>,left:usize)->bool {
    e.fuel==left && e.stack@==values(t)
}
spec fn aligned(h:&H,e:&H,i:usize,s:Seq<ReplayWord>,f:usize,b:usize,t:Seq<ReplayWord>,left:usize,
        a:&ReplaySegment,z:&ReplaySegment,r:RawStatus)->bool {
    let n=s.len()-4;
    let d=row_domain(s[n].value,s[n+1].value,s[n+2].value,s[n+3].value);
    &&& h.changed(e,i as u64)
    &&& procedure::raw_instruction(Kind::Op(i),a,z,b,s,t,f,left,r)
    &&& if f<5 {
        &&& r==(Err(DataFault::Take(Fault::Fuel)),None) && left==0 && *a==*z
        &&& e.fault==1 && t==s.take(s.len()-popped(h.fuel)) && sync(e,t,left)
    } else if let Err(DataFault::Host(bad))=r.0 {
        &&& d && r.1.is_none() && a.nodes().len()==crate::audit_rules::K5_ROWS
        &&& a.sealed(z,Err(bad)) && *z==*a && t==s.take(n) && left+5==f
    } else {
        &&& sync(e,t,left) && r.1.is_some()
        &&& if f==5 {
            &&& e.fault==1 && r.0==Err(DataFault::Output(Fault::Fuel)) && t==s.take(n) && left==0
        } else {
            &&& e.fault==0 && r.0.is_ok() && t==s.take(n).push(t.last()) && left+6==f
            &&& native_value(i,s,t.last().value)
        }
        &&& exists |w:ReplayWord,ev:RawEvent| #[trigger] procedure::raw_completion(Kind::Op(i),a,z,s,t,f,left,Ok((w,ev)),r) && scalar_closure::raw_transition(a,z,i==26,s[n].value,s[n+1],s[n+2],s[n+3],Ok((w,ev)))
            && r.1==Some(ev) && (f>5 ==> t.last()==w)
            && native_value(i,s,w.value)
            && (d <==> ev!=RawEvent::Invalid)
    }
}
#[verifier::spinoff_prover]
proof fn compare(h:&H,e:&H,i:usize,s:Seq<ReplayWord>,f:usize,b:usize,t:Seq<ReplayWord>,left:usize,
        a:&ReplaySegment,z:&ReplaySegment,r:RawStatus)
    requires frame(h,s,f,b,i), h.changed(e,i as u64),
        procedure::raw_instruction(Kind::Op(i),a,z,b,s,t,f,left,r),
    ensures aligned(h,e,i,s,f,b,t,left,a,z,r),
{
    crate::audit_rules::raw_rows();
    let k=Kind::Op(i);
    let n=s.len()-4;
    if f<5 {
        assert(!procedure::can_invoke(k,PRIMITIVES@,0,b,s,f));
        assert(r.0==Err(DataFault::Take(Fault::Fuel)));
        assert(ext_equal(values(t),e.stack@));
    } else {
        assert(procedure::can_invoke(k,PRIMITIVES@,0,b,s,f));
        let answer=choose |answer| #[trigger] procedure::raw_completion(k,a,z,s,t,f,left,answer,r);
        match answer {
            Err(err)=>{assert(r.0==Err(DataFault::Host(err)));},
            Ok((word,event))=>{
                let op=s[n].value;
                let x=s[n+1].value;
                let y=s[n+2].value;
                let v=s[n+3].value;
                let d=row_domain(op,x,y,v);
                assert(procedure::raw_completion(k,a,z,s,t,f,left,Ok((word,event)),r));
                assert(scalar_closure::raw_transition(a,z,i==26,op,s[n+1],s[n+2],s[n+3],Ok((word,event))));
                if !d {assert(word.value==0);}
                else if i==26 {assert(word.value==1);}
                else {
                    assert(word.value==z.goals().last().out);
                    assert(replay_accepts(op,x,y,v,word.value));
                }
                assert(native_value(i,s,word.value));
                assert(d <==> event!=RawEvent::Invalid);
                if f>5 {
                    let result=e.stack@.last();
                    if d && i==25 {
                        assert(replay_accepts(op,x,y,v,result));
                        assert(result==word.value);
                    }
                    assert(result==word.value);
                    assert(t==s.take(n).push(word));
                } else {assert(t==s.take(n));}
                assert(ext_equal(values(t),e.stack@));
            }
        }
    }
}
fn actual(h:&mut H,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,i:usize,a:&mut ReplaySegment)
    ->(out:Option<RawStatus>)
    requires frame(old(h),old(s)@,*old(f),b,i),old(a).shaped(),
    ensures out.is_some(),aligned(old(h),final(h),i,old(s)@,*old(f),b,final(s)@,*final(f),old(a),final(a),out.unwrap()),
        final(a).shaped(),
{
    let _=h.op(i as u64);
    let out=raw_step(Kind::Op(i),a,s,b,f);
    proof {compare(old(h),h,i,old(s)@,*old(f),b,s@,*f,old(a),a,out.unwrap());}
    out
}
}
use crate::front_guard::{DrivePath,DriveFault,Stopped,RowPoint,record_run};
use crate::procedure::{Function,ReplayState};
use crate::control::ReplayProgress;
use crate::procedure_render::{self as render,Output,visit};
verus! {
pub(super) closed spec fn moved(fs:Seq<Function>,bytes:Seq<u8>,files:Output,path:DrivePath,at:int,i:usize,h:&H,end:&H)->bool {
    let q=path.v[at];
    let r=path.v[at+1];
    let a=q.active.vm;
    let b=r.active.vm;
    &&& site(fs,bytes,files,q,i)
    &&& q.heaps.len()>0 && r.heaps==q.heaps
    &&& r.active.id==q.active.id && r.callers==q.callers && r.active.slots==q.active.slots
    &&& b.frame.pc==a.frame.pc+1 && b.frame.base==a.frame.base && b.frame.depth==a.frame.depth
    &&& r.files==q.files && q.record_answer(fs,r,&path.seg[at],&path.seg[at+1])
    &&& input(end,r)
    &&& end.fault==0 && end.fuel+6int==h.fuel
    &&& exists |status:RawStatus| #[trigger] aligned(h,end,i,a.stack,a.fuel,a.frame.base,b.stack,b.fuel,&path.seg[at],&path.seg[at+1],status) && status.0.is_ok()
}
#[verifier::spinoff_prover]
pub(super) fn edge(h:&mut H,i:usize,Ghost(fs):Ghost<Seq<Function>>,Ghost(bytes):Ghost<Seq<u8>>,
        Ghost(files):Ghost<Output>,Ghost(path):Ghost<DrivePath>,Ghost(at):Ghost<int>)
    requires (i==25 || i==26), 0<=at<path.v.len()-1,
        path.start.initial(fs,bytes,path.budget),path.start.starts(fs,path.v,path.seg),
        record_run(fs,bytes,path.v,path.seg),render::indexed(fs,bytes,files),
        path.v[at].active.kind(fs)==Kind::Op(i),input(old(h),path.v[at]),
    ensures moved(fs,bytes,files,path,at,i,old(h),final(h)),
        input(final(h),path.v[at+1]),site(fs,bytes,files,path.v[at],i),
        old(h).changed(final(h),i as u64),
        final(h).files==old(h).files,final(h).budget==old(h).budget,
{
    let ghost q=path.v[at];
    let ghost r=path.v[at+1];
    let ghost a=q.active.vm;
    let ghost b=r.active.vm;
    proof {
        render::project(fs,bytes,files,path);
        assert(visit(fs,bytes,files,path,at));
        assert(a.frame.base+4<=a.stack.len());
        from_point(fs,bytes,files,path,at,i,h);
    }
    let _=h.op(i as u64);
    proof {
        let u=&path.seg[at];
        let v=&path.seg[at+1];
        assert(q.record_step(fs,bytes,r,u,v));
        let k=Kind::Op(i);
        let status=choose |status:RawStatus| #[trigger] procedure::raw_instruction(k,u,v,a.frame.base,
                        a.stack,b.stack,a.fuel,b.fuel,status) && status.0.is_ok();
        assert(procedure::raw_instruction(k,u,v,a.frame.base,a.stack,b.stack,a.fuel,b.fuel,status));
        compare(old(h),h,i,a.stack,a.fuel,a.frame.base,b.stack,b.fuel,u,v,status);
    }
}
// Sealing is a replay obligation. At five ticks the generated code also
// runs out of fuel while pushing, but this is a separate diagnosis.
pub(super) open spec fn seal(op:Operation)->bool {
    matches!(op,Operation::Raw((Err(DataFault::Host(_)),_)))
}
pub(super) closed spec fn refused(fs:Seq<Function>,bytes:Seq<u8>,files:Output,path:DrivePath,stop:Stopped,
        id:usize,pos:usize,op:Operation,i:usize,h:&H,end:&H)->bool {
    let q=path.v.last();
    let a=q.active.vm;
    &&& q.heaps.len()>0 && site(fs,bytes,files,q,i)
    &&& q.active.id==id && fs[id as int].code@[a.frame.pc as int].pos==pos
    &&& stop.heap==q.heaps.last() && stop.files==q.files
    &&& match op {
        Operation::Raw(ans)=>ans.0.is_err() &&
            aligned(h,end,i,a.stack,a.fuel,a.frame.base,stop.stack,stop.fuel,&path.seg.last(),&stop.segment,ans)
            && (!matches!(ans.0,Err(DataFault::Host(_))) ==> end.fault==1 &&
                same(end,&stop.heap,stop.stack,stop.fuel)),
        _=>false,
    }
}
#[verifier::spinoff_prover]
pub(super) fn stop_at(h:&mut H,i:usize,Ghost(fs):Ghost<Seq<Function>>,Ghost(bytes):Ghost<Seq<u8>>,
        Ghost(files):Ghost<Output>,Ghost(path):Ghost<DrivePath>,Ghost(stop):Ghost<Stopped>,
        Ghost(id):Ghost<usize>,Ghost(pos):Ghost<usize>,Ghost(op):Ghost<Operation>)
    requires (i==25 || i==26),path.failed(fs,bytes,stop,DriveFault::Data(id,pos,op)),
        render::indexed(fs,bytes,files),
        path.v.last().active.kind(fs)==Kind::Op(i),input(old(h),path.v.last()),
    ensures refused(fs,bytes,files,path,stop,id,pos,op,i,old(h),final(h)),
        site(fs,bytes,files,path.v.last(),i),
        old(h).changed(final(h),i as u64),
        !seal(op) ==> final(h).fault==1,
        final(h).fault!=0 ==> same(final(h),&stop.heap,stop.stack,stop.fuel),
        seal(op) ==> ({
            let s=path.v.last().active.vm.stack;
            &&& stop.segment==path.seg.last() && stop.fuel+5==old(h).fuel
            &&& stop.stack==s.take(s.len()-4) && stop.heap==path.v.last().heaps.last()
            &&& if old(h).fuel==5 {final(h).fault==1 && final(h).fuel==0}
                else {final(h).fault==0 && final(h).fuel+1==stop.fuel &&
                    final(h).stack@==values(stop.stack).push(final(h).stack@.last())}
        }),
{
    let ghost q=path.v.last();
    let ghost a=q.active.vm;
    proof {
        let at=path.v.len()-1;
        assert(procedure::valid_function(fs,PRIMITIVES@,q.active.id as int));
        assert(procedure::valid_row(fs,PRIMITIVES@,q.active.id as int,a.frame.pc as int));
        crate::audit_rules::raw_rows();
        assert(a.frame.base+4<=a.stack.len());
        render::project(fs,bytes,files,path);
        assert(visit(fs,bytes,files,path,at));
        from_point(fs,bytes,files,path,at,i,h);
    }
    let _=h.op(i as u64);
    proof {
        if let Operation::Raw(ans)=op {
            assert(ans.0.is_err());
            compare(old(h),h,i,a.stack,a.fuel,a.frame.base,stop.stack,stop.fuel,&path.seg.last(),&stop.segment,ans);
            if seal(op) {
                let n=a.stack.len()-4;
                assert(a.fuel>=5 && stop.stack==a.stack.take(n));
                assert(ext_equal(values(stop.stack),values(a.stack).take(n)));
            }
        } else {
            assert(false);
        }
    }
}
}

verus! {
spec fn bound_pair(s:Seq<ReplayWord>,x:u64,y:u64,z:u64)->bool {
    let n=s.len()-4;
    &&& s[n].value==24 && s[n+1].value==x && s[n+2].value==y && s[n+3].value==z
}
spec fn observed_args(a:&ReplaySegment,z:&ReplaySegment,s:Seq<ReplayWord>,t:Seq<ReplayWord>,i:usize,f:usize,left:usize,r:RawStatus)->bool {
    let n=s.len()-4;
    &&& z.goals()==a.goals().push(z.goals().last())
    &&& z.nodes().len()==a.nodes().len()+1 && z.number()==a.number()
    &&& scalar_closure::raw_row(z.number(),s[n].value,s[n+1],s[n+2],s[n+3],z.nodes().last(),z.goals().last())
    &&& r.1==Some(RawEvent::Recorded{sealed:None,refs:z.nodes().last().refs})
    &&& if f==5 {left==0 && r.0==Err(DataFault::Output(Fault::Fuel)) && t==s.take(n)}
        else {r.0.is_ok() && left+6==f && t==s.take(n).push(t.last()) &&
            t.last()==if i==26 {ReplayWord{value:1,origin:None}}
            else {ReplayWord{value:z.goals().last().out,origin:Some((z.number(),a.nodes().len() as u64))}}}
}
#[verifier::spinoff_prover]
proof fn unpack_args(h:&H,e:&H,i:usize,s:Seq<ReplayWord>,f:usize,b:usize,t:Seq<ReplayWord>,left:usize,
        a:&ReplaySegment,z:&ReplaySegment,r:RawStatus)
    requires frame(h,s,f,b,i),a.shaped(),z.shaped(),f>=5,a.nodes().len()<4096,
        row_domain(s[s.len()-4].value,s[s.len()-3].value,s[s.len()-2].value,s.last().value),
        aligned(h,e,i,s,f,b,t,left,a,z,r),
    ensures observed_args(a,z,s,t,i,f,left,r),
{
    crate::audit_rules::k5_row_limit();
    let n=s.len()-4;
    assert(!matches!(r.0,Err(DataFault::Host(_))));
    let (w,ev)=choose |w:ReplayWord,ev:RawEvent| #[trigger] procedure::raw_completion(Kind::Op(i),a,z,s,t,f,left,Ok((w,ev)),r)
        && scalar_closure::raw_transition(a,z,i==26,s[n].value,s[n+1],s[n+2],s[n+3],Ok((w,ev)))
        && r.1==Some(ev) && (f>5 ==> t.last()==w) && native_value(i,s,w.value) && ev!=RawEvent::Invalid;
    assert(scalar_closure::raw_transition(a,z,i==26,s[n].value,s[n+1],s[n+2],s[n+3],Ok((w,ev))));
    match ev {
        RawEvent::Recorded{sealed,refs} => {
            assert(sealed.is_none());
            assert(refs==z.nodes().last().refs);
        },
        _=>{assert(false);}
    }
}
#[verifier::spinoff_prover]
fn partial(h:&mut H,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,i:usize,a:&mut ReplaySegment)->(o:Option<RawStatus>)
    requires frame(old(h),old(s)@,*old(f),b,i),old(a).shaped(), *old(f)<=4,
    ensures o==Some((Err(DataFault::Take(Fault::Fuel)),None)),*final(f)==0,final(h).fault==1,*final(a)==*old(a),
        final(s)@==old(s)@.take(old(s)@.len()-(if *old(f)<=1 {0int} else {*old(f)-1})),
{ actual(h,s,f,b,i,a) }

#[verifier::spinoff_prover]
fn five(h:&mut H,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,i:usize,a:&mut ReplaySegment)->(o:Option<RawStatus>)
    requires frame(old(h),old(s)@,*old(f),b,i),old(a).shaped(), *old(f)==5,old(a).nodes().len()<4096,
        bound_pair(old(s)@,9,4,0),
    ensures o.is_some(),o.unwrap().0==Err(DataFault::Output(Fault::Fuel)),*final(f)==0,final(h).fault==1,
        final(s)@==old(s)@.take(old(s)@.len()-4),final(a).goals().last().out==5,
        final(a).nodes().len()==old(a).nodes().len()+1,
        o.unwrap().1==Some(RawEvent::Recorded{sealed:None,refs:final(a).nodes().last().refs}),
{
    let r=actual(h,s,f,b,i,a);
    proof {
        unpack_args(old(h),h,i,old(s)@,*old(f),b,s@,*f,old(a),a,r.unwrap());
        reveal(crate::native_k5::meaning);
        assert(crate::native_k5::meaning(a.goals().last()));
    }
    r
}

#[verifier::spinoff_prover]
fn six_zero(h:&mut H,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,i:usize,a:&mut ReplaySegment)->(o:Option<RawStatus>)
    requires frame(old(h),old(s)@,*old(f),b,i),old(a).shaped(), *old(f)==6,old(a).nodes().len()<4096,
        bound_pair(old(s)@,9,9,0),
    ensures o.is_some(),o.unwrap().0.is_ok(),*final(f)==0,final(h).fault==0,
        final(s)@==old(s)@.take(old(s)@.len()-4).push(final(s)@.last()),final(a).goals().last().out==0,
        final(s)@.last()==if i==26 {ReplayWord{value:1,origin:None}}
            else {ReplayWord{value:0,origin:Some((old(a).number(),old(a).nodes().len() as u64))}},
{
    let r=actual(h,s,f,b,i,a);
    proof {
        unpack_args(old(h),h,i,old(s)@,*old(f),b,s@,*f,old(a),a,r.unwrap());
        reveal(crate::native_k5::meaning);
        assert(crate::native_k5::meaning(a.goals().last()));
    }
    r
}

#[verifier::spinoff_prover]
fn slot_provenance(h:&mut H,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,a:&mut ReplaySegment,row:u64,other:usize)->(o:Option<RawStatus>)
    requires frame(old(h),old(s)@,*old(f),b,25),old(a).shaped(), *old(f)>=6,old(a).nodes().len()<4096,
        bound_pair(old(s)@,9,4,0),
        old(s)@[old(s)@.len()-3].origin==Some((old(a).number(),row)),
        old(s)@[old(s)@.len()-2].origin==Some((other,row)),other!=old(a).number(),
        old(s)@.last().origin==Some((old(a).number(),row)),
    ensures o.is_some(),o.unwrap().0.is_ok(),o.unwrap().1==Some(RawEvent::Recorded{sealed:None,refs:1}),
        final(a).nodes().last().x==row,final(a).nodes().last().y==4,final(a).nodes().last().z==0,
        final(a).goals().last().x==9,final(a).goals().last().y==4,final(a).goals().last().z==0,
        final(s)@.last()==(ReplayWord{value:5,origin:Some((old(a).number(),old(a).nodes().len() as u64))}),
        crate::business_graph::closed_row(final(a).nodes(),final(a).goals(),old(a).nodes().len() as int)
            <==> row<old(a).goals().len() && old(a).goals()[row as int].out==9,
{
    let r=actual(h,s,f,b,25,a);
    proof {
        unpack_args(old(h),h,25,old(s)@,*old(f),b,s@,*f,old(a),a,r.unwrap());
        let n=old(s)@.len();
        let j=old(a).nodes().len() as int;
        reveal(crate::native_k5::meaning);
        assert(crate::native_k5::meaning(a.goals().last()));
        assert(a.goals()==old(a).goals().push(a.goals().last()));
        assert(ext_equal(a.goals().take(j),old(a).goals()));
        scalar_closure::raw_premises(a.number(),24,old(s)@[n-3],old(s)@[n-2],old(s)@[n-1],a.nodes(),a.goals(),j);
    }
    r
}

#[verifier::spinoff_prover]
fn invalid_skips_seal(h:&mut H,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,i:usize,a:&mut ReplaySegment)->(o:Option<RawStatus>)
    requires frame(old(h),old(s)@,*old(f),b,i),old(a).shaped(), *old(f)>=5,
        bound_pair(old(s)@,9,4,1),
    ensures o.is_some(),o.unwrap().1==Some(RawEvent::Invalid),*final(a)==*old(a),
        if *old(f)==5 {o.unwrap().0==Err(DataFault::Output(Fault::Fuel)) && *final(f)==0 &&
            final(s)@==old(s)@.take(old(s)@.len()-4)}
        else {o.unwrap().0.is_ok() && *final(f)+6==*old(f) &&
            final(s)@==old(s)@.take(old(s)@.len()-4).push(ReplayWord{value:0,origin:None})},
{
    let r=actual(h,s,f,b,i,a);
    proof {
        let n=old(s)@.len()-4;
        assert(!row_domain(24,9,4,1));
        crate::audit_rules::raw_rows();
        assert(procedure::can_invoke(Kind::Op(i),PRIMITIVES@,0,b,old(s)@,*old(f)));
        let ans=choose |ans| #[trigger] procedure::raw_completion(Kind::Op(i),old(a),a,old(s)@,s@,*old(f),*f,ans,r.unwrap());
        assert(scalar_closure::raw_transition(old(a),a,i==26,24,old(s)@[n+1],old(s)@[n+2],old(s)@[n+3],ans));
        assert(ans==Ok((ReplayWord{value:0,origin:None},RawEvent::Invalid)));
    }
    r
}
#[verifier::spinoff_prover]
fn full_rejected(h:&mut H,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,i:usize,a:&mut ReplaySegment)->(o:Option<RawStatus>)
    requires frame(old(h),old(s)@,*old(f),b,i),old(a).shaped(), *old(f)>=5,old(a).nodes().len()==4096,
        !scalar_closure::established_for(old(a).nodes(),old(a).goals(),old(a).scalar_only()),
        bound_pair(old(s)@,9,4,0),
    ensures o.is_some(),o.unwrap().1.is_none(),*final(a)==*old(a),*final(f)+5==*old(f),
        final(s)@==old(s)@.take(old(s)@.len()-4),
        matches!(o.unwrap().0,Err(DataFault::Host(SealFault::Rejected(..)))),
        if *old(f)==5 {final(h).fault==1 && final(h).fuel==0}
        else {final(h).fault==0 && final(h).fuel+1==*final(f) && final(h).stack@.len()==final(s)@.len()+1},
{
    let r=actual(h,s,f,b,i,a);
    proof {
        crate::audit_rules::k5_row_limit();
        crate::audit_rules::raw_rows();
        let n=old(s)@.len()-4;
        assert(row_domain(24,9,4,0));
        assert(procedure::can_invoke(Kind::Op(i),PRIMITIVES@,0,b,old(s)@,*old(f)));
        let ans=choose |ans| #[trigger] procedure::raw_completion(Kind::Op(i),old(a),a,old(s)@,s@,*old(f),*f,ans,r.unwrap());
        assert(scalar_closure::raw_transition(old(a),a,i==26,24,old(s)@[n+1],old(s)@[n+2],old(s)@[n+3],ans));
        match ans {
            Err(SealFault::Rejected(_, _))=>{},
            _=>{assert(false);}
        }
    }
    r
}
#[verifier::spinoff_prover]
fn full_ordinal(h:&mut H,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,a:&mut ReplaySegment)->(o:Option<RawStatus>)
    requires frame(old(h),old(s)@,*old(f),b,26),old(a).shaped(), *old(f)==6,old(a).nodes().len()==4096,
        old(a).number()==usize::MAX,
        scalar_closure::established_for(old(a).nodes(),old(a).goals(),old(a).scalar_only()),
        bound_pair(old(s)@,9,4,0),
    ensures o==Some((Err(DataFault::Host(SealFault::Ordinal)),None)),*final(a)==*old(a),*final(f)==1,
        final(s)@==old(s)@.take(old(s)@.len()-4),final(h).fault==0,final(h).fuel==0,final(h).stack@.last()==1,
{
    let r=actual(h,s,f,b,26,a);
    proof {
        crate::audit_rules::k5_row_limit();
        crate::audit_rules::raw_rows();
        let n=old(s)@.len()-4;
        assert(row_domain(24,9,4,0));
        assert(procedure::can_invoke(Kind::Op(26),PRIMITIVES@,0,b,old(s)@,*old(f)));
        let ans=choose |ans| #[trigger] procedure::raw_completion(Kind::Op(26),old(a),a,old(s)@,s@,*old(f),*f,ans,r.unwrap());
        assert(scalar_closure::raw_transition(old(a),a,true,24,old(s)@[n+1],old(s)@[n+2],old(s)@[n+3],ans));
        match ans {
            Err(SealFault::Ordinal)=>{},
            _=>{assert(false);}
        }
    }
    r
}
}
