//! Generated operations 0 through 15 on the same stack, heap and buffer views.
//! Accesses assume mode 3, an already loaded table and enough frame operands.
//! Each modeled fault corresponds to the first diagnostic followed by exit.
#![allow(unused_mut, unused_variables, unused_assignments, dead_code)]
use super::H;
use super::super::physical_binary;
use crate::audit_rules::word_result;
use crate::control::{Fault,ReplayWord,values};
use crate::buffer_rules::{ReplayHeap,HeapFault};
use crate::procedure::{self,Kind,buffer_step,BufferFault,DataFault};
use alloc::vec::Vec;
use vstd::prelude::*;

verus! {
pub open spec fn zero(i:u64,s:Seq<u64>)->bool {
    s.len()>=2 && (i==3 || i==4) && s.last()==0
}
pub open spec fn stop(i:u64,s:Seq<u64>,f:u64)->u8 {
    if f<2 {1} else if s.len()==0 {3} else if f==2 {1}
    else if s.len()==1 {3} else if zero(i,s) {4} else if f==3 {1} else {0}
}
pub open spec fn spent(i:u64,s:Seq<u64>,f:u64)->int {
    if f<2 {f as int} else if s.len()==0 || f==2 {2}
    else if s.len()==1 || zero(i,s) || f==3 {3} else {4}
}
pub open spec fn popped(s:Seq<u64>,f:u64)->int {
    if f<2 || s.len()==0 {0} else if f==2 || s.len()==1 {1} else {2}
}
pub open spec fn effect(i:u64,s:Seq<u64>,f:u64,t:Seq<u64>,left:u64,fault:u8)->bool {
    let n=s.len();
    &&& fault==stop(i,s,f)
    &&& left as int + spent(i,s,f)==f
    &&& t.len()<=16384
    &&& if fault==0 {
        &&& n>=2 && f>=4 && f as int-left==4 && t.len()==n-1
        &&& ext_equal(t,s.take(n-2).push(t.last()))
        &&& word_result(i as usize,s[n-2],s[n-1],t.last())
    } else {
        ext_equal(t,s.take(n-popped(s,f)))
    }
}
}
verus! {
spec fn arity(op:u64)->int {op as int-12}
spec fn consumed(op:u64,f:u64)->int {
    if f==0 {0} else if f<=arity(op) {f as int-1} else {arity(op)}
}
}
impl H {
verus! {
spec fn env(&self,end:&H)->bool {
    end.budget==self.budget && end.pending==self.pending &&
    end.memory==self.memory && end.table==self.table && end.mode==self.mode && end.bytes==self.bytes
}
spec fn ready(&self)->bool {
    &&& self.mode==3 && self.table==0 && self.fault==0
    &&& self.stack@.len()<=16384 && 1<=self.heap@.len()<=2000001
    &&& forall|j:int| 0<=j<self.heap@.len() ==> #[trigger] self.heap@[j]@.len()<=usize::MAX
}
spec fn good(&self,x:u64)->bool {0<x<self.heap@.len()}
spec fn wrote(&self,end:&H,x:u64,y:u64,v:u64)->bool {
    &&& end.heap@.len()==self.heap@.len()
    &&& end.heap@[x as int]@==self.heap@[x as int]@.update(y as int,v)
    &&& forall |j:int| 0<=j<self.heap@.len() && j!=x ==> #[trigger] end.heap@[j]==self.heap@[j]
}
spec fn ran(&self,end:&H,op:u64)->bool {
    let s=self.stack@;
    let f=self.fuel;
    let k=arity(op);
    let n=s.len()-k;
    let x=s[n];
    let y=if op==13 {0u64}else{s[n+1]};
    let a=self.heap@[x as int]@;
    let t=end.stack@;
    let fault=if f<=k {1u8} else if !self.good(x) {8u8}
        else if op!=13 && y>=a.len() {9u8} else if op!=15 && f==k+1 {1u8} else {0u8};
    &&& self.env(end)
    &&& end.fault==fault
    &&& end.fuel as int + (if f<=k {f as int} else if fault==0 && op!=15 {k+2} else {k+1})==f
    &&& if fault==0 && op!=15 {
        t==s.take(n).push(if op==13 {a.len() as u64} else {a[y as int]})
    } else {t==s.take(s.len()-consumed(op,f))}
    &&& if fault==0 && op==15 {self.wrote(end,x,y,s[n+2])} else {end.heap@==self.heap@}
}
}
}
impl H {
verus! {
spec fn admissible(&self)->bool {
    &&& self.fault == 0
    &&& self.stack@.len() <= 16384
    &&& 1 <= self.heap@.len() <= 2000001
}
spec fn empty_added(&self,end:&H)->bool {
    &&& end.heap@.len() == self.heap@.len()+1
    &&& end.heap@[self.heap@.len() as int]@.len()==0
    &&& forall |i:int| 0<=i<self.heap@.len() ==> #[trigger] end.heap@[i]==self.heap@[i]
}
spec fn op12(&self,end:&H)->bool {
    let first = self.fuel > 0;
    let made = first && self.heap@.len() <= 2000000;
    let push = made && self.fuel >= 2;
    &&& end.memory == self.memory
    &&& end.fault == if !first {1u8} else if !made {7u8} else if !push {1u8}
                      else if self.stack@.len()==16384 {2u8} else {0u8}
    &&& end.fuel as int + (if !first {0int} else if !push {1int} else {2int}) == self.fuel
    &&& if made {self.empty_added(end)} else {end.heap@==self.heap@}
    &&& if end.fault == 0 {end.stack@ == self.stack@.push(self.heap@.len() as u64)}
        else {end.stack@==self.stack@}
}
}
}
verus! {
spec fn matched(h:&H,m:&ReplayHeap)->bool {
    &&& m.valid()
    &&& h.heap@.len()==m.words().len()
    &&& forall |i:int| 0<=i<m.words().len() ==> #[trigger] h.heap@[i]@==m.words()[i]@
    &&& h.memory as int + 8*m.used()==256000000
}
proof fn invalid_frame(h:&H,phys:&H,m:&ReplayHeap,bytes:Seq<u8>,s:Seq<ReplayWord>,base:usize,f:usize,
        end:&ReplayHeap,t:Seq<ReplayWord>,left:usize,out:Result<(), DataFault<BufferFault>>)
    requires s.len()<base, same(h,m,s,f), h.admissible(), h.op12(phys),
        procedure::buffer_transition(Kind::Op(12),bytes,m,end,base,s,t,f,left,out),
    ensures out==Err(DataFault::Frame),left==f, t==s, *m==*end, projected(out)!=phys.fault,
        f>0 ==> phys.fuel<left,
{}
type Answer = Result<(),DataFault<BufferFault>>;
spec fn status(q:&H,n:nat)->Answer {
    if q.fuel==0 {Err(DataFault::Take(Fault::Fuel))}
    else if n>2000000 {Err(DataFault::Host(BufferFault::Heap(HeapFault::Handles)))}
    else if q.fuel==1 {Err(DataFault::Output(Fault::Fuel))}
    else if q.stack@.len()==16384 {Err(DataFault::Output(Fault::Stack))}
    else {Ok(())}
}
spec fn projected(x:Answer)->u8 {
    match x {
        Ok(()) => 0,
        Err(DataFault::Take(Fault::Fuel)) | Err(DataFault::Output(Fault::Fuel)) => 1,
        Err(DataFault::Output(Fault::Stack)) => 2,
        Err(DataFault::Host(BufferFault::Heap(HeapFault::Handles))) => 7,
        _ => 255,
    }
}
spec fn same(h:&H,m:&ReplayHeap,s:Seq<ReplayWord>,f:usize)->bool {
    matched(h,m) && values(s)==h.stack@ && h.fuel==f
}
spec fn done(h:&H,end:&H,m:&ReplayHeap,next:&ReplayHeap,s:Seq<ReplayWord>,t:Seq<ReplayWord>,left:usize,out:Answer)->bool {
    &&& h.op12(end)
    &&& out==status(h,m.words().len()) && end.fault==projected(out)
    &&& same(end,next,t,left)
    &&& next.used()==m.used() && next.active()==m.active() && next.high()==m.high()
    &&& t==if out.is_ok() {
            s.push(ReplayWord{value:m.words().len() as u64,origin:None})
        }else{s}
    &&& next.words().len()==m.words().len()+
            if h.fuel>0 && m.words().len()<=2000000 {1int}else{0int}
}
#[verifier::spinoff_prover]
proof fn heap_agrees(h:&H,end:&H,m:&ReplayHeap,next:&ReplayHeap,a:Result<usize,HeapFault>)
    requires h.admissible(),matched(h,m),h.fuel>0,h.op12(end),
        next.valid(),m.allocate_effect(next,Seq::empty(),a),
    ensures matched(end,next),
        next.used()==m.used(),next.active()==m.active(),next.high()==m.high(),
        a==if m.words().len()<=2000000 {Ok(m.words().len() as usize)}else{Err(HeapFault::Handles)},
{
    crate::buffer_rules::replay_limits();
    if m.words().len()<=2000000 {
        if let Err(e)=a { match e { HeapFault::Cells=>{},HeapFault::Range=>{},HeapFault::Handles=>{} } assert(false); }
        assert(a.is_ok());
        assert(next.words()[m.words().len() as int]@.len()==0);
        assert(end.heap@[m.words().len() as int]@.len()==0);
        assert forall |i:int| 0<=i<next.words().len() implies #[trigger] end.heap@[i]@==next.words()[i]@ by {
            if i<m.words().len() {
                assert(h.heap@[i]@==m.words()[i]@);
                assert(next.words()[i]==m.words()[i]);
                assert(end.heap@[i]==h.heap@[i]);
            } else {
                assert(i==m.words().len());
                assert(ext_equal(end.heap@[i]@,next.words()[i]@));
            }
        }
    } else {
        assert(a==Err(HeapFault::Handles));
    }
}
#[verifier::spinoff_prover]
proof fn join(h:&H,end:&H,m:&ReplayHeap,next:&ReplayHeap,s:Seq<ReplayWord>,t:Seq<ReplayWord>,
              bytes:Seq<u8>,base:usize,f:usize,left:usize,out:Answer)
    requires h.admissible(),same(h,m,s,f),base<=s.len(),h.op12(end),next.valid(),
        procedure::buffer_transition(Kind::Op(12),bytes,m,next,base,s,t,f,left,out),
    ensures done(h,end,m,next,s,t,left,out),
{
    let k=Kind::Op(12);
    procedure::buffer_arity(k);
    crate::audit_rules::buffer_rows();
    assert(ext_equal(s.take(s.len() as int),s));
    if f>0 {
        assert(procedure::can_invoke(k,procedure::PRIMITIVES@,m.words().len() as usize,base,s,f));
        let r=choose |r:procedure::BufferResult| procedure::buffer_completion(k,bytes,m,next,s,t,f,left,r,out);
        assert(procedure::buffer_effect(k,bytes,m,next,s,r));
        let a=choose |a:Result<usize,HeapFault>| #[trigger] procedure::issued(a)==r && m.allocate_effect(next,Seq::empty(),a);
        heap_agrees(h,end,m,next,a);
        if m.words().len()<=2000000 {
            assert(r==procedure::returned(m.words().len() as u64));
        }
    } else {
        assert(out==Err(DataFault::Take(Fault::Fuel)));
    }
    assert(out==status(h,m.words().len()));
    assert(t==if out.is_ok(){s.push(ReplayWord{value:m.words().len() as u64,origin:None})}else{s});
    if out.is_ok() {
        assert(ext_equal(values(t),values(s).push(m.words().len() as u64)));
    }
}
fn actual(h:&mut H,m:&mut ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,base:usize,bytes:&[u8])->(result:Option<Answer>)
    requires old(h).admissible(),same(old(h),old(m),old(s)@,*old(f)),base<=old(s)@.len(),
    ensures result.is_some(),done(old(h),final(h),old(m),final(m),old(s)@,final(s)@,*final(f),result.unwrap()),
{
    let _=h.op(12);
    let out=buffer_step(Kind::Op(12),bytes,m,s,base,f);
    proof {join(old(h),h,old(m),m,old(s)@,s@,bytes@,base,*old(f),*f,out.unwrap());}
    out
}
}
verus! {
proof fn parts(s:Seq<u64>)
    ensures
        s.take(s.len() as int)==s,
        0<s.len() ==> s.take(s.len()-1)==s.drop_last(),
        1<s.len() ==> s.take(s.len()-2)==s.drop_last().drop_last(),
        2<s.len() ==> s.take(s.len()-3)==s.drop_last().drop_last().drop_last(),
{
    assert(ext_equal(s.take(s.len() as int),s));
    if 0<s.len(){ assert(ext_equal(s.take(s.len()-1),s.drop_last())); }
    if 1<s.len(){ assert(ext_equal(s.take(s.len()-2),s.drop_last().drop_last())); }
    if 2<s.len(){ assert(ext_equal(s.take(s.len()-3),s.drop_last().drop_last().drop_last())); }
}
}
verus! {
spec fn host(e:BufferFault)->Answer {Err(DataFault::Host(e))}
spec fn access_status(h:&H,i:u64)->Answer {
    let k=arity(i);
    let n=h.stack@.len()-k;
    let x=h.stack@[n];
    let y=if i==13 {0u64} else {h.stack@[n+1]};
    if h.fuel<=k {Err(DataFault::Take(Fault::Fuel))}
    else if x>usize::MAX {host(BufferFault::Index)}
    else if !h.good(x) {host(BufferFault::Handle(x))}
    else if i!=13 && y>usize::MAX {host(BufferFault::Index)}
    else if i!=13 && y>=h.heap@[x as int]@.len() {host(if i==14 {BufferFault::Get}else{BufferFault::Put})}
    else if i!=15 && h.fuel==k+1 {Err(DataFault::Output(Fault::Fuel))}
    else {Ok(())}
}
spec fn tag(out:Answer,x:u64)->u8 {
    match out {
        Ok(())=>0,
        Err(DataFault::Take(Fault::Fuel)) | Err(DataFault::Output(Fault::Fuel))=>1,
        Err(DataFault::Host(BufferFault::Handle(_)))=>8,
        Err(DataFault::Host(BufferFault::Index))=>if x>usize::MAX {8u8}else{9u8},
        Err(DataFault::Host(BufferFault::Get)) | Err(DataFault::Host(BufferFault::Put))=>9,
        _=>255,
    }
}
spec fn access_aligned(h:&H,end:&H,m:&ReplayHeap,next:&ReplayHeap,s:Seq<ReplayWord>,t:Seq<ReplayWord>,left:usize,out:Answer,i:u64)->bool {
    let n=s.len()-arity(i);
    &&& h.ran(end,i)
    &&& out==access_status(h,i) && end.fault==tag(out,h.stack@[n])
    &&& same(end,next,t,left)
    &&& next.used()==m.used() && next.active()==m.active() && next.high()==m.high()
    &&& t==if out.is_ok() && i!=15 {
        s.take(n).push(ReplayWord{value:end.stack@.last(),origin:None})
    } else {s.take(s.len()-consumed(i,h.fuel))}
}
#[verifier::spinoff_prover]
proof fn put(h:&H,end:&H,m:&ReplayHeap,next:&ReplayHeap,x:u64,y:u64,v:u64)
    requires matched(h,m),h.good(x),y<h.heap@[x as int]@.len(),
        h.wrote(end,x,y,v),h.env(end),next.valid(),m.grew(next,0),
        m.edited(next,x as usize,m.words()[x as int]@.update(y as int,v)),
    ensures matched(end,next),next.used()==m.used(),next.active()==m.active(),next.high()==m.high(),
{
    assert(h.heap@[x as int]@==m.words()[x as int]@);
    assert forall |j:int| 0<=j<next.words().len() implies #[trigger] end.heap@[j]@==next.words()[j]@ by {
        if j!=x {
            assert(end.heap@[j]==h.heap@[j]);
            assert(next.words()[j]==m.words()[j]);
            assert(h.heap@[j]@==m.words()[j]@);
        }
    }
}
#[verifier::spinoff_prover]
proof fn join_access(h:&H,end:&H,m:&ReplayHeap,next:&ReplayHeap,s:Seq<ReplayWord>,t:Seq<ReplayWord>,
        bytes:Seq<u8>,base:usize,f:usize,left:usize,out:Answer,i:u64)
    requires 13<=i<=15,h.ready(),same(h,m,s,f),base+arity(i)<=s.len(),h.ran(end,i),next.valid(),
        procedure::buffer_transition(Kind::Op(i as usize),bytes,m,next,base,s,t,f,left,out),
    ensures access_aligned(h,end,m,next,s,t,left,out,i),
{
    let k=arity(i);
    let n=s.len()-k;
    let op=Kind::Op(i as usize);
    let x=s[n].value;
    let y=if i==13 {0u64}else{s[n+1].value};
    let v=if i==15 {s[n+2].value}else{0u64};
    procedure::buffer_arity(op);
    crate::audit_rules::buffer_rows();
    assert(h.stack@[n]==x);
    assert(i==13 || h.stack@[n+1]==y);
    assert(i!=15 || h.stack@[n+2]==v);
    if h.good(x) {
        assert(h.heap@[x as int]@==m.words()[x as int]@);
    }
    if f>k {
        assert(procedure::can_invoke(op,procedure::PRIMITIVES@,m.words().len() as usize,base,s,f));
        let r=choose |r:procedure::BufferResult| procedure::buffer_completion(op,bytes,m,next,s,t,f,left,r,out);
        let args=s.subrange(n,s.len() as int);
        assert(args[0].value==x);
        assert(i==13 || args[1].value==y);
        assert(i!=15 || args[2].value==v);
        assert(procedure::buffer_effect(op,bytes,m,next,args,r));
        if i==15 && h.good(x) && y<h.heap@[x as int]@.len() {
            put(h,end,m,next,x,y,v);
        }
    } else {
        assert(out==Err(DataFault::Take(Fault::Fuel)));
    }
    assert(out==access_status(h,i));
    assert(end.fault==tag(out,x));
    assert(left==end.fuel);
    let p=s.len()-consumed(i,h.fuel);
    assert(ext_equal(values(s.take(p)),values(s).take(p)));
    if out.is_ok() && i!=15 {
        assert(t==s.take(n).push(ReplayWord{value:end.stack@.last(),origin:None}));
        assert(ext_equal(values(t),values(s.take(n)).push(end.stack@.last())));
    } else {
        assert(t==s.take(p));
    }
}
fn access_step(h:&mut H,m:&mut ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,base:usize,bytes:&[u8],i:u64)->(result:Option<Answer>)
    requires 13<=i<=15,old(h).ready(),same(old(h),old(m),old(s)@,*old(f)),base+arity(i)<=old(s)@.len(),
    ensures result.is_some(),access_aligned(old(h),final(h),old(m),final(m),old(s)@,final(s)@,*final(f),result.unwrap(),i),
{
    let _=h.op(i);
    let out=buffer_step(Kind::Op(i as usize),bytes,m,s,base,f);
    proof {join_access(old(h),h,old(m),m,old(s)@,s@,bytes@,base,*old(f),*f,out.unwrap(),i);}
    out
}
}
impl H {
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).fault==0, ensures old(self).env(final(self)),final(self).heap@==old(self).heap@,final(self).memory==old(self).memory,final(self).fault==(if old(self).fuel==0 {1u8}else{0u8}),final(self).fuel as int==if old(self).fuel==0 {0int}else{old(self).fuel-1},final(self).stack@==old(self).stack@,out==0,))]
fn tick(&mut self,)->u64{
let s0=self.fuel;
let s1=0u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
{self.fault=1;return 0;}
}
let s0=self.fuel;
let s1=1u64;
let a=s0;let b=s1;let s0=a.wrapping_sub(b);
let a=s0;self.fuel=a;
let s0=0u64;
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).fault==0,old(self).stack@.len()<=16384, ensures old(self).env(final(self)),final(self).heap@==old(self).heap@,final(self).memory==old(self).memory,final(self).fault==(if old(self).fuel==0 {1u8} else if old(self).stack@.len()==16384 {2u8}else{0u8}),final(self).fuel as int==if old(self).fuel==0 {0int}else{old(self).fuel-1},final(self).stack@==(if final(self).fault==0 {old(self).stack@.push(r0)}else{old(self).stack@}),out==0,))]
fn p(&mut self,mut r0:u64,)->u64{
let s0=self.tick();
if self.fault!=0 {return 0;}
let a=s0;let _=a;
let s0=self.stack.len() as u64;
let s1=16384u64;
let a=s0;let b=s1;let s0=if a<b {1u64}else{0u64};
let s1=0u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
{self.fault=2;return 0;}
}
let s0=r0;
let a=s0;self.stack.push(a);
let s0=0u64;
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).fault==0, ensures old(self).env(final(self)),final(self).heap@==old(self).heap@,final(self).memory==old(self).memory,final(self).fault==(if old(self).fuel==0 {1u8} else if old(self).stack@.len()==0 {3u8}else{0u8}),final(self).fuel as int==if old(self).fuel==0 {0int}else{old(self).fuel-1},final(self).fault==0 ==> out==old(self).stack@.last(),final(self).stack@==(if final(self).fault==0 {old(self).stack@.drop_last()}else{old(self).stack@}),))]
fn take(&mut self,)->u64{
let s0=self.tick();
if self.fault!=0 {return 0;}
let a=s0;let _=a;
let s0=self.stack.len() as u64;
let s1=0u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
{self.fault=3;return 0;}
}
let s0=self.stack.pop().unwrap();
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires r0<12, old(self).fault==0, ensures old(self).env(final(self)),final(self).heap@==old(self).heap@,final(self).memory==old(self).memory,final(self).fault==(if (r0==3 || r0==4) && r2==0 {4u8}else{0u8}),final(self).fault==0 ==> word_result(r0 as usize,r1,r2,out),final(self).stack@==old(self).stack@,final(self).fuel==old(self).fuel,))]
fn binary(&mut self,mut r0:u64,mut r1:u64,mut r2:u64,)->u64{
let s0=r0;
let s1=0u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=r2;
let a=s0;let b=s1;let s0=a.wrapping_add(b);
return s0;
}
let s0=r0;
let s1=1u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=r2;
let a=s0;let b=s1;let s0=a.wrapping_sub(b);
return s0;
}
let s0=r0;
let s1=2u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=r2;
let a=s0;let b=s1;let s0=a.wrapping_mul(b);
return s0;
}
let s0=r0;
let s1=3u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
let s1=r0;
let s2=4u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a|b;
let s1=r2;
let s2=0u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a&b;
proof! { assert((s0 != 0) == ((r0 == 3 || r0 == 4) && r2 == 0)) by(bit_vector) requires s0 == (if r0==3 {1u64} else {0u64} | if r0==4 {1u64} else {0u64}) & (if r2==0 {1u64} else {0u64}); }
if s0!=0{
{self.fault=4;return 0;}
}
let s0=r0;
let s1=3u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=r2;
let a=s0;let b=s1;let s0=a/b;
return s0;
}
let s0=r0;
let s1=4u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=r2;
let a=s0;let b=s1;let s0=a%b;
return s0;
}
let s0=r0;
let s1=5u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=r2;
let a=s0;let b=s1;let s0=if b<64 {a<<(b as u32)}else{0};
return s0;
}
let s0=r0;
let s1=6u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=r2;
let a=s0;let b=s1;let s0=if b<64 {a>>(b as u32)}else{0};
return s0;
}
let s0=r0;
let s1=7u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=r2;
let a=s0;let b=s1;let s0=a&b;
return s0;
}
let s0=r0;
let s1=8u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=r2;
let a=s0;let b=s1;let s0=a|b;
return s0;
}
let s0=r0;
let s1=9u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=r2;
let a=s0;let b=s1;let s0=a^b;
return s0;
}
let s0=r0;
let s1=10u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=r2;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
return s0;
}
let s0=r1;
let s1=r2;
let a=s0;let b=s1;let s0=if a<b {1u64}else{0u64};
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).admissible(), ensures old(self).env(final(self)),final(self).memory==old(self).memory,final(self).fuel==old(self).fuel, final(self).stack@==old(self).stack@, if old(self).heap@.len() > 2000000 { final(self).fault==7 && final(self).heap@==old(self).heap@ }else{ final(self).fault==0 && out as int==old(self).heap@.len() && old(self).empty_added(final(self)) }, ))]
fn fresh(&mut self,)->u64{
let mut r0=0u64;
let s0=self.heap.len() as u64;
r0=s0;
let s0=2000000u64;
let s1=r0;
let a=s0;let b=s1;let s0=if a<b {1u64}else{0u64};
if s0!=0{
{self.fault=7;return 0;}
}
self.heap.push(Vec::new());
let s0=r0;
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).ready(),old(self).stack@.len()>0, ensures old(self).env(final(self)), final(self).heap@==old(self).heap@, final(self).fault==(if old(self).fuel==0 {1u8} else if old(self).good(old(self).stack@.last()) {0u8} else {8u8}), final(self).fuel as int==if old(self).fuel==0 {0int}else{old(self).fuel-1}, final(self).fault==0 ==> out==old(self).stack@.last() && old(self).valid(out), final(self).stack@==(if old(self).fuel==0 {old(self).stack@}else{old(self).stack@.drop_last()}), ))]
fn handle(&mut self,)->u64{
let mut r0=0u64;
let s0=self.take();
if self.fault!=0 {return 0;}
r0=s0;
let s0=r0;
let s1=0u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
let s1=r0;
let s2=self.heap.len() as u64;
let a=s1;let b=s2;let s1=if a<b {1u64}else{0u64};
let s2=0u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a|b;
proof! { assert((s0!=0)==(a!=0 || b!=0)) by(bit_vector) requires s0==a|b; }
if s0!=0{
{self.fault=8;return 0;}
}
let s0=r0;
let s1=2u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
let s1=self.table;
let s2=0u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let s2=0u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a&b;
proof! { assert(s0==0) by(bit_vector) requires b==0,s0==a&b; }
if s0!=0{
let s0=self.table;
let s1=r0;
#[cfg(verus_keep_ghost)] let s0={proof!{assert(false);}0u64};#[cfg(not(verus_keep_ghost))] let s0=self.read_into(s0,s1,);
let a=s0;let _=a;
let s0=0u64;
let a=s0;self.table=a;
}
let s0=r0;
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires r0<=15,r0>12 ==> old(self).ready() && arity(r0)<=old(self).stack@.len(),old(self).fault==0,old(self).stack@.len()<=16384,r0==12 ==> old(self).admissible(),ensures old(self).env(final(self)),r0>12 ==> old(self).ran(final(self),r0),r0<12 ==> effect(r0,old(self).stack@,old(self).fuel,final(self).stack@,final(self).fuel,final(self).fault),r0<12 && old(self).stack@.len()>=2 ==> physical_binary(r0 as usize,old(self).stack@,old(self).fuel,final(self).stack@,final(self).fuel,final(self).fault),r0<12 ==> final(self).heap@==old(self).heap@ && final(self).memory==old(self).memory,r0==12 ==> old(self).op12(final(self)),out==0,))]
fn op(&mut self,mut r0:u64,)->u64{
proof! { parts(self.stack@); }
let mut r1=0u64;
let mut r2=0u64;
let mut r3=0u64;
let mut r4=0u64;
let mut r5=0u64;
let mut r6=0u64;
let mut r7=0u64;
let s0=self.tick();
if self.fault!=0 {return 0;}
let a=s0;let _=a;
let s0=r0;
let s1=12u64;
let a=s0;let b=s1;let s0=if a<b {1u64}else{0u64};
if s0!=0{
let s0=self.take();
if self.fault!=0 {return 0;}
r4=s0;
let s0=self.take();
if self.fault!=0 {return 0;}
r3=s0;
let s0=r0;
let s1=r3;
let s2=r4;
let s0=self.binary(s0,s1,s2,);
if self.fault!=0 {return 0;}
let s0=self.p(s0,);
if self.fault!=0 {return 0;}
let a=s0;let _=a;
let s0=0u64;
return s0;
}
let s0=r0;
let s1=12u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=self.fresh();
if self.fault!=0 {return 0;}
let s0=self.p(s0,);
if self.fault!=0 {return 0;}
let a=s0;let _=a;
let s0=0u64;
return s0;
}
let s0=r0;
let s1=13u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=self.handle();
if self.fault!=0 {return 0;}
let s0=self.size(s0,);
let s0=self.p(s0,);
let a=s0;let _=a;
let s0=0u64;
return s0;
}
let s0=r0;
let s1=14u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
let s1=r0;
let s2=15u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a|b;
proof! { assert((s0!=0)==(a!=0 || b!=0)) by(bit_vector) requires s0==a|b; }
if s0!=0{
let s0=r0;
let s1=15u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=self.take();
if self.fault!=0 {return 0;}
r3=s0;
}
let s0=self.take();
if self.fault!=0 {return 0;}
r6=s0;
let s0=self.handle();
if self.fault!=0 {return 0;}
r2=s0;
let s0=r6;
let s1=r2;
let s1=self.size(s1,);
let a=s0;let b=s1;let s0=if a<b {1u64}else{0u64};
let s1=0u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
{self.fault=9;return 0;}
}
let s0=r0;
let s1=15u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r2;
let s1=r6;
let s2=r3;
let s0=self.replace(s0,s1,s2,);
let a=s0;let _=a;
}else{
let s0=r2;
let s1=r6;
let s0=self.raw(s0,s1,);
let s0=self.p(s0,);
let a=s0;let _=a;
}
let s0=0u64;
return s0;
}
{proof!{assert(false);}0u64}
}
}
