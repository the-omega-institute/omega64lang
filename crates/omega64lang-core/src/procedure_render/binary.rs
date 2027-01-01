//! Generated operations 0 through 27 on the same stack, heap and buffer views.
//! The replay access and edit contracts use mode 3. Ordinary Len, word
//! append and diagnostics can also use the dispatcher with no pending table load.
//! Each modeled fault corresponds to the first diagnostic followed by exit.
#![allow(unused_mut, unused_variables, unused_assignments, dead_code)]
use super::{H,packed,correspondence};
use crate::procedure::{fail_step,byte_cells,byte_values,replay_bytes};
use super::super::physical_binary;
use crate::audit_rules::word_result;
use crate::control::{Fault,ReplayWord,values};
use crate::buffer_rules::{ReplayHeap,HeapFault};
use crate::procedure::{self,Kind,buffer_step,BufferFault,DataFault};
use alloc::{string::String, vec::Vec};
use vstd::prelude::*;

#[path = "save.rs"]
mod save;
#[path = "raw.rs"]
mod raw;
use crate::native_proof::{dispatch_eval as m_eval, dispatch_valid as m_valid};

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
pub(super) open spec fn env(&self,end:&H)->bool {
    end.files==self.files && end.name==self.name &&
    end.budget==self.budget && end.pending==self.pending &&
    end.memory==self.memory && end.table==self.table && end.mode==self.mode && end.bytes==self.bytes
}
spec fn ready(&self)->bool {
    &&& self.mode==3 && self.table==0 && self.fault==0
    &&& self.stack@.len()<=16384 && 1<=self.heap@.len()<=2000001
    &&& forall|j:int| 0<=j<self.heap@.len() ==> #[trigger] self.heap@[j]@.len()<=usize::MAX
}
spec fn good(&self,x:u64)->bool {0<x<self.heap@.len()}
spec fn ordinary_len_input(&self)->bool {
    &&& self.mode==0 && self.table==0 && self.fault==0
    &&& 0<self.stack@.len()<=16384 && self.valid(self.stack@.last())
}
spec fn ordinary_fail_input(&self) -> bool {
    &&& self.ordinary_len_input()
    &&& !crate::buffer_rules::is_stream_spec(0, self.stack@.last())
}
spec fn ordinary_at_input(&self) -> bool {
    let stack = self.stack@;
    let handle = stack[stack.len() - 2];
    let index = stack.last();
    &&& self.mode == 0 && self.table == 0 && self.fault == 0
    &&& 2 <= stack.len() <= 16384 && self.valid(handle)
    &&& !crate::buffer_rules::is_stream_spec(self.mode, handle)
    &&& index < self.view_cells(handle).len() && self.fuel >= 4
}

spec fn ordinary_same_input(&self) -> bool {
    let stack = self.stack@;
    let name = stack[stack.len()-2];
    let word = stack.last();
    &&& 2 <= stack.len() <= 16384 && self.ordinary_len_input()
    &&& self.valid(name) && !crate::buffer_rules::is_stream_spec(0, name)
    &&& !crate::buffer_rules::is_stream_spec(0, word)
}
pub(super) open spec fn ordinary_word_append_input(&self)->bool {
    let s=self.stack@;
    let dst=s[s.len()-2];
    &&& self.mode==0 && self.table==0 && self.fault==0
    &&& 2<=s.len()<=16384 && self.valid(dst)
    &&& !crate::buffer_rules::is_stream_spec(self.mode,dst)
    &&& self.view_cells(dst).len()<usize::MAX
}

spec fn ordinary_cat_input(&self) -> bool {
    let stack = self.stack@;
    let dst = stack[stack.len()-2];
    let src = stack.last();
    &&& self.ordinary_word_append_input()
    &&& self.valid(src) && !crate::buffer_rules::is_stream_spec(0, src)
    &&& self.view_cells(dst).len() + self.view_cells(src).len() <= usize::MAX
}

spec fn ordinary_num_input(&self) -> bool {
    let stack = self.stack@;
    let dst = stack[stack.len()-2];
    &&& self.ordinary_word_append_input()
    &&& self.view_cells(dst).len()+20 <= usize::MAX
}

pub(super) open spec fn ordinary_len_read(&self,end:&H)->bool {
    &&& self.env(end) && end.heap==self.heap && end.heap@==self.heap@
    &&& end.fault==0 && end.fuel as int+3==self.fuel
    &&& end.stack@==self.stack@.drop_last().push(self.view_cells(self.stack@.last()).len() as u64)
}
spec fn halted(&self,e:&H)->bool {
    let x=self.stack@.last();
    &&& e.files==self.files && e.name==self.name
    &&& e.memory==self.memory && e.budget==self.budget && e.table==self.table
    &&& e.mode==self.mode && e.bytes==self.bytes && e.heap==self.heap
    &&& e.fuel+(if self.fuel<2 {self.fuel as int} else {2int})==self.fuel
    &&& e.stack@==if self.fuel<2 {self.stack@}else{self.stack@.drop_last()}
    &&& if self.fuel<2 {e.fault==1 && e.pending==self.pending}
        else if !self.good(x) {e.fault==8 && e.pending==self.pending}
        else {(e.fault==5 || e.fault==23) &&
             packed(self.heap@[x as int]@,e.pending@,if e.fault==23 {0u8}else{5u8})}
}
spec fn dropped(&self,end:&H)->bool {
    &&& self.env(end) && end.heap==self.heap && end.heap@==self.heap@
    &&& end.fuel+(if self.fuel<2 {self.fuel as int} else {2int})==self.fuel
    &&& end.fault==if self.fuel<2 {1u8} else if self.stack@.len()==0 {3u8} else {0u8}
    &&& end.stack@==if end.fault==0 {self.stack@.drop_last()} else {self.stack@}
}
pub(super) open spec fn read_mode(&self,end:&H)->bool {
    &&& self.env(end) && end.heap==self.heap && end.heap@==self.heap@
    &&& end.fuel+(if self.fuel<2 {self.fuel as int} else {2int})==self.fuel
    &&& end.fault==if self.fuel<2 {1u8} else if self.stack@.len()==16384 {2u8} else {0u8}
    &&& end.stack@==if end.fault==0 {self.stack@.push(self.mode)} else {self.stack@}
}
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
pub(super) open spec fn admissible(&self)->bool {
    &&& self.fault == 0
    &&& self.stack@.len() <= 16384
    &&& 1 <= self.heap@.len() <= 2000001
}
pub(super) open spec fn empty_added(&self,end:&H)->bool {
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
        Err(DataFault::Host(BufferFault::Heap(HeapFault::Cells))) => 6,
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
use crate::front_guard::{DrivePath,DriveFault,Stopped,RowPoint,record_run};
use crate::procedure::{Function,PRIMITIVES,Operation,ReplayState};
use crate::control::ReplayProgress;
use crate::procedure_render::{self as render,Output,Positions,interval,visit,statement};
use crate::business_render::decimal;
use crate::scalar_closure::ReplaySegment;
verus! {
type Result23=DataFault<ReplayWord>;
spec fn fail_input(h:&H,m:&ReplayHeap,s:Seq<ReplayWord>,f:usize,b:usize)->bool {
    &&& same(h,m,s,f) && h.mode==3 && h.table==0 && h.fault==0
    &&& b<s.len()<=16384
}
proof fn prepared(h:&H,m:&ReplayHeap,s:Seq<ReplayWord>,f:usize,b:usize)
    requires fail_input(h,m,s,f,b),
    ensures h.ready(),0<h.stack@.len(),h.stack@.last()==s.last().value,
{
    valid(h,m,s,f);
}
spec fn classified(h:&H,e:&H,m:&ReplayHeap,s:Seq<ReplayWord>,f:usize,t:Seq<ReplayWord>,left:usize,r:Result23)->bool {
    let w=s.last();
    let j=w.value as int;
    let p=e.pending@;
    &&& h.halted(e) && same(e,m,t,left) && e.fault!=0
    &&& left+(if f<2 {f as int}else{2int})==f
    &&& if f<2 {r==DataFault::Take(Fault::Fuel) && e.fault==1 && t==s && p==h.pending@}
        else {
            &&& r==DataFault::Host(w) && t==s.drop_last()
            &&& if j==0 || j>=m.words().len(){e.fault==8 && p==h.pending@}
                else {
                    let c=m.words()[j]@;
                    &&& (e.fault==23 <==> byte_cells(c))
                    &&& p==byte_values(c.take(p.len() as int))
                    &&& forall |i:int| 0<=i<p.len() ==> #[trigger] c[i]<=255
                    &&& if e.fault==23 {p==byte_values(c)}
                        else {e.fault==5 && p.len()<c.len() && c[p.len() as int]>255}
                }
        }
}
#[verifier::spinoff_prover]
proof fn join_fail(h:&H,e:&H,m:&ReplayHeap,s:Seq<ReplayWord>,f:usize,b:usize,t:Seq<ReplayWord>,left:usize,r:Result23)
    requires fail_input(h,m,s,f,b),h.halted(e),procedure::fail_transition(b,s,f,t,left,r),
    ensures classified(h,e,m,s,f,t,left,r),
{
    prepared(h,m,s,f,b);
    let j=s.last().value as int;
    if f<2 {
        assert(ext_equal(s.take(s.len() as int),s));
        assert(r==DataFault::Take(Fault::Fuel));
    } else {
        assert(ext_equal(s.take(s.len()-1),s.drop_last()));
        assert(ext_equal(values(s.drop_last()),values(s).drop_last()));
        assert(r==DataFault::Host(s.last()));
        if 0<j<m.words().len() {
            assert(h.heap@[j]@==m.words()[j]@);
            correspondence(m.words()[j]@,e.pending@,if e.fault==23 {0u8}else{5u8});
        }
    }
}
#[verifier::spinoff_prover]
fn fail_both(h:&mut H,m:&ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize)
    ->(out:(Result23,Option<Vec<u8>>))
    requires fail_input(old(h),m,old(s)@,*old(f),b),usize::BITS==64,
    ensures classified(old(h),final(h),m,old(s)@,*old(f),final(s)@,*final(f),out.0),
        out.1.is_some() <==> final(h).fault==23,
        out.1.is_some() ==> out.1.unwrap()@==final(h).pending@,
{
    proof {prepared(h,m,s@,*f,b);}
    let _=h.op(23);
    let r=fail_step(s,b,f);
    proof {join_fail(old(h),h,m,old(s)@,*old(f),b,s@,*f,r);}
    let msg=match &r {
        DataFault::Host(w)=>{
            let i=w.value as usize;
            let heap=m.buffers();
            if crate::audit_rules::valid_handle(i,heap.len()) {
                replay_bytes(&heap[i])
            } else {None}
        }
        _=>None,
    };
    (r,msg)
}
type Observed23=(Result23,Option<Vec<u8>>);

#[verifier::spinoff_prover]
fn empty_is_some(h:&mut H,m:&ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize)->(r:Observed23)
    requires fail_input(old(h),m,old(s)@,*old(f),b), usize::BITS==64,*old(f)>=2,
        old(s)@.last().value==1,1<m.words().len(),m.words()[1]@.len()==0,
    ensures r.0==DataFault::Host(old(s)@.last()),r.1.is_some(),r.1.unwrap()@.len()==0,
        final(h).fault==23,final(h).pending@.len()==0,final(s)@==old(s)@.drop_last(),
        final(h).heap==old(h).heap,*final(f)+2==*old(f),final(h).fuel==*final(f),
{
    proof { assert(byte_cells(m.words()[1]@)); }
    fail_both(h,m,s,f,b)
}

#[verifier::spinoff_prover]
fn invalid_text_still_bytes(h:&mut H,m:&ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize)->(r:Observed23)
    requires fail_input(old(h),m,old(s)@,*old(f),b), usize::BITS==64,*old(f)==2,
        old(s)@.last().value==1,1<m.words().len(),m.words()[1]@==seq![255u64],
    ensures r.0==DataFault::Host(old(s)@.last()),r.1.is_some(),r.1.unwrap()@==seq![255u8],
        final(h).fault==23,final(h).pending@==seq![255u8],*final(f)==0,
{
    proof {
        assert forall|i:int| 0<=i<m.words()[1]@.len() implies #[trigger] m.words()[1]@[i]<=255 by {assert(i==0);}
        assert(byte_cells(m.words()[1]@));
        assert(ext_equal(byte_values(m.words()[1]@),seq![255u8]));
    }
    fail_both(h,m,s,f,b)
}

#[verifier::spinoff_prover]
fn first_nonbyte(h:&mut H,m:&ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize)->(r:Observed23)
    requires fail_input(old(h),m,old(s)@,*old(f),b),usize::BITS==64,*old(f)>=2,
        old(s)@.last().value==1,1<m.words().len(),
        m.words()[1]@==seq![65u64,255u64,256u64,66u64,901u64],
    ensures r.0==DataFault::Host(old(s)@.last()),r.1.is_none(),final(h).fault==5,
        final(h).pending@==seq![65u8,255u8],final(h).heap==old(h).heap,
        *final(f)+2==*old(f),final(s)@==old(s)@.drop_last(),final(h).fuel==*final(f),
{
    let r=fail_both(h,m,s,f,b);
    proof {
        let c=m.words()[1]@;
        let p=h.pending@;
        assert(c[2]==256);
        assert(!byte_cells(c));
        assert(h.fault==5);
        assert(p.len()<=2) by {if 2<p.len() { assert(c[2]<=255); }}
        assert(c[p.len() as int]>255);
        assert(p.len()==2) by { if p.len()==0 {assert(c[0]==65);} else if p.len()==1 {assert(c[1]==255);} }
        assert(ext_equal(p,seq![65u8,255u8]));
    }
    r
}

#[verifier::spinoff_prover]
fn equal_values_distinct_sources(h:&mut H,m:&ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize)->(r:Observed23)
    requires fail_input(old(h),m,old(s)@,*old(f),b),usize::BITS==64,*old(f)>=2,
        old(s)@.len()==b+1, b>0,old(s)@[b-1].value==old(s)@[b as int].value,
        old(s)@[b-1].origin!=old(s)@[b as int].origin,
    ensures r.0==DataFault::Host(old(s)@[b as int]),r.0!=DataFault::Host(old(s)@[b-1]),
        final(s)@==old(s)@.take(b as int),final(s)@.last()==old(s)@[b-1],*final(f)+2==*old(f),
{ fail_both(h,m,s,f,b) }
spec fn operands(i:usize)->int {if i==27 {0} else if i==25 || i==26 {4} else if i<=15 {arity(i as u64)} else if i==19 {3} else if i==22 || i==23 {1} else {2}}
spec fn input(h:&H,q:RowPoint)->bool {
    &&& h.mode==3 && h.table==0 && h.fault==0
    &&& same(h,&q.heaps.last(),q.active.vm.stack,q.active.vm.fuel)
}
pub(super) closed spec fn site(fs:Seq<Function>,bytes:Seq<u8>,files:Output,q:RowPoint,i:usize)->bool {
    let a=q.active;
    let pc=a.vm.frame.pc as int;
    &&& a.id<fs.len() && pc<fs[a.id as int].code@.len()
    &&& a.kind(fs)==Kind::Op(i) && 12<=i<=27
    &&& a.vm.frame.base+operands(i)<=a.vm.stack.len()<=16384
    &&& exists |p:Positions| #[trigger] p.located(fs,bytes,a.id,files)
        && p.at[pc].live && p.emit[pc]
        && interval(p.at[pc],fs[a.id as int].code@[pc],bytes,true,p.at[pc+1],files)
        && files.rust.subrange(p.at[pc].out.rust.len() as int,p.at[pc+1].out.rust.len() as int)
           ==b"h.op("@+decimal(i as u64)+b");\n"@
}

// A successful read of the mode at the indexed root has a unique erased
// successor. Construct the corresponding logical edge from that state.
pub(super) open spec fn first_mode_physical_result(h: &H,
    states: (relay::HStateProjection, relay::HStateProjection)) -> bool {
    &&& states.0 == relay::h_projection(h)
    &&& states.1 == relay::read_mode_projection(states.0)
    &&& forall |after: &H| #[trigger] h.read_mode(after) ==> relay::h_projection(after) == states.1
}

#[verifier::spinoff_prover]
pub(super) proof fn indexed_first_mode(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    first: RowPoint, s: ReplaySegment, h: &H, heap: crate::mode_heap::ModeHeap)
    -> (out: (Seq<RowPoint>, Seq<crate::front_guard::ModeMachine>,
        Seq<crate::front_guard::ModeAnswer>, (relay::HStateProjection, relay::HStateProjection)))
    requires render::indexed(fs, bytes, files),
        crate::front_guard::vm_prefix(fs, bytes, seq![first]),
        first.active.id < fs.len(), first.active.kind(fs) == Kind::Op(27),
        1 < fs[first.active.id as int].code@.len() <= usize::MAX,
        first.active.vm.frame == (crate::control::ReplayFrame { pc: 0, base: 0, depth: 1 }),
        first.active.vm.stack.len() == 0 && first.callers.len() == 0,
        h.mode == 0 && h.fault == 0 && h.stack@.len() == 0,
        h.fuel == first.active.vm.fuel && h.fuel >= 2,
        first.heaps.len() > 0 && first.heaps.last().valid(),
        heap.kind() == 0 && heap.words() == first.heaps.last().words(),
        s.shaped(),
    ensures ({
        let (v, w, o, states) = out;
        &&& site(fs, bytes, files, first, 27)
        &&& v.len() == 2 && v[0] == first
        &&& v[1].active.vm.frame == (crate::control::ReplayFrame { pc: 1, ..first.active.vm.frame })
        &&& v[1].active.vm.stack == seq![ReplayWord { value: 0, origin: None }]
        &&& v[1].active.vm.fuel + 2 == first.active.vm.fuel
        &&& v[1].active.id == first.active.id && v[1].active.slots == first.active.slots
        &&& v[1].callers == first.callers && v[1].heaps == first.heaps && v[1].files == first.files
        &&& crate::front_guard::vm_prefix(fs, bytes, v)
        &&& crate::front_guard::RowTrace::ordinary_edges(fs, bytes, v, seq![s, s])
        &&& crate::front_guard::ordinary_first_turn(fs, bytes, w, o)
        &&& w.len() == 2 && o.len() == 1
        &&& o[0].told is Moved && o[0].fault is None
        &&& w[0] == (crate::front_guard::ModeMachine { id: first.active.id, vm: first.active.vm,
            slots: first.active.slots, heap, segment: s, files: first.files, callers: Seq::empty() })
        &&& w[1] == (crate::front_guard::ModeMachine { vm: v[1].active.vm, ..w[0] })
        &&& first_mode_physical_result(h, states)
        &&& states.0.mode == h.mode && states.0.stack == h.stack@ && states.0.fuel == h.fuel
        &&& states.1.mode == h.mode && states.1.fault == 0
        &&& states.1.stack == values(v[1].active.vm.stack) && states.1.fuel == v[1].active.vm.fuel
    }),
{
    let id = first.active.id;
    let code = fs[id as int].code@;
    let a = first.active;
    assert(procedure::valid_function(fs, PRIMITIVES@, id as int));
    assert(code[0].depth == 0);
    render::entry_visible(fs, bytes, files, a);
    let p = choose |p: Positions| #[trigger] p.located(fs, bytes, id, files) && p.at[0].live;
    render::flow::emitted(p, fs, bytes, files, id, 0);
    assert(interval(p.at[0], code[0], bytes, true, p.at[1], files));
    assert(statement::rust_line(code[0], bytes, true) == b"h.op("@ + decimal(27u64) + b");\n"@);
    assert(site(fs, bytes, files, first, 27));

    let states = relay::read_mode_projection_result(h);
    let k = Kind::Op(27);
    let stack = seq![ReplayWord { value: states.1.stack.last(), origin: None }];
    let ready = ReplayState { stack, fuel: states.1.fuel as usize, ..a.vm };
    let vm = ReplayState { frame: crate::control::ReplayFrame { pc: 1, ..a.vm.frame }, ..ready };
    let next = RowPoint { active: crate::front_guard::RowFrame { vm, ..a }, ..first };
    let v = seq![first, next];
    let before = crate::front_guard::DataBoundary { vm: a.vm, heap: first.heaps.last(),
        segment: s, slots: a.slots, files: first.files };
    let after = crate::front_guard::DataBoundary { vm, ..before };
    let op = Operation::Intrinsic(Ok(()));
    let dispatch: procedure::DispatchStatus = (Ok(ReplayProgress::Moved), None);
    crate::audit_rules::mode_row();
    assert(states.1.stack == seq![0u64]);
    assert(states.1.fuel <= usize::MAX && ready.fuel + 2 == a.vm.fuel);
    assert(a.vm.stack.take(0) =~= a.vm.stack);
    assert(stack =~= a.vm.stack.push(ReplayWord { value: 0, origin: None }));
    assert(values(stack) =~= states.1.stack);
    assert(procedure::intrinsic_result(k, 0, 0, a.vm.stack, a.slots, a.vm.fuel,
        stack, a.slots, ready.fuel, Ok(())));
    assert(before.applied(k, 0, bytes, after, op));
    assert(before.control(k, code.len() as usize, after, op, Some(dispatch)));
    assert(procedure::data_effect(k, PRIMITIVES@, 0, a.vm.stack, a.vm.fuel, stack, ready.fuel));
    assert(procedure::result_stack(k, a.vm.stack, stack));
    assert(first.data_done(fs, bytes, next, ready));
    assert(procedure::step_result::<()>(fs, id as int, ready, vm, Ok(ReplayProgress::Moved)));
    assert(first.vm_step(fs, bytes, next));
    assert(before.matches_point(first, s) && after.matches_point(next, s));
    assert(crate::front_guard::RowTrace::ordinary_operation(fs, bytes, first, next, s, s));
    let seg = seq![s, s];
    assert forall |j: int| 0 <= j < v.len() - 1 implies #[trigger] v[j].vm_step(fs, bytes, v[j + 1]) by {
        assert(j == 0);
    }
    assert forall |j: int| 0 <= j < v.len() - 1 implies
        #[trigger] crate::front_guard::RowTrace::ordinary_operation(fs, bytes, v[j], v[j + 1], seg[j], seg[j + 1]) by {
        assert(j == 0);
    }
    assert(crate::front_guard::vm_prefix(fs, bytes, v));
    assert(crate::front_guard::RowTrace::ordinary_edges(fs, bytes, v, seg));
    assert(first_mode_physical_result(h, states));
    let (w, o) = crate::front_guard::ordinary_first_mode_round(
        fs, bytes, first, next, heap, before, after,
    );
    (v, w, o, states)
}

// Four sections compared by the original preparation on one prefix.
pub(super) open spec fn ordinary_runtime_ranges(
    prefix: Seq<u8>, run: render::RuntimeRun, marks: Seq<crate::audit_rules::RuntimeMark>,
    publication: Seq<u8>,
) -> Seq<(int, int)> {
    let end = crate::audit_rules::runtime_method_boundary(prefix, marks, 14);
    let binary = crate::audit_rules::runtime_method_boundary(prefix, marks, 12);
    let op = crate::audit_rules::runtime_method_boundary(prefix, marks, 13);
    seq![
        (crate::audit_rules::runtime_method_boundary(prefix, marks, 0),
            crate::audit_rules::runtime_method_boundary(prefix, marks, 1)),
        (binary, op),
        (op, end),
        (end + publication.len(), run.start as int),
    ]
}

pub(super) open spec fn ordinary_runtime_expected(methods: Seq<String>, launch: Seq<u8>)
    -> Seq<Seq<u8>> {
    seq![vstd::utf8::encode_utf8(methods[0]@), vstd::utf8::encode_utf8(methods[12]@),
        vstd::utf8::encode_utf8(methods[13]@), launch]
}

pub(super) open spec fn ordinary_runtime_spans(
    rust: Seq<u8>, split: usize, expected: Seq<Seq<u8>>, spans: Seq<(int, int)>,
) -> bool {
    &&& spans.len() == 4 && expected.len() == 4
    &&& spans[0].1 <= spans[1].0
    &&& spans[1].1 == spans[2].0
    &&& spans[2].1 <= spans[3].0
    &&& forall |i: int| 0 <= i < 4 ==> {
        let (start, end) = #[trigger] spans[i];
        0 <= start <= end <= split && rust.subrange(start, end) == expected[i]
    }
}

#[verifier::prophetic]
pub(super) open spec fn ordinary_projected_runtime<'a, E, A, P>(
    rust: Seq<u8>, split: usize, approve: A, project: P,
) -> bool
where
    A: FnOnce(&'a [u8], (usize, usize), &[crate::audit_rules::RuntimeMark])
        -> Result<[String; 14], E>,
    P: FnOnce() -> Result<(String, String), E>,
{
    let prefix = rust.take(split as int);
    &&& split <= rust.len()
    &&& exists |run: render::RuntimeRun, input: &'a [u8], reference: (usize, usize),
        marks: &[crate::audit_rules::RuntimeMark], methods: [String; 14],
        startup: (String, String)| {
        let publication = vstd::utf8::encode_utf8(startup.0@);
        let launch = vstd::utf8::encode_utf8(startup.1@);
        &&& #[trigger] approve.ensures((input, reference, marks), Ok(methods))
        &&& #[trigger] project.ensures((), Ok(startup))
        &&& input@ == prefix && run.start <= split
        &&& rust.subrange(run.start as int, split as int) == run.bytes@
        &&& #[trigger] render::prepared_runtime_sections(prefix, run, marks@, methods@,
            vstd::utf8::encode_utf8(startup.0@), vstd::utf8::encode_utf8(startup.1@))
        &&& ordinary_runtime_spans(rust, split, ordinary_runtime_expected(methods@, launch),
            ordinary_runtime_ranges(prefix, run, marks@, publication))
    }
}

pub(super) proof fn ordinary_guard_method_order(
    prefix: Seq<u8>, marks: Seq<crate::audit_rules::RuntimeMark>, methods: Seq<String>,
    first: int, last: int,
)
    requires 0 <= first <= last <= 14,
        forall |i: int| 0 <= i < 14 ==>
            #[trigger] crate::audit_rules::runtime_method_matched(prefix, marks, methods, i),
    ensures crate::audit_rules::runtime_method_boundary(prefix, marks, first)
        <= crate::audit_rules::runtime_method_boundary(prefix, marks, last),
    decreases last - first,
{
    if first < last {
        ordinary_guard_method_order(prefix, marks, methods, first, last - 1);
        assert(crate::audit_rules::runtime_method_matched(prefix, marks, methods, last - 1));
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn ordinary_guard_runtime_spans<'a, E, A, P>(
    rust: Seq<u8>, split: usize, approve: A, project: P,
)
where
    A: FnOnce(&'a [u8], (usize, usize), &[crate::audit_rules::RuntimeMark])
        -> Result<[String; 14], E>,
    P: FnOnce() -> Result<(String, String), E>,
    requires split <= rust.len(),
        exists |run: render::RuntimeRun| #[trigger]
            render::runtime_prepared(rust.take(split as int), run, approve, project)
            && run.start <= split && rust.subrange(run.start as int, split as int) == run.bytes@,
    ensures ordinary_projected_runtime(rust, split, approve, project),
{
    use crate::audit_rules::{runtime_method_matched, RuntimeMark};
    use vstd::utf8::encode_utf8;

    let prefix = rust.take(split as int);
    let run = choose |run: render::RuntimeRun| #[trigger]
        render::runtime_prepared(prefix, run, approve, project)
        && run.start <= split && rust.subrange(run.start as int, split as int) == run.bytes@;
    let (input, reference, marks, methods, startup) = choose |
        input: &'a [u8], reference: (usize, usize), marks: &[RuntimeMark],
        methods: [String; 14], startup: (String, String)|
        #[trigger] approve.ensures((input, reference, marks), Ok(methods))
        && #[trigger] project.ensures((), Ok(startup))
        && input@ == prefix
        && render::prepared_runtime_sections(prefix, run, marks@, methods@,
            encode_utf8(startup.0@), encode_utf8(startup.1@));
    let publication = encode_utf8(startup.0@);
    let launch = encode_utf8(startup.1@);
    let expected = ordinary_runtime_expected(methods@, launch);
    let spans = ordinary_runtime_ranges(prefix, run, marks@, publication);
    assert(runtime_method_matched(prefix, marks@, methods@, 0));
    assert(runtime_method_matched(prefix, marks@, methods@, 12));
    assert(runtime_method_matched(prefix, marks@, methods@, 13));
    ordinary_guard_method_order(prefix, marks@, methods@, 1, 12);
    assert forall |i: int| 0 <= i < 4 implies {
        let (start, end) = #[trigger] spans[i];
        0 <= start <= end <= split && rust.subrange(start, end) == expected[i]
    } by {
        let (start, end) = spans[i];
        if i == 0 {
            assert(spans[i] == spans[0]);
        } else if i == 1 {
            assert(spans[i] == spans[1]);
        } else if i == 2 {
            assert(spans[i] == spans[2]);
        } else {
            assert(spans[i] == spans[3]);
        }
        assert(prefix.subrange(start, end) =~= rust.subrange(start, end));
    }
    assert(ordinary_runtime_spans(rust, split, expected, spans));
}

pub(super) open spec fn ordinary_guard_eq_take(
    before: relay::HStateProjection, compared: relay::HStateProjection,
    taken: relay::HStateProjection, condition: u64,
) -> bool {
    &&& render::physical_binary(10, before.stack, before.fuel, compared.stack,
        compared.fuel, compared.fault)
    &&& before.fault == 0 && compared.fault == 0
    &&& compared.stack.len() > 0 && compared.fuel > 0
    &&& compared == (relay::HStateProjection { stack: compared.stack, fuel: compared.fuel, ..before })
    &&& condition == compared.stack.last()
    &&& taken == (relay::HStateProjection {
        stack: compared.stack.drop_last(), fuel: (compared.fuel - 1) as u64, ..compared
    })
}

// Execute the indexed ordinary guard on its loaded H. The same receiver
// supplies both mode reads; the branch observes the result of the real take.
#[verifier::spinoff_prover]
pub(super) fn ordinary_guard_read(
    h: &mut H, Ghost(p): Ghost<Seq<relay::HStateProjection>>,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
) -> (out: Ghost<(relay::HStateProjection, u64)>)
    requires ordinary_guard_at(site.0, site.1, site.2, site.3, site.4),
        p.len() == 5, p[0] == relay::h_projection(old(h)),
        p[0].mode == 0, old(h).mode == 0, old(h).fault == 0,
        old(h).stack@.len() == 0, old(h).fuel == 499999997,
        p[1] == relay::read_mode_projection(p[0]),
        p[2] == (relay::HStateProjection { stack: seq![0u64, 3u64], fuel: 499999994, ..p[1] }),
        p[3] == (relay::HStateProjection { stack: seq![0u64], fuel: 499999990, ..p[1] }),
        p[4] == (relay::HStateProjection { stack: Seq::empty(), fuel: 499999989, ..p[1] }),
    ensures out@.0 == relay::h_projection(final(h)),
        out@.0 == relay::read_mode_projection(p[4]),
        out@.0 == (relay::HStateProjection { stack: seq![0u64], fuel: 499999987, ..p[4] }),
        old(h).env(final(h)) && final(h).heap@ == old(h).heap@,
        final(h).fault == 0 && final(h).stack@ == out@.0.stack && final(h).fuel == out@.0.fuel,
        out@.1 == 0, ordinary_guard_eq_take(p[2], p[3], p[4], out@.1),
        exists |before: H| #[trigger] relay::h_projection(&before) == p[4]
            && before.fault == 0 && before.read_mode(final(h)),
{
    let ghost entry = *h;
    proof {
        let (projected, _) = relay::read_mode_projection_result(&entry);
        assert(projected == p[0] && p[0].fault == 0 && p[0].fuel == entry.fuel);
    }
    h.op(27);
    proof {
        relay::read_mode_projection_agrees(&entry, h);
        assert(relay::h_projection(h) == p[1]);
        assert(h.stack@ =~= seq![0u64]);
    }
    let ghost first = *h;
    h.p(3);
    proof {
        relay::stack_fuel_only(&first, h);
        assert(h.stack@ =~= p[2].stack && h.fuel == p[2].fuel);
        assert(relay::h_projection(h) == p[2]);
    }
    let ghost pushed = *h;
    h.op(10);
    proof {
        crate::audit_rules::numeric_row(10);
        assert(h.fault == 0 && h.fuel == 499999990);
        assert(h.stack@ =~= p[3].stack);
        assert(render::physical_binary(10, pushed.stack@, pushed.fuel, h.stack@, h.fuel, h.fault));
        relay::stack_fuel_only(&pushed, h);
        assert(relay::h_projection(h) == p[3]);
        assert(pushed.stack@ == p[2].stack && pushed.fuel == p[2].fuel);
        assert(h.stack@ == p[3].stack && h.fuel == p[3].fuel);
        assert(p[3].fault == h.fault);
        assert(render::physical_binary(10, p[2].stack, p[2].fuel, p[3].stack, p[3].fuel, p[3].fault));
    }
    let ghost compared = *h;
    let condition = h.take();
    proof {
        assert(condition == 0);
        relay::stack_fuel_only(&compared, h);
        assert(h.stack@ =~= Seq::<u64>::empty());
        assert(relay::h_projection(h) == p[4]);
        assert(ordinary_guard_eq_take(p[2], p[3], p[4], condition));
    }
    let ghost second = *h;
    h.op(27);
    proof {
        assert(second.read_mode(h));
        relay::read_mode_projection_agrees(&second, h);
        assert(relay::h_projection(h) == relay::read_mode_projection(p[4]));
        assert(p[4].stack.push(p[4].mode) =~= seq![0u64]);
    }
    Ghost((relay::h_projection(h), condition))
}

pub(super) open spec fn ordinary_guard_shape(fs: Seq<Function>, id: usize) -> bool {
    let code = fs[id as int].code@;
    &&& id < fs.len() && 8 < code.len() <= usize::MAX
    &&& code[0].kind == Kind::Op(27)
    &&& code[1].kind == Kind::Local(crate::control::Local::Push(3))
    &&& code[2].kind == Kind::Op(10)
    &&& code[3].kind == Kind::If(8)
    &&& code[8].kind == Kind::Op(27)
}

pub(super) open spec fn ordinary_guard_at(fs: Seq<Function>, bytes: Seq<u8>,
    files: Output, id: usize, p: Positions) -> bool {
    p.located(fs, bytes, id, files)
        && p.at[0].live && p.at[1].live && p.at[2].live && p.at[3].live && p.at[8].live
        && p.emit[0] && p.emit[1] && p.emit[2] && p.emit[3] && p.emit[8]
        && files.rust.subrange(p.at[0].out.rust.len() as int, p.at[1].out.rust.len() as int)
            == b"h.op("@ + decimal(27) + b");\n"@
        && files.rust.subrange(p.at[1].out.rust.len() as int, p.at[2].out.rust.len() as int)
            == crate::control::local_statement(crate::control::Local::Push(3))
        && files.rust.subrange(p.at[2].out.rust.len() as int, p.at[3].out.rust.len() as int)
            == b"h.op("@ + decimal(10) + b");\n"@
        && files.rust.subrange(p.at[3].out.rust.len() as int, p.at[4].out.rust.len() as int)
            == b"if h.take()!=0{\n"@
        && files.rust.subrange(p.at[8].out.rust.len() as int, p.at[9].out.rust.len() as int)
            == b"h.op("@ + decimal(27) + b");\n"@
}

pub(super) open spec fn ordinary_guard_sites(fs: Seq<Function>, bytes: Seq<u8>,
    files: Output, id: usize) -> bool {
    exists |p: Positions| #[trigger] ordinary_guard_at(fs, bytes, files, id, p)
}

pub(super) open spec fn ordinary_second_guard_at(
    fs: Seq<Function>, bytes: Seq<u8>, files: Output, id: usize, p: Positions,
) -> bool {
    &&& ordinary_guard_at(fs, bytes, files, id, p)
    &&& p.at[9].live && p.at[10].live && p.at[11].live && p.at[18].live
    &&& p.emit[9] && p.emit[10] && p.emit[11]
    &&& files.rust.subrange(p.at[9].out.rust.len() as int, p.at[10].out.rust.len() as int)
        == crate::control::local_statement(crate::control::Local::Push(2))
    &&& files.rust.subrange(p.at[10].out.rust.len() as int, p.at[11].out.rust.len() as int)
        == b"h.op("@ + decimal(10) + b");\n"@
    &&& files.rust.subrange(p.at[11].out.rust.len() as int, p.at[12].out.rust.len() as int)
        == b"if h.take()!=0{\n"@
}

#[verifier::spinoff_prover]
pub(super) proof fn ordinary_second_guard_sites(
    fs: Seq<Function>, bytes: Seq<u8>, files: Output, id: usize, p: Positions,
)
    requires ordinary_guard_at(fs, bytes, files, id, p), id < fs.len(),
        procedure::valid_function(fs, PRIMITIVES@, id as int),
        18 < fs[id as int].code@.len(),
        fs[id as int].code@[8].kind == Kind::Op(27),
        fs[id as int].code@[9].kind == Kind::Local(crate::control::Local::Push(2)),
        fs[id as int].code@[10].kind == Kind::Op(10),
        fs[id as int].code@[11].kind == Kind::If(18),
    ensures ordinary_second_guard_at(fs, bytes, files, id, p),
{
    render::flow::follow(p, fs, bytes, files, id, 8, 9);
    render::flow::follow(p, fs, bytes, files, id, 9, 10);
    render::flow::follow(p, fs, bytes, files, id, 10, 11);
    render::flow::follow(p, fs, bytes, files, id, 11, 18);
    render::flow::emitted(p, fs, bytes, files, id, 9);
    render::flow::emitted(p, fs, bytes, files, id, 10);
    render::flow::emitted(p, fs, bytes, files, id, 11);
    ordinary_guard_statement(p, fs, bytes, files, id, 9);
    ordinary_guard_statement(p, fs, bytes, files, id, 10);
    ordinary_guard_statement(p, fs, bytes, files, id, 11);
    assert(ordinary_second_guard_at(fs, bytes, files, id, p));
}

// These are the three existing statements on the mode-0 receiver at PC9.
#[verifier::spinoff_prover]
pub(super) fn ordinary_second_guard_read(
    h: &mut H,
    Ghost(before): Ghost<relay::HStateProjection>,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
) -> (out: Ghost<(relay::HStateProjection, relay::HStateProjection, relay::HStateProjection)>)
    requires ordinary_second_guard_at(site.0, site.1, site.2, site.3, site.4),
        before == relay::h_projection(old(h)), before.fault == 0,
        old(h).fault == 0, old(h).stack@ == seq![0u64], old(h).fuel == 499999987,
    ensures
        out@.0 == (relay::HStateProjection { stack: seq![0u64, 2u64], fuel: 499999986, ..before }),
        out@.1 == (relay::HStateProjection { stack: seq![0u64], fuel: 499999982, ..before }),
        out@.2 == (relay::HStateProjection { stack: Seq::empty(), fuel: 499999981, ..before }),
        out@.2 == relay::h_projection(final(h)), final(h).fault == 0,
        old(h).env(final(h)) && final(h).heap@ == old(h).heap@,
        final(h).stack@ == out@.2.stack && final(h).fuel == out@.2.fuel,
        ordinary_guard_eq_take(out@.0, out@.1, out@.2, 0),
{
    let ghost input = *h;
    h.p(2);
    let ghost pushed = *h;
    let ghost a = relay::h_projection(&pushed);
    proof {
        relay::stack_fuel_only(&input, &pushed);
        assert(pushed.stack@ =~= seq![0u64, 2u64]);
        assert(a == (relay::HStateProjection { stack: pushed.stack@, fuel: pushed.fuel, ..before }));
    }
    h.op(10);
    let ghost compared = *h;
    let ghost b = relay::h_projection(&compared);
    proof {
        crate::audit_rules::numeric_row(10);
        assert(compared.stack@ =~= seq![0u64]);
        assert(render::physical_binary(10, pushed.stack@, pushed.fuel, compared.stack@,
            compared.fuel, compared.fault));
        relay::stack_fuel_only(&pushed, &compared);
        assert(b == (relay::HStateProjection { stack: compared.stack@, fuel: compared.fuel, ..before }));
        assert(render::physical_binary(10, a.stack, a.fuel, b.stack, b.fuel, b.fault));
    }
    let condition = h.take();
    let ghost c = relay::h_projection(h);
    proof {
        assert(condition == 0);
        relay::stack_fuel_only(&compared, h);
        assert(h.stack@ =~= Seq::<u64>::empty());
        assert(c == (relay::HStateProjection { stack: h.stack@, fuel: h.fuel, ..before }));
        assert(ordinary_guard_eq_take(a, b, c, condition));
    }
    Ghost((a, b, c))
}

// Continue the very same indexed root after the second false branch.
pub(super) open spec fn ordinary_names_at(
    fs: Seq<Function>, bytes: Seq<u8>, files: Output, id: usize, p: Positions,
    start: usize, end: usize, names: usize,
) -> bool {
    &&& ordinary_second_guard_at(fs, bytes, files, id, p)
    &&& p.at[18].live && p.at[19].live && p.at[20].live
    &&& p.emit[18] && p.emit[19] && p.emit[20]
    &&& files.rust.subrange(p.at[18].out.rust.len() as int, p.at[19].out.rust.len() as int)
        == crate::control::local_statement(crate::control::Local::Push(1))
    &&& files.rust.subrange(p.at[19].out.rust.len() as int, p.at[20].out.rust.len() as int)
        == b"h.text(&["@ + statement::payload(bytes, start, end) + b"]);\n"@
    &&& files.rust.subrange(p.at[20].out.rust.len() as int, p.at[21].out.rust.len() as int)
        == b"f"@ + decimal(names as u64) + b"(h);\n"@
}

#[verifier::spinoff_prover]
pub(super) proof fn ordinary_names_sites(
    fs: Seq<Function>, bytes: Seq<u8>, files: Output, id: usize, p: Positions,
    start: usize, end: usize, names: usize,
)
    requires ordinary_second_guard_at(fs, bytes, files, id, p), id < fs.len(),
        procedure::valid_function(fs, PRIMITIVES@, id as int),
        20 < fs[id as int].code@.len(),
        fs[id as int].code@[18].kind == Kind::Local(crate::control::Local::Push(1)),
        fs[id as int].code@[19].kind == (Kind::Text { start, end }),
        fs[id as int].code@[20].kind == Kind::Call(names),
    ensures ordinary_names_at(fs, bytes, files, id, p, start, end, names),
{
    render::flow::follow(p, fs, bytes, files, id, 18, 19);
    render::flow::follow(p, fs, bytes, files, id, 19, 20);
    render::flow::emitted(p, fs, bytes, files, id, 18);
    render::flow::emitted(p, fs, bytes, files, id, 19);
    render::flow::emitted(p, fs, bytes, files, id, 20);
    ordinary_guard_statement(p, fs, bytes, files, id, 18);
    ordinary_guard_statement(p, fs, bytes, files, id, 19);
    ordinary_guard_statement(p, fs, bytes, files, id, 20);
}

#[verifier::spinoff_prover]
pub(super) fn ordinary_names_read(
    h: &mut H, compiler: &[u8], start: usize, end: usize,
    Ghost(site): Ghost<(Seq<Function>, Output, usize, Positions, usize)>,
    Ghost(heap): Ghost<crate::mode_heap::ModeHeap>,
) -> (out: Ghost<(relay::HStateProjection, relay::HStateProjection, crate::mode_heap::ModeHeap)>)
    requires ordinary_names_at(site.0, compiler@, site.1, site.2, site.3, start, end, site.4),
        start + 7 == end && end <= compiler@.len(),
        compiler@.subrange(start as int, end as int) == crate::front_guard::main_prefix(),
        old(h).mode == 0 && old(h).fault == 0, old(h).stack@.len() == 0,
        old(h).fuel == 499999981, old(h).heap@.len() == 6, old(h).memory >= 56,
        heap.valid(), heap.balanced(), heap.kind() == 0, heap.active() + 7 <= 32_000_000,
        heap.words() == old(h).heap@, heap.free() == old(h).memory,
    ensures ({
        let (pushed, text, next) = out@;
        let before = relay::h_projection(old(h));
        &&& pushed == (relay::HStateProjection { stack: seq![1u64], fuel: 499999980, ..before })
        &&& text == relay::h_projection(final(h))
        &&& text == (relay::HStateProjection {
            stack: seq![1u64, 6u64], fuel: 499999979, memory: final(h).memory,
            heap: before.heap.push(Seq::new(7, |i: int| crate::front_guard::main_prefix()[i] as u64)), ..before
        })
        &&& final(h).fault == 0 && final(h).memory + 56 == old(h).memory
        &&& final(h).stack@ == text.stack && final(h).fuel == text.fuel
        &&& final(h).mode == old(h).mode && final(h).table == old(h).table
        &&& final(h).heap@.len() == 7
        &&& next.valid() && next.balanced() && next.kind() == 0
        &&& next.active() <= heap.active() + 7
        &&& next.words() == final(h).heap@ && next.free() == final(h).memory
        &&& heap.text_effect(&next, compiler@.subrange(start as int, end as int), Ok(6))
    }),
{
    let ghost before = *h;
    h.p(1);
    let ghost pushed = *h;
    proof {
        relay::stack_fuel_only(&before, &pushed);
        assert(h.stack@ =~= seq![1u64]);
        assert(h.admissible());
    }
    h.text(&compiler[start..end]);
    let ghost literal = compiler@.subrange(start as int, end as int);
    let ghost next = {
        assert(h.fault == 0 && h.stack@ =~= seq![1u64, 6u64]);
        crate::buffer_rules::byte_units();
        relay::ordinary_names_projection(&pushed, h, literal);
        heap.ordinary_text_heap(h.heap, h.memory as usize, literal)
    };
    Ghost((relay::h_projection(&pushed), relay::h_projection(h), next))
}

// The callee has its own indexed positions in the same audited Rust.
pub(super) open spec fn ordinary_table_at(
    fs: Seq<Function>, bytes: Seq<u8>, files: Output, names: usize, p: Positions,
) -> bool {
    &&& p.located(fs, bytes, names, files)
    &&& p.at[0].live && p.at[1].live && p.emit[0] && p.emit[1]
    &&& files.rust.subrange(p.at[0].out.rust.len() as int, p.at[1].out.rust.len() as int)
        == b"h.op("@ + decimal(12) + b");\n"@
    &&& files.rust.subrange(p.at[1].out.rust.len() as int, p.at[2].out.rust.len() as int)
        == crate::control::local_statement(crate::control::Local::Set(0))
}

#[verifier::spinoff_prover]
pub(super) proof fn ordinary_table_sites(
    fs: Seq<Function>, bytes: Seq<u8>, files: Output, names: usize, p: Positions,
)
    requires names < fs.len(), 2 < fs[names as int].code@.len(),
        procedure::valid_function(fs, PRIMITIVES@, names as int),
        p.located(fs, bytes, names, files),
        fs[names as int].code@[0].kind == Kind::Op(12),
        fs[names as int].code@[1].kind == Kind::Local(crate::control::Local::Set(0)),
    ensures ordinary_table_at(fs, bytes, files, names, p),
{
    assert(p.at[0].live);
    render::flow::follow(p, fs, bytes, files, names, 0, 1);
    render::flow::emitted(p, fs, bytes, files, names, 0);
    render::flow::emitted(p, fs, bytes, files, names, 1);
    ordinary_guard_statement(p, fs, bytes, files, names, 0);
    ordinary_guard_statement(p, fs, bytes, files, names, 1);
}

#[verifier::spinoff_prover]
pub(super) fn ordinary_table_read(
    h: &mut H, slot: &mut u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
    Ghost(heap): Ghost<crate::mode_heap::ModeHeap>,
) -> (out: Ghost<(relay::HStateProjection, relay::HStateProjection, crate::mode_heap::ModeHeap)>)
    requires ordinary_table_at(site.0, site.1, site.2, site.3, site.4),
        old(h).mode == 0 && old(h).fault == 0 && old(h).stack@ == seq![1u64, 6u64],
        old(h).fuel == 499999979 && old(h).heap@.len() == 7 && *old(slot) == 0,
        heap.valid() && heap.balanced() && heap.kind() == 0 && heap.active() <= 32_000_000,
        heap.words() == old(h).heap@ && heap.free() == old(h).memory,
    ensures ({
        let (opened, saved, next) = out@;
        let before = relay::h_projection(old(h));
        &&& opened == (relay::HStateProjection { stack: seq![1u64, 6u64, 7u64],
            heap: before.heap.push(Seq::empty()), fuel: 499999977, ..before })
        &&& saved == (relay::HStateProjection { stack: seq![1u64, 6u64], fuel: 499999976, ..opened })
        &&& saved == relay::h_projection(final(h)) && *final(slot) == 7
        &&& final(h).mode == 0 && final(h).fault == 0 && final(h).memory == old(h).memory
        &&& final(h).table == old(h).table
        &&& final(h).stack@ == seq![1u64, 6u64] && final(h).fuel == 499999976
        &&& next.valid() && next.balanced() && next.kind() == 0
        &&& next.words() == final(h).heap@ && next.free() == final(h).memory
        &&& next.active() == heap.active()
        &&& heap.text_effect(&next, Seq::empty(), Ok(7))
    }),
{
    let ghost before = *h;
    h.op(12);
    let ghost opened = *h;
    let ghost next = {
        crate::buffer_rules::byte_units();
        assert(opened.stack@ =~= seq![1u64, 6u64, 7u64]);
        assert(before.empty_added(&opened));
        relay::ordinary_table_projection(&before, &opened);
        let bytes = Seq::<u8>::empty();
        assert(opened.heap@[7]@ =~= Seq::new(bytes.len(), |i: int| bytes[i] as u64));
        heap.ordinary_text_heap(opened.heap, opened.memory as usize, bytes)
    };
    *slot = h.take();
    proof {
        relay::stack_fuel_only(&opened, h);
        assert(h.stack@ =~= seq![1u64, 6u64]);
        assert(*slot == 7);
        assert(h.mode == 0 && h.fault == 0 && h.memory == before.memory);
        assert(h.fuel == 499999976 && opened.fuel == 499999977);
        assert(next.words() == h.heap@ && next.free() == h.memory);
        let p = relay::h_projection(&before);
        let q = relay::h_projection(&opened);
        assert(p.stack =~= seq![1u64, 6u64]);
        assert(q == (relay::HStateProjection { stack: seq![1u64, 6u64, 7u64],
            heap: p.heap.push(Seq::empty()), fuel: 499999977, ..p }));
        assert(relay::h_projection(h) == (relay::HStateProjection {
            stack: p.stack, fuel: 499999976, ..q }));
    }
    Ghost((relay::h_projection(&opened), relay::h_projection(h), next))
}

proof fn ordinary_guard_statement(p: Positions, fs: Seq<Function>, bytes: Seq<u8>,
    files: Output, id: usize, pc: int)
    requires p.located(fs, bytes, id, files), 0 <= pc < fs[id as int].code@.len(), p.emit[pc],
    ensures files.rust.subrange(p.at[pc].out.rust.len() as int, p.at[pc + 1].out.rust.len() as int)
        == statement::rust_line(fs[id as int].code@[pc], bytes, true),
{
    let code = fs[id as int].code@;
    assert(interval(p.at[pc], code[pc], bytes, p.emit[pc], p.at[pc + 1], files));
}

#[verifier::spinoff_prover]
pub(super) fn ordinary_names_last_read(
    h: &mut H, slot: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
)
    requires ({
        let (fs, bytes, files, id, p) = site;
        &&& id < fs.len() && p.located(fs, bytes, id, files)
        &&& procedure::valid_function(fs, PRIMITIVES@, id as int)
        &&& fs[id as int].code@.len() == 103
        &&& fs[id as int].code@[101].kind == Kind::Local(crate::control::Local::Get(0))
        &&& fs[id as int].code@[102].kind == Kind::Finish
        &&& p.at[101].live
    }),
    old(h).fault == 0 && old(h).fuel > 0 && old(h).stack@.len() == 2,
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@,
        final(h).fault == 0 && final(h).fuel + 1 == old(h).fuel,
        final(h).stack@ == old(h).stack@.push(slot),
{
    proof {
        let (fs, bytes, files, id, p) = site;
        render::flow::follow(p, fs, bytes, files, id, 101, 102);
        render::flow::emitted(p, fs, bytes, files, id, 101);
        render::flow::emitted(p, fs, bytes, files, id, 102);
        ordinary_guard_statement(p, fs, bytes, files, id, 101);
        ordinary_guard_statement(p, fs, bytes, files, id, 102);
    }
    let _ = h.p(slot);
}

// Construct the proof heap of an allocation already performed by H.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_tail_open_heap(
    before: &H, after: &H, heap: crate::mode_heap::ModeHeap,
) -> (next: crate::mode_heap::ModeHeap)
    requires heap.valid(), heap.balanced(), heap.kind() == 0,
        heap.words() == before.heap@ && heap.free() == before.memory,
        6 <= heap.size() <= 42 && heap.active() <= 32_000_000,
        before.env(after) && before.empty_added(after),
    ensures next.valid() && next.balanced() && next.kind() == 0,
        next.words() == after.heap@ && next.free() == after.memory,
        next.active() == heap.active(),
        heap.text_effect(&next, Seq::empty(), Ok(heap.size() as usize)),
{
    crate::buffer_rules::byte_units();
    let bytes = Seq::<u8>::empty();
    assert(after.heap@[heap.size() as int]@ =~= Seq::new(bytes.len(), |i: int| bytes[i] as u64));
    heap.ordinary_text_heap(after.heap, after.memory as usize, bytes)
}

// Read the parent allocation and the callee's existing argument prologue.
#[verifier::spinoff_prover]
pub(super) fn ordinary_render_arguments(
    h: &mut H,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions, Positions)>,
) -> (out: ([u64; 4], Ghost<H>))
    requires ({
        let (fs, bytes, files, main, callee, caller, target) = site;
        &&& main < fs.len() && callee < fs.len()
        &&& procedure::valid_program(fs, PRIMITIVES@)
        &&& fs[main as int].code@.len() == 24 && fs[callee as int].args == 4
        &&& fs[callee as int].slots == 12
        &&& caller.located(fs, bytes, main, files) && caller.at[21].live
        &&& target.located(fs, bytes, callee, files)
        &&& fs[main as int].code@[21].kind == Kind::Op(12)
        &&& fs[main as int].code@[22].kind == Kind::Call(callee)
    }),
    old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
    old(h).stack@ == seq![1u64, 6u64, 7u64] && old(h).fuel == 499999810,
    old(h).heap@.len() == 41,
    ensures ({
        let (slots, opened) = out;
        &&& opened@.stack@ == seq![1u64, 6u64, 7u64, 41u64]
        &&& opened@.fuel == 499999808 && opened@.fault == 0
        &&& old(h).empty_added(&opened@) && old(h).env(&opened@)
        &&& slots@ == opened@.stack@ && final(h).stack@.len() == 0
        &&& final(h).heap@ == opened@.heap@ && opened@.env(final(h))
        &&& final(h).fault == 0 && final(h).fuel == 499999804
    }),
{
    proof {
        let (fs, bytes, files, main, callee, caller, target) = site;
        render::flow::follow(caller, fs, bytes, files, main, 21, 22);
        render::flow::emitted(caller, fs, bytes, files, main, 21);
        render::flow::emitted(caller, fs, bytes, files, main, 22);
        ordinary_guard_statement(caller, fs, bytes, files, main, 21);
        ordinary_guard_statement(caller, fs, bytes, files, main, 22);
        let f = fs[callee as int];
        // The four generated local assignments consume the top of the
        // same caller stack in reverse order.
        render::entry_step(target, fs, bytes, files, callee,
            seq![1u64, 6u64, 7u64, 41u64], 499999808, 0);
        render::entry_step(target, fs, bytes, files, callee,
            seq![1u64, 6u64, 7u64, 41u64], 499999808, 1);
        render::entry_step(target, fs, bytes, files, callee,
            seq![1u64, 6u64, 7u64, 41u64], 499999808, 2);
        render::entry_step(target, fs, bytes, files, callee,
            seq![1u64, 6u64, 7u64, 41u64], 499999808, 3);
    }
    let _ = h.op(12);
    let ghost opened = *h;
    let d = h.take();
    let c = h.take();
    let b = h.take();
    let a = h.take();
    proof {
        assert(h.stack@ =~= Seq::<u64>::empty());
        assert(seq![a, b, c, d] =~= opened.stack@);
    }
    ([a, b, c, d], Ghost(opened))
}

// Read the two live render slots and the parse callee's original
// arguments, then execute its initial allocation.
#[verifier::spinoff_prover]
pub(super) fn ordinary_parse_arguments(
    h: &mut H, render_slots: &[u64; 4],
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions, Positions)>,
) -> (out: ([u64; 2], Ghost<(H, H, H)>))
    requires ({
        let (fs, bytes, files, render_id, parse, renderer, target) = site;
        &&& render_id < fs.len() && parse < fs.len() && procedure::valid_program(fs, PRIMITIVES@)
        &&& 3 < fs[render_id as int].code@.len() && 1 < fs[parse as int].code@.len()
        &&& fs[parse as int].args == 2 && fs[parse as int].slots == 8
        &&& renderer.located(fs, bytes, render_id, files) && renderer.at[0].live
        &&& target.located(fs, bytes, parse, files) && target.at[0].live
        &&& fs[render_id as int].code@[0].kind == Kind::Local(crate::control::Local::Get(0))
        &&& fs[render_id as int].code@[1].kind == Kind::Local(crate::control::Local::Get(2))
        &&& fs[render_id as int].code@[2].kind == Kind::Call(parse)
        &&& fs[parse as int].code@[0].kind == Kind::Op(12)
    }),
    render_slots@ == seq![1u64, 6u64, 7u64, 41u64],
    old(h).fault == 0 && old(h).mode == 0 && old(h).table == 0,
    old(h).stack@.len() == 0 && old(h).fuel == 499999804 && old(h).heap@.len() == 42,
    ensures ({
        let (args, view) = out;
        let (one, two, entered) = view@;
        &&& one.stack@ == seq![1u64] && one.fuel == 499999803
        &&& two.stack@ == seq![1u64, 7u64] && two.fuel == 499999802
        &&& entered.stack@.len() == 0 && entered.fuel == 499999800
        &&& entered.fault == 0 && entered.heap@ == old(h).heap@ && old(h).env(&entered)
        &&& args@ == two.stack@
        &&& final(h).stack@ == seq![42u64] && final(h).fuel == 499999798 && final(h).fault == 0
        &&& entered.env(final(h)) && entered.empty_added(final(h))
    }),
{
    proof {
        let (fs, bytes, files, render_id, parse, renderer, target) = site;
        render::flow::follow(renderer, fs, bytes, files, render_id, 0, 1);
        render::flow::follow(renderer, fs, bytes, files, render_id, 1, 2);
        render::flow::emitted(renderer, fs, bytes, files, render_id, 0);
        render::flow::emitted(renderer, fs, bytes, files, render_id, 1);
        render::flow::emitted(renderer, fs, bytes, files, render_id, 2);
        render::flow::emitted(target, fs, bytes, files, parse, 0);
        ordinary_guard_statement(renderer, fs, bytes, files, render_id, 0);
        ordinary_guard_statement(renderer, fs, bytes, files, render_id, 1);
        ordinary_guard_statement(renderer, fs, bytes, files, render_id, 2);
        ordinary_guard_statement(target, fs, bytes, files, parse, 0);
        render::entry_step(target, fs, bytes, files, parse, seq![1u64, 7u64], 499999802, 0);
        render::entry_step(target, fs, bytes, files, parse, seq![1u64, 7u64], 499999802, 1);
    }
    let _ = h.p(render_slots[0]);
    let ghost one = *h;
    let _ = h.p(render_slots[2]);
    let ghost two = *h;
    let names = h.take();
    let source = h.take();
    let ghost entered = *h;
    let _ = h.op(12);
    proof {
        assert(entered.stack@ =~= Seq::<u64>::empty());
        assert(seq![source, names] =~= two.stack@);
        assert(h.stack@ =~= seq![42u64]);
    }
    ([source, names], Ghost((one, two, entered)))
}

// Transfer the fresh parse handle into its local, run the zero-argument
// literal helper, and store the returned word in the original frame.
#[verifier::spinoff_prover]
pub(super) fn ordinary_parse_index(
    h: &mut H, output: &mut u64, index: &mut u64,
    compiler: &[u8], start: usize, end: usize,
    Ghost(site): Ghost<(Seq<Function>, Output, usize, usize, Positions, Positions)>,
) -> (out: Ghost<(H, H)>)
    requires ({
        let (fs, files, parse, data, parent, child) = site;
        &&& data < parse < fs.len() && procedure::valid_program(fs, PRIMITIVES@)
        &&& 4 < fs[parse as int].code@.len() && fs[data as int].code@.len() == 2 && fs[data as int].args == 0
        &&& parent.located(fs, compiler@, parse, files) && parent.at[1].live
        &&& child.located(fs, compiler@, data, files) && child.at[0].live
        &&& fs[parse as int].code@[1].kind == Kind::Local(crate::control::Local::Set(2))
        &&& fs[parse as int].code@[2].kind == Kind::Call(data)
        &&& fs[parse as int].code@[3].kind == Kind::Local(crate::control::Local::Set(7))
        &&& fs[data as int].code@[0].kind == (Kind::Text { start, end })
        &&& fs[data as int].code@[1].kind == Kind::Finish
    }),
    start <= end <= compiler@.len() && end - start <= 524288,
    old(h).fault == 0 && old(h).mode == 0 && old(h).table == 0,
    old(h).heap@.len() == 43 && 8 * (end - start) <= old(h).memory,
    old(h).stack@ == seq![42u64] && old(h).fuel == 499999798,
    *old(output) == 0 && *old(index) == 0,
    ensures ({
        let (stored, copied) = out@;
        let literal = compiler@.subrange(start as int, end as int);
        &&& *final(output) == 42 && *final(index) == 43
        &&& stored.stack@.len() == 0 && stored.fuel == 499999797 && stored.fault == 0
        &&& old(h).env(&stored) && stored.heap@ == old(h).heap@
        &&& copied.stack@ == seq![43u64] && copied.fuel == 499999796 && copied.fault == 0
        &&& copied.mode == stored.mode && copied.table == stored.table
        &&& copied.memory + 8 * literal.len() == stored.memory
        &&& copied.heap@.len() == 44 && copied.heap@[43]@ == Seq::new(literal.len(), |i: int| literal[i] as u64)
        &&& final(h).stack@.len() == 0 && final(h).fuel == 499999795 && final(h).fault == 0
        &&& copied.env(final(h)) && final(h).heap@ == copied.heap@
        &&& final(h).memory + 8 * literal.len() == old(h).memory
        &&& forall |i: int| 0 <= i < 43 ==> #[trigger] final(h).heap@[i] == old(h).heap@[i]
        &&& site.4.at[4].live
    }),
{
    proof {
        let (fs, files, parse, data, parent, child) = site;
        render::flow::follow(parent, fs, compiler@, files, parse, 1, 2);
        render::flow::follow(parent, fs, compiler@, files, parse, 2, 3);
        render::flow::follow(parent, fs, compiler@, files, parse, 3, 4);
        render::flow::follow(child, fs, compiler@, files, data, 0, 1);
        render::flow::emitted(parent, fs, compiler@, files, parse, 1);
        render::flow::emitted(parent, fs, compiler@, files, parse, 2);
        render::flow::emitted(parent, fs, compiler@, files, parse, 3);
        render::flow::emitted(child, fs, compiler@, files, data, 0);
        render::flow::emitted(child, fs, compiler@, files, data, 1);
        ordinary_guard_statement(parent, fs, compiler@, files, parse, 1);
        ordinary_guard_statement(parent, fs, compiler@, files, parse, 2);
        ordinary_guard_statement(parent, fs, compiler@, files, parse, 3);
        ordinary_guard_statement(child, fs, compiler@, files, data, 0);
        ordinary_guard_statement(child, fs, compiler@, files, data, 1);
    }
    *output = h.take();
    let ghost stored = *h;
    proof { assert(h.admissible()); }
    let _ = h.text(&compiler[start..end]);
    let ghost copied = *h;
    proof { assert(copied.stack@ =~= seq![43u64]); }
    *index = h.take();
    Ghost((stored, copied))
}

// The generated loop begins with the original host tick.
#[verifier::spinoff_prover]
pub(super) fn ordinary_parse_loop_tick(
    h: &mut H,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
)
    requires ({
        let (fs, bytes, files, id, p) = site;
        &&& id < fs.len() && procedure::valid_function(fs, PRIMITIVES@, id as int)
        &&& 5 < fs[id as int].code@.len() && p.located(fs, bytes, id, files) && p.at[4].live
        &&& fs[id as int].code@[4].kind == Kind::Loop
    }),
    old(h).fault == 0 && old(h).fuel > 0,
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@,
        final(h).fault == 0 && final(h).stack@ == old(h).stack@ && final(h).fuel + 1 == old(h).fuel,
{
    proof {
        let (fs, bytes, files, id, p) = site;
        render::flow::emitted(p, fs, bytes, files, id, 4);
        ordinary_guard_statement(p, fs, bytes, files, id, 4);
    }
    let _ = h.tick();
}

#[verifier::spinoff_prover]
pub(super) fn ordinary_parse_guard_len(
    h: &mut H, source: u64, cursor: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
) -> (out: Ghost<(H, H)>)
    requires ({
        let (fs, bytes, files, id, p) = site;
        &&& id < fs.len() && procedure::valid_function(fs, PRIMITIVES@, id as int)
        &&& 8 < fs[id as int].code@.len() && p.located(fs, bytes, id, files) && p.at[5].live
        &&& fs[id as int].code@[5].kind == Kind::Local(crate::control::Local::Get(3))
        &&& fs[id as int].code@[6].kind == Kind::Local(crate::control::Local::Get(0))
        &&& fs[id as int].code@[7].kind == Kind::Op(13)
    }),
    source == 1,
    old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
    old(h).stack@.len() == 0 && 1 < old(h).heap@.len() <= usize::MAX,
    old(h).heap@[1]@.len() <= 524288 && old(h).fuel >= 5,
    ensures ({
        let (cursor_read, len_input) = out@;
        &&& old(h).env(&cursor_read) && cursor_read.heap@ == old(h).heap@
        &&& cursor_read.stack@ == seq![cursor] && cursor_read.fuel + 1 == old(h).fuel
        &&& cursor_read.env(&len_input) && len_input.heap@ == old(h).heap@
        &&& len_input.stack@ == seq![cursor, source] && len_input.fuel + 1 == cursor_read.fuel
        &&& len_input.mode == 0 && len_input.table == 0 && len_input.fault == 0
        &&& len_input.ordinary_len_read(final(h))
        &&& final(h).stack@ == seq![cursor, old(h).heap@[1]@.len() as u64]
        &&& final(h).fuel + 5 == old(h).fuel
    }),
{
    proof {
        let (fs, bytes, files, id, p) = site;
        render::flow::follow(p, fs, bytes, files, id, 5, 6);
        render::flow::follow(p, fs, bytes, files, id, 6, 7);
        render::flow::emitted(p, fs, bytes, files, id, 5);
        render::flow::emitted(p, fs, bytes, files, id, 6);
        render::flow::emitted(p, fs, bytes, files, id, 7);
        ordinary_guard_statement(p, fs, bytes, files, id, 5);
        ordinary_guard_statement(p, fs, bytes, files, id, 6);
        ordinary_guard_statement(p, fs, bytes, files, id, 7);
    }
    let _ = h.p(cursor);
    let ghost cursor_read = *h;
    let _ = h.p(source);
    let ghost next = *h;
    proof {
        assert(h.stack@ =~= seq![cursor, source]);
        assert(h.ordinary_len_input());
    }
    let _ = h.op(13);
    proof { assert(h.stack@ =~= seq![cursor, old(h).heap@[1]@.len() as u64]); }
    Ghost((cursor_read, next))
}

// Execute the emitted not once and leave its result above the caller's prefix.
#[verifier::spinoff_prover]
pub(super) fn ordinary_not_read(
    h: &mut H,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions, Positions)>,
    Ghost(call): Ghost<usize>,
) -> (out: Ghost<(H, H, H, H)>)
    requires ({
        let (fs, bytes, files, id, neg, p, q) = site;
        &&& id < fs.len() && procedure::valid_program(fs, PRIMITIVES@)
        &&& crate::front_guard::neg_code(fs, neg) && call < fs[id as int].code@.len()
        &&& fs[id as int].code@[call as int].kind == Kind::Call(neg)
        &&& p.located(fs, bytes, id, files) && p.at[call as int].live
        &&& q.located(fs, bytes, neg, files) && q.at[0].live
    }),
        old(h).fault == 0 && old(h).fuel >= 7 && 1 <= old(h).stack@.len() < 16384,
    ensures ({
        let (entered, read, zero, eq) = out@;
        let before = old(h).stack@;
        let prefix = before.drop_last();
        &&& entered.stack@ == prefix && entered.fuel + 1 == old(h).fuel
        &&& read.stack@ == before && read.fuel + 1 == entered.fuel
        &&& zero.stack@ == before.push(0u64) && zero.fuel + 1 == read.fuel
        &&& eq.stack@ == prefix.push((before.last() == 0) as u64) && eq.fuel + 4 == zero.fuel
        &&& eq == *final(h)
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0
    }),
{
    proof {
        let (fs, bytes, files, id, neg, p, q) = site;
        render::flow::emitted(p, fs, bytes, files, id, call as int);
        ordinary_guard_statement(p, fs, bytes, files, id, call as int);
        render::flow::follow(q, fs, bytes, files, neg, 0, 1);
        render::flow::follow(q, fs, bytes, files, neg, 1, 2);
        render::flow::follow(q, fs, bytes, files, neg, 2, 3);
        assert forall |pc: int| 0 <= pc <= 3 implies #[trigger] q.emit[pc] by {
            assert(pc == 0 || pc == 1 || pc == 2 || pc == 3);
            render::flow::emitted(q, fs, bytes, files, neg, pc);
            ordinary_guard_statement(q, fs, bytes, files, neg, pc);
        }
        render::entry_step(q, fs, bytes, files, neg, h.stack@, h.fuel as usize, 0);
    }
    let word = h.take();
    let ghost entered = *h;
    let _ = h.p(word);
    let ghost read = *h;
    assert(read.stack@ =~= old(h).stack@);
    let _ = h.p(0);
    let ghost zero = *h;
    let _ = h.op(10);
    proof {
        let before = old(h).stack@;
        assert(zero.stack@.take(zero.stack@.len()-2) =~= before.drop_last());
        assert(h.stack@ =~= before.drop_last().push((word == 0) as u64));
    }
    Ghost((entered, read, zero, *h))
}

// Take the emitted not's result at the caller's If.
#[verifier::spinoff_prover]
pub(super) fn ordinary_not_if_read(
    h: &mut H,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions, Positions)>,
    Ghost(call): Ghost<usize>, Ghost(target): Ghost<usize>,
) -> (out: (bool, Ghost<(H, H, H, H)>))
    requires ({
        let (fs, bytes, files, id, neg, p, q) = site;
        &&& id < fs.len() && procedure::valid_program(fs, PRIMITIVES@)
        &&& crate::front_guard::neg_code(fs, neg)
        &&& call + 2 < fs[id as int].code@.len() && target < fs[id as int].code@.len()
        &&& fs[id as int].code@[call as int].kind == Kind::Call(neg)
        &&& fs[id as int].code@[call as int + 1].kind == Kind::If(target)
        &&& p.located(fs, bytes, id, files) && p.at[call as int].live
        &&& q.located(fs, bytes, neg, files) && q.at[0].live
    }),
    old(h).fault == 0 && old(h).fuel >= 8 && old(h).stack@.len() == 1,
    ensures ({
        let (branch, view) = out;
        let (entered, read, zero, eq) = view@;
        let word = old(h).stack@[0];
        &&& branch == (word == 0)
        &&& entered.stack@.len() == 0 && entered.fuel + 1 == old(h).fuel
        &&& read.stack@ == seq![word] && read.fuel + 1 == entered.fuel
        &&& zero.stack@ == seq![word, 0u64] && zero.fuel + 1 == read.fuel
        &&& eq.stack@ == seq![(word == 0) as u64] && eq.fuel + 4 == zero.fuel
        &&& final(h).stack@.len() == 0 && final(h).fuel + 1 == eq.fuel
        &&& site.5.at[call as int + 1].live
        &&& site.5.at[if branch { call as int + 2 } else { target as int }].live
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0
    }),
{
    proof {
        let (fs, bytes, files, id, _, p, _) = site;
        render::flow::follow(p, fs, bytes, files, id, call as int, call as int + 1);
        render::flow::emitted(p, fs, bytes, files, id, call as int + 1);
        ordinary_guard_statement(p, fs, bytes, files, id, call as int + 1);
    }
    let Ghost(states) = ordinary_not_read(h, Ghost(site), Ghost(call));
    let branch = h.take() != 0;
    proof {
        let (fs, bytes, files, id, _, p, _) = site;
        let dest = if branch { call as int + 2 } else { target as int };
        render::flow::follow(p, fs, bytes, files, id, call as int + 1, dest);
        let (entered, read, zero, eq) = states;
        let word = old(h).stack@[0];
        assert(entered.stack@ =~= Seq::<u64>::empty());
        assert(read.stack@ =~= seq![word] && zero.stack@ =~= seq![word, 0u64]);
        assert(eq.stack@ =~= seq![(word == 0) as u64]);
    }
    (branch, Ghost(states))
}

// Stop each comparison at its result so the caller can record before continuing.
#[verifier::spinoff_prover]
pub(super) fn ordinary_width_between_compare_read(
    h: &mut H, words: &[u64; 3], low: bool,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, crate::front_guard::Parser, Positions)>,
) -> (out: Ghost<(H, H, H)>)
    requires ({
        let (fs, bytes, files, parser, p) = site;
        &&& crate::front_guard::parser_code(fs, bytes, parser) && procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, parser.between, files) && p.at[if low { 0int } else { 4int }].live
    }),
        old(h).fault == 0 && old(h).fuel >= 6 && old(h).stack@.len() <= 16382,
    ensures ({
        let (a, b, end) = out@;
        let lhs = if low { words@[0] } else { words@[2] };
        let rhs = if low { words@[1] } else { words@[0] };
        let before = old(h).stack@;
        &&& a.stack@ == before.push(lhs) && a.fuel+1 == old(h).fuel
        &&& b.stack@ == before.push(lhs).push(rhs) && b.fuel+2 == old(h).fuel
        &&& end == *final(h) && final(h).fuel+6 == old(h).fuel
        &&& final(h).stack@ == before.push((lhs < rhs) as u64)
        &&& site.4.at[if low { 3int } else { 7int }].live
        &&& final(h).fault == 0 && final(h).heap@ == old(h).heap@ && old(h).env(final(h))
    }),
{
    let ghost (fs, bytes, files, parser, p) = site;
    let ghost j = if low { 0int } else { 4int };
    proof {
        crate::front_guard::ordinary_width_between_code(fs, bytes, parser);
        let id = parser.between;
        render::flow::follow(p, fs, bytes, files, id, j, j+1);
        render::flow::follow(p, fs, bytes, files, id, j+1, j+2);
        render::flow::follow(p, fs, bytes, files, id, j+2, j+3);
        assert forall |pc: int| j <= pc < j+3 implies #[trigger] p.emit[pc] by {
            assert(pc == j || pc == j+1 || pc == j+2);
            render::flow::emitted(p, fs, bytes, files, id, pc);
            ordinary_guard_statement(p, fs, bytes, files, id, pc);
        }
    }
    let (lhs, rhs) = if low { (words[0], words[1]) } else { (words[2], words[0]) };
    let _ = h.p(lhs);
    let ghost a = *h;
    let _ = h.p(rhs);
    let ghost b = *h;
    let _ = h.op(11);
    proof { assert(h.stack@ =~= old(h).stack@.push((lhs < rhs) as u64)); }
    Ghost((a, b, *h))
}

// Execute the final And and leave its result for the original Finish.
#[verifier::spinoff_prover]
pub(super) fn ordinary_width_between_and_read(
    h: &mut H,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, crate::front_guard::Parser, Positions)>,
)
    requires ({
        let (fs, bytes, files, parser, p) = site;
        &&& crate::front_guard::parser_code(fs, bytes, parser) && procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, parser.between, files) && p.at[8].live
    }),
        old(h).fault == 0 && old(h).fuel >= 4 && 2 <= old(h).stack@.len() <= 16384,
    ensures ({
        let before = old(h).stack@;
        let base = before.len()-2;
        &&& final(h).stack@ == before.take(base).push(before[base] & before.last())
        &&& final(h).fuel+4 == old(h).fuel && final(h).fault == 0
        &&& final(h).heap@ == old(h).heap@ && old(h).env(final(h))
        &&& site.4.at[9].live
    }),
{
    proof {
        let (fs, bytes, files, parser, p) = site;
        crate::front_guard::ordinary_width_between_code(fs, bytes, parser);
        render::flow::follow(p, fs, bytes, files, parser.between, 8, 9);
        render::flow::emitted(p, fs, bytes, files, parser.between, 8);
        ordinary_guard_statement(p, fs, bytes, files, parser.between, 8);
    }
    let _ = h.op(7);
}

// Bind the loop guard to the real less-than, not call, and take.
#[verifier::spinoff_prover]
pub(super) fn ordinary_parse_test(
    h: &mut H,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions, Positions)>,
) -> (out: (bool, Ghost<(H, H, H, H, H)>))
    requires ({
        let (fs, bytes, files, id, neg, p, q) = site;
        &&& id < fs.len() && crate::front_guard::neg_code(fs, neg) && procedure::valid_program(fs, PRIMITIVES@)
        &&& 13 < fs[id as int].code@.len() && p.located(fs, bytes, id, files) && p.at[8].live
        &&& q.located(fs, bytes, neg, files) && q.at[0].live
        &&& fs[id as int].code@[8].kind == Kind::Op(11)
        &&& fs[id as int].code@[9].kind == Kind::Call(neg)
        &&& fs[id as int].code@[10].kind == Kind::If(13)
    }),
    old(h).fault == 0 && old(h).mode == 0 && old(h).table == 0,
    old(h).stack@ == seq![old(h).stack@[0], old(h).heap@[1]@.len() as u64],
    1 < old(h).heap@.len() && old(h).heap@[1]@.len() <= 524288,
    old(h).fuel >= 12,
    ensures ({
        let (branch, view) = out;
        let (lt, entered, read, zero, eq) = view@;
        let less = if old(h).stack@[0] < old(h).stack@[1] { 1u64 } else { 0u64 };
        &&& branch == (less == 0) && lt.stack@ == seq![less] && lt.fuel + 4 == old(h).fuel
        &&& entered.stack@.len() == 0 && entered.fuel + 1 == lt.fuel
        &&& read.stack@ == seq![less] && read.fuel + 1 == entered.fuel
        &&& zero.stack@ == seq![less, 0u64] && zero.fuel + 1 == read.fuel
        &&& eq.stack@ == seq![(1u64 - less) as u64] && eq.fuel + 4 == zero.fuel
        &&& final(h).stack@.len() == 0 && final(h).fuel + 1 == eq.fuel
        &&& site.5.at[10].live
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0
    }),
{
    proof {
        let (fs, bytes, files, id, neg, p, q) = site;
        render::flow::follow(p, fs, bytes, files, id, 8, 9);
        render::flow::emitted(p, fs, bytes, files, id, 8);
        ordinary_guard_statement(p, fs, bytes, files, id, 8);
    }
    let ghost less = if h.stack@[0] < h.stack@[1] { 1u64 } else { 0u64 };
    let _ = h.op(11);
    let ghost lt = *h;
    proof { assert(lt.stack@ =~= seq![less]); }
    let (branch, observed) =
        ordinary_not_if_read(h, Ghost(site), Ghost(9), Ghost(13));
    let ghost (entered, read, zero, eq) = observed@;
    (branch, Ghost((lt, entered, read, zero, eq)))
}

// Count the admitted line and prepare the original line_end arguments.
#[verifier::spinoff_prover]
pub(super) fn ordinary_parse_line_count(
    h: &mut H, count: &mut u64, source: u64, cursor: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
) -> (out: Ghost<(H, H, H, H, H)>)
    requires ({
        let (fs, bytes, files, id, p) = site;
        &&& id < fs.len() && procedure::valid_function(fs, PRIMITIVES@, id as int)
        &&& 19 < fs[id as int].code@.len() && p.located(fs, bytes, id, files) && p.at[13].live
        &&& fs[id as int].code@[13].kind == Kind::Local(crate::control::Local::Get(4))
        &&& fs[id as int].code@[14].kind == Kind::Local(crate::control::Local::Push(1))
        &&& fs[id as int].code@[15].kind == Kind::Op(0)
        &&& fs[id as int].code@[16].kind == Kind::Local(crate::control::Local::Set(4))
        &&& fs[id as int].code@[17].kind == Kind::Local(crate::control::Local::Get(0))
        &&& fs[id as int].code@[18].kind == Kind::Local(crate::control::Local::Get(3))
    }),
    *old(count) < u64::MAX,
    old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
    old(h).stack@.len() == 0 && old(h).fuel >= 9,
    ensures ({
        let (read, one, added, stored, input) = out@;
        &&& read.stack@ == seq![*old(count)] && read.fuel + 1 == old(h).fuel
        &&& one.stack@ == seq![*old(count), 1u64] && one.fuel + 2 == old(h).fuel
        &&& added.stack@ == seq![*final(count)] && added.fuel + 6 == old(h).fuel
        &&& physical_binary(0, one.stack@, one.fuel, added.stack@, added.fuel, added.fault)
        &&& *final(count) as int == *old(count) as int + 1
        &&& stored.stack@.len() == 0 && stored.fuel + 7 == old(h).fuel
        &&& input.stack@ == seq![source] && input.fuel + 8 == old(h).fuel
        &&& site.4.at[19].live
        &&& final(h).stack@ == seq![source, cursor] && final(h).fuel + 9 == old(h).fuel
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0
    }),
{
    proof {
        let (fs, bytes, files, id, p) = site;
        render::flow::follow(p, fs, bytes, files, id, 13, 14);
        render::flow::follow(p, fs, bytes, files, id, 14, 15);
        render::flow::follow(p, fs, bytes, files, id, 15, 16);
        render::flow::follow(p, fs, bytes, files, id, 16, 17);
        render::flow::follow(p, fs, bytes, files, id, 17, 18);
        render::flow::follow(p, fs, bytes, files, id, 18, 19);
        assert forall |pc: int| 13 <= pc <= 18 implies #[trigger] p.emit[pc] by {
            assert(p.at[pc].live);
            render::flow::emitted(p, fs, bytes, files, id, pc);
            ordinary_guard_statement(p, fs, bytes, files, id, pc);
        }
    }
    let previous = *count;
    let _ = h.p(previous);
    let ghost read = *h;
    let _ = h.p(1);
    let ghost one = *h;
    let _ = h.op(0);
    let ghost added = *h;
    proof {
        assert(one.stack@ =~= seq![previous, 1u64]);
        assert(word_result(0, previous, 1, added.stack@.last()));
        assert((previous as int + 1) % 0x10000000000000000 == previous as int + 1);
    }
    *count = h.take();
    let ghost stored = *h;
    let _ = h.p(source);
    let ghost input = *h;
    let _ = h.p(cursor);
    Ghost((read, one, added, stored, input))
}

// The original line loop tests the physical length before reading a byte.
#[verifier::spinoff_prover]
pub(super) fn ordinary_line_length_read(h: &mut H, source: u64, cursor: u64)
    -> (out: ((u64, bool), Ghost<Seq<H>>))
    requires old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).valid(source) && old(h).fuel >= 11,
    ensures ({
        let ((length, at_end), view) = out;
        let states = view@;
        let start = old(h).fuel;
        &&& length == old(h).view_cells(source).len()
        &&& at_end == (cursor == length)
        &&& states.len() == 6 && states[5] == *final(h)
        &&& states[0].stack@.len() == 0 && states[0].fuel + 1 == start
        &&& states[1].stack@ == seq![cursor] && states[1].fuel + 2 == start
        &&& states[2].stack@ == seq![cursor, source] && states[2].fuel + 3 == start
        &&& states[3].stack@ == seq![cursor, length] && states[3].fuel + 6 == start
        &&& states[4].stack@ == seq![if at_end { 1u64 } else { 0u64 }] && states[4].fuel + 10 == start
        &&& final(h).stack@.len() == 0 && final(h).fuel + 11 == start && final(h).fault == 0
        &&& old(h).env(final(h)) && old(h).heap@ == final(h).heap@
    }),
{
    let _ = h.tick();
    let ghost looped = *h;
    let _ = h.p(cursor);
    let ghost left = *h;
    let _ = h.p(source);
    let ghost len_args = *h;
    proof { assert(h.ordinary_len_input()); }
    let _ = h.op(13);
    let ghost length = *h;
    let measured_length = h.stack[1];
    let _ = h.op(10);
    let ghost end_test = *h;
    let at_end = h.take() != 0;
    let ghost states = seq![looped, left, len_args, length, end_test, *h];
    ((measured_length, at_end), Ghost(states))
}

// Read and test the byte only on the admitted non-EOF arm of line_end.
#[verifier::spinoff_prover]
pub(super) fn ordinary_line_byte_read(
    h: &mut H, source: u64, cursor: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
) -> (out: ((u64, bool), Ghost<Seq<H>>))
    requires ({
        let (fs, bytes, files, line, p) = site;
        &&& line < fs.len() && procedure::valid_function(fs, PRIMITIVES@, line as int)
        &&& 16 < fs[line as int].code@.len() && p.located(fs, bytes, line, files) && p.at[8].live
        &&& ({
            let c = fs[line as int].code@;
            &&& c[8].kind == Kind::Local(crate::control::Local::Get(0))
            &&& c[9].kind == Kind::Local(crate::control::Local::Get(1))
            &&& c[10].kind == Kind::Op(14)
            &&& c[11].kind == Kind::Local(crate::control::Local::Push(10))
            &&& c[12].kind == Kind::Op(10) && c[13].kind == Kind::If(16)
        })
    }),
    old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
    old(h).stack@.len() == 0 && old(h).valid(source),
    !crate::buffer_rules::is_stream_spec(0, source),
    cursor < old(h).view_cells(source).len() && old(h).fuel >= 12,
    ensures ({
        let ((byte, is_lf), view) = out;
        let states = view@;
        let start = old(h).fuel;
        &&& byte == old(h).view_cells(source)[cursor as int] && is_lf == (byte == 10)
        &&& site.4.at[14].live && site.4.at[16].live
        &&& states.len() == 6 && states[5] == *final(h)
        &&& states[0].stack@ == seq![source] && states[0].fuel + 1 == start
        &&& states[1].stack@ == seq![source, cursor] && states[1].fuel + 2 == start
        &&& states[2].stack@ == seq![byte] && states[2].fuel + 6 == start
        &&& states[3].stack@ == seq![byte, 10u64] && states[3].fuel + 7 == start
        &&& states[4].stack@ == seq![if is_lf { 1u64 } else { 0u64 }] && states[4].fuel + 11 == start
        &&& physical_binary(10, states[3].stack@, states[3].fuel,
            states[4].stack@, states[4].fuel, states[4].fault)
        &&& final(h).stack@.len() == 0 && final(h).fuel + 12 == start && final(h).fault == 0
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@
    }),
{
    proof {
        let (fs, bytes, files, line, p) = site;
        render::flow::follow(p, fs, bytes, files, line, 8, 9);
        render::flow::follow(p, fs, bytes, files, line, 9, 10);
        render::flow::follow(p, fs, bytes, files, line, 10, 11);
        render::flow::follow(p, fs, bytes, files, line, 11, 12);
        render::flow::follow(p, fs, bytes, files, line, 12, 13);
        render::flow::follow(p, fs, bytes, files, line, 13, 14);
        render::flow::follow(p, fs, bytes, files, line, 13, 16);
        assert forall |pc: int| 8 <= pc <= 13 implies #[trigger] p.emit[pc] by {
            assert(p.at[pc].live);
            render::flow::emitted(p, fs, bytes, files, line, pc);
            ordinary_guard_statement(p, fs, bytes, files, line, pc);
        }
    }
    let _ = h.p(source);
    let ghost handle = *h;
    let _ = h.p(cursor);
    let ghost at_args = *h;
    proof { assert(h.ordinary_at_input()); }
    let _ = h.op(14);
    let ghost fetched = *h;
    let byte = h.stack[0];
    let _ = h.p(10);
    let ghost lf_args = *h;
    let _ = h.op(10);
    let ghost lf_test = *h;
    let is_lf = h.take() != 0;
    let ghost states = seq![handle, at_args, fetched, lf_args, lf_test, *h];
    ((byte, is_lf), Ghost(states))
}

// The non-LF arm updates the local cursor and takes the zero-cost loop backedge.
#[verifier::spinoff_prover]
fn ordinary_cursor_increment(h: &mut H, cursor: &mut u64) -> (out: Ghost<Seq<H>>)
    requires *old(cursor) < u64::MAX,
        old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel >= 7,
    ensures ({
        let states = out@;
        let start = old(h).fuel;
        &&& states.len() == 4 && states[3] == *final(h)
        &&& states[0].stack@ == seq![*old(cursor)] && states[0].fuel + 1 == start
        &&& states[1].stack@ == seq![*old(cursor), 1u64] && states[1].fuel + 2 == start
        &&& states[2].stack@ == seq![*final(cursor)] && states[2].fuel + 6 == start
        &&& physical_binary(0, states[1].stack@, states[1].fuel, states[2].stack@, states[2].fuel, states[2].fault)
        &&& *final(cursor) as int == *old(cursor) as int + 1
        &&& final(h).stack@.len() == 0 && final(h).fuel + 7 == start && final(h).fault == 0
        &&& old(h).env(final(h)) && old(h).heap@ == final(h).heap@
    }),
{
    let previous = *cursor;
    let _ = h.p(previous);
    let ghost read = *h;
    let _ = h.p(1);
    let ghost one = *h;
    let _ = h.op(0);
    let ghost added = *h;
    proof {
        assert(one.stack@ =~= seq![previous, 1u64]);
        assert(word_result(0, previous, 1, added.stack@.last()));
        assert((previous as int + 1) % 0x10000000000000000 == previous as int + 1);
    }
    *cursor = h.take();
    let ghost states = seq![read, one, added, *h];
    Ghost(states)
}

#[verifier::spinoff_prover]
pub(super) fn ordinary_line_cursor_advance(
    h: &mut H, cursor: &mut u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
) -> (out: Ghost<Seq<H>>)
    requires ({
        let (fs, bytes, files, line, p) = site;
        &&& line < fs.len() && procedure::valid_function(fs, PRIMITIVES@, line as int)
        &&& 20 < fs[line as int].code@.len() && p.located(fs, bytes, line, files) && p.at[16].live
        &&& ({
            let c = fs[line as int].code@;
            &&& c[16].kind == Kind::Local(crate::control::Local::Get(1))
            &&& c[17].kind == Kind::Local(crate::control::Local::Push(1))
            &&& c[18].kind == Kind::Op(0)
            &&& c[19].kind == Kind::Local(crate::control::Local::Set(1))
            &&& c[20].kind == Kind::End(Some(0))
        })
    }),
    *old(cursor) < u64::MAX,
    old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel >= 7,
    ensures ({
        let states = out@;
        let start = old(h).fuel;
        &&& site.4.at[0].live && states.len() == 4 && states[3] == *final(h)
        &&& states[0].stack@ == seq![*old(cursor)] && states[0].fuel + 1 == start
        &&& states[1].stack@ == seq![*old(cursor), 1u64] && states[1].fuel + 2 == start
        &&& states[2].stack@ == seq![*final(cursor)] && states[2].fuel + 6 == start
        &&& physical_binary(0, states[1].stack@, states[1].fuel,
            states[2].stack@, states[2].fuel, states[2].fault)
        &&& *final(cursor) as int == *old(cursor) as int + 1
        &&& final(h).stack@.len() == 0 && final(h).fuel + 7 == start && final(h).fault == 0
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@
    }),
{
    proof {
        let (fs, bytes, files, line, p) = site;
        render::flow::follow(p, fs, bytes, files, line, 16, 17);
        render::flow::follow(p, fs, bytes, files, line, 17, 18);
        render::flow::follow(p, fs, bytes, files, line, 18, 19);
        render::flow::follow(p, fs, bytes, files, line, 19, 20);
        render::flow::follow(p, fs, bytes, files, line, 20, 0);
        assert forall |pc: int| 16 <= pc <= 20 implies #[trigger] p.emit[pc] by {
            assert(p.at[pc].live);
            render::flow::emitted(p, fs, bytes, files, line, pc);
            ordinary_guard_statement(p, fs, bytes, files, line, pc);
        }
    }
    ordinary_cursor_increment(h, cursor)
}

// Bind the two original argument locals of line_end on the caller's H.
#[verifier::spinoff_prover]
pub(super) fn ordinary_line_enter_read(
    h: &mut H,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions, Positions)>,
) -> (out: ((u64, u64), Ghost<H>))
    requires ({
        let (fs, bytes, files, parse, line, caller, child) = site;
        &&& parse < fs.len() && line < parse && procedure::valid_program(fs, PRIMITIVES@)
        &&& 19 < fs[parse as int].code@.len()
        &&& fs[parse as int].code@[19].kind == Kind::Call(line)
        &&& caller.located(fs, bytes, parse, files) && caller.at[19].live
        &&& child.located(fs, bytes, line, files)
        &&& fs[line as int].args == 2 && fs[line as int].slots == 2
    }),
    old(h).fault == 0 && old(h).stack@.len() == 2 && old(h).fuel >= 2,
    ensures ({
        let (fs, bytes, files, parse, line, caller, child) = site;
        let callee = fs[line as int];
        let start = child.before.rust.len() + render::header(line, callee).len() as int;
        let stack = old(h).stack@;
        &&& caller.emit[19] && child.at[0].live
        &&& files.rust.subrange(caller.at[19].out.rust.len() as int,
            caller.at[20].out.rust.len() as int)
            == statement::rust_line(fs[parse as int].code@[19], bytes, true)
        &&& render::entry_take(callee, stack, 2, 0, files.rust, start)
        &&& render::entry_take(callee, stack, 2, 1, files.rust, start)
        &&& out.0 == (stack[0], stack[1]) && out.1@ == *final(h)
        &&& final(h).stack@.len() == 0 && final(h).fault == 0
        &&& final(h).fuel + 2 == old(h).fuel
        &&& old(h).env(final(h)) && final(h).heap == old(h).heap
        &&& final(h).heap@ == old(h).heap@
    }),
{
    proof {
        let (fs, bytes, files, parse, line, caller, child) = site;
        render::flow::emitted(caller, fs, bytes, files, parse, 19);
        ordinary_guard_statement(caller, fs, bytes, files, parse, 19);
        // The two byte spans depend on the successful pops at the minimum fuel.
        render::entry_step(child, fs, bytes, files, line, h.stack@, 2, 0);
        render::entry_step(child, fs, bytes, files, line, h.stack@, 2, 1);
        assert(child.at[0].live);
    }
    let cursor = h.take();
    let source = h.take();
    ((source, cursor), Ghost(*h))
}

// Push the final cursor word. Finish belongs to the first-return consumer.
#[verifier::spinoff_prover]
pub(super) fn ordinary_line_final_get(
    h: &mut H, cursor: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
)
    requires ({
        let (fs, bytes, files, line, p) = site;
        &&& line < fs.len() && procedure::valid_function(fs, PRIMITIVES@, line as int)
        &&& 22 < fs[line as int].code@.len() && p.located(fs, bytes, line, files) && p.at[21].live
        &&& fs[line as int].code@[21].kind == Kind::Local(crate::control::Local::Get(1))
        &&& fs[line as int].code@[22].kind == Kind::Finish
    }),
    old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel > 0,
    ensures ({
        let (fs, bytes, files, line, p) = site;
        &&& p.at[22].live && p.emit[21] && p.emit[22]
        &&& files.rust.subrange(p.at[21].out.rust.len() as int, p.at[22].out.rust.len() as int)
            == statement::rust_line(fs[line as int].code@[21], bytes, true)
        &&& files.rust.subrange(p.at[22].out.rust.len() as int, p.at[23].out.rust.len() as int)
            == statement::rust_line(fs[line as int].code@[22], bytes, true)
        &&& final(h).stack@ == seq![cursor] && final(h).fault == 0
        &&& final(h).fuel + 1 == old(h).fuel
        &&& old(h).env(final(h)) && final(h).heap == old(h).heap
        &&& final(h).heap@ == old(h).heap@
    }),
{
    proof {
        let (fs, bytes, files, line, p) = site;
        render::flow::follow(p, fs, bytes, files, line, 21, 22);
        render::flow::emitted(p, fs, bytes, files, line, 21);
        render::flow::emitted(p, fs, bytes, files, line, 22);
        ordinary_guard_statement(p, fs, bytes, files, line, 21);
        ordinary_guard_statement(p, fs, bytes, files, line, 22);
    }
    let _ = h.p(cursor);
}

// The first line scan on input beginning with LF.
#[verifier::spinoff_prover]
pub(super) fn ordinary_first_lf_read(
    h: &mut H,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions, Positions)>,
) -> (out: ((u64, u64), Ghost<Seq<H>>))
    requires ({
        let (fs, bytes, files, parse, line, caller, child) = site;
        &&& parse < fs.len() && line < parse && procedure::valid_program(fs, PRIMITIVES@)
        &&& 19 < fs[parse as int].code@.len()
        &&& fs[parse as int].code@[19].kind == Kind::Call(line)
        &&& caller.located(fs, bytes, parse, files) && caller.at[19].live
        &&& child.located(fs, bytes, line, files)
        &&& fs[line as int].args == 2 && fs[line as int].slots == 2
        &&& ({
            let c = fs[line as int].code@;
            &&& c.len() == 23 && c[0].kind == Kind::Loop
            &&& c[1].kind == Kind::Local(crate::control::Local::Get(1))
            &&& c[2].kind == Kind::Local(crate::control::Local::Get(0))
            &&& c[3].kind == Kind::Op(13) && c[4].kind == Kind::Op(10) && c[5].kind == Kind::If(8)
            &&& c[8].kind == Kind::Local(crate::control::Local::Get(0))
            &&& c[9].kind == Kind::Local(crate::control::Local::Get(1))
            &&& c[10].kind == Kind::Op(14)
            &&& c[11].kind == Kind::Local(crate::control::Local::Push(10))
            &&& c[12].kind == Kind::Op(10) && c[13].kind == Kind::If(16) && c[14].kind == Kind::Break(21)
            &&& c[21].kind == Kind::Local(crate::control::Local::Get(1)) && c[22].kind == Kind::Finish
        })
    }),
    old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
    old(h).stack@ == seq![1u64, 0] && old(h).fuel == 499999768 && old(h).heap@.len() == 44,
    0 < old(h).heap@[1]@.len() <= 524288 && old(h).heap@[1]@[0] == 10,
    ensures ({
        let (measured, view) = out;
        let states = view@;
        let length = old(h).heap@[1]@.len() as u64;
        &&& measured == (length, 10)
        &&& states.len() == 14
        &&& states[0].stack@.len() == 0 && states[0].fuel == 499999766
        &&& states[1].stack@.len() == 0 && states[1].fuel == 499999765
        &&& states[2].stack@ == seq![0u64] && states[2].fuel == 499999764
        &&& states[3].stack@ == seq![0u64, 1] && states[3].fuel == 499999763
        &&& states[4].stack@ == seq![0u64, length] && states[4].fuel == 499999760
        &&& states[5].stack@ == seq![0u64] && states[5].fuel == 499999756
        &&& states[6].stack@.len() == 0 && states[6].fuel == 499999755
        &&& states[7].stack@ == seq![1u64] && states[7].fuel == 499999754
        &&& states[8].stack@ == seq![1u64, 0] && states[8].fuel == 499999753
        &&& states[9].stack@ == seq![10u64] && states[9].fuel == 499999749
        &&& states[10].stack@ == seq![10u64, 10] && states[10].fuel == 499999748
        &&& states[11].stack@ == seq![1u64] && states[11].fuel == 499999744
        &&& states[12].stack@.len() == 0 && states[12].fuel == 499999743
        &&& states[13] == *final(h)
        &&& final(h).stack@ == seq![0u64] && final(h).fuel == 499999742 && final(h).fault == 0
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@
    }),
{
    let ((source, cursor), Ghost(entered)) = ordinary_line_enter_read(h, Ghost(site));
    proof {
        let (fs, bytes, files, _, line, _, child) = site;
        render::flow::follow(child, fs, bytes, files, line, 0, 1);
        render::flow::follow(child, fs, bytes, files, line, 1, 2);
        render::flow::follow(child, fs, bytes, files, line, 2, 3);
        render::flow::follow(child, fs, bytes, files, line, 3, 4);
        render::flow::follow(child, fs, bytes, files, line, 4, 5);
        render::flow::follow(child, fs, bytes, files, line, 5, 8);
        assert forall |pc: int| 0 <= pc <= 5
            implies #[trigger] child.emit[pc] by {
            assert(child.at[pc].live);
            render::flow::emitted(child, fs, bytes, files, line, pc);
            ordinary_guard_statement(child, fs, bytes, files, line, pc);
        }
    }
    let ((measured_length, at_end), Ghost(head)) = ordinary_line_length_read(h, source, cursor);
    proof { assert(!at_end); }
    let ((measured_byte, is_lf), Ghost(tail)) = ordinary_line_byte_read(h, source, cursor,
        Ghost((site.0, site.1, site.2, site.4, site.6)));
    proof {
        assert(is_lf);
        let (fs, bytes, files, _, line, _, child) = site;
        render::flow::follow(child, fs, bytes, files, line, 14, 21);
        render::flow::emitted(child, fs, bytes, files, line, 14);
        ordinary_guard_statement(child, fs, bytes, files, line, 14);
    }
    ordinary_line_final_get(h, cursor, Ghost((site.0, site.1, site.2, site.4, site.6)));
    let ghost states = seq![entered] + head + tail + seq![*h];
    ((measured_length, measured_byte), Ghost(states))
}

// The five original caller operations after the first return from line_end.
#[verifier::spinoff_prover]
pub(super) fn ordinary_fields_arguments(
    h: &mut H, source: u64, cursor: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions)>,
) -> (out: (u64, Ghost<Seq<H>>))
    requires ({
        let (fs, bytes, files, parse, fields, p) = site;
        &&& parse < fs.len() && procedure::valid_function(fs, PRIMITIVES@, parse as int)
        &&& 25 < fs[parse as int].code@.len() && p.located(fs, bytes, parse, files) && p.at[20].live
        &&& ({
            let c = fs[parse as int].code@;
            &&& c[20].kind == Kind::Local(crate::control::Local::Set(5))
            &&& c[21].kind == Kind::Local(crate::control::Local::Get(0))
            &&& c[22].kind == Kind::Local(crate::control::Local::Get(3))
            &&& c[23].kind == Kind::Local(crate::control::Local::Get(5))
            &&& c[24].kind == Kind::Local(crate::control::Local::Push(1))
            &&& c[25].kind == Kind::Call(fields)
        })
    }),
    old(h).fault == 0 && old(h).stack@.len() == 1 && old(h).fuel >= 5,
    ensures ({
        let (end, view) = out;
        let a = view@;
        &&& site.5.at[25].live && site.5.emit[25]
        &&& end == old(h).stack@.last() && a.len() == 5 && a[4] == *final(h)
        &&& a[0].stack@.len() == 0 && a[0].fuel + 1 == old(h).fuel
        &&& a[1].stack@ == seq![source] && a[1].fuel + 2 == old(h).fuel
        &&& a[2].stack@ == seq![source, cursor] && a[2].fuel + 3 == old(h).fuel
        &&& a[3].stack@ == seq![source, cursor, end] && a[3].fuel + 4 == old(h).fuel
        &&& final(h).stack@ == seq![source, cursor, end, 1u64] && final(h).fuel + 5 == old(h).fuel
        &&& final(h).fault == 0 && old(h).env(final(h)) && old(h).heap@ == final(h).heap@
    }),
{
    proof {
        let (fs, bytes, files, parse, fields, p) = site;
        render::flow::follow(p, fs, bytes, files, parse, 20, 21);
        render::flow::follow(p, fs, bytes, files, parse, 21, 22);
        render::flow::follow(p, fs, bytes, files, parse, 22, 23);
        render::flow::follow(p, fs, bytes, files, parse, 23, 24);
        render::flow::follow(p, fs, bytes, files, parse, 24, 25);
        assert forall |pc: int| 20 <= pc <= 25 implies #[trigger] p.emit[pc] by {
            assert(p.at[pc].live);
            render::flow::emitted(p, fs, bytes, files, parse, pc);
            ordinary_guard_statement(p, fs, bytes, files, parse, pc);
        }
    }
    let end = h.take();
    let ghost stored = *h;
    let _ = h.p(source);
    let ghost loaded_source = *h;
    let _ = h.p(cursor);
    let ghost loaded_cursor = *h;
    let _ = h.p(end);
    let ghost loaded_end = *h;
    let _ = h.p(1);
    let ghost states = seq![stored, loaded_source, loaded_cursor, loaded_end, *h];
    (end, Ghost(states))
}

// Both fields visits read and save the current byte on the active H.
#[verifier::spinoff_prover]
pub(super) fn ordinary_field_byte_read(
    h: &mut H, source: u64, cursor: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions, int)>,
) -> (out: (u64, Ghost<Seq<H>>))
    requires ({
        let (fs, bytes, files, id, p, pc) = site;
        &&& id < fs.len() && procedure::valid_function(fs, PRIMITIVES@, id as int)
        &&& crate::front_guard::ordinary_field_byte_code_at(fs[id as int].code@, pc)
        &&& p.located(fs, bytes, id, files) && p.at[pc].live
    }),
    old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
    old(h).stack@.len() == 0 && old(h).valid(source),
    !crate::buffer_rules::is_stream_spec(0, source),
    cursor < old(h).view_cells(source).len() && old(h).fuel >= 7,
    ensures ({
        let (byte, view) = out;
        let s = view@;
        let fuel = old(h).fuel;
        &&& s.len() == 4 && s[3] == *final(h) && site.4.at[site.5+4].live
        &&& byte == old(h).view_cells(source)[cursor as int]
        &&& s[0].stack@ == seq![source] && s[0].fuel + 1 == fuel
        &&& s[1].stack@ == seq![source, cursor] && s[1].fuel + 2 == fuel
        &&& s[2].stack@ == seq![byte] && s[2].fuel + 6 == fuel
        &&& final(h).stack@.len() == 0 && final(h).fuel + 7 == fuel
        &&& final(h).fault == 0 && old(h).env(final(h)) && final(h).heap@ == old(h).heap@
    }),
{
    proof {
        let (fs, bytes, files, id, p, pc) = site;
        render::flow::follow(p, fs, bytes, files, id, pc, pc+1);
        render::flow::follow(p, fs, bytes, files, id, pc+1, pc+2);
        render::flow::follow(p, fs, bytes, files, id, pc+2, pc+3);
        render::flow::follow(p, fs, bytes, files, id, pc+3, pc+4);
        assert forall |i: int| pc <= i < pc+4 implies #[trigger] p.emit[i] by {
            assert(i == pc || i == pc+1 || i == pc+2 || i == pc+3);
            render::flow::emitted(p, fs, bytes, files, id, i);
            ordinary_guard_statement(p, fs, bytes, files, id, i);
        }
    }
    let _ = h.p(source);
    let ghost handle = *h;
    let _ = h.p(cursor);
    let ghost at = *h;
    proof { assert(h.ordinary_at_input()); }
    let _ = h.op(14);
    let ghost fetched = *h;
    let byte = h.take();
    let ghost states = seq![handle, at, fetched, *h];
    (byte, Ghost(states))
}

// Fields read their current byte once, save it, then load the comment test operands.
#[verifier::spinoff_prover]
pub(super) fn ordinary_field_read_hash(
    h: &mut H, source: u64, cursor: u64, comments: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
) -> (out: (u64, Ghost<Seq<H>>))
    requires ({
        let (fs, bytes, files, id, p) = site;
        &&& id < fs.len() && procedure::valid_function(fs, PRIMITIVES@, id as int)
        &&& 17 < fs[id as int].code@.len() && p.located(fs, bytes, id, files) && p.at[9].live
        &&& ({
            let c = fs[id as int].code@;
            use crate::control::Local::{Get, Push, Set};
            &&& c[9].kind == Kind::Local(Get(0)) && c[10].kind == Kind::Local(Get(1))
            &&& c[11].kind == Kind::Op(14) && c[12].kind == Kind::Local(Set(5))
            &&& c[13].kind == Kind::Local(Get(5)) && c[14].kind == Kind::Local(Push(35))
            &&& c[15].kind == Kind::Op(10) && c[16].kind == Kind::Local(Get(3))
        })
    }),
    old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
    old(h).stack@.len() == 0 && old(h).valid(source),
    !crate::buffer_rules::is_stream_spec(0, source),
    cursor < old(h).view_cells(source).len() && old(h).fuel >= 14,
    ensures ({
        let (byte, view) = out;
        let s = view@;
        let fuel = old(h).fuel;
        let equal = if byte == 35 { 1u64 } else { 0u64 };
        &&& s.len() == 8 && s[7] == *final(h) && site.4.at[17].live
        &&& byte == old(h).view_cells(source)[cursor as int]
        &&& s[0].stack@ == seq![source] && s[0].fuel + 1 == fuel
        &&& s[1].stack@ == seq![source, cursor] && s[1].fuel + 2 == fuel
        &&& s[2].stack@ == seq![byte] && s[2].fuel + 6 == fuel
        &&& s[3].stack@.len() == 0 && s[3].fuel + 7 == fuel
        &&& s[4].stack@ == seq![byte] && s[4].fuel + 8 == fuel
        &&& s[5].stack@ == seq![byte, 35u64] && s[5].fuel + 9 == fuel
        &&& s[6].stack@ == seq![equal] && s[6].fuel + 13 == fuel
        &&& physical_binary(10, s[5].stack@, s[5].fuel, s[6].stack@, s[6].fuel, s[6].fault)
        &&& final(h).stack@ == seq![equal, comments] && final(h).fuel + 14 == fuel
        &&& final(h).fault == 0 && old(h).env(final(h)) && final(h).heap@ == old(h).heap@
    }),
{
    let ghost (fs, bytes, files, id, p) = site;
    let (byte, Ghost(prefix)) = ordinary_field_byte_read(h, source, cursor,
        Ghost((fs, bytes, files, id, p, 9int)));
    proof {
        render::flow::follow(p, fs, bytes, files, id, 13, 14);
        render::flow::follow(p, fs, bytes, files, id, 14, 15);
        render::flow::follow(p, fs, bytes, files, id, 15, 16);
        render::flow::follow(p, fs, bytes, files, id, 16, 17);
        assert forall |pc: int| 13 <= pc <= 16 implies #[trigger] p.emit[pc] by {
            assert(p.at[pc].live);
            render::flow::emitted(p, fs, bytes, files, id, pc);
            ordinary_guard_statement(p, fs, bytes, files, id, pc);
        }
    }
    let _ = h.p(byte);
    let ghost reloaded = *h;
    let _ = h.p(35);
    let ghost args = *h;
    let _ = h.op(10);
    let ghost equal = *h;
    let _ = h.p(comments);
    let ghost states = prefix + seq![reloaded, args, equal, *h];
    (byte, Ghost(states))
}

// The nonempty field visit tests the saved hash equality and comment flag.
#[verifier::spinoff_prover]
pub(super) fn ordinary_field_comment_read(
    h: &mut H, Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
) -> (out: (bool, Ghost<H>))
    requires ({
        let (fs, bytes, files, id, p) = site;
        &&& id < fs.len() && procedure::valid_function(fs, PRIMITIVES@, id as int)
        &&& 83 < fs[id as int].code@.len() && p.located(fs, bytes, id, files) && p.at[17].live
        &&& fs[id as int].code@[17].kind == Kind::Op(7)
        &&& fs[id as int].code@[18].kind == Kind::If(21)
        &&& fs[id as int].code@[19].kind == Kind::Break(83)
    }),
    old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
    old(h).stack@.len() == 2 && old(h).fuel >= 5,
    ensures ({
        let (taken, test) = out;
        let (fs, bytes, files, id, p) = site;
        let s = old(h).stack@;
        &&& test@.stack@ == seq![s[0] & s[1]] && test@.fuel + 4 == old(h).fuel && test@.fault == 0
        &&& physical_binary(7, s, old(h).fuel, test@.stack@, test@.fuel, test@.fault)
        &&& taken == (test@.stack@.last() != 0)
        &&& final(h).stack@.len() == 0 && final(h).fuel + 5 == old(h).fuel && final(h).fault == 0
        &&& old(h).env(&test@) && old(h).env(final(h))
        &&& test@.heap@ == old(h).heap@ && final(h).heap@ == old(h).heap@
        &&& p.at[21].live && p.at[83].live && p.emit[17] && p.emit[18] && p.emit[19]
    }),
{
    proof {
        let (fs, bytes, files, id, p) = site;
        render::flow::follow(p, fs, bytes, files, id, 17, 18);
        render::flow::follow(p, fs, bytes, files, id, 18, 19);
        render::flow::follow(p, fs, bytes, files, id, 18, 21);
        render::flow::follow(p, fs, bytes, files, id, 19, 83);
        assert forall |pc: int| 17 <= pc <= 19 implies #[trigger] p.emit[pc] by {
            assert(p.at[pc].live);
            render::flow::emitted(p, fs, bytes, files, id, pc);
            ordinary_guard_statement(p, fs, bytes, files, id, pc);
        }
    }
    let _ = h.op(7);
    let ghost test = *h;
    let taken = h.take() != 0;
    (taken, Ghost(test))
}

// The generated Get(5) and f4 entry each spend one tick.
#[verifier::spinoff_prover]
pub(super) fn ordinary_field_space_enter(
    h: &mut H, byte: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions, Positions, int)>,
) -> (out: (u64, Ghost<u64>))
    requires ({
        let (fs, bytes, files, fields, space, p, q, pc) = site;
        &&& space < fields < fs.len() && procedure::valid_program(fs, PRIMITIVES@)
        &&& crate::front_guard::space_code(fs, space)
        &&& 0 <= pc && pc+2 < fs[fields as int].code@.len()
        &&& fs[fields as int].code@[pc].kind == Kind::Local(crate::control::Local::Get(5))
        &&& fs[fields as int].code@[pc+1].kind == Kind::Call(space)
        &&& p.located(fs, bytes, fields, files) && p.at[pc].live
        &&& q.located(fs, bytes, space, files)
    }),
    old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel >= 2,
    ensures ({
        let (fs, bytes, files, fields, space, p, q, pc) = site;
        &&& out.0 == byte && out.1@ + 1 == old(h).fuel && final(h).fuel + 2 == old(h).fuel
        &&& final(h).fault == 0 && final(h).stack@.len() == 0
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@
        &&& p.at[pc+2].live && q.at[0].live
    }),
{
    proof {
        let (fs, bytes, files, fields, space, p, q, pc) = site;
        render::flow::follow(p, fs, bytes, files, fields, pc, pc+1);
        render::flow::follow(p, fs, bytes, files, fields, pc+1, pc+2);
        render::flow::emitted(p, fs, bytes, files, fields, pc);
        render::flow::emitted(p, fs, bytes, files, fields, pc+1);
        ordinary_guard_statement(p, fs, bytes, files, fields, pc);
        ordinary_guard_statement(p, fs, bytes, files, fields, pc+1);
    }
    let _ = h.p(byte);
    let ghost fuel = h.fuel;
    proof {
        let (fs, bytes, files, fields, space, p, q, _) = site;
        render::entry_step(q, fs, bytes, files, space, h.stack@, 1, 0);
    }
    let entered = h.take();
    (entered, Ghost(fuel))
}

// Match the emitted f4 body, including its final zero-tick Finish.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_field_space_body(
    fs: Seq<Function>, bytes: Seq<u8>, files: Output, id: usize, p: Positions,
)
    requires crate::front_guard::space_code(fs, id),
        procedure::valid_function(fs, PRIMITIVES@, id as int),
        p.located(fs, bytes, id, files), p.at[0].live,
    ensures p.at[15].live && forall |i: int| 0 <= i < 16 ==> #[trigger] p.emit[i],
{
    ordinary_field_space_emissions(fs, bytes, files, id, p, 15);
}

proof fn ordinary_field_space_emissions(
    fs: Seq<Function>, bytes: Seq<u8>, files: Output, id: usize, p: Positions, pc: int,
)
    requires crate::front_guard::space_code(fs, id),
        procedure::valid_function(fs, PRIMITIVES@, id as int),
        p.located(fs, bytes, id, files), p.at[0].live, 0 <= pc <= 15,
    ensures p.at[pc].live && forall |i: int| 0 <= i <= pc ==> #[trigger] p.emit[i],
    decreases pc,
{
    if pc > 0 {
        ordinary_field_space_emissions(fs, bytes, files, id, p, pc-1);
        render::flow::follow(p, fs, bytes, files, id, pc-1, pc);
    }
    render::flow::emitted(p, fs, bytes, files, id, pc);
    ordinary_guard_statement(p, fs, bytes, files, id, pc);
    assert forall |i: int| 0 <= i <= pc implies #[trigger] p.emit[i] by {
        if i < pc { assert(i <= pc-1); }
    }
}

// A group of the generated whitespace function consumes two loads and Eq.
// The three groups after the first also consume the preceding result with Or.
#[verifier::spinoff_prover]
pub(super) fn ordinary_field_space_digit(
    h: &mut H, byte: u64, literal: u64, fold: bool,
) -> (out: Ghost<Seq<(Seq<u64>, u64)>>)
    requires old(h).fault == 0 && old(h).stack@.len() == if fold { 1int } else { 0int },
        old(h).fuel >= if fold { 10int } else { 6int },
    ensures ({
        let s = out@;
        let before = old(h).stack@;
        let fuel = old(h).fuel;
        let eq = (byte == literal) as u64;
        &&& s.len() == if fold { 4int } else { 3int }
        &&& s[0].0 == before.push(byte) && s[0].1 + 1 == fuel
        &&& s[1].0 == s[0].0.push(literal) && s[1].1 + 2 == fuel
        &&& s[2].0 == before.push(eq) && s[2].1 + 6 == fuel
        &&& fold ==> s[3].0 == seq![before.last() | eq] && s[3].1 + 10 == fuel
        &&& s.last() == (final(h).stack@, final(h).fuel)
        &&& final(h).fault == 0 && old(h).env(final(h)) && final(h).heap@ == old(h).heap@
    }),
{
    let _ = h.p(byte);
    let ghost loaded = (h.stack@, h.fuel);
    let _ = h.p(literal);
    let ghost ready = (h.stack@, h.fuel);
    let _ = h.op(10);
    let ghost equal = (h.stack@, h.fuel);
    proof {
        assert(ready.0[ready.0.len()-2] == byte && ready.0.last() == literal);
        assert(ready.0.take(ready.0.len()-2) =~= old(h).stack@);
    }
    let ghost prefix = seq![loaded, ready, equal];
    if fold {
        let _ = h.op(8);
        proof { assert(equal.0.take(0) =~= Seq::<u64>::empty()); }
        Ghost(prefix.push((h.stack@, h.fuel)))
    } else {
        Ghost(prefix)
    }
}

// The two fields sites do the same four operations on the f4 result.
#[verifier::spinoff_prover]
pub(super) fn ordinary_field_blank_prefix_read(
    h: &mut H, byte: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions, int)>,
) -> (out: Ghost<Seq<(Seq<u64>, u64)>>)
    requires ({
        let (fs, bytes, files, id, p, pc) = site;
        &&& id < fs.len() && procedure::valid_function(fs, PRIMITIVES@, id as int)
        &&& crate::front_guard::ordinary_field_blank_prefix_at(fs[id as int].code@, pc)
        &&& p.located(fs, bytes, id, files) && p.at[pc].live
    }),
    old(h).fault == 0 && old(h).stack@.len() == 1 && old(h).fuel >= 10,
    ensures ({
        let s = out@;
        &&& crate::front_guard::ordinary_space_measured(old(h).stack@, old(h).fuel as int, byte, 12, true, s)
        &&& final(h).stack@ == seq![old(h).stack@.last() | (byte == 12) as u64]
        &&& final(h).fuel + 10 == old(h).fuel && final(h).fault == 0
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@
        &&& site.4.at[site.5+4].live
    }),
{
    proof {
        let (fs, bytes, files, id, p, pc) = site;
        render::flow::follow(p, fs, bytes, files, id, pc, pc+1);
        render::flow::follow(p, fs, bytes, files, id, pc+1, pc+2);
        render::flow::follow(p, fs, bytes, files, id, pc+2, pc+3);
        render::flow::follow(p, fs, bytes, files, id, pc+3, pc+4);
        assert forall |i: int| pc <= i < pc+4 implies #[trigger] p.emit[i] by {
            assert(i == pc || i == pc+1 || i == pc+2 || i == pc+3);
            render::flow::emitted(p, fs, bytes, files, id, i);
            ordinary_guard_statement(p, fs, bytes, files, id, i);
        }
    }
    let Ghost(measured) = ordinary_field_space_digit(h, byte, 12, true);
    proof { assert(measured.last() == measured[3]); }
    Ghost(measured)
}

// At the outer site the generated If also takes the result.
#[verifier::spinoff_prover]
pub(super) fn ordinary_field_blank_read(
    h: &mut H, byte: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
) -> (out: (bool, Ghost<Seq<(Seq<u64>, u64)>>))
    requires ({
        let (fs, bytes, files, id, p) = site;
        &&& id < fs.len() && procedure::valid_function(fs, PRIMITIVES@, id as int)
        &&& 33 < fs[id as int].code@.len() && p.located(fs, bytes, id, files) && p.at[23].live
        &&& fs[id as int].code@[23].kind == Kind::Local(crate::control::Local::Get(5))
        &&& fs[id as int].code@[24].kind == Kind::Local(crate::control::Local::Push(12))
        &&& fs[id as int].code@[25].kind == Kind::Op(10) && fs[id as int].code@[26].kind == Kind::Op(8)
        &&& fs[id as int].code@[27].kind == Kind::If(33)
    }),
    old(h).fault == 0 && old(h).stack@.len() == 1 && old(h).fuel >= 11,
    ensures ({
        let (taken, measured) = out;
        let s = measured@;
        let p = site.4;
        &&& crate::front_guard::ordinary_space_measured(old(h).stack@, old(h).fuel as int, byte, 12, true, s)
        &&& taken == ((old(h).stack@.last() | (byte == 12) as u64) != 0)
        &&& final(h).stack@.len() == 0 && final(h).fuel + 11 == old(h).fuel && final(h).fault == 0
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@
        &&& p.at[28].live && p.at[33].live
    }),
{
    let ghost (fs, bytes, files, id, p) = site;
    let Ghost(measured) = ordinary_field_blank_prefix_read(h, byte, Ghost((fs, bytes, files, id, p, 23int)));
    proof {
        render::flow::follow(p, fs, bytes, files, id, 27, 28);
        render::flow::follow(p, fs, bytes, files, id, 27, 33);
        render::flow::emitted(p, fs, bytes, files, id, 27);
        ordinary_guard_statement(p, fs, bytes, files, id, 27);
    }
    let taken = h.take() != 0;
    (taken, Ghost(measured))
}

// Execute the original inner comment test on the result of the preceding Or.
#[verifier::spinoff_prover]
pub(super) fn ordinary_field_inner_comment_read(
    h: &mut H, byte: u64, comments: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
) -> (out: (bool, Ghost<Seq<(Seq<u64>, u64)>>))
    requires ({
        let (fs, bytes, files, id, p) = site;
        &&& id < fs.len() && procedure::valid_function(fs, PRIMITIVES@, id as int)
        &&& crate::front_guard::ordinary_field_inner_comment_code_at(fs[id as int].code@)
        &&& p.located(fs, bytes, id, files) && p.at[52].live
    }),
    old(h).fault == 0 && old(h).stack@.len() == 1 && old(h).fuel >= 16,
    ensures ({
        let (taken, view) = out;
        let steps = view@;
        let mask = old(h).stack@.last();
        &&& crate::front_guard::ordinary_field_inner_comment_measured(mask, byte, comments, old(h).fuel, steps)
        &&& taken == ((mask | ((byte == 35) as u64 & comments)) != 0)
        &&& final(h).stack@.len() == 0 && final(h).fuel + 16 == old(h).fuel && final(h).fault == 0
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@
        &&& site.4.at[61].live && site.4.at[66].live
    }),
{
    proof {
        let (fs, bytes, files, id, p) = site;
        render::flow::follow(p, fs, bytes, files, id, 52, 53);
        render::flow::follow(p, fs, bytes, files, id, 53, 54);
        render::flow::follow(p, fs, bytes, files, id, 54, 55);
        render::flow::follow(p, fs, bytes, files, id, 55, 56);
        render::flow::follow(p, fs, bytes, files, id, 56, 57);
        render::flow::follow(p, fs, bytes, files, id, 57, 58);
        render::flow::follow(p, fs, bytes, files, id, 58, 59);
        render::flow::follow(p, fs, bytes, files, id, 58, 61);
        render::flow::follow(p, fs, bytes, files, id, 59, 66);
        assert forall |i: int| 52 <= i <= 59 implies #[trigger] p.emit[i] by {
            assert(p.at[i].live);
            render::flow::emitted(p, fs, bytes, files, id, i);
            ordinary_guard_statement(p, fs, bytes, files, id, i);
        }
    }
    let _ = h.p(byte);
    let ghost loaded = (h.stack@, h.fuel);
    let _ = h.p(35);
    let ghost args = (h.stack@, h.fuel);
    let ghost mask = old(h).stack@.last();
    proof {
        assert(loaded.0 =~= seq![mask, byte]);
        assert(loaded.1 + 1 == old(h).fuel && args.1 + 1 == loaded.1);
        assert(args.0 == seq![mask, byte, 35u64]);
        assert(args.0.take(1) =~= seq![mask]);
    }
    let _ = h.op(10);
    let ghost equal = (h.stack@, h.fuel);
    proof {
        assert(equal.0 == seq![mask, (byte == 35) as u64]);
        assert(equal.1 + 4 == args.1);
    }
    let _ = h.p(comments);
    let ghost flags = (h.stack@, h.fuel);
    proof {
        assert(flags.0 =~= seq![mask, (byte == 35) as u64, comments]);
        assert(flags.0.take(1) =~= seq![mask] && flags.1 + 1 == equal.1);
    }
    let _ = h.op(7);
    let ghost meet = (h.stack@, h.fuel);
    proof {
        assert(meet.0 == seq![mask, (byte == 35) as u64 & comments]);
        assert(meet.1 + 4 == flags.1);
        assert(meet.0.take(0) =~= Seq::<u64>::empty());
    }
    let _ = h.op(8);
    let ghost joined = (h.stack@, h.fuel);
    proof {
        assert(joined.0 == seq![mask | ((byte == 35) as u64 & comments)]);
        assert(joined.1 + 4 == meet.1);
    }
    let taken = h.take() != 0;
    let ghost measured = seq![loaded, args, equal, flags, meet, joined];
    proof {
        assert(crate::front_guard::ordinary_field_inner_comment_measured(mask, byte, comments, old(h).fuel, measured));
    }
    (taken, Ghost(measured))
}

// The inner End is free; the following Loop is the only new tick.
#[verifier::spinoff_prover]
pub(super) fn ordinary_field_inner_skip_read(
    h: &mut H, cursor: &mut u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
) -> (out: Ghost<Seq<H>>)
    requires ({
        let (fs, bytes, files, fields, p) = site;
        &&& fields < fs.len() && procedure::valid_function(fs, PRIMITIVES@, fields as int)
        &&& crate::front_guard::ordinary_field_inner_skip_code_at(fs[fields as int].code@)
        &&& p.located(fs, bytes, fields, files) && p.at[61].live
    }),
    *old(cursor) < u64::MAX,
    old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel >= 8,
    ensures ({
        let s = out@;
        let start = old(h).fuel;
        &&& s.len() == 4 && site.4.at[36].live
        &&& s[0].stack@ == seq![*old(cursor)] && s[0].fuel + 1 == start
        &&& s[1].stack@ == seq![*old(cursor), 1u64] && s[1].fuel + 2 == start
        &&& s[2].stack@ == seq![*final(cursor)] && s[2].fuel + 6 == start
        &&& s[3].stack@.len() == 0 && s[3].fuel + 7 == start
        &&& *final(cursor) as int == *old(cursor) as int + 1
        &&& final(h).fault == 0 && final(h).stack@.len() == 0 && final(h).fuel + 8 == start
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@
    }),
{
    proof {
        let (fs, bytes, files, fields, p) = site;
        render::flow::follow(p, fs, bytes, files, fields, 61, 62);
        render::flow::follow(p, fs, bytes, files, fields, 62, 63);
        render::flow::follow(p, fs, bytes, files, fields, 63, 64);
        render::flow::follow(p, fs, bytes, files, fields, 64, 65);
        render::flow::follow(p, fs, bytes, files, fields, 65, 35);
        render::flow::follow(p, fs, bytes, files, fields, 35, 36);
        assert forall |i: int| 61 <= i <= 65 || i == 35 implies #[trigger] p.emit[i] by {
            assert(p.at[i].live);
            render::flow::emitted(p, fs, bytes, files, fields, i);
            ordinary_guard_statement(p, fs, bytes, files, fields, i);
        }
    }
    let Ghost(increment) = ordinary_cursor_increment(h, cursor);
    let _ = h.tick();
    Ghost(increment)
}

// Save the cursor in the token-start slot before the first inner test.
#[verifier::spinoff_prover]
pub(super) fn ordinary_field_body_enter_read(
    h: &mut H, cursor: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
) -> (out: (u64, Ghost<(u64, u64)>))
    requires ({
        let (fs, bytes, files, fields, p) = site;
        &&& fields < fs.len() && procedure::valid_function(fs, PRIMITIVES@, fields as int)
        &&& 36 < fs[fields as int].code@.len() && p.located(fs, bytes, fields, files) && p.at[33].live
        &&& fs[fields as int].code@[33].kind == Kind::Local(crate::control::Local::Get(1))
        &&& fs[fields as int].code@[34].kind == Kind::Local(crate::control::Local::Set(6))
        &&& fs[fields as int].code@[35].kind == Kind::Loop
    }),
    old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel >= 3,
    ensures ({
        let (saved, measured) = out;
        &&& saved == cursor && measured@.0 + 1 == old(h).fuel && measured@.1 + 2 == old(h).fuel
        &&& final(h).fuel + 3 == old(h).fuel && final(h).stack@.len() == 0 && final(h).fault == 0
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && site.4.at[36].live
    }),
{
    proof {
        let (fs, bytes, files, fields, p) = site;
        render::flow::follow(p, fs, bytes, files, fields, 33, 34);
        render::flow::follow(p, fs, bytes, files, fields, 34, 35);
        render::flow::follow(p, fs, bytes, files, fields, 35, 36);
        assert forall |pc: int| 33 <= pc <= 35 implies #[trigger] p.emit[pc] by {
            assert(p.at[pc].live);
            render::flow::emitted(p, fs, bytes, files, fields, pc);
            ordinary_guard_statement(p, fs, bytes, files, fields, pc);
        }
    }
    let _ = h.p(cursor);
    let ghost loaded = h.fuel;
    let saved = h.take();
    let ghost stored = h.fuel;
    let _ = h.tick();
    (saved, Ghost((loaded, stored)))
}

// The inner guard reads the current cursor and original stop. Break has no H instruction.
#[verifier::spinoff_prover]
pub(super) fn ordinary_field_guard_read(
    h: &mut H, cursor: u64, stop: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions, int)>,
) -> (out: (bool, Ghost<Seq<(Seq<u64>, u64)>>))
    requires ({
        let (fs, bytes, files, fields, p, pc) = site;
        let next = if pc == 3 { 9usize } else { 42 };
        let exit = if pc == 3 { 83usize } else { 66 };
        let code = fs[fields as int].code@;
        &&& pc == 3 || pc == 36
        &&& fields < fs.len() && procedure::valid_function(fs, PRIMITIVES@, fields as int)
        &&& exit < code.len() && p.located(fs, bytes, fields, files) && p.at[pc].live
        &&& code[pc].kind == Kind::Local(crate::control::Local::Get(1))
        &&& code[pc+1].kind == Kind::Local(crate::control::Local::Get(2))
        &&& code[pc+2].kind == Kind::Op(10)
        &&& code[pc+3].kind == Kind::If(next)
        &&& code[pc+4].kind == Kind::Break(exit)
    }),
    old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel >= 7,
    ensures ({
        let (equal, view) = out;
        let s = view@;
        let p = site.4;
        &&& equal == (cursor == stop) && s.len() == 3
        &&& s[0].0 == seq![cursor] && s[0].1 + 1 == old(h).fuel
        &&& s[1].0 == seq![cursor, stop] && s[1].1 + 2 == old(h).fuel
        &&& s[2].0 == seq![equal as u64] && s[2].1 + 6 == old(h).fuel
        &&& final(h).stack@.len() == 0 && final(h).fuel + 7 == old(h).fuel && final(h).fault == 0
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@
        &&& p.at[if site.5 == 3 { 9int } else { 42 }].live
        &&& p.at[if site.5 == 3 { 83int } else { 66 }].live
    }),
{
    proof {
        let (fs, bytes, files, fields, p, pc) = site;
        let next = if pc == 3 { 9int } else { 42 };
        let exit = if pc == 3 { 83int } else { 66 };
        render::flow::follow(p, fs, bytes, files, fields, pc, pc+1);
        render::flow::follow(p, fs, bytes, files, fields, pc+1, pc+2);
        render::flow::follow(p, fs, bytes, files, fields, pc+2, pc+3);
        render::flow::follow(p, fs, bytes, files, fields, pc+3, pc+4);
        render::flow::follow(p, fs, bytes, files, fields, pc+3, next);
        render::flow::follow(p, fs, bytes, files, fields, pc+4, exit);
        assert forall |i: int| pc <= i <= pc+4 implies #[trigger] p.emit[i] by {
            assert(p.at[i].live);
            render::flow::emitted(p, fs, bytes, files, fields, i);
            ordinary_guard_statement(p, fs, bytes, files, fields, i);
        }
    }
    let (equal, Ghost(states)) = ordinary_fields_guard_read(h, cursor, stop);
    let ghost measured = seq![(states[0].stack@, states[0].fuel),
        (states[1].stack@, states[1].fuel), (states[2].stack@, states[2].fuel)];
    (equal, Ghost(measured))
}

pub(super) open spec fn ordinary_fields_head_site(
    site: (Seq<Function>, Seq<u8>, Output, usize, usize, Positions, Positions),
) -> bool {
    let (fs, bytes, files, parse, fields, caller, child) = site;
    &&& parse < fs.len() && fields < parse && procedure::valid_program(fs, PRIMITIVES@)
    &&& 26 < fs[parse as int].code@.len() && fs[parse as int].code@[25].kind == Kind::Call(fields)
    &&& fs[fields as int].args == 4 && fs[fields as int].slots == 7
    &&& caller.located(fs, bytes, parse, files) && caller.at[25].live
    &&& child.located(fs, bytes, fields, files)
    &&& ({
        let c = fs[fields as int].code@;
        &&& c.len() == 85 && c[0].kind == Kind::Op(12)
        &&& c[1].kind == Kind::Local(crate::control::Local::Set(4)) && c[2].kind == Kind::Loop
        &&& c[3].kind == Kind::Local(crate::control::Local::Get(1))
        &&& c[4].kind == Kind::Local(crate::control::Local::Get(2))
        &&& c[5].kind == Kind::Op(10) && c[6].kind == Kind::If(9)
    })
}

// Read the current cursor and stop on the original fields receiver.
#[verifier::spinoff_prover]
fn ordinary_fields_guard_read(h: &mut H, cursor: u64, stop: u64) -> (out: (bool, Ghost<Seq<H>>))
    requires old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel >= 7,
    ensures ({
        let (done, view) = out;
        let s = view@;
        let fuel = old(h).fuel;
        let equal = if cursor == stop { 1u64 } else { 0u64 };
        &&& done == (cursor == stop)
        &&& s.len() == 4 && s[3] == *final(h)
        &&& s[0].stack@ == seq![cursor] && s[0].fuel + 1 == fuel
        &&& s[1].stack@ == seq![cursor, stop] && s[1].fuel + 2 == fuel
        &&& s[2].stack@ == seq![equal] && s[2].fuel + 6 == fuel
        &&& physical_binary(10, s[1].stack@, s[1].fuel, s[2].stack@, s[2].fuel, s[2].fault)
        &&& final(h).stack@.len() == 0 && final(h).fuel + 7 == fuel && final(h).fault == 0
        &&& old(h).env(final(h)) && old(h).heap@ == final(h).heap@
    }),
{
    let _ = h.p(cursor);
    let ghost first = *h;
    let _ = h.p(stop);
    let ghost second = *h;
    let _ = h.op(10);
    let ghost equal = *h;
    let done = h.take() != 0;
    let ghost states = seq![first, second, equal, *h];
    (done, Ghost(states))
}

// Continue the original fields loop using its one mutable cursor.
#[verifier::spinoff_prover]
pub(super) fn ordinary_field_blank_advance_read(
    h: &mut H, cursor: &mut u64, stop: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
) -> (out: (bool, Ghost<Seq<H>>))
    requires ({
        let (fs, bytes, files, fields, p) = site;
        let c = fs[fields as int].code@;
        &&& fields < fs.len() && procedure::valid_function(fs, PRIMITIVES@, fields as int)
        &&& c.len() == 85 && p.located(fs, bytes, fields, files) && p.at[28].live
        &&& c[28].kind == Kind::Local(crate::control::Local::Get(1))
        &&& c[29].kind == Kind::Local(crate::control::Local::Push(1))
        &&& c[30].kind == Kind::Op(0)
        &&& c[31].kind == Kind::Local(crate::control::Local::Set(1))
        &&& c[32].kind == Kind::Else(82) && c[82].kind == Kind::End(Some(2))
        &&& c[2].kind == Kind::Loop
        &&& c[3].kind == Kind::Local(crate::control::Local::Get(1))
        &&& c[4].kind == Kind::Local(crate::control::Local::Get(2))
        &&& c[5].kind == Kind::Op(10) && c[6].kind == Kind::If(9) && c[7].kind == Kind::Break(83)
    }),
    *old(cursor) < stop, old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel >= 15,
    ensures ({
        let (done, view) = out;
        let s = view@;
        let fuel = old(h).fuel;
        let equal = if done { 1u64 } else { 0u64 };
        &&& *final(cursor) as int == *old(cursor) as int + 1
        &&& done == (*final(cursor) == stop)
        &&& s.len() == 9 && s[8] == *final(h)
        &&& s[0].stack@ == seq![*old(cursor)] && s[0].fuel + 1 == fuel
        &&& s[1].stack@ == seq![*old(cursor), 1u64] && s[1].fuel + 2 == fuel
        &&& s[2].stack@ == seq![*final(cursor)] && s[2].fuel + 6 == fuel
        &&& s[3].stack@.len() == 0 && s[3].fuel + 7 == fuel
        &&& s[4].stack@.len() == 0 && s[4].fuel + 8 == fuel
        &&& s[5].stack@ == seq![*final(cursor)] && s[5].fuel + 9 == fuel
        &&& s[6].stack@ == seq![*final(cursor), stop] && s[6].fuel + 10 == fuel
        &&& s[7].stack@ == seq![equal] && s[7].fuel + 14 == fuel
        &&& final(h).stack@.len() == 0 && final(h).fuel + 15 == fuel && final(h).fault == 0
        &&& old(h).env(final(h)) && old(h).heap@ == final(h).heap@
        &&& site.4.at[9].live && site.4.at[83].live
    }),
{
    proof {
        let (fs, bytes, files, fields, p) = site;
        render::flow::follow(p, fs, bytes, files, fields, 28, 29);
        render::flow::follow(p, fs, bytes, files, fields, 29, 30);
        render::flow::follow(p, fs, bytes, files, fields, 30, 31);
        render::flow::follow(p, fs, bytes, files, fields, 31, 32);
        render::flow::follow(p, fs, bytes, files, fields, 32, 82);
        render::flow::follow(p, fs, bytes, files, fields, 82, 2);
        render::flow::follow(p, fs, bytes, files, fields, 2, 3);
        render::flow::follow(p, fs, bytes, files, fields, 3, 4);
        render::flow::follow(p, fs, bytes, files, fields, 4, 5);
        render::flow::follow(p, fs, bytes, files, fields, 5, 6);
        render::flow::follow(p, fs, bytes, files, fields, 6, 7);
        render::flow::follow(p, fs, bytes, files, fields, 6, 9);
        render::flow::follow(p, fs, bytes, files, fields, 7, 83);
        assert forall |pc: int| 28 <= pc <= 32 || pc == 82 || 2 <= pc <= 7
            implies #[trigger] p.emit[pc] by {
            assert(p.at[pc].live);
            render::flow::emitted(p, fs, bytes, files, fields, pc);
            ordinary_guard_statement(p, fs, bytes, files, fields, pc);
        }
    }
    let Ghost(increment) = ordinary_cursor_increment(h, cursor);
    let _ = h.tick();
    let ghost looped = *h;
    let (done, Ghost(guard)) = ordinary_fields_guard_read(h, *cursor, stop);
    let ghost states = increment + seq![looped] + guard;
    (done, Ghost(states))
}

#[verifier::spinoff_prover]
pub(super) fn ordinary_fields_head_read(
    h: &mut H,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions, Positions)>,
) -> (out: ([u64; 4], u64, bool, Ghost<Seq<H>>))
    requires ordinary_fields_head_site(site),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 4 && old(h).fuel >= 15,
        1 <= old(h).heap@.len() <= crate::buffer_rules::HANDLE_LIMIT,
    ensures ({
        let (args, table, done, view) = out;
        let s = view@;
        let fuel = old(h).fuel;
        let equal = if args@[1] == args@[2] { 1u64 } else { 0u64 };
        &&& args@ == old(h).stack@ && table == old(h).heap@.len() && done == (args@[1] == args@[2])
        &&& s.len() == 8 && s[7] == *final(h)
        &&& s[0].stack@.len() == 0 && s[0].fuel + 4 == fuel
        &&& s[1].stack@ == seq![table] && s[1].fuel + 6 == fuel
        &&& s[2].stack@.len() == 0 && s[2].fuel + 7 == fuel
        &&& s[3].stack@.len() == 0 && s[3].fuel + 8 == fuel
        &&& s[4].stack@ == seq![args@[1]] && s[4].fuel + 9 == fuel
        &&& s[5].stack@ == seq![args@[1], args@[2]] && s[5].fuel + 10 == fuel
        &&& s[6].stack@ == seq![equal] && s[6].fuel + 14 == fuel
        &&& physical_binary(10, s[5].stack@, s[5].fuel, s[6].stack@, s[6].fuel, s[6].fault)
        &&& final(h).stack@.len() == 0 && final(h).fuel + 15 == fuel && final(h).fault == 0
        &&& old(h).env(final(h)) && old(h).empty_added(final(h))
        &&& old(h).env(&s[1]) && old(h).empty_added(&s[1]) && s[1].heap@ == final(h).heap@
        &&& site.5.at[26].live && site.5.emit[25] && site.6.at[0].live
        &&& site.6.at[7].live && site.6.at[9].live
    }),
{
    proof {
        let (fs, bytes, files, parse, fields, caller, child) = site;
        render::flow::follow(caller, fs, bytes, files, parse, 25, 26);
        render::flow::emitted(caller, fs, bytes, files, parse, 25);
        ordinary_guard_statement(caller, fs, bytes, files, parse, 25);
        render::entry_step(child, fs, bytes, files, fields, h.stack@, 4, 0);
        render::entry_step(child, fs, bytes, files, fields, h.stack@, 4, 1);
        render::entry_step(child, fs, bytes, files, fields, h.stack@, 4, 2);
        render::entry_step(child, fs, bytes, files, fields, h.stack@, 4, 3);
        assert(child.at[0].live);
        render::flow::follow(child, fs, bytes, files, fields, 0, 1);
        render::flow::follow(child, fs, bytes, files, fields, 1, 2);
        render::flow::follow(child, fs, bytes, files, fields, 2, 3);
        render::flow::follow(child, fs, bytes, files, fields, 3, 4);
        render::flow::follow(child, fs, bytes, files, fields, 4, 5);
        render::flow::follow(child, fs, bytes, files, fields, 5, 6);
        render::flow::follow(child, fs, bytes, files, fields, 6, 7);
        render::flow::follow(child, fs, bytes, files, fields, 6, 9);
        assert forall |pc: int| 0 <= pc <= 6 implies #[trigger] child.emit[pc] by {
            assert(child.at[pc].live);
            render::flow::emitted(child, fs, bytes, files, fields, pc);
            ordinary_guard_statement(child, fs, bytes, files, fields, pc);
        }
    }
    let comments = h.take();
    let stop = h.take();
    let start = h.take();
    let source = h.take();
    let ghost entered = *h;
    proof {
        crate::buffer_rules::replay_limits();
        assert(h.admissible());
    }
    let _ = h.op(12);
    let ghost opened = *h;
    let table = h.take();
    let ghost saved = *h;
    let _ = h.tick();
    let ghost looped = *h;
    let (done, Ghost(guard)) = ordinary_fields_guard_read(h, start, stop);
    let ghost states = seq![entered, opened, saved, looped] + guard;
    ([source, start, stop, comments], table, done, Ghost(states))
}

// The field scan returns by pushing its own table. Finish only restores the caller.
#[verifier::spinoff_prover]
pub(super) fn ordinary_fields_final_get(
    h: &mut H, table: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions, Positions)>,
)
    requires ({
        let (fs, bytes, files, parse, fields, caller, child) = site;
        &&& fields < parse < fs.len() && procedure::valid_program(fs, PRIMITIVES@)
        &&& 26 < fs[parse as int].code@.len() && fs[parse as int].code@[25].kind == Kind::Call(fields)
        &&& 84 < fs[fields as int].code@.len()
        &&& fs[fields as int].code@[83].kind == Kind::Local(crate::control::Local::Get(4))
        &&& fs[fields as int].code@[84].kind == Kind::Finish
        &&& caller.located(fs, bytes, parse, files) && caller.at[25].live
        &&& child.located(fs, bytes, fields, files) && child.at[83].live
    }),
    old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel > 0,
    ensures ({
        let (fs, bytes, files, parse, fields, caller, child) = site;
        &&& caller.at[26].live && caller.emit[25] && child.at[84].live && child.emit[83] && child.emit[84]
        &&& files.rust.subrange(child.at[83].out.rust.len() as int, child.at[84].out.rust.len() as int)
            == statement::rust_line(fs[fields as int].code@[83], bytes, true)
        &&& files.rust.subrange(child.at[84].out.rust.len() as int, child.at[85].out.rust.len() as int)
            == statement::rust_line(fs[fields as int].code@[84], bytes, true)
        &&& final(h).stack@ == seq![table] && final(h).fault == 0 && final(h).fuel + 1 == old(h).fuel
        &&& old(h).env(final(h)) && final(h).heap == old(h).heap && final(h).heap@ == old(h).heap@
    }),
{
    proof {
        let (fs, bytes, files, parse, fields, caller, child) = site;
        render::flow::follow(caller, fs, bytes, files, parse, 25, 26);
        render::flow::emitted(caller, fs, bytes, files, parse, 25);
        ordinary_guard_statement(caller, fs, bytes, files, parse, 25);
        render::flow::follow(child, fs, bytes, files, fields, 83, 84);
        render::flow::emitted(child, fs, bytes, files, fields, 83);
        render::flow::emitted(child, fs, bytes, files, fields, 84);
        ordinary_guard_statement(child, fs, bytes, files, fields, 83);
        ordinary_guard_statement(child, fs, bytes, files, fields, 84);
    }
    let _ = h.p(table);
}

// The empty field call continues from the same guard through its original return.
#[verifier::spinoff_prover]
pub(super) fn ordinary_zero_fields_read_at(
    h: &mut H, source: u64, cursor: u64, end: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions, Positions)>,
) -> (out: (u64, Ghost<Seq<H>>))
    requires ({
        let (fs, bytes, files, parse, fields, caller, child) = site;
        &&& parse < fs.len() && fields < parse && procedure::valid_program(fs, PRIMITIVES@)
        &&& 26 < fs[parse as int].code@.len() && fs[parse as int].code@[25].kind == Kind::Call(fields)
        &&& fs[fields as int].args == 4 && fs[fields as int].slots == 7
        &&& caller.located(fs, bytes, parse, files) && caller.at[25].live
        &&& child.located(fs, bytes, fields, files)
        &&& ({
            let c = fs[fields as int].code@;
            &&& c.len() == 85 && c[0].kind == Kind::Op(12)
            &&& c[1].kind == Kind::Local(crate::control::Local::Set(4)) && c[2].kind == Kind::Loop
            &&& c[3].kind == Kind::Local(crate::control::Local::Get(1))
            &&& c[4].kind == Kind::Local(crate::control::Local::Get(2))
            &&& c[5].kind == Kind::Op(10) && c[6].kind == Kind::If(9) && c[7].kind == Kind::Break(83)
            &&& c[83].kind == Kind::Local(crate::control::Local::Get(4)) && c[84].kind == Kind::Finish
        })
    }),
    old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
    old(h).stack@ == seq![source, cursor, end, 1u64] && cursor == end && old(h).fuel >= 16,
    1 <= old(h).heap@.len() <= crate::buffer_rules::HANDLE_LIMIT,
    ensures ({
        let (table, view) = out;
        let s = view@;
        let fuel = old(h).fuel;
        &&& s.len() == 10 && s[9] == *final(h) && table == old(h).heap@.len()
        &&& s[0].stack@.len() == 0 && s[0].fuel + 4 == fuel
        &&& s[1].stack@ == seq![table] && s[1].fuel + 6 == fuel
        &&& s[2].stack@.len() == 0 && s[2].fuel + 7 == fuel
        &&& s[3].stack@.len() == 0 && s[3].fuel + 8 == fuel
        &&& s[4].stack@ == seq![cursor] && s[4].fuel + 9 == fuel
        &&& s[5].stack@ == seq![cursor, end] && s[5].fuel + 10 == fuel
        &&& s[6].stack@ == seq![1u64] && s[6].fuel + 14 == fuel
        &&& physical_binary(10, s[5].stack@, s[5].fuel, s[6].stack@, s[6].fuel, s[6].fault)
        &&& s[7].stack@.len() == 0 && s[7].fuel + 15 == fuel && s[8] == s[7]
        &&& final(h).stack@ == seq![table] && final(h).fuel + 16 == fuel && final(h).fault == 0
        &&& old(h).env(final(h)) && old(h).empty_added(final(h))
        &&& old(h).env(&s[1]) && old(h).empty_added(&s[1]) && s[1].heap@ == final(h).heap@
        &&& site.5.at[26].live && site.5.emit[25] && site.6.at[0].live
    }),
{
    let (_, table, done, Ghost(head)) = ordinary_fields_head_read(h, Ghost(site));
    proof {
        let (fs, bytes, files, parse, fields, caller, child) = site;
        assert(done);
        render::flow::follow(child, fs, bytes, files, fields, 7, 83);
        render::flow::follow(child, fs, bytes, files, fields, 83, 84);
        assert forall |pc: int| pc == 7 || 83 <= pc <= 84 implies #[trigger] child.emit[pc] by {
            assert(child.at[pc].live);
            render::flow::emitted(child, fs, bytes, files, fields, pc);
            ordinary_guard_statement(child, fs, bytes, files, fields, pc);
        }
    }
    let _ = h.p(table);
    let ghost states = head.push(head[7]).push(*h);
    (table, Ghost(states))
}

// Keep the original PC20 entry and all fifteen checkpoints for the first LF.
#[verifier::spinoff_prover]
pub(super) fn ordinary_zero_fields_read(
    h: &mut H,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions, Positions)>,
) -> (out: ((u64, u64), Ghost<Seq<H>>))
    requires ({
        let (fs, bytes, files, parse, fields, caller, child) = site;
        &&& parse < fs.len() && fields < parse && procedure::valid_program(fs, PRIMITIVES@)
        &&& 26 < fs[parse as int].code@.len()
        &&& fs[fields as int].args == 4 && fs[fields as int].slots == 7
        &&& caller.located(fs, bytes, parse, files) && caller.at[20].live
        &&& child.located(fs, bytes, fields, files)
        &&& ({
            let p = fs[parse as int].code@;
            &&& p[20].kind == Kind::Local(crate::control::Local::Set(5))
            &&& p[21].kind == Kind::Local(crate::control::Local::Get(0))
            &&& p[22].kind == Kind::Local(crate::control::Local::Get(3))
            &&& p[23].kind == Kind::Local(crate::control::Local::Get(5))
            &&& p[24].kind == Kind::Local(crate::control::Local::Push(1))
            &&& p[25].kind == Kind::Call(fields)
        })
        &&& ({
            let c = fs[fields as int].code@;
            &&& c.len() == 85 && c[0].kind == Kind::Op(12)
            &&& c[1].kind == Kind::Local(crate::control::Local::Set(4))
            &&& c[2].kind == Kind::Loop
            &&& c[3].kind == Kind::Local(crate::control::Local::Get(1))
            &&& c[4].kind == Kind::Local(crate::control::Local::Get(2))
            &&& c[5].kind == Kind::Op(10) && c[6].kind == Kind::If(9) && c[7].kind == Kind::Break(83)
            &&& c[83].kind == Kind::Local(crate::control::Local::Get(4)) && c[84].kind == Kind::Finish
        })
    }),
    old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
    old(h).stack@ == seq![0u64] && old(h).fuel == 499999742 && old(h).heap@.len() == 44,
    ensures ({
        let (measured, view) = out;
        let s = view@;
        &&& measured == (0u64, 0u64) && s.len() == 15
        &&& s[0].stack@.len() == 0 && s[0].fuel == 499999741
        &&& s[1].stack@ == seq![1u64] && s[1].fuel == 499999740
        &&& s[2].stack@ == seq![1u64, 0] && s[2].fuel == 499999739
        &&& s[3].stack@ == seq![1u64, 0, 0] && s[3].fuel == 499999738
        &&& s[4].stack@ == seq![1u64, 0, 0, 1] && s[4].fuel == 499999737
        &&& s[5].stack@.len() == 0 && s[5].fuel == 499999733
        &&& s[6].stack@ == seq![44u64] && s[6].fuel == 499999731
        &&& s[7].stack@.len() == 0 && s[7].fuel == 499999730
        &&& s[8].stack@.len() == 0 && s[8].fuel == 499999729
        &&& s[9].stack@ == seq![0u64] && s[9].fuel == 499999728
        &&& s[10].stack@ == seq![0u64, 0] && s[10].fuel == 499999727
        &&& s[11].stack@ == seq![1u64] && s[11].fuel == 499999723
        &&& s[12].stack@.len() == 0 && s[12].fuel == 499999722
        &&& s[13] == s[12] && s[14] == *final(h)
        &&& final(h).stack@ == seq![44u64] && final(h).fuel == 499999721 && final(h).fault == 0
        &&& old(h).env(final(h)) && old(h).empty_added(final(h))
        &&& old(h).env(&s[6]) && old(h).empty_added(&s[6]) && s[6].heap@ == final(h).heap@
    }),
{
    let (end, Ghost(arguments)) = ordinary_fields_arguments(h, 1, 0,
        Ghost((site.0, site.1, site.2, site.3, site.4, site.5)));
    proof { crate::buffer_rules::replay_limits(); }
    let (_, Ghost(child)) = ordinary_zero_fields_read_at(h, 1, 0, end, Ghost(site));
    let ghost states = arguments + child;
    ((0, end), Ghost(states))
}

// Both field-table branches use the length read by the same receiver.
#[verifier::spinoff_prover]
pub(super) fn ordinary_parse_fields_gate_read(
    h: &mut H, table: u64, Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
) -> (out: (u64, Ghost<Seq<H>>))
    requires ({
        let (fs, bytes, files, id, p) = site;
        &&& id < fs.len() && 38 < fs[id as int].code@.len()
        &&& procedure::valid_function(fs, PRIMITIVES@, id as int)
        &&& p.located(fs, bytes, id, files) && p.at[26].live
        &&& fs[id as int].code@[26].kind == Kind::Local(crate::control::Local::Set(6))
        &&& fs[id as int].code@[27].kind == Kind::Local(crate::control::Local::Get(6))
        &&& fs[id as int].code@[28].kind == Kind::Op(13)
        &&& fs[id as int].code@[29].kind == Kind::If(38)
    }),
    old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
    old(h).stack@ == seq![table] && old(h).fuel >= 6
        && old(h).valid(table) && !crate::buffer_rules::is_stream_spec(0, table)
        && old(h).heap@[table as int]@.len() <= 524288,
    ensures ({
        let (condition, view) = out;
        let states = view@;
        &&& condition == old(h).heap@[table as int]@.len()
        &&& states.len() == 4 && states[3] == *final(h)
        &&& states[0].stack@.len() == 0 && states[0].fuel + 1 == old(h).fuel
        &&& states[1].stack@ == seq![table] && states[1].fuel + 2 == old(h).fuel
        &&& states[2].stack@ == seq![condition] && states[2].fuel + 5 == old(h).fuel
        &&& final(h).stack@.len() == 0 && final(h).fuel + 6 == old(h).fuel
        &&& final(h).fault == 0 && old(h).env(final(h)) && old(h).heap@ == final(h).heap@
        &&& site.4.at[if condition == 0 {38int} else {30int}].live
    }),
{
    proof {
        let (fs, bytes, files, id, p) = site;
        render::flow::follow(p, fs, bytes, files, id, 26, 27);
        render::flow::follow(p, fs, bytes, files, id, 27, 28);
        render::flow::follow(p, fs, bytes, files, id, 28, 29);
        assert forall |pc: int| 26 <= pc <= 29 implies #[trigger] p.emit[pc] by {
            assert(p.at[pc].live);
            render::flow::emitted(p, fs, bytes, files, id, pc);
            ordinary_guard_statement(p, fs, bytes, files, id, pc);
        }
    }
    let handle = h.take();
    let ghost stored = *h;
    let _ = h.p(handle);
    let ghost read = *h;
    proof { assert(h.ordinary_len_input()); }
    let _ = h.op(13);
    let ghost length = *h;
    let condition = h.take();
    proof {
        let (fs, bytes, files, id, p) = site;
        render::flow::follow(p, fs, bytes, files, id, 29, if condition == 0 {38int} else {30int});
    }
    let ghost states = seq![stored, read, length, *h];
    (condition, Ghost(states))
}

// The emitted five Gets push the live caller locals in source order.
#[verifier::spinoff_prover]
pub(super) fn ordinary_row_call_setup_push(
    h: &mut H, words: [u64; 5],
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions)>,
) -> (out: Ghost<Seq<H>>)
    requires ({
        let (fs, bytes, files, parse, row, p) = site;
        let c = fs[parse as int].code@;
        &&& row < parse < fs.len() && 35 < c.len()
        &&& procedure::valid_function(fs,PRIMITIVES@,parse as int)
        &&& p.located(fs,bytes,parse,files) && p.at[30].live
        &&& c[30].kind == Kind::Local(crate::control::Local::Get(6))
        &&& c[31].kind == Kind::Local(crate::control::Local::Get(2))
        &&& c[32].kind == Kind::Local(crate::control::Local::Get(1))
        &&& c[33].kind == Kind::Local(crate::control::Local::Get(7))
        &&& c[34].kind == Kind::Local(crate::control::Local::Get(4))
        &&& c[35].kind == Kind::Call(row)
    }),
    old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel >= 5,
    ensures ({
        let s = out@;
        &&& s.len() == 5 && s[4] == *final(h)
        &&& s[0].fuel+1 == old(h).fuel && s[1].fuel+1 == s[0].fuel
        &&& s[2].fuel+1 == s[1].fuel && s[3].fuel+1 == s[2].fuel
        &&& s[4].fuel+1 == s[3].fuel && final(h).fuel+5 == old(h).fuel
        &&& final(h).stack@ == words@ && final(h).fault == 0
        &&& old(h).env(final(h)) && final(h).heap == old(h).heap
        &&& site.5.at[35].live
    }),
{
    proof {
        let (fs, bytes, files, parse, row, p) = site;
        render::flow::follow(p,fs,bytes,files,parse,30,31);
        render::flow::follow(p,fs,bytes,files,parse,31,32);
        render::flow::follow(p,fs,bytes,files,parse,32,33);
        render::flow::follow(p,fs,bytes,files,parse,33,34);
        render::flow::follow(p,fs,bytes,files,parse,34,35);
        assert forall |pc:int| 30 <= pc < 35 implies #[trigger] p.emit[pc] by {
            render::flow::emitted(p,fs,bytes,files,parse,pc);
            ordinary_guard_statement(p,fs,bytes,files,parse,pc);
        }
    }
    let _ = h.p(words[0]);
    let ghost a = *h;
    let _ = h.p(words[1]);
    let ghost b = *h;
    let _ = h.p(words[2]);
    let ghost c = *h;
    let _ = h.p(words[3]);
    let ghost d = *h;
    let _ = h.p(words[4]);
    proof { assert(h.stack@ =~= words@); }
    let ghost states = seq![a,b,c,d,*h];
    Ghost(states)
}

// The original call prologue takes exactly those words, in reverse stack
// order, and stores them as the first five row-function parameters.
#[verifier::spinoff_prover]
pub(super) fn ordinary_row_call_setup_enter(
    h: &mut H,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions, Positions)>,
) -> (out: [u64; 5])
    requires ({
        let (fs, bytes, files, parse, row, p, q) = site;
        &&& row < parse < fs.len() && 35 < fs[parse as int].code@.len()
        &&& procedure::valid_program(fs,PRIMITIVES@)
        &&& fs[parse as int].code@[35].kind == Kind::Call(row)
        &&& fs[row as int].args == 5
        &&& p.located(fs,bytes,parse,files) && p.at[35].live
        &&& q.located(fs,bytes,row,files)
    }),
    old(h).fault == 0 && old(h).stack@.len() == 5 && 5 <= old(h).fuel <= usize::MAX,
    ensures out@ == old(h).stack@ && final(h).stack@.len() == 0
        && final(h).fuel+5 == old(h).fuel && final(h).fault == 0,
        old(h).env(final(h)) && final(h).heap == old(h).heap && site.6.at[0].live,
{
    proof {
        let (fs, bytes, files, parse, row, p, q) = site;
        render::flow::emitted(p,fs,bytes,files,parse,35);
        ordinary_guard_statement(p,fs,bytes,files,parse,35);
        assert(procedure::valid_function(fs,PRIMITIVES@,row as int));
        let fuel = h.fuel as usize;
        assert(5 <= fuel);
        render::entry_step(q,fs,bytes,files,row,h.stack@,fuel,0);
        render::entry_step(q,fs,bytes,files,row,h.stack@,fuel,1);
        render::entry_step(q,fs,bytes,files,row,h.stack@,fuel,2);
        render::entry_step(q,fs,bytes,files,row,h.stack@,fuel,3);
        render::entry_step(q,fs,bytes,files,row,h.stack@,fuel,4);
    }
    let line = h.take();
    let index = h.take();
    let names = h.take();
    let rows = h.take();
    let fields = h.take();
    let out = [fields, rows, names, index, line];
    proof { assert(out@ =~= old(h).stack@); }
    out
}

// Read rows on the existing receiver and take the length into local 5.
#[verifier::spinoff_prover]
pub(super) fn ordinary_row_length_read(
    h: &mut H, rows: u64, Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
) -> (out: (u64, Ghost<Seq<(Seq<u64>, u64)>>))
    requires ({
        let (fs, bytes, files, row, p) = site;
        &&& row < fs.len() && crate::front_guard::parse_write_code(fs,row)
        &&& procedure::valid_program(fs,PRIMITIVES@)
        &&& fs[row as int].code@.len() <= usize::MAX
        &&& p.located(fs,bytes,row,files) && p.at[0].live
    }),
    old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
    old(h).stack@.len() == 0 && old(h).valid(rows)
        && !crate::buffer_rules::is_stream_spec(0,rows) && old(h).fuel >= 5,
    ensures ({
        let (length, observed) = out;
        let steps = observed@;
        &&& length == old(h).heap@[rows as int]@.len()
        &&& steps.len() == 3
        &&& steps[0].0 == seq![rows] && steps[0].1+1 == old(h).fuel
        &&& steps[1].0 == seq![length] && steps[1].1+4 == old(h).fuel
        &&& steps[2] == (final(h).stack@, final(h).fuel)
        &&& final(h).stack@.len() == 0 && final(h).fault == 0
        &&& final(h).fuel+5 == old(h).fuel
        &&& old(h).env(final(h)) && final(h).heap == old(h).heap
        &&& site.4.at[3].live
    }),
{
    proof {
        let (fs, bytes, files, row, p) = site;
        crate::front_guard::ordinary_row_length_code(fs,row);
        render::flow::follow(p,fs,bytes,files,row,0,1);
        render::flow::follow(p,fs,bytes,files,row,1,2);
        render::flow::follow(p,fs,bytes,files,row,2,3);
        assert forall |pc:int| 0 <= pc < 3 implies #[trigger] p.emit[pc] by {
            assert(pc == 0 || pc == 1 || pc == 2);
            render::flow::emitted(p,fs,bytes,files,row,pc);
            ordinary_guard_statement(p,fs,bytes,files,row,pc);
        }
    }
    let ghost before = *h;
    let _ = h.p(rows);
    let ghost loaded = (h.stack@, h.fuel);
    proof {
        assert(h.stack@ =~= seq![rows]);
        assert(h.ordinary_len_input());
        assert(h.view_cells(rows) == before.heap@[rows as int]@);
    }
    let _ = h.op(13);
    proof { assert(h.stack@ =~= seq![before.heap@[rows as int]@.len() as u64]); }
    let ghost read = (h.stack@, h.fuel);
    let length = h.take();
    let ghost steps = seq![loaded,read,(h.stack@,h.fuel)];
    (length, Ghost(steps))
}

// Read the empty Rows table from the same receiver before the diagnostic.
#[verifier::spinoff_prover]
pub(super) fn ordinary_parse_empty_rows_read(
    h: &mut H, rows: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions, Positions)>,
) -> (out: Ghost<Seq<(Seq<u64>, u64)>>)
    requires ({
        let (fs, bytes, files, id, neg, p, q) = site;
        &&& crate::front_guard::ordinary_parse_exit_site(fs, id, neg)
        &&& procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, id, files) && p.at[43].live
        &&& q.located(fs, bytes, neg, files) && q.at[0].live
    }),
    old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
    old(h).stack@.len() == 0 && old(h).valid(rows)
        && !crate::buffer_rules::is_stream_spec(0, rows)
        && old(h).heap@[rows as int]@.len() == 0 && old(h).fuel >= 12,
    ensures ({
        let steps = out@;
        let fuel = old(h).fuel;
        &&& steps.len() == 7
        &&& steps[0].0 == seq![rows] && steps[0].1 + 1 == fuel
        &&& steps[1].0 == seq![0u64] && steps[1].1 + 4 == fuel
        &&& steps[2].0.len() == 0 && steps[2].1 + 5 == fuel
        &&& steps[3].0 == seq![0u64] && steps[3].1 + 6 == fuel
        &&& steps[4].0 == seq![0u64, 0u64] && steps[4].1 + 7 == fuel
        &&& steps[5].0 == seq![1u64] && steps[5].1 + 11 == fuel
        &&& steps[6] == (final(h).stack@, final(h).fuel)
        &&& final(h).stack@.len() == 0 && final(h).fuel + 12 == fuel
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0
        &&& site.5.at[47].live
    }),
{
    proof {
        let (fs, bytes, files, id, neg, p, _) = site;
        render::flow::follow(p, fs, bytes, files, id, 43, 44);
        render::flow::follow(p, fs, bytes, files, id, 44, 45);
        render::flow::emitted(p, fs, bytes, files, id, 43);
        render::flow::emitted(p, fs, bytes, files, id, 44);
        ordinary_guard_statement(p, fs, bytes, files, id, 43);
        ordinary_guard_statement(p, fs, bytes, files, id, 44);
    }
    let _ = h.p(rows);
    let ghost read = *h;
    proof {
        assert(h.stack@ =~= seq![rows]);
        assert(h.ordinary_len_input());
        assert(h.view_cells(rows) == old(h).heap@[rows as int]@);
    }
    let _ = h.op(13);
    let ghost measured = *h;
    proof { assert(measured.stack@ =~= seq![0u64]); }
    let (_, observed) = ordinary_not_if_read(h, Ghost(site), Ghost(45), Ghost(50));
    let ghost (entered, loaded, zero, eq) = observed@;
    let ghost states = seq![read, measured, entered, loaded, zero, eq, *h];
    Ghost(Seq::new(7, |i: int| (states[i].stack@, states[i].fuel)))
}

// The generated message entry consumes slot 1 before slot 0 on this receiver.
#[verifier::spinoff_prover]
pub(super) fn ordinary_message_call_enter(
    h: &mut H, Ghost(pc): Ghost<int>,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions, Positions)>,
) -> (out: ([u64; 2], Ghost<H>))
    requires ({
        let (fs, bytes, files, row, message, parent, child) = site;
        &&& message < row < fs.len() && 0 <= pc && pc+1 < fs[row as int].code@.len()
        &&& fs[row as int].code@[pc].kind == Kind::Call(message)
        &&& fs[message as int].args == 2 && fs[message as int].slots == 2
        &&& procedure::valid_program(fs, PRIMITIVES@)
        &&& parent.located(fs, bytes, row, files) && parent.at[pc].live
        &&& child.located(fs, bytes, message, files)
    }),
        old(h).fault == 0 && old(h).stack@.len() == 2 && 2 <= old(h).fuel <= usize::MAX,
    ensures ({
        let (slots, first) = out;
        &&& slots@ == old(h).stack@
        &&& first@.stack@ == seq![slots@[0]] && first@.fuel+1 == old(h).fuel
        &&& old(h).env(&first@) && first@.heap == old(h).heap && first@.fault == 0
        &&& final(h).stack@.len() == 0 && final(h).fuel+1 == first@.fuel && final(h).fault == 0
        &&& old(h).env(final(h)) && final(h).heap == old(h).heap
        &&& render::entry_slots(site.0[site.4 as int], old(h).stack@, 2) == slots@
        &&& site.5.at[pc+1].live && site.6.at[0].live
    }),
{
    proof {
        let (fs, bytes, files, row, message, parent, child) = site;
        render::flow::follow(parent, fs, bytes, files, row, pc, pc+1);
        render::flow::emitted(parent, fs, bytes, files, row, pc);
        ordinary_guard_statement(parent, fs, bytes, files, row, pc);
        let fuel = h.fuel as usize;
        render::entry_step(child, fs, bytes, files, message, h.stack@, fuel, 0);
        render::entry_step(child, fs, bytes, files, message, h.stack@, fuel, 1);
    }
    let line = h.take();
    let ghost first = *h;
    let message = h.take();
    let slots = [message, line];
    proof {
        assert(first.stack@ =~= seq![message]);
        assert(slots@ =~= old(h).stack@);
        assert(render::entry_slots(site.0[site.4 as int], old(h).stack@, 2) =~= slots@);
    }
    (slots, Ghost(first))
}

// Read the existing operand diagnostic and line before consuming both arguments.
#[verifier::spinoff_prover]
pub(super) fn ordinary_row_operand_message_enter(
    h: &mut H, destination: u64, line: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions, Positions)>,
) -> (out: ([u64; 2], Ghost<Seq<H>>))
    requires ({
        let (fs, bytes, files, row, message, parent, child) = site;
        &&& crate::front_guard::ordinary_row_operand_message_site(fs, row, message)
        &&& procedure::valid_program(fs, PRIMITIVES@)
        &&& parent.located(fs, bytes, row, files) && parent.at[48].live
        &&& child.located(fs, bytes, message, files)
    }),
        old(h).fault == 0 && old(h).stack@.len() == 0 && 4 <= old(h).fuel <= usize::MAX,
    ensures ({
        let (slots, states) = out;
        let s = states@;
        &&& slots@ == seq![destination, line] && s.len() == 3
        &&& s[0].stack@ == seq![destination] && s[0].fuel+1 == old(h).fuel
        &&& s[1].stack@ == slots@ && s[1].fuel+1 == s[0].fuel
        &&& s[2].stack@ == seq![destination] && s[2].fuel+1 == s[1].fuel
        &&& forall |i: int| 0 <= i < s.len() ==> ({
            let snapshot = #[trigger] s[i];
            old(h).env(&snapshot) && snapshot.heap == old(h).heap && snapshot.fault == 0
        })
        &&& final(h).stack@.len() == 0 && final(h).fuel+1 == s[2].fuel && final(h).fault == 0
        &&& old(h).env(final(h)) && final(h).heap == old(h).heap
        &&& render::entry_slots(site.0[site.4 as int], s[1].stack@, 2) == slots@
        &&& site.5.at[51].live && site.6.at[0].live
    }),
{
    proof {
        let (fs, bytes, files, row, _, parent, _) = site;
        assert(procedure::valid_function(fs, PRIMITIVES@, row as int));
        render::flow::follow(parent, fs, bytes, files, row, 48, 49);
        render::flow::emitted(parent, fs, bytes, files, row, 48);
        ordinary_guard_statement(parent, fs, bytes, files, row, 48);
        render::flow::follow(parent, fs, bytes, files, row, 49, 50);
        render::flow::emitted(parent, fs, bytes, files, row, 49);
        ordinary_guard_statement(parent, fs, bytes, files, row, 49);
    }
    h.p(destination);
    let ghost first_push = *h;
    h.p(line);
    let ghost call = *h;
    let (slots, Ghost(first_take)) = ordinary_message_call_enter(h, Ghost(50int), Ghost(site));
    let ghost states = seq![first_push, call, first_take];
    (slots, Ghost(states))
}

// Read the original two arguments without invoking the message function.
#[verifier::spinoff_prover]
pub(super) fn ordinary_unknown_message_args_read(
    h: &mut H, line: u64, compiler: &[u8], start: usize, end: usize,
    Ghost(site): Ghost<(Seq<Function>, Output, usize, usize, Positions)>,
) -> (out: (u64, Ghost<H>))
    requires ({
        let (fs, files, row, message, p) = site;
        &&& crate::front_guard::ordinary_unknown_message_site(fs, compiler@, row, message, start, end)
        &&& procedure::valid_function(fs, PRIMITIVES@, row as int)
        &&& p.located(fs, compiler@, row, files) && p.at[22].live
    }),
        start<=end<=compiler.len() && end-start==17,
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).stack@.len() == 0,
        6 <= old(h).heap@.len() <= 2_000_000 && old(h).memory >= 136 && old(h).fuel >= 2,
    ensures ({
        let (handle, text) = out;
        let literal = compiler@.subrange(start as int, end as int);
        &&& handle == old(h).heap@.len() && text@.stack@ == seq![handle]
        &&& text@.fault == 0 && text@.fuel+1 == old(h).fuel
        &&& text@.memory+136 == old(h).memory && text@.heap@.len() == old(h).heap@.len()+1
        &&& text@.heap@[handle as int]@ == Seq::new(17, |i: int| literal[i] as u64)
        &&& forall |i:int| 0 <= i < old(h).heap@.len() ==> #[trigger] text@.heap@[i] == old(h).heap@[i]
        &&& text@.env(final(h)) && final(h).heap == text@.heap
        &&& final(h).stack@ == seq![handle, line] && final(h).fuel+1 == text@.fuel && final(h).fault == 0
        &&& final(h).mode == 0 && final(h).table == 0 && final(h).pending == old(h).pending
        &&& final(h).files == old(h).files && final(h).name == old(h).name
        &&& final(h).budget == old(h).budget && final(h).bytes == old(h).bytes
        &&& site.4.at[23].live && site.4.at[24].live
    }),
{
    proof {
        let (fs, files, row, _, p) = site;
        render::flow::follow(p, fs, compiler@, files, row, 22, 23);
        render::flow::follow(p, fs, compiler@, files, row, 23, 24);
        render::flow::emitted(p, fs, compiler@, files, row, 22);
        render::flow::emitted(p, fs, compiler@, files, row, 23);
        ordinary_guard_statement(p, fs, compiler@, files, row, 22);
        ordinary_guard_statement(p, fs, compiler@, files, row, 23);
        assert(h.admissible());
    }
    let _ = h.text(&compiler[start..end]);
    let ghost text = *h;
    let handle = h.stack[0];
    let _ = h.p(line);
    proof { assert(h.stack@ =~= seq![handle, line]); }
    (handle, Ghost(text))
}

// Materialize and report the parser diagnostic on the original receiver.
#[verifier::spinoff_prover]
pub(super) fn ordinary_parse_diagnostic_read(
    h: &mut H, compiler: &[u8], start: usize, end: usize,
    Ghost(site): Ghost<(Seq<Function>, Output, usize, Positions)>,
) -> (out: (u64, Ghost<H>))
    requires ({
        let (fs, files, parse, p) = site;
        &&& parse < fs.len() && procedure::valid_function(fs, PRIMITIVES@, parse as int)
        &&& p.located(fs, compiler@, parse, files) && p.at[47].live
        &&& 48 < fs[parse as int].code@.len()
        &&& fs[parse as int].code@[47].kind == (Kind::Text { start, end })
        &&& fs[parse as int].code@[48].kind == Kind::Op(23)
    }),
        start <= end <= compiler.len() && end-start == 13,
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).stack@.len() == 0,
        6 <= old(h).heap@.len() <= 2_000_000 && old(h).memory >= 104 && old(h).fuel >= 3,
    ensures ({
        let (handle, text) = out;
        let literal = compiler@.subrange(start as int,end as int);
        &&& text@.fault == 0 && text@.fuel+1 == old(h).fuel && text@.memory+104 == old(h).memory
        &&& text@.mode == 0 && text@.table == 0 && text@.pending == old(h).pending
        &&& handle == old(h).heap@.len() && text@.stack@ == seq![handle]
        &&& text@.heap@.len() == old(h).heap@.len()+1
        &&& forall |i:int| 0 <= i < old(h).heap@.len() ==> (#[trigger] text@.heap@[i]) == old(h).heap@[i]
        &&& site.3.at[48].live
        &&& final(h).heap == text@.heap && final(h).heap@[handle as int]@ == Seq::new(13, |i:int| literal[i] as u64)
        &&& final(h).files == old(h).files && final(h).name == old(h).name && final(h).budget == old(h).budget
        &&& final(h).mode == 0 && final(h).table == 0 && final(h).bytes == old(h).bytes
        &&& final(h).pending@ == literal && final(h).fault == 23
        &&& final(h).stack@.len() == 0 && final(h).fuel+3 == old(h).fuel && final(h).memory+104 == old(h).memory
    }),
{
    proof {
        let (fs, files, parse, p) = site;
        render::flow::follow(p,fs,compiler@,files,parse,47,48);
        render::flow::emitted(p,fs,compiler@,files,parse,47);
        render::flow::emitted(p,fs,compiler@,files,parse,48);
        ordinary_guard_statement(p,fs,compiler@,files,parse,47);
        ordinary_guard_statement(p,fs,compiler@,files,parse,48);
        assert(h.admissible());
    }
    let _ = h.text(&compiler[start..end]);
    let ghost text = *h;
    proof {
        assert(h.stack@ =~= seq![old(h).heap@.len() as u64]);
        assert(h.ordinary_fail_input());
    }
    let handle = h.stack[0];
    let _ = h.op(23);
    proof {
        let c = text.heap@[handle as int]@;
        let literal = compiler@.subrange(start as int,end as int);
        assert forall |i:int| 0 <= i < c.len() implies #[trigger] c[i] <= 255 by {
            assert(c[i] == literal[i] as u64);
        }
        correspondence(c,h.pending@,if h.fault==23 {0u8} else {5u8});
        assert(h.pending@ =~= literal);
    }
    (handle, Ghost(text))
}

// Execute Get(0) and Text on the original message child.
#[verifier::spinoff_prover]
pub(super) fn ordinary_message_text_read(
    h: &mut H, handle: u64, compiler: &[u8], start: usize, end: usize,
    Ghost(site): Ghost<(Seq<Function>, Output, usize, Positions)>,
) -> (text_handle: u64)
    requires ({
        let (fs, files, id, p) = site;
        &&& id < fs.len() && procedure::valid_function(fs, PRIMITIVES@, id as int)
        &&& 2 < fs[id as int].code@.len()
        &&& fs[id as int].code@[0].kind == Kind::Local(crate::control::Local::Get(0))
        &&& fs[id as int].code@[1].kind == (Kind::Text { start, end })
        &&& p.located(fs, compiler@, id, files) && p.at[0].live
    }),
        start <= end <= compiler.len() && end-start == 9,
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).stack@.len() == 0,
        6 <= handle < old(h).heap@.len() <= crate::buffer_rules::HANDLE_LIMIT,
        old(h).memory >= 72 && old(h).fuel >= 2,
    ensures text_handle == old(h).heap@.len() && final(h).heap@.len() == old(h).heap@.len()+1,
        final(h).stack@ == seq![handle, text_handle] && final(h).fault == 0,
        final(h).fuel+2 == old(h).fuel && final(h).memory+72 == old(h).memory,
        final(h).mode == old(h).mode && final(h).table == old(h).table && final(h).bytes == old(h).bytes,
        final(h).files == old(h).files && final(h).budget == old(h).budget
            && final(h).name == old(h).name && final(h).pending == old(h).pending,
        final(h).heap@[text_handle as int]@ == Seq::new(9, |i: int| compiler@[start+i] as u64),
        forall |i: int| 0 <= i < old(h).heap@.len() ==> (#[trigger] final(h).heap@[i]) == old(h).heap@[i],
        site.3.at[2].live,
{
    proof {
        crate::buffer_rules::byte_units();
        let (fs, files, id, p) = site;
        render::flow::follow(p, fs, compiler@, files, id, 0, 1);
        render::flow::follow(p, fs, compiler@, files, id, 1, 2);
        render::flow::emitted(p, fs, compiler@, files, id, 0);
        render::flow::emitted(p, fs, compiler@, files, id, 1);
        ordinary_guard_statement(p, fs, compiler@, files, id, 0);
        ordinary_guard_statement(p, fs, compiler@, files, id, 1);
    }
    h.p(handle);
    proof {
        assert(h.stack@ =~= seq![handle]);
        assert(h.admissible());
    }
    let _ = h.text(&compiler[start..end]);
    proof { assert(h.stack@ =~= seq![handle, old(h).heap@.len() as u64]); }
    h.stack[1]
}

// Observe Cat or Num on the message receiver at the decoded instruction.
#[verifier::spinoff_prover]
pub(super) fn ordinary_message_append_read(
    h: &mut H, operation: u64, destination: u64, argument: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions, int)>,
)
    requires operation == 17 || operation == 21,
        ({
            let (fs, bytes, files, id, p, pc) = site;
            &&& id < fs.len() && procedure::valid_function(fs, PRIMITIVES@, id as int)
            &&& 0 <= pc && pc+1 < fs[id as int].code@.len()
            &&& fs[id as int].code@[pc].kind == Kind::Op(operation as usize)
            &&& p.located(fs, bytes, id, files) && p.at[pc].live
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@ == seq![destination, argument] && 3 <= old(h).fuel,
        6 <= destination < old(h).heap@.len() <= crate::buffer_rules::HANDLE_LIMIT+1,
        old(h).heap@[destination as int]@.len() < usize::MAX,
        ({
            let size = old(h).heap@[destination as int]@.len();
            if operation == 17 {
                &&& 6 <= argument < old(h).heap@.len()
                &&& size + old(h).heap@[argument as int]@.len() <= usize::MAX
                &&& 8*old(h).heap@[argument as int]@.len() <= old(h).memory
            } else {
                &&& size+20 <= usize::MAX
                &&& 8*decimal(argument).len() <= old(h).memory
            }
        }),
    ensures ({
        let cells = if operation == 17 { old(h).heap@[argument as int]@ }
            else { crate::mode_heap::digits(argument) };
        &&& final(h).mode == old(h).mode && final(h).table == old(h).table && final(h).bytes == old(h).bytes
        &&& final(h).files == old(h).files && final(h).budget == old(h).budget
        &&& final(h).name == old(h).name && final(h).pending == old(h).pending
        &&& final(h).heap@.len() == old(h).heap@.len()
        &&& forall |i: int| 0 <= i < old(h).heap@.len() && i != destination ==>
            (#[trigger] final(h).heap@[i]) == old(h).heap@[i]
        &&& final(h).heap@[destination as int]@ == old(h).heap@[destination as int]@ + cells
        &&& final(h).memory + 8*cells.len() == old(h).memory
        &&& final(h).stack@.len() == 0 && final(h).fuel+3 == old(h).fuel && final(h).fault == 0
        &&& site.4.at[site.5+1].live
    }),
{
    proof {
        crate::buffer_rules::byte_units();
        let (fs, bytes, files, id, p, pc) = site;
        render::flow::follow(p, fs, bytes, files, id, pc, pc+1);
        render::flow::emitted(p, fs, bytes, files, id, pc);
        ordinary_guard_statement(p, fs, bytes, files, id, pc);
        assert(h.view_cells(destination) == h.heap@[destination as int]@);
        assert(h.valid(destination));
        assert(h.ordinary_word_append_input());
        if operation == 17 {
            assert(h.view_cells(argument) == h.heap@[argument as int]@);
            assert(h.valid(argument));
            assert(h.ordinary_cat_input());
        } else {
            assert(h.ordinary_num_input());
        }
    }
    let _ = h.op(operation);
    proof {
        let before = old(h).after_args(h);
        let d = destination;
        if operation == 17 {
            let n = old(h).heap@[argument as int]@.len() as int;
            assert(before.complete(h, d, argument, 0, n));
            let written = h.view_cells(d).len()-before.view_cells(d).len();
            if written < n {
                assert(h.fault == before.first_fault(d, before.view_cells(argument)[written]));
                assert(h.memory < before.unit_cost(d));
                assert(h.memory+8*written == before.memory);
                assert(written+1 <= n);
                assert(false);
            }
            assert(written == n);
            assert(h.view_cells(d) =~= old(h).view_cells(d) + old(h).view_cells(argument));
        } else {
            assert(before.output(h, d, argument));
            let written = h.view_cells(d).len()-before.view_cells(d).len();
            assert(h.fault == 0);
            assert(written == decimal(argument).len());
            assert(h.view_cells(d) =~= old(h).view_cells(d) + crate::mode_heap::digits(argument));
        }
    }
}

// Load parse_row's existing message handle and operand number before Num.
#[verifier::spinoff_prover]
pub(super) fn ordinary_row_operand_number_read(
    h: &mut H, destination: u64, operand: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
)
    requires ({
        let (fs, bytes, files, row, p) = site;
        &&& crate::front_guard::ordinary_row_operand_number_site(fs, row)
        &&& procedure::valid_function(fs, PRIMITIVES@, row as int)
        &&& p.located(fs, bytes, row, files) && p.at[45].live
    }),
        old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel >= 2,
    ensures old(h).env(final(h)) && final(h).heap == old(h).heap && final(h).fault == 0,
        final(h).stack@ == seq![destination, operand] && final(h).fuel+2 == old(h).fuel,
        site.4.at[47].live,
{
    proof {
        let (fs, bytes, files, row, p) = site;
        render::flow::follow(p, fs, bytes, files, row, 45, 46);
        render::flow::emitted(p, fs, bytes, files, row, 45);
        ordinary_guard_statement(p, fs, bytes, files, row, 45);
        render::flow::follow(p, fs, bytes, files, row, 46, 47);
        render::flow::emitted(p, fs, bytes, files, row, 46);
        ordinary_guard_statement(p, fs, bytes, files, row, 46);
    }
    h.p(destination);
    h.p(operand);
}

// Reload the original destination and, before Num, the original line word.
#[verifier::spinoff_prover]
pub(super) fn ordinary_message_get_read(
    h: &mut H, destination: u64, line: u64, with_line: bool,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
)
    requires ({
        let (fs, bytes, files, id, p) = site;
        let pc = if with_line { 3int } else { 6int };
        &&& id < fs.len() && 7 < fs[id as int].code@.len()
        &&& procedure::valid_function(fs, PRIMITIVES@, id as int)
        &&& fs[id as int].code@[pc].kind == Kind::Local(crate::control::Local::Get(0))
        &&& with_line ==> fs[id as int].code@[4].kind == Kind::Local(crate::control::Local::Get(1))
        &&& p.located(fs, bytes, id, files) && p.at[pc].live
    }),
        old(h).fault == 0 && old(h).stack@.len() == 0 && (if with_line { 2int } else { 1 }) <= old(h).fuel,
    ensures old(h).env(final(h)) && final(h).heap == old(h).heap && final(h).fault == 0,
        final(h).stack@ == if with_line { seq![destination, line] } else { seq![destination] },
        final(h).fuel + (if with_line { 2int } else { 1 }) == old(h).fuel,
        site.4.at[if with_line { 5int } else { 7int }].live,
{
    proof {
        let (fs, bytes, files, id, p) = site;
        let pc = if with_line { 3int } else { 6int };
        render::flow::follow(p, fs, bytes, files, id, pc, pc+1);
        render::flow::emitted(p, fs, bytes, files, id, pc);
        ordinary_guard_statement(p, fs, bytes, files, id, pc);
        if with_line {
            render::flow::follow(p, fs, bytes, files, id, 4, 5);
            render::flow::emitted(p, fs, bytes, files, id, 4);
            ordinary_guard_statement(p, fs, bytes, files, id, 4);
        }
    }
    h.p(destination);
    if with_line {
        h.p(line);
    }
}

// Fail on the original parent with the message handle returned by f47.
#[verifier::spinoff_prover]
pub(super) fn ordinary_message_fail_read(
    h: &mut H, handle: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
)
    requires ({
        let (fs, bytes, files, row, p) = site;
        &&& row < fs.len() && 25 < fs[row as int].code@.len()
        &&& procedure::valid_function(fs, PRIMITIVES@, row as int)
        &&& fs[row as int].code@[25].kind == Kind::Op(23)
        &&& p.located(fs, bytes, row, files) && p.at[25].live
    }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@ == seq![handle] && 2 <= old(h).fuel,
        6 <= handle < old(h).heap@.len() <= crate::buffer_rules::HANDLE_LIMIT+1,
        old(h).heap@[handle as int]@.len() <= usize::MAX,
        crate::procedure::byte_cells(old(h).heap@[handle as int]@),
    ensures final(h).fault == 23 && final(h).stack@.len() == 0 && final(h).fuel+2 == old(h).fuel,
        final(h).pending@ == crate::procedure::byte_values(old(h).heap@[handle as int]@),
        final(h).heap == old(h).heap && final(h).memory == old(h).memory,
        final(h).files == old(h).files && final(h).name == old(h).name && final(h).budget == old(h).budget,
        final(h).mode == 0 && final(h).table == 0 && final(h).bytes == old(h).bytes,
{
    proof {
        crate::buffer_rules::byte_units();
        let (fs, bytes, files, row, p) = site;
        render::flow::emitted(p, fs, bytes, files, row, 25);
        ordinary_guard_statement(p, fs, bytes, files, row, 25);
        assert(h.ordinary_fail_input());
    }
    let _ = h.op(23);
    proof {
        let cells = old(h).heap@[handle as int]@;
        correspondence(cells, h.pending@, if h.fault == 23 { 0u8 } else { 5u8 });
    }
}

// Evaluate the original row-capacity branch with the length just read.
#[verifier::spinoff_prover]
pub(super) fn ordinary_row_limit_read(
    h: &mut H, length: u64, Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
) -> (out: (bool, Ghost<Seq<(Seq<u64>, u64)>>))
    requires ({
        let (fs, bytes, files, row, p) = site;
        &&& row < fs.len() && crate::front_guard::parse_write_code(fs,row)
        &&& procedure::valid_program(fs,PRIMITIVES@) && fs[row as int].code@.len() <= usize::MAX
        &&& p.located(fs,bytes,row,files) && p.at[3].live
    }),
    old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel >= 7,
    ensures ({
        let (full, view) = out;
        let measured = view@;
        &&& full == (length == 45056) && measured.len() == 3
        &&& measured[0].0 == seq![length] && measured[0].1+1 == old(h).fuel
        &&& measured[1].0 == seq![length,45056u64] && measured[1].1+2 == old(h).fuel
        &&& measured[2].0 == seq![full as u64] && measured[2].1+6 == old(h).fuel
        &&& final(h).stack@.len() == 0 && final(h).fault == 0 && final(h).fuel+7 == old(h).fuel
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@
        &&& site.4.at[if full { 7int } else { 12 }].live
    }),
{
    proof {
        let (fs, bytes, files, row, p) = site;
        crate::front_guard::ordinary_row_limit_code(fs,row);
        render::flow::follow(p,fs,bytes,files,row,3,4);
        render::flow::follow(p,fs,bytes,files,row,4,5);
        render::flow::follow(p,fs,bytes,files,row,5,6);
        render::flow::follow(p,fs,bytes,files,row,6,7);
        render::flow::follow(p,fs,bytes,files,row,6,12);
        assert forall |pc:int| 3 <= pc <= 6 implies #[trigger] p.emit[pc] by {
            assert(pc == 3 || pc == 4 || pc == 5 || pc == 6);
            render::flow::emitted(p,fs,bytes,files,row,pc);
            ordinary_guard_statement(p,fs,bytes,files,row,pc);
        }
    }
    let (full, Ghost(states)) = ordinary_fields_guard_read(h,length,45056);
    let ghost measured = seq![(states[0].stack@, states[0].fuel),
        (states[1].stack@, states[1].fuel), (states[2].stack@, states[2].fuel)];
    (full, Ghost(measured))
}

// Keep both lookup arguments on the original receiver while reading field zero.
#[verifier::spinoff_prover]
pub(super) fn ordinary_row_first_field_read(
    h: &mut H, locals: [u64; 3],
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
) -> (out: (u64, Ghost<Seq<(Seq<u64>, u64)>>))
    requires ({
        let (fs, bytes, files, row, p) = site;
        &&& row < fs.len()
        &&& crate::front_guard::parse_write_code(fs, row) && crate::front_guard::operation_site(fs[row as int].code@)
        &&& procedure::valid_program(fs, PRIMITIVES@) && fs[row as int].code@.len() <= usize::MAX
        &&& p.located(fs, bytes, row, files) && p.at[12].live
    }),
    old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
    old(h).stack@.len() == 0 && old(h).fuel >= 8,
    old(h).valid(locals[2]) && !crate::buffer_rules::is_stream_spec(0, locals[2]),
    0 < old(h).heap@[locals[2] as int]@.len() <= 5,
    ensures ({
        let (field, observed) = out;
        let steps = observed@;
        let fuel = old(h).fuel;
        &&& field == old(h).heap@[locals[2] as int]@[0]
        &&& steps.len() == 5
        &&& steps[0].0 == seq![locals[0]] && steps[0].1+1 == fuel
        &&& steps[1].0 == seq![locals[0], locals[1]] && steps[1].1+2 == fuel
        &&& steps[2].0 == seq![locals[0], locals[1], locals[2]] && steps[2].1+3 == fuel
        &&& steps[3].0 == seq![locals[0], locals[1], locals[2], 0u64] && steps[3].1+4 == fuel
        &&& steps[4] == (final(h).stack@, final(h).fuel)
        &&& final(h).stack@ == seq![locals[0], locals[1], field] && final(h).fuel+8 == fuel
        &&& final(h).fault == 0 && old(h).env(final(h)) && final(h).heap@ == old(h).heap@
        &&& site.4.at[17].live
    }),
{
    proof {
        let (fs, bytes, files, row, p) = site;
        crate::front_guard::ordinary_row_first_field_code(fs, row);
        render::flow::follow(p, fs, bytes, files, row, 12, 13);
        render::flow::follow(p, fs, bytes, files, row, 13, 14);
        render::flow::follow(p, fs, bytes, files, row, 14, 15);
        render::flow::follow(p, fs, bytes, files, row, 15, 16);
        render::flow::follow(p, fs, bytes, files, row, 16, 17);
        assert forall |pc: int| 12 <= pc < 17 implies #[trigger] p.emit[pc] by {
            render::flow::emitted(p, fs, bytes, files, row, pc);
            ordinary_guard_statement(p, fs, bytes, files, row, pc);
        }
    }
    let _ = h.p(locals[0]);
    let ghost names = (h.stack@, h.fuel);
    let _ = h.p(locals[1]);
    let ghost index = (h.stack@, h.fuel);
    let _ = h.p(locals[2]);
    let ghost table = (h.stack@, h.fuel);
    let _ = h.p(0);
    let ghost at = (h.stack@, h.fuel);
    proof {
        assert(h.stack@ =~= seq![locals[0], locals[1], locals[2], 0u64]);
        assert(h.heap@ == old(h).heap@);
        assert(h.ordinary_at_input());
    }
    let _ = h.op(14);
    let field = h.stack[2];
    let ghost steps = seq![names, index, table, at, (h.stack@, h.fuel)];
    (field, Ghost(steps))
}

// Read the first width comparison before recording its branch.
#[verifier::spinoff_prover]
pub(super) fn ordinary_width_zero_eq_read(
    h: &mut H, operation: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
)
    requires ({
        let (fs, bytes, files, width, p) = site;
        &&& crate::front_guard::ordinary_width_zero_code(fs, width)
        &&& procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, width, files) && p.at[0].live
    }),
        old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel >= 6,
    ensures final(h).fault == 0 && final(h).stack@ == seq![(operation == 19) as u64],
        final(h).fuel+6 == old(h).fuel && old(h).env(final(h)) && final(h).heap@ == old(h).heap@,
        site.4.at[3].live,
{
    proof {
        let (fs, bytes, files, width, p) = site;
        reveal(procedure::valid_program);
        render::flow::follow(p, fs, bytes, files, width, 0, 1);
        render::flow::follow(p, fs, bytes, files, width, 1, 2);
        render::flow::follow(p, fs, bytes, files, width, 2, 3);
        assert forall |i: int| 0 <= i < 3 implies #[trigger] p.emit[i] by {
            assert(i == 0 || i == 1 || i == 2);
            render::flow::emitted(p, fs, bytes, files, width, i);
            ordinary_guard_statement(p, fs, bytes, files, width, i);
        }
    }
    let _ = h.p(operation);
    let _ = h.p(19);
    let _ = h.op(10);
}

// Take the actual comparison result at the original width If.
#[verifier::spinoff_prover]
pub(super) fn ordinary_width_zero_if_read(
    h: &mut H, Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
) -> (taken: bool)
    requires ({
        let (fs, bytes, files, width, p) = site;
        &&& crate::front_guard::ordinary_width_zero_code(fs, width)
        &&& procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, width, files) && p.at[3].live
    }),
        old(h).fault == 0 && old(h).stack@.len() == 1 && old(h).fuel >= 1,
    ensures taken == (old(h).stack@.last() != 0),
        final(h).fault == 0 && final(h).stack@.len() == 0 && final(h).fuel+1 == old(h).fuel,
        old(h).env(final(h)) && final(h).heap == old(h).heap,
        site.4.at[4].live && site.4.at[7].live,
{
    proof {
        let (fs, bytes, files, width, p) = site;
        reveal(procedure::valid_program);
        render::flow::follow(p, fs, bytes, files, width, 3, 4);
        render::flow::follow(p, fs, bytes, files, width, 3, 7);
        render::flow::emitted(p, fs, bytes, files, width, 3);
        ordinary_guard_statement(p, fs, bytes, files, width, 3);
    }
    h.take() != 0
}

// Read one comparison in the first width guard with its original stack prefix.
#[verifier::spinoff_prover]
pub(super) fn ordinary_width_first_choice_compare(
    h: &mut H, operation: u64, low: bool,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
)
    requires ({
        let (fs, bytes, files, width, p) = site;
        &&& crate::front_guard::ordinary_width_first_choice_site(fs, width)
        &&& procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, width, files) && p.at[if low { 7int } else { 10int }].live
    }),
        old(h).fault == 0 && old(h).stack@.len() == (if low { 0nat } else { 1nat }),
        old(h).fuel >= 6,
    ensures final(h).fault == 0 && old(h).env(final(h)) && final(h).heap@ == old(h).heap@,
        final(h).fuel+6 == old(h).fuel,
        final(h).stack@ == old(h).stack@.push((if low { operation < 5 } else { operation == 6 }) as u64),
        site.4.at[if low { 10int } else { 13int }].live,
{
    proof {
        let (fs, bytes, files, width, p) = site;
        let pc = if low { 7int } else { 10int };
        reveal(procedure::valid_program);
        render::flow::follow(p, fs, bytes, files, width, pc, pc+1);
        render::flow::follow(p, fs, bytes, files, width, pc+1, pc+2);
        render::flow::follow(p, fs, bytes, files, width, pc+2, pc+3);
        assert forall |i: int| pc <= i < pc+3 implies #[trigger] p.emit[i] by {
            assert(i == pc || i == pc+1 || i == pc+2);
            render::flow::emitted(p, fs, bytes, files, width, i);
            ordinary_guard_statement(p, fs, bytes, files, width, i);
        }
    }
    let _ = h.p(operation);
    let _ = h.p(if low { 5 } else { 6 });
    let _ = h.op(if low { 11 } else { 10 });
}

#[verifier::spinoff_prover]
pub(super) fn ordinary_width_first_choice_or(
    h: &mut H, Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
)
    requires ({
        let (fs, bytes, files, width, p) = site;
        &&& crate::front_guard::ordinary_width_first_choice_site(fs, width)
        &&& procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, width, files) && p.at[13].live
    }),
        old(h).fault == 0 && old(h).stack@.len() == 2 && old(h).fuel >= 4,
    ensures final(h).fault == 0 && old(h).env(final(h)) && final(h).heap@ == old(h).heap@,
        final(h).fuel+4 == old(h).fuel,
        final(h).stack@ == seq![old(h).stack@[0] | old(h).stack@[1]], site.4.at[14].live,
{
    proof {
        let (fs, bytes, files, width, p) = site;
        reveal(procedure::valid_program);
        render::flow::follow(p, fs, bytes, files, width, 13, 14);
        render::flow::emitted(p, fs, bytes, files, width, 13);
        ordinary_guard_statement(p, fs, bytes, files, width, 13);
    }
    let _ = h.op(8);
}

// Push the original three between arguments without consuming the width flag.
#[verifier::spinoff_prover]
pub(super) fn ordinary_width_between_args_read(
    h: &mut H, operation: u64, first: bool,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions)>,
)
    requires ({
        let (fs, bytes, files, width, between, p) = site;
        &&& crate::front_guard::ordinary_width_between_args_site(fs, width, between, first)
        &&& procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, width, files) && p.at[if first { 14int } else { 31int }].live
    }),
        old(h).fault == 0 && old(h).stack@.len() == (if first { 1nat } else { 0nat }),
        old(h).fuel >= 3,
    ensures final(h).fault == 0 && old(h).env(final(h)) && final(h).heap == old(h).heap,
        final(h).fuel+3 == old(h).fuel,
        final(h).stack@ == old(h).stack@ + seq![operation, if first { 17u64 } else { 7 }, if first { 18u64 } else { 8 }],
        site.5.at[if first { 17int } else { 34int }].live,
{
    proof {
        let (fs, bytes, files, width, _, p) = site;
        let pc = if first { 14int } else { 31int };
        reveal(procedure::valid_program);
        render::flow::follow(p, fs, bytes, files, width, pc, pc+1);
        render::flow::follow(p, fs, bytes, files, width, pc+1, pc+2);
        render::flow::follow(p, fs, bytes, files, width, pc+2, pc+3);
        assert forall |i: int| pc <= i < pc+3 implies #[trigger] p.emit[i] by {
            assert(i == pc || i == pc+1 || i == pc+2);
            render::flow::emitted(p, fs, bytes, files, width, i);
            ordinary_guard_statement(p, fs, bytes, files, width, i);
        }
    }
    let _ = h.p(operation);
    let _ = h.p(if first { 17 } else { 7 });
    let _ = h.p(if first { 18 } else { 8 });
    proof {
        assert(h.stack@ =~= old(h).stack@ + seq![
            operation, if first { 17u64 } else { 7 }, if first { 18u64 } else { 8 }]);
    }
}

// Read the next Eq in width while keeping the accumulated word below it.
#[verifier::spinoff_prover]
pub(super) fn ordinary_width_fold_eq_read(
    h: &mut H, operation: u64, literal: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions, int)>,
) -> (out: Ghost<Seq<(Seq<u64>, u64)>>)
    requires ({
        let (fs, bytes, files, width, p, pc) = site;
        &&& crate::front_guard::ordinary_width_fold_site(fs, width, pc, literal)
        &&& procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, width, files) && p.at[pc].live
    }),
        old(h).fault == 0 && old(h).stack@.len() == 1 && old(h).fuel >= 6,
    ensures final(h).fault == 0 && old(h).env(final(h)) && final(h).heap@ == old(h).heap@,
        final(h).stack@ == old(h).stack@.push((operation == literal) as u64),
        final(h).fuel+6 == old(h).fuel && site.4.at[site.5+3].live,
        ({
            let s = out@;
            &&& s.len() == 3
            &&& s[0].0 == old(h).stack@.push(operation) && s[0].1+1 == old(h).fuel
            &&& s[1].0 == s[0].0.push(literal) && s[1].1+2 == old(h).fuel
            &&& s[2] == (final(h).stack@, final(h).fuel)
        }),
{
    proof {
        let (fs, bytes, files, width, p, pc) = site;
        reveal(procedure::valid_program);
        render::flow::follow(p, fs, bytes, files, width, pc, pc+1);
        render::flow::follow(p, fs, bytes, files, width, pc+1, pc+2);
        render::flow::follow(p, fs, bytes, files, width, pc+2, pc+3);
        assert forall |i: int| pc <= i < pc+3 implies #[trigger] p.emit[i] by {
            assert(i == pc || i == pc+1 || i == pc+2);
            render::flow::emitted(p, fs, bytes, files, width, i);
            ordinary_guard_statement(p, fs, bytes, files, width, i);
        }
    }
    let _ = h.p(operation);
    let ghost read = (h.stack@, h.fuel);
    let _ = h.p(literal);
    let ghost pushed = (h.stack@, h.fuel);
    let _ = h.op(10);
    let ghost observed = seq![read, pushed, (h.stack@, h.fuel)];
    Ghost(observed)
}

#[verifier::spinoff_prover]
pub(super) fn ordinary_width_guard_or_read(
    h: &mut H, Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions, int)>,
)
    requires ({
        let (fs, bytes, files, width, p, pc) = site;
        &&& width < fs.len() && 0 <= pc && pc+1 < fs[width as int].code@.len()
        &&& fs[width as int].code@[pc].kind == Kind::Op(8)
        &&& procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, width, files) && p.at[pc].live
    }),
        old(h).fault == 0 && old(h).stack@.len() == 2 && old(h).fuel >= 4,
    ensures final(h).fault == 0 && old(h).env(final(h)) && final(h).heap@ == old(h).heap@,
        final(h).stack@ == seq![old(h).stack@[0] | old(h).stack@[1]],
        final(h).fuel+4 == old(h).fuel && site.4.at[site.5+1].live,
{
    proof {
        let (fs, bytes, files, width, p, pc) = site;
        reveal(procedure::valid_program);
        render::flow::follow(p, fs, bytes, files, width, pc, pc+1);
        render::flow::emitted(p, fs, bytes, files, width, pc);
        ordinary_guard_statement(p, fs, bytes, files, width, pc);
    }
    let _ = h.op(8);
}

// Evaluate one of the two original width guards using the actual result on H.
#[verifier::spinoff_prover]
pub(super) fn ordinary_width_branch_read(
    h: &mut H, first: bool, Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
) -> (taken: bool)
    requires ({
        let (fs, bytes, files, width, p) = site;
        &&& crate::front_guard::ordinary_width_branch_site(fs, width, first)
        &&& procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, width, files) && p.at[if first { 27int } else { 47int }].live
    }),
        old(h).fault == 0 && old(h).stack@.len() == 1 && old(h).fuel >= 1,
    ensures taken == (old(h).stack@.last() != 0),
        final(h).fault == 0 && final(h).stack@.len() == 0 && final(h).fuel+1 == old(h).fuel,
        old(h).env(final(h)) && final(h).heap == old(h).heap,
        site.4.at[if first { 28int } else { 48int }].live,
        site.4.at[if first { 31int } else { 51int }].live,
{
    proof {
        let (fs, bytes, files, width, p) = site;
        let pc = if first { 27int } else { 47int };
        let target = if first { 31int } else { 51int };
        reveal(procedure::valid_program);
        render::flow::follow(p, fs, bytes, files, width, pc, pc+1);
        render::flow::follow(p, fs, bytes, files, width, pc, target);
        render::flow::emitted(p, fs, bytes, files, width, pc);
        ordinary_guard_statement(p, fs, bytes, files, width, pc);
    }
    h.take() != 0
}

// A width-zero return pushes its original literal and does no H work at Return.
#[verifier::spinoff_prover]
pub(super) fn ordinary_width_zero_return_read(
    h: &mut H, Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions, Positions)>,
)
    requires ({
        let (fs, bytes, files, row, width, parent, child) = site;
        &&& crate::front_guard::ordinary_width_zero_return_site(fs, row, width)
        &&& procedure::valid_program(fs, PRIMITIVES@)
        &&& parent.located(fs, bytes, row, files) && parent.at[28].live
        &&& child.located(fs, bytes, width, files) && child.at[4].live
    }),
        old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel > 0,
    ensures final(h).stack@ == seq![0u64] && final(h).fuel+1 == old(h).fuel,
        final(h).fault == 0 && old(h).env(final(h)) && final(h).heap == old(h).heap,
        site.5.at[29].live && site.6.at[5].live,
{
    proof {
        let (fs, bytes, files, row, width, parent, child) = site;
        reveal(procedure::valid_program);
        render::flow::follow(child, fs, bytes, files, width, 4, 5);
        render::flow::emitted(child, fs, bytes, files, width, 4);
        render::flow::emitted(child, fs, bytes, files, width, 5);
        ordinary_guard_statement(child, fs, bytes, files, width, 4);
        ordinary_guard_statement(child, fs, bytes, files, width, 5);
        render::flow::follow(parent, fs, bytes, files, row, 28, 29);
    }
    let _ = h.p(0);
}

// Save the exact width word at the original parse_row Set(7).
#[verifier::spinoff_prover]
pub(super) fn ordinary_row_width_store_read(
    h: &mut H, Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, crate::front_guard::Parser, Positions)>,
) -> (width: u64)
    requires ({
        let (fs, bytes, files, parser, p) = site;
        &&& crate::front_guard::parser_code(fs, bytes, parser) && procedure::valid_program(fs, PRIMITIVES@)
        &&& 30 < fs[parser.row as int].code@.len() <= usize::MAX
        &&& p.located(fs, bytes, parser.row, files) && p.at[29].live
    }),
        old(h).fault == 0 && old(h).stack@.len() == 1 && old(h).fuel > 0,
    ensures width == old(h).stack@.last(), final(h).stack@.len() == 0,
        final(h).fault == 0 && final(h).fuel+1 == old(h).fuel && site.4.at[30].live,
        old(h).env(final(h)) && final(h).heap == old(h).heap,
{
    proof {
        let (fs, bytes, files, parser, p) = site;
        crate::front_guard::ordinary_row_width_code(fs, bytes, parser);
        reveal(procedure::valid_program);
        render::flow::follow(p, fs, bytes, files, parser.row, 29, 30);
        render::flow::emitted(p, fs, bytes, files, parser.row, 29);
        ordinary_guard_statement(p, fs, bytes, files, parser.row, 29);
    }
    h.take()
}

// Push the selected original width literal before restoring the saved row.
#[verifier::spinoff_prover]
pub(super) fn ordinary_width_nonzero_exit_read(
    h: &mut H, result: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions, Positions)>,
)
    requires ({
        let (fs, bytes, files, row, width, parent, child) = site;
        &&& crate::front_guard::ordinary_width_nonzero_exit_site(fs, row, width, result)
        &&& procedure::valid_program(fs, PRIMITIVES@)
        &&& parent.located(fs, bytes, row, files) && parent.at[28].live
        &&& child.located(fs, bytes, width, files)
        &&& child.at[crate::front_guard::ordinary_width_nonzero_exit_pc(result)].live
    }),
        old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel > 0,
    ensures final(h).stack@ == seq![result] && final(h).fuel+1 == old(h).fuel,
        final(h).fault == 0 && old(h).env(final(h)) && final(h).heap == old(h).heap,
        site.5.at[29].live && site.6.at[crate::front_guard::ordinary_width_nonzero_exit_pc(result)+1].live,
{
    proof {
        let (fs, bytes, files, row, width, parent, child) = site;
        let pc = crate::front_guard::ordinary_width_nonzero_exit_pc(result);
        reveal(procedure::valid_program);
        render::flow::follow(child, fs, bytes, files, width, pc, pc+1);
        render::flow::emitted(child, fs, bytes, files, width, pc);
        render::flow::emitted(child, fs, bytes, files, width, pc+1);
        ordinary_guard_statement(child, fs, bytes, files, width, pc);
        ordinary_guard_statement(child, fs, bytes, files, width, pc+1);
        render::flow::follow(parent, fs, bytes, files, row, 28, 29);
    }
    let _ = h.p(result);
}


// Read the row handle and the original header word before Append.
#[verifier::spinoff_prover]
pub(super) fn ordinary_row_header_arguments_read(
    h: &mut H, table: u64, operation: u64, first: bool,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
)
    requires ({
        let (fs, bytes, files, row, p) = site;
        &&& crate::front_guard::ordinary_row_header_site(fs, row, first)
        &&& procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, row, files) && p.at[if first { 30int } else { 33int }].live
    }),
        old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel >= 2,
    ensures final(h).fault == 0 && old(h).env(final(h)) && final(h).heap == old(h).heap,
        final(h).fuel+2 == old(h).fuel,
        final(h).stack@ == seq![table, if first { operation } else { 0u64 }],
        site.4.at[if first { 32int } else { 35int }].live,
{
    proof {
        let (fs, bytes, files, row, p) = site;
        let pc = if first { 30int } else { 33int };
        reveal(procedure::valid_program);
        render::flow::follow(p, fs, bytes, files, row, pc, pc+1);
        render::flow::follow(p, fs, bytes, files, row, pc+1, pc+2);
        render::flow::emitted(p, fs, bytes, files, row, pc);
        render::flow::emitted(p, fs, bytes, files, row, pc+1);
        ordinary_guard_statement(p, fs, bytes, files, row, pc);
        ordinary_guard_statement(p, fs, bytes, files, row, pc+1);
    }
    let _ = h.p(table);
    let _ = h.p(if first { operation } else { 0 });
    proof {
        assert(h.stack@ =~= seq![table, if first { operation } else { 0u64 }]);
    }
}


// Allocate the empty buffer selected by the row's original Op(12) and save its handle.
#[verifier::spinoff_prover]
pub(super) fn ordinary_row_workspace_read(
    h: &mut H,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
    Ghost(heap): Ghost<crate::mode_heap::ModeHeap>,
) -> (out: (u64, Ghost<crate::mode_heap::ModeHeap>))
    requires ({
        let (fs, bytes, files, row, p) = site;
        &&& crate::front_guard::ordinary_row_workspace_site(fs, row)
        &&& procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, row, files) && p.at[36].live
    }),
        old(h).fault == 0 && old(h).mode == 0 && old(h).table == 0
            && old(h).stack@.len() == 0 && old(h).fuel >= 3,
        heap.valid() && heap.balanced() && heap.kind() == 0 && heap.size() <= crate::buffer_rules::HANDLE_LIMIT,
        heap.active() <= 32_000_000,
        heap.words() == old(h).heap@ && heap.free() == old(h).memory,
    ensures out.0 == heap.size() && final(h).fault == 0 && final(h).stack@.len() == 0,
        final(h).fuel+3 == old(h).fuel && old(h).empty_added(final(h)) && old(h).env(final(h)),
        site.4.at[38].live,
        ({
            let next = out.1@;
            &&& next.valid() && next.balanced() && next.kind() == 0 && next.active() == heap.active()
            &&& next.words() == final(h).heap@ && next.free() == final(h).memory
            &&& heap.text_effect(&next, Seq::empty(), Ok(heap.size() as usize))
        }),
{
    let ghost before = *h;
    proof {
        let (fs, bytes, files, row, p) = site;
        reveal(procedure::valid_program);
        render::flow::follow(p, fs, bytes, files, row, 36, 37);
        render::flow::follow(p, fs, bytes, files, row, 37, 38);
        render::flow::emitted(p, fs, bytes, files, row, 36);
        render::flow::emitted(p, fs, bytes, files, row, 37);
        ordinary_guard_statement(p, fs, bytes, files, row, 36);
        ordinary_guard_statement(p, fs, bytes, files, row, 37);
        crate::buffer_rules::replay_limits();
        assert(h.heap@.len() == heap.size());
        assert(1 <= h.heap@.len() <= 2_000_000);
        assert(h.admissible());
    }
    let _ = h.op(12);
    let ghost opened = *h;
    let ghost next = {
        let bytes = Seq::<u8>::empty();
        assert(before.empty_added(&opened));
        assert(opened.heap@[heap.size() as int]@ =~= Seq::new(bytes.len(), |i: int| bytes[i] as u64));
        heap.ordinary_text_heap(opened.heap, opened.memory as usize, bytes)
    };
    let handle = h.take();
    proof {
        relay::stack_fuel_only(&opened, h);
    }
    (handle, Ghost(next))
}


// Tick the original operand loop and save the result of Get9, Push1, Add, Set10.
#[verifier::spinoff_prover]
pub(super) fn ordinary_row_operand_head_read(
    h: &mut H, previous: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
) -> (out: (u64, Ghost<Seq<H>>))
    requires ({
        let (fs, bytes, files, row, p) = site;
        &&& crate::front_guard::ordinary_row_operand_head_site(fs, row)
        &&& procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, row, files) && p.at[38].live
    }),
        previous < u64::MAX, old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel >= 8,
    ensures ({
        let (index, states) = out;
        let s = states@;
        &&& index as int == previous as int+1 && s.len() == 4 && s[3] == *final(h)
        &&& s[0].fuel+2 == old(h).fuel && s[1].fuel+3 == old(h).fuel
        &&& s[2].fuel+7 == old(h).fuel && s[3].fuel+8 == old(h).fuel
        &&& s[2].stack@ == seq![index]
        &&& word_result(0, previous, 1, s[2].stack@.last())
        &&& final(h).fault == 0 && final(h).stack@.len() == 0 && final(h).fuel+8 == old(h).fuel
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && site.4.at[43].live
    }),
{
    proof {
        let (fs, bytes, files, row, p) = site;
        reveal(procedure::valid_program);
        render::flow::follow(p, fs, bytes, files, row, 38, 39);
        render::flow::follow(p, fs, bytes, files, row, 39, 40);
        render::flow::follow(p, fs, bytes, files, row, 40, 41);
        render::flow::follow(p, fs, bytes, files, row, 41, 42);
        render::flow::follow(p, fs, bytes, files, row, 42, 43);
        assert forall |i: int| 38 <= i < 43 implies #[trigger] p.emit[i] by {
            render::flow::emitted(p, fs, bytes, files, row, i);
            ordinary_guard_statement(p, fs, bytes, files, row, i);
        }
    }
    let _ = h.tick();
    let mut index = previous;
    let Ghost(states) = ordinary_cursor_increment(h, &mut index);
    proof {
        assert(word_result(0, previous, 1, states[2].stack@.last()));
    }
    (index, Ghost(states))
}


// Materialize the original invalid-operand prefix and save its actual handle.
#[verifier::spinoff_prover]
pub(super) fn ordinary_operand_message_text_read(
    h: &mut H, compiler: &[u8], start: usize, end: usize,
    Ghost(site): Ghost<(Seq<Function>, Output, usize, Positions)>,
    Ghost(heap): Ghost<crate::mode_heap::ModeHeap>,
) -> (out: (u64, Ghost<crate::mode_heap::ModeHeap>))
    requires ({
        let (fs, files, row, p) = site;
        &&& crate::front_guard::ordinary_operand_message_site(fs, compiler@, row, start, end)
        &&& procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, compiler@, row, files) && p.at[43].live
    }),
        start <= end <= compiler.len(),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).stack@.len() == 0,
        old(h).memory >= 128 && old(h).fuel >= 2,
        heap.valid() && heap.balanced() && heap.kind() == 0 && heap.size() <= crate::buffer_rules::HANDLE_LIMIT,
        heap.active()+16 <= 32_000_000 && heap.words() == old(h).heap@ && heap.free() == old(h).memory,
    ensures out.0 == heap.size() && final(h).fault == 0 && final(h).stack@.len() == 0,
        final(h).fuel+2 == old(h).fuel && final(h).memory+128 == old(h).memory,
        final(h).mode == 0 && final(h).table == 0 && final(h).files == old(h).files
            && final(h).name == old(h).name && final(h).budget == old(h).budget
            && final(h).bytes == old(h).bytes && final(h).pending == old(h).pending,
        site.3.at[45].live,
        ({
            let next = out.1@;
            let literal = compiler@.subrange(start as int, end as int);
            &&& next.valid() && next.balanced() && next.kind() == 0
            &&& next.words() == final(h).heap@ && next.free() == final(h).memory
            &&& heap.text_effect(&next, literal, Ok(heap.size() as usize))
        }),
{
    proof {
        let (fs, files, row, p) = site;
        reveal(procedure::valid_program);
        render::flow::follow(p, fs, compiler@, files, row, 43, 44);
        render::flow::follow(p, fs, compiler@, files, row, 44, 45);
        render::flow::emitted(p, fs, compiler@, files, row, 43);
        render::flow::emitted(p, fs, compiler@, files, row, 44);
        ordinary_guard_statement(p, fs, compiler@, files, row, 43);
        ordinary_guard_statement(p, fs, compiler@, files, row, 44);
        crate::buffer_rules::byte_units();
        assert(h.heap@.len() == heap.size());
        assert(1 <= h.heap@.len() <= 2_000_000);
        assert(h.admissible());
    }
    let _ = h.text(&compiler[start..end]);
    let ghost opened = *h;
    let ghost next = {
        let literal = compiler@.subrange(start as int, end as int);
        assert(opened.heap@[heap.size() as int]@ =~= Seq::new(literal.len(), |i: int| literal[i] as u64));
        heap.ordinary_text_heap(opened.heap, opened.memory as usize, literal)
    };
    let handle = h.take();
    proof {
        relay::stack_fuel_only(&opened, h);
    }
    (handle, Ghost(next))
}


// Save and reload the word returned by the original lookup call.
#[verifier::spinoff_prover]
pub(super) fn ordinary_row_name_result_read(
    h: &mut H, Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
) -> (stored: Ghost<u64>)
    requires ({
        let (fs, bytes, files, row, p) = site;
        &&& crate::front_guard::parse_write_code(fs, row) && crate::front_guard::lookup_body(fs, row)
        &&& crate::front_guard::operation_site(fs[row as int].code@)
        &&& procedure::valid_program(fs, PRIMITIVES@) && 20 < fs[row as int].code@.len() <= usize::MAX
        &&& fs[row as int].code@[19].kind == Kind::Local(crate::control::Local::Get(6))
        &&& p.located(fs, bytes, row, files) && p.at[18].live
    }),
    old(h).fault == 0 && old(h).stack@.len() == 1 && old(h).fuel >= 2,
    ensures stored@+1 == old(h).fuel && final(h).fuel+1 == stored@,
        final(h).stack@ == old(h).stack@ && final(h).fault == 0,
        old(h).env(final(h)) && final(h).heap == old(h).heap && final(h).heap@ == old(h).heap@,
        site.4.at[20].live,
{
    proof {
        let (fs, bytes, files, row, p) = site;
        crate::front_guard::ordinary_row_name_result_code(fs, row);
        render::flow::follow(p, fs, bytes, files, row, 18, 19);
        render::flow::follow(p, fs, bytes, files, row, 19, 20);
        render::flow::emitted(p, fs, bytes, files, row, 18);
        ordinary_guard_statement(p, fs, bytes, files, row, 18);
        render::flow::emitted(p, fs, bytes, files, row, 19);
        ordinary_guard_statement(p, fs, bytes, files, row, 19);
    }
    let word = h.take();
    let ghost stored = h.fuel;
    let _ = h.p(word);
    assert(h.stack@ =~= old(h).stack@);
    Ghost(stored)
}

// Take a callee's three parameters and retain the suspended caller's stack prefix.
#[verifier::spinoff_prover]
fn ordinary_three_call_takes(
    h: &mut H,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
) -> (out: [u64; 3])
    requires ({
        let (fs, bytes, files, id, child) = site;
        &&& id < fs.len() && fs[id as int].args == 3 && 3 <= fs[id as int].slots
        &&& child.located(fs, bytes, id, files)
    }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        3 <= old(h).stack@.len() && 3 <= old(h).fuel <= usize::MAX,
    ensures out@ == old(h).stack@.skip(old(h).stack@.len()-3),
        final(h).stack@ == old(h).stack@.take(old(h).stack@.len()-3),
        final(h).fuel+3 == old(h).fuel && final(h).fault == 0,
        old(h).env(final(h)) && final(h).heap == old(h).heap,
        site.4.at[0].live,
{
    proof {
        let (fs, bytes, files, id, child) = site;
        let fuel = h.fuel as usize;
        render::entry_step(child, fs, bytes, files, id, h.stack@, fuel, 0);
        render::entry_step(child, fs, bytes, files, id, h.stack@, fuel, 1);
        render::entry_step(child, fs, bytes, files, id, h.stack@, fuel, 2);
    }
    let last = h.take();
    let middle = h.take();
    let first = h.take();
    let out = [first, middle, last];
    proof {
        let stack = old(h).stack@;
        let base = stack.len()-3;
        assert(h.stack@ =~= stack.take(base));
        assert(out@ =~= stack.skip(base));
    }
    out
}

// Enter the original between child while keeping width's accumulated operand.
#[verifier::spinoff_prover]
pub(super) fn ordinary_width_between_call_read(
    h: &mut H,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, crate::front_guard::Parser, Positions, Positions)>,
    Ghost(pc): Ghost<usize>,
) -> (out: [u64; 3])
    requires ({
        let (fs, bytes, files, parser, p, child) = site;
        &&& crate::front_guard::parser_code(fs, bytes, parser) && procedure::valid_program(fs, PRIMITIVES@)
        &&& parser.width < fs.len()
        &&& matches!(pc, 17 | 34) && pc+1 < fs[parser.width as int].code@.len()
        &&& fs[parser.width as int].code@[pc as int].kind == Kind::Call(parser.between)
        &&& p.located(fs, bytes, parser.width, files) && p.at[pc as int].live
        &&& child.located(fs, bytes, parser.between, files)
    }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == (if pc == 17 { 4nat } else { 3nat }),
        3 <= old(h).fuel <= usize::MAX,
    ensures out@ == old(h).stack@.skip(old(h).stack@.len()-3),
        final(h).stack@ == old(h).stack@.take(old(h).stack@.len()-3),
        final(h).fuel+3 == old(h).fuel && final(h).fault == 0,
        old(h).env(final(h)) && final(h).heap == old(h).heap,
        site.4.at[pc as int + 1].live && site.5.at[0].live,
{
    let ghost (fs, bytes, files, parser, p, child) = site;
    proof {
        crate::front_guard::ordinary_width_between_code(fs, bytes, parser);
        render::flow::follow(p, fs, bytes, files, parser.width, pc as int, pc as int+1);
        render::flow::emitted(p, fs, bytes, files, parser.width, pc as int);
        ordinary_guard_statement(p, fs, bytes, files, parser.width, pc as int);
    }
    ordinary_three_call_takes(h, Ghost((fs, bytes, files, parser.between, child)))
}

// Consume the arguments at the original lookup entry on the same receiver.
#[verifier::spinoff_prover]
pub(super) fn ordinary_operation_call_enter(
    h: &mut H,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions, Positions)>,
) -> (out: [u64; 3])
    requires ({
        let (fs, bytes, files, row, lookup, p, child) = site;
        &&& lookup < row < fs.len() && 17 < fs[row as int].code@.len()
        &&& fs[row as int].code@[17].kind == Kind::Call(lookup)
        &&& fs[lookup as int].args == 3 && fs[lookup as int].slots == 6
        &&& procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, row, files) && p.at[17].live
        &&& child.located(fs, bytes, lookup, files)
    }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 3 && 3 <= old(h).fuel <= usize::MAX,
    ensures out@ == old(h).stack@ && final(h).stack@.len() == 0,
        final(h).fuel+3 == old(h).fuel && final(h).fault == 0,
        old(h).env(final(h)) && final(h).heap == old(h).heap,
        render::entry_slots(site.0[site.4 as int], old(h).stack@, 3) ==
            out@ + seq![0u64, 0u64, 0u64],
        site.6.at[0].live,
{
    proof {
        let (fs, bytes, files, row, _, p, _) = site;
        render::flow::emitted(p, fs, bytes, files, row, 17);
        ordinary_guard_statement(p, fs, bytes, files, row, 17);
    }
    let ghost (fs, bytes, files, _, lookup, _, child) = site;
    let out = ordinary_three_call_takes(h, Ghost((fs, bytes, files, lookup, child)));
    proof {
        assert(old(h).stack@.skip(0) =~= old(h).stack@);
        assert(ext_equal(out@, old(h).stack@));
        assert(ext_equal(render::entry_slots(site.0[site.4 as int], old(h).stack@, 3),
            out@ + seq![0u64, 0u64, 0u64]));
    }
    out
}

// Execute the generated Get(6) and the width function's single parameter take.
#[verifier::spinoff_prover]
pub(super) fn ordinary_row_width_call_read(
    h: &mut H, operation: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, crate::front_guard::Parser, Positions, Positions)>,
) -> (out: u64)
    requires ({
        let (fs, bytes, files, parser, p, child) = site;
        &&& crate::front_guard::parser_code(fs, bytes, parser)
        &&& procedure::valid_program(fs, PRIMITIVES@)
        &&& fs[parser.row as int].code@.len() <= usize::MAX
        &&& p.located(fs, bytes, parser.row, files) && p.at[27].live
        &&& child.located(fs, bytes, parser.width, files)
    }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && 2 <= old(h).fuel <= usize::MAX,
    ensures out == operation && final(h).stack@.len() == 0,
        final(h).fuel+2 == old(h).fuel && final(h).fault == 0,
        old(h).env(final(h)) && final(h).heap == old(h).heap,
        site.4.at[28].live && site.5.at[0].live,
{
    proof {
        let (fs, bytes, files, parser, p, _) = site;
        crate::front_guard::ordinary_row_width_code(fs, bytes, parser);
        render::flow::follow(p, fs, bytes, files, parser.row, 27, 28);
        render::flow::emitted(p, fs, bytes, files, parser.row, 27);
        ordinary_guard_statement(p, fs, bytes, files, parser.row, 27);
    }
    h.p(operation);
    proof {
        let (fs, bytes, files, parser, p, child) = site;
        render::flow::emitted(p, fs, bytes, files, parser.row, 28);
        ordinary_guard_statement(p, fs, bytes, files, parser.row, 28);
        render::entry_step(child, fs, bytes, files, parser.width, h.stack@, h.fuel as usize, 0);
    }
    h.take()
}

// Measure the original lookup's first branch on the active child receiver.
#[verifier::spinoff_prover]
pub(super) fn ordinary_lookup_first_branch_read(
    h: &mut H, word: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions)>,
) -> (out: ((u64, bool), Ghost<Seq<(Seq<u64>, u64)>>))
    requires ({
        let (fs, bytes, files, row, lookup, p) = site;
        &&& lookup < row < fs.len() && 17 < fs[row as int].code@.len()
        &&& fs[row as int].code@[17].kind == Kind::Call(lookup)
        &&& crate::front_guard::lookup_body(fs, row) && procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, lookup, files) && p.at[0].live
    }),
    old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
    old(h).stack@.len() == 0 && old(h).fuel >= 12,
    old(h).valid(word) && !crate::buffer_rules::is_stream_spec(0, word),
    ensures ({
        let ((length, short), observed) = out;
        let steps = observed@;
        let fuel = old(h).fuel;
        &&& length == old(h).heap@[word as int]@.len() && short == (length < 2)
        &&& steps.len() == 7
        &&& steps[0].0 == seq![word] && steps[0].1+1 == fuel
        &&& steps[1].0 == seq![length] && steps[1].1+4 == fuel
        &&& steps[2].0.len() == 0 && steps[2].1+5 == fuel
        &&& steps[3].0 == seq![length] && steps[3].1+6 == fuel
        &&& steps[4].0 == seq![length, 2u64] && steps[4].1+7 == fuel
        &&& steps[5].0 == seq![short as u64] && steps[5].1+11 == fuel
        &&& steps[6] == (final(h).stack@, final(h).fuel)
        &&& final(h).stack@.len() == 0 && final(h).fuel+12 == fuel
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0
        &&& site.5.at[if short { 7int } else { 10 }].live
    }),
{
    proof {
        let (fs, bytes, files, row, lookup, p) = site;
        crate::front_guard::ordinary_lookup_first_branch_code(fs, row, lookup);
        render::flow::follow(p, fs, bytes, files, lookup, 0, 1);
        render::flow::follow(p, fs, bytes, files, lookup, 1, 2);
        render::flow::follow(p, fs, bytes, files, lookup, 2, 3);
        render::flow::follow(p, fs, bytes, files, lookup, 3, 4);
        render::flow::follow(p, fs, bytes, files, lookup, 4, 5);
        render::flow::follow(p, fs, bytes, files, lookup, 5, 6);
        render::flow::follow(p, fs, bytes, files, lookup, 6, 7);
        render::flow::follow(p, fs, bytes, files, lookup, 6, 10);
        assert forall |pc: int| 0 <= pc <= 6 implies #[trigger] p.emit[pc] by {
            assert(pc == 0 || pc == 1 || pc == 2 || pc == 3 || pc == 4 || pc == 5 || pc == 6);
            render::flow::emitted(p, fs, bytes, files, lookup, pc);
            ordinary_guard_statement(p, fs, bytes, files, lookup, pc);
        }
        crate::audit_rules::numeric_row(11);
        crate::buffer_rules::byte_units();
    }
    let _ = h.p(word);
    let ghost loaded = (h.stack@, h.fuel);
    proof {
        assert(h.ordinary_len_input());
        assert(h.view_cells(word) == old(h).heap@[word as int]@);
    }
    let _ = h.op(13);
    let ghost measured = (h.stack@, h.fuel);
    let length = h.take();
    let ghost stored = (h.stack@, h.fuel);
    let _ = h.p(length);
    let ghost size = (h.stack@, h.fuel);
    let _ = h.p(2);
    let ghost args = (h.stack@, h.fuel);
    let _ = h.op(11);
    let ghost test = (h.stack@, h.fuel);
    let short = h.take() != 0;
    let ghost steps = seq![loaded, measured, stored, size, args, test, (h.stack@, h.fuel)];
    ((length, short), Ghost(steps))
}

// The short lookup emits a single push followed by an explicit return.
#[verifier::spinoff_prover]
pub(super) fn ordinary_lookup_short_return_read(
    h: &mut H,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions, Positions)>,
)
    requires ({
        let (fs, bytes, files, row, lookup, p, child) = site;
        &&& lookup < row < fs.len() && 18 < fs[row as int].code@.len()
        &&& fs[row as int].code@[17].kind == Kind::Call(lookup)
        &&& crate::front_guard::lookup_body(fs, row)
        &&& crate::front_guard::operation_site(fs[row as int].code@)
        &&& procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, row, files) && p.at[17].live
        &&& child.located(fs, bytes, lookup, files) && child.at[7].live
    }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).fuel > 0,
    ensures final(h).stack@ == seq![0u64] && final(h).fuel+1 == old(h).fuel,
        final(h).fault == 0 && old(h).env(final(h)) && final(h).heap == old(h).heap,
        site.5.at[18].live && site.6.at[8].live,
{
    proof {
        let (fs, bytes, files, row, lookup, p, child) = site;
        crate::front_guard::ordinary_lookup_short_return_code(fs, row, lookup);
        render::flow::follow(child, fs, bytes, files, lookup, 7, 8);
        render::flow::emitted(child, fs, bytes, files, lookup, 7);
        render::flow::emitted(child, fs, bytes, files, lookup, 8);
        ordinary_guard_statement(child, fs, bytes, files, lookup, 7);
        ordinary_guard_statement(child, fs, bytes, files, lookup, 8);
        render::flow::follow(p, fs, bytes, files, row, 17, 18);
    }
    let _ = h.p(0);
}

// Finish closes the generated function. Only the literal push charges H.
#[verifier::spinoff_prover]
pub(super) fn ordinary_lookup_zero_return_read(
    h: &mut H,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions, Positions)>,
)
    requires ({
        let (fs, bytes, files, row, lookup, p, child) = site;
        &&& lookup < row < fs.len() && 18 < fs[row as int].code@.len()
        &&& fs[row as int].code@[17].kind == Kind::Call(lookup)
        &&& crate::front_guard::lookup_body(fs, row)
        &&& crate::front_guard::operation_site(fs[row as int].code@)
        &&& procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, row, files) && p.at[17].live
        &&& child.located(fs, bytes, lookup, files) && child.at[48].live
    }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).fuel > 0,
    ensures final(h).stack@ == seq![0u64] && final(h).fuel+1 == old(h).fuel,
        final(h).fault == 0 && old(h).env(final(h)) && final(h).heap == old(h).heap,
        site.5.at[18].live && site.6.at[49].live,
{
    proof {
        let (fs, bytes, files, row, lookup, p, child) = site;
        crate::front_guard::ordinary_lookup_zero_return_code(fs, row, lookup);
        render::flow::follow(child, fs, bytes, files, lookup, 48, 49);
        render::flow::emitted(child, fs, bytes, files, lookup, 48);
        render::flow::emitted(child, fs, bytes, files, lookup, 49);
        ordinary_guard_statement(child, fs, bytes, files, lookup, 48);
        ordinary_guard_statement(child, fs, bytes, files, lookup, 49);
        render::flow::follow(p, fs, bytes, files, row, 17, 18);
    }
    let _ = h.p(0);
}

// Get(5) pushes the selected operation before the generated return.
#[verifier::spinoff_prover]
pub(super) fn ordinary_lookup_match_return_read(
    h: &mut H, hit: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions, Positions)>,
)
    requires ({
        let (fs, bytes, files, row, lookup, p, child) = site;
        &&& lookup < row < fs.len() && 18 < fs[row as int].code@.len()
        &&& fs[row as int].code@[17].kind == Kind::Call(lookup)
        &&& crate::front_guard::lookup_body(fs, row)
        &&& crate::front_guard::operation_site(fs[row as int].code@)
        &&& procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, row, files) && p.at[17].live
        &&& child.located(fs, bytes, lookup, files) && child.at[44].live
    }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).fuel > 0,
    ensures final(h).stack@ == seq![hit] && final(h).fuel+1 == old(h).fuel,
        final(h).fault == 0 && old(h).env(final(h)) && final(h).heap == old(h).heap,
        site.5.at[18].live && site.6.at[45].live,
{
    proof {
        let (fs, bytes, files, row, lookup, p, child) = site;
        crate::front_guard::ordinary_lookup_match_return_code(fs, row, lookup);
        render::flow::follow(child, fs, bytes, files, lookup, 44, 45);
        render::flow::emitted(child, fs, bytes, files, lookup, 44);
        render::flow::emitted(child, fs, bytes, files, lookup, 45);
        ordinary_guard_statement(child, fs, bytes, files, lookup, 44);
        ordinary_guard_statement(child, fs, bytes, files, lookup, 45);
        render::flow::follow(p, fs, bytes, files, row, 17, 18);
    }
    let _ = h.p(hit);
}

// Take the original word handle from slot 2 and read its first cell.
#[verifier::spinoff_prover]
pub(super) fn ordinary_lookup_long_first_read(
    h: &mut H, word: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions)>,
) -> (out: (u64, Ghost<Seq<(Seq<u64>, u64)>>))
    requires ({
        let (fs, bytes, files, row, lookup, p) = site;
        &&& lookup < row < fs.len() && 17 < fs[row as int].code@.len()
        &&& fs[row as int].code@[17].kind == Kind::Call(lookup)
        &&& crate::front_guard::lookup_body(fs, row) && procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, lookup, files) && p.at[10].live
    }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).fuel >= 6,
        old(h).valid(word) && !crate::buffer_rules::is_stream_spec(0, word),
        2 <= old(h).heap@[word as int]@.len(),
    ensures ({
        let (first, receipts) = out;
        let steps = receipts@;
        &&& first == old(h).heap@[word as int]@[0]
        &&& steps.len() == 3 && steps[0].0 == seq![word] && steps[0].1+1 == old(h).fuel
        &&& steps[1].0 == seq![word, 0u64] && steps[1].1+2 == old(h).fuel
        &&& steps[2] == (final(h).stack@, final(h).fuel)
        &&& final(h).stack@ == seq![first] && final(h).fuel+6 == old(h).fuel
        &&& final(h).fault == 0 && old(h).env(final(h)) && final(h).heap@ == old(h).heap@
        &&& site.5.at[13].live
    }),
{
    proof {
        let (fs, bytes, files, row, lookup, p) = site;
        crate::front_guard::ordinary_lookup_long_first_code(fs, row, lookup);
        render::flow::follow(p, fs, bytes, files, lookup, 10, 11);
        render::flow::follow(p, fs, bytes, files, lookup, 11, 12);
        render::flow::follow(p, fs, bytes, files, lookup, 12, 13);
        assert forall |pc: int| 10 <= pc < 13 implies #[trigger] p.emit[pc] by {
            assert(pc == 10 || pc == 11 || pc == 12);
            render::flow::emitted(p, fs, bytes, files, lookup, pc);
            ordinary_guard_statement(p, fs, bytes, files, lookup, pc);
        }
    }
    let _ = h.p(word);
    let ghost loaded = (h.stack@, h.fuel);
    let _ = h.p(0);
    let ghost at = (h.stack@, h.fuel);
    proof {
        assert(h.view_cells(word) == old(h).heap@[word as int]@);
        assert(h.ordinary_at_input());
    }
    let _ = h.op(14);
    let first = h.stack[0];
    let ghost steps = seq![loaded, at, (h.stack@, h.fuel)];
    (first, Ghost(steps))
}

// Execute the two original arithmetic statements on the same word stack.
#[verifier::spinoff_prover]
pub(super) fn ordinary_lookup_slot_prefix_run(
    h: &mut H, first: u64, length: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions)>,
) -> (out: Ghost<Seq<(Seq<u64>, u64)>>)
    requires ({
        let (fs, bytes, files, row, lookup, p) = site;
        &&& lookup < row < fs.len() && 17 < fs[row as int].code@.len()
        &&& fs[row as int].code@[17].kind == Kind::Call(lookup)
        &&& crate::front_guard::lookup_body(fs, row) && procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, lookup, files) && p.at[13].live
    }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@ == seq![first] && old(h).fuel >= 10,
    ensures ({
        let steps = out@;
        &&& steps.len() == 4
        &&& steps[0].0 == seq![first, length] && steps[0].1+1 == old(h).fuel
        &&& steps[1].0 == seq![first, length, 12u64] && steps[1].1+2 == old(h).fuel
        &&& steps[2].0.len() == 2 && steps[2].0[0] == first && steps[2].1+6 == old(h).fuel
        &&& crate::audit_rules::word_result(2, length, 12, steps[2].0[1])
        &&& steps[3] == (final(h).stack@, final(h).fuel)
        &&& steps[3].0.len() == 1 && steps[3].1+10 == old(h).fuel
        &&& crate::audit_rules::word_result(0, first, steps[2].0[1], steps[3].0[0])
        &&& final(h).fault == 0 && old(h).env(final(h)) && final(h).heap@ == old(h).heap@
        &&& site.5.at[17].live
    }),
{
    proof {
        let (fs, bytes, files, row, lookup, p) = site;
        crate::front_guard::ordinary_lookup_slot_prefix_code(fs, row, lookup);
        render::flow::follow(p, fs, bytes, files, lookup, 13, 14);
        render::flow::follow(p, fs, bytes, files, lookup, 14, 15);
        render::flow::follow(p, fs, bytes, files, lookup, 15, 16);
        render::flow::follow(p, fs, bytes, files, lookup, 16, 17);
        assert forall |pc: int| 13 <= pc < 17 implies #[trigger] p.emit[pc] by {
            assert(pc == 13 || pc == 14 || pc == 15 || pc == 16);
            render::flow::emitted(p, fs, bytes, files, lookup, pc);
            ordinary_guard_statement(p, fs, bytes, files, lookup, pc);
        }
    }
    let _ = h.p(length);
    let ghost loaded = (h.stack@, h.fuel);
    let _ = h.p(12);
    let ghost args = (h.stack@, h.fuel);
    let _ = h.op(2);
    let ghost product = (h.stack@, h.fuel);
    proof { assert(args.0.take(1) =~= seq![first]); }
    let _ = h.op(0);
    let ghost steps = seq![loaded, args, product, (h.stack@, h.fuel)];
    Ghost(steps)
}

// Execute the length-minus-one read of the same word on the active receiver.
#[verifier::spinoff_prover]
pub(super) fn ordinary_lookup_tail_cell_read(
    h: &mut H, sum: u64, word: u64, size: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions)>,
) -> (out: (u64, Ghost<Seq<(Seq<u64>, u64)>>))
    requires ({
        let (fs, bytes, files, row, lookup, p) = site;
        &&& lookup < row < fs.len() && 17 < fs[row as int].code@.len()
        &&& fs[row as int].code@[17].kind == Kind::Call(lookup)
        &&& crate::front_guard::lookup_body(fs, row) && procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, lookup, files) && p.at[17].live
    }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@ == seq![sum] && old(h).fuel >= 11,
        old(h).valid(word) && !crate::buffer_rules::is_stream_spec(0, word),
        2 <= size <= usize::MAX && size == old(h).heap@[word as int]@.len(),
    ensures ({
        let (tail, receipt) = out;
        let steps = receipt@;
        &&& tail == old(h).heap@[word as int]@.last()
        &&& steps.len() == 5
        &&& steps[0].0 == seq![sum, word] && steps[0].1+1 == old(h).fuel
        &&& steps[1].0 == seq![sum, word, size] && steps[1].1+2 == old(h).fuel
        &&& steps[2].0 == seq![sum, word, size, 1u64] && steps[2].1+3 == old(h).fuel
        &&& steps[3].0 == seq![sum, word, (size-1) as u64] && steps[3].1+7 == old(h).fuel
        &&& steps[4] == (final(h).stack@, final(h).fuel)
        &&& final(h).stack@ == seq![sum, tail] && final(h).fuel+11 == old(h).fuel
        &&& final(h).fault == 0 && old(h).env(final(h)) && final(h).heap@ == old(h).heap@
        &&& site.5.at[22].live
    }),
{
    proof {
        let (fs, bytes, files, row, lookup, p) = site;
        crate::front_guard::ordinary_lookup_tail_cell_code(fs, row, lookup);
        render::flow::follow(p, fs, bytes, files, lookup, 17, 18);
        render::flow::follow(p, fs, bytes, files, lookup, 18, 19);
        render::flow::follow(p, fs, bytes, files, lookup, 19, 20);
        render::flow::follow(p, fs, bytes, files, lookup, 20, 21);
        render::flow::follow(p, fs, bytes, files, lookup, 21, 22);
        assert forall |pc: int| 17 <= pc < 22 implies #[trigger] p.emit[pc] by {
            assert(pc == 17 || pc == 18 || pc == 19 || pc == 20 || pc == 21);
            render::flow::emitted(p, fs, bytes, files, lookup, pc);
            ordinary_guard_statement(p, fs, bytes, files, lookup, pc);
        }
    }
    let _ = h.p(word);
    let ghost loaded = (h.stack@, h.fuel);
    let _ = h.p(size);
    let ghost len = (h.stack@, h.fuel);
    let _ = h.p(1);
    let ghost args = (h.stack@, h.fuel);
    let _ = h.op(1);
    let ghost index = (h.stack@, h.fuel);
    proof {
        assert((size as int-1) % 0x10000000000000000 == size as int-1);
        assert(index.0 =~= seq![sum, word, (size-1) as u64]);
        assert(h.view_cells(word) == old(h).heap@[word as int]@);
        assert(h.ordinary_at_input());
    }
    let _ = h.op(14);
    let tail = h.stack[1];
    let ghost steps = seq![loaded, len, args, index, (h.stack@, h.fuel)];
    (tail, Ghost(steps))
}

// Carry out the original shift, subtract, mask and local store.
#[verifier::spinoff_prover]
pub(super) fn ordinary_lookup_slot_store_run(
    h: &mut H, sum: u64, tail: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions)>,
) -> (out: (u64, Ghost<Seq<(Seq<u64>, u64)>>))
    requires ({
        let (fs, bytes, files, row, lookup, p) = site;
        &&& lookup < row < fs.len() && 17 < fs[row as int].code@.len()
        &&& fs[row as int].code@[17].kind == Kind::Call(lookup)
        &&& crate::front_guard::lookup_body(fs, row) && procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, lookup, files) && p.at[22].live
    }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@ == seq![sum, tail] && old(h).fuel >= 15,
    ensures ({
        let (slot, receipt) = out;
        let steps = receipt@;
        let shifted = tail << 4u64;
        &&& steps.len() == 6
        &&& steps[0].0 == seq![sum, tail, 4u64] && steps[0].1+1 == old(h).fuel
        &&& steps[1].0 == seq![sum, shifted] && steps[1].1+5 == old(h).fuel
        &&& steps[2].0.len() == 1 && steps[2].1+9 == old(h).fuel
        &&& crate::audit_rules::word_result(1, sum, shifted, steps[2].0[0])
        &&& steps[3].0 == seq![steps[2].0[0], 63u64] && steps[3].1+10 == old(h).fuel
        &&& steps[4].0 == seq![slot] && slot == steps[2].0[0] & 63u64 && steps[4].1+14 == old(h).fuel
        &&& steps[5] == (final(h).stack@, final(h).fuel)
        &&& final(h).stack@.len() == 0 && final(h).fuel+15 == old(h).fuel
        &&& final(h).fault == 0 && old(h).env(final(h)) && final(h).heap@ == old(h).heap@
        &&& site.5.at[28].live
    }),
{
    proof {
        let (fs, bytes, files, row, lookup, p) = site;
        crate::front_guard::ordinary_lookup_slot_store_code(fs, row, lookup);
        render::flow::follow(p, fs, bytes, files, lookup, 22, 23);
        render::flow::follow(p, fs, bytes, files, lookup, 23, 24);
        render::flow::follow(p, fs, bytes, files, lookup, 24, 25);
        render::flow::follow(p, fs, bytes, files, lookup, 25, 26);
        render::flow::follow(p, fs, bytes, files, lookup, 26, 27);
        render::flow::follow(p, fs, bytes, files, lookup, 27, 28);
        assert forall |pc: int| 22 <= pc < 28 implies #[trigger] p.emit[pc] by {
            assert(pc == 22 || pc == 23 || pc == 24 || pc == 25 || pc == 26 || pc == 27);
            render::flow::emitted(p, fs, bytes, files, lookup, pc);
            ordinary_guard_statement(p, fs, bytes, files, lookup, pc);
        }
    }
    let _ = h.p(4);
    let ghost shift_args = (h.stack@, h.fuel);
    let _ = h.op(5);
    let ghost shifted = (h.stack@, h.fuel);
    proof { assert(shift_args.0.take(1) =~= seq![sum]); }
    let _ = h.op(1);
    let ghost difference = (h.stack@, h.fuel);
    let _ = h.p(63);
    let ghost mask_args = (h.stack@, h.fuel);
    let _ = h.op(7);
    let ghost masked = (h.stack@, h.fuel);
    let slot = h.take();
    let ghost steps = seq![shift_args, shifted, difference, mask_args, masked, (h.stack@, h.fuel)];
    (slot, Ghost(steps))
}

// Read the encoded candidate using the table and slot from this invocation.
#[verifier::spinoff_prover]
pub(super) fn ordinary_lookup_index_read(
    h: &mut H, table: u64, slot: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions)>,
) -> (out: (u64, Ghost<Seq<(Seq<u64>, u64)>>))
    requires ({
        let (fs, bytes, files, row, lookup, p) = site;
        &&& lookup < row < fs.len() && 17 < fs[row as int].code@.len()
        &&& fs[row as int].code@[17].kind == Kind::Call(lookup)
        &&& crate::front_guard::lookup_body(fs, row) && procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, lookup, files) && p.at[28].live
    }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).fuel >= 6,
        old(h).valid(table) && !crate::buffer_rules::is_stream_spec(0, table),
        old(h).heap@[table as int]@.len() == 64, slot < 64,
    ensures ({
        let (candidate, receipts) = out;
        let steps = receipts@;
        &&& candidate == old(h).heap@[table as int]@[slot as int]
        &&& steps.len() == 3 && steps[0].0 == seq![table] && steps[0].1+1 == old(h).fuel
        &&& steps[1].0 == seq![table, slot] && steps[1].1+2 == old(h).fuel
        &&& steps[2] == (final(h).stack@, final(h).fuel)
        &&& final(h).stack@ == seq![candidate] && final(h).fuel+6 == old(h).fuel
        &&& final(h).fault == 0 && old(h).env(final(h)) && final(h).heap@ == old(h).heap@
        &&& site.5.at[31].live
    }),
{
    proof {
        let (fs, bytes, files, row, lookup, p) = site;
        crate::front_guard::ordinary_lookup_index_read_code(fs, row, lookup);
        render::flow::follow(p, fs, bytes, files, lookup, 28, 29);
        render::flow::follow(p, fs, bytes, files, lookup, 29, 30);
        render::flow::follow(p, fs, bytes, files, lookup, 30, 31);
        assert forall |pc: int| 28 <= pc < 31 implies #[trigger] p.emit[pc] by {
            assert(pc == 28 || pc == 29 || pc == 30);
            render::flow::emitted(p, fs, bytes, files, lookup, pc);
            ordinary_guard_statement(p, fs, bytes, files, lookup, pc);
        }
    }
    let _ = h.p(table);
    let ghost loaded = (h.stack@, h.fuel);
    let _ = h.p(slot);
    let ghost at = (h.stack@, h.fuel);
    proof {
        assert(h.view_cells(table) == old(h).heap@[table as int]@);
        assert(h.ordinary_at_input());
    }
    let _ = h.op(14);
    let candidate = h.stack[0];
    let ghost steps = seq![loaded, at, (h.stack@, h.fuel)];
    (candidate, Ghost(steps))
}

// Decode the original cell, store the result and test its reloaded value.
#[verifier::spinoff_prover]
pub(super) fn ordinary_lookup_hit_branch_run(
    h: &mut H, raw: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions)>,
) -> (out: ((u64, bool), Ghost<Seq<(Seq<u64>, u64)>>))
    requires ({
        let (fs, bytes, files, row, lookup, p) = site;
        &&& lookup < row < fs.len() && 17 < fs[row as int].code@.len()
        &&& fs[row as int].code@[17].kind == Kind::Call(lookup)
        &&& crate::front_guard::lookup_body(fs, row) && procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, lookup, files) && p.at[31].live
    }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@ == seq![raw] && old(h).fuel >= 8,
    ensures ({
        let ((hit, taken), receipt) = out;
        let steps = receipt@;
        &&& hit == raw.wrapping_sub(48) && taken == (hit != 0)
        &&& steps.len() == 5
        &&& steps[0].0 == seq![raw, 48u64] && steps[0].1+1 == old(h).fuel
        &&& steps[1].0 == seq![hit] && steps[1].1+5 == old(h).fuel
        &&& crate::audit_rules::word_result(1, raw, 48, hit)
        &&& steps[2].0.len() == 0 && steps[2].1+6 == old(h).fuel
        &&& steps[3].0 == seq![hit] && steps[3].1+7 == old(h).fuel
        &&& steps[4] == (final(h).stack@, final(h).fuel)
        &&& final(h).stack@.len() == 0 && final(h).fuel+8 == old(h).fuel
        &&& final(h).fault == 0 && old(h).env(final(h)) && final(h).heap@ == old(h).heap@
        &&& site.5.at[if taken { 36 } else { 48 }].live
    }),
{
    proof {
        let (fs, bytes, files, row, lookup, p) = site;
        crate::front_guard::ordinary_lookup_hit_branch_code(fs, row, lookup);
        render::flow::follow(p, fs, bytes, files, lookup, 31, 32);
        render::flow::follow(p, fs, bytes, files, lookup, 32, 33);
        render::flow::follow(p, fs, bytes, files, lookup, 33, 34);
        render::flow::follow(p, fs, bytes, files, lookup, 34, 35);
        render::flow::follow(p, fs, bytes, files, lookup, 35, 36);
        render::flow::follow(p, fs, bytes, files, lookup, 35, 48);
        assert forall |pc: int| 31 <= pc < 36 implies #[trigger] p.emit[pc] by {
            assert(pc == 31 || pc == 32 || pc == 33 || pc == 34 || pc == 35);
            render::flow::emitted(p, fs, bytes, files, lookup, pc);
            ordinary_guard_statement(p, fs, bytes, files, lookup, pc);
        }
    }
    let _ = h.p(48);
    let ghost args = (h.stack@, h.fuel);
    let _ = h.op(1);
    let ghost difference = (h.stack@, h.fuel);
    let hit = h.take();
    let ghost stored = (h.stack@, h.fuel);
    let _ = h.p(hit);
    let ghost loaded = (h.stack@, h.fuel);
    let taken = h.take() != 0;
    let ghost steps = seq![args, difference, stored, loaded, (h.stack@, h.fuel)];
    ((hit, taken), Ghost(steps))
}

// Read the name selected by the actual nonzero lookup candidate.
#[verifier::spinoff_prover]
pub(super) fn ordinary_lookup_name_read(
    h: &mut H, names: u64, hit: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions)>,
) -> (out: (u64, Ghost<Seq<(Seq<u64>, u64)>>))
    requires ({
        let (fs, bytes, files, row, lookup, p) = site;
        &&& lookup < row < fs.len() && 17 < fs[row as int].code@.len()
        &&& fs[row as int].code@[17].kind == Kind::Call(lookup)
        &&& crate::front_guard::lookup_body(fs, row) && procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, lookup, files) && p.at[36].live
    }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).fuel >= 11,
        old(h).valid(names) && !crate::buffer_rules::is_stream_spec(0, names),
        old(h).heap@[names as int]@.len() == 33, 1 <= hit <= 33,
    ensures ({
        let (name, receipt) = out;
        let steps = receipt@;
        &&& name == old(h).heap@[names as int]@[(hit-1) as int]
        &&& steps.len() == 5
        &&& steps[0].0 == seq![names] && steps[0].1+1 == old(h).fuel
        &&& steps[1].0 == seq![names, hit] && steps[1].1+2 == old(h).fuel
        &&& steps[2].0 == seq![names, hit, 1u64] && steps[2].1+3 == old(h).fuel
        &&& steps[3].0 == seq![names, (hit-1) as u64] && steps[3].1+7 == old(h).fuel
        &&& steps[4] == (final(h).stack@, final(h).fuel)
        &&& final(h).stack@ == seq![name] && final(h).fuel+11 == old(h).fuel
        &&& final(h).fault == 0 && old(h).env(final(h)) && final(h).heap@ == old(h).heap@
        &&& site.5.at[41].live
    }),
{
    proof {
        let (fs, bytes, files, row, lookup, p) = site;
        crate::front_guard::ordinary_lookup_name_read_code(fs, row, lookup);
        render::flow::follow(p, fs, bytes, files, lookup, 36, 37);
        render::flow::follow(p, fs, bytes, files, lookup, 37, 38);
        render::flow::follow(p, fs, bytes, files, lookup, 38, 39);
        render::flow::follow(p, fs, bytes, files, lookup, 39, 40);
        render::flow::follow(p, fs, bytes, files, lookup, 40, 41);
        assert forall |pc: int| 36 <= pc < 41 implies #[trigger] p.emit[pc] by {
            assert(pc == 36 || pc == 37 || pc == 38 || pc == 39 || pc == 40);
            render::flow::emitted(p, fs, bytes, files, lookup, pc);
            ordinary_guard_statement(p, fs, bytes, files, lookup, pc);
        }
    }
    let _ = h.p(names);
    let ghost table = (h.stack@, h.fuel);
    let _ = h.p(hit);
    let ghost candidate = (h.stack@, h.fuel);
    let _ = h.p(1);
    let ghost args = (h.stack@, h.fuel);
    let _ = h.op(1);
    let ghost index = (h.stack@, h.fuel);
    proof {
        assert((hit as int-1) % 0x10000000000000000 == hit as int-1);
        assert(index.0 =~= seq![names, (hit-1) as u64]);
        assert(h.view_cells(names) == old(h).heap@[names as int]@);
        assert(h.ordinary_at_input());
    }
    let _ = h.op(14);
    let name = h.stack[0];
    let ghost steps = seq![table, candidate, args, index, (h.stack@, h.fuel)];
    (name, Ghost(steps))
}

// Compare the selected name and original word on the same physical H.
#[verifier::spinoff_prover]
pub(super) fn ordinary_lookup_compare_read(
    h: &mut H, word: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, usize, Positions)>,
) -> (out: (bool, Ghost<Seq<(Seq<u64>, u64)>>))
    requires ({
        let (fs, bytes, files, row, lookup, p) = site;
        &&& lookup < row < fs.len() && 17 < fs[row as int].code@.len()
        &&& fs[row as int].code@[17].kind == Kind::Call(lookup)
        &&& crate::front_guard::lookup_body(fs, row) && procedure::valid_program(fs, PRIMITIVES@)
        &&& p.located(fs, bytes, lookup, files) && p.at[41].live
    }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 1 && old(h).fuel >= 6,
        old(h).valid(word) && !crate::buffer_rules::is_stream_spec(0, word),
        old(h).valid(old(h).stack@.last()) && !crate::buffer_rules::is_stream_spec(0, old(h).stack@.last()),
    ensures ({
        let (matched, receipt) = out;
        let steps = receipt@;
        let name = old(h).stack@.last();
        &&& matched == (old(h).heap@[name as int]@ == old(h).heap@[word as int]@)
        &&& steps.len() == 3
        &&& steps[0].0 == seq![name, word] && steps[0].1+1 == old(h).fuel
        &&& steps[1].0 == seq![matched as u64] && steps[1].1+5 == old(h).fuel
        &&& steps[2] == (final(h).stack@, final(h).fuel)
        &&& final(h).stack@.len() == 0 && final(h).fuel+6 == old(h).fuel
        &&& final(h).fault == 0 && old(h).env(final(h)) && final(h).heap@ == old(h).heap@
        &&& site.5.at[if matched { 44 } else { 48 }].live
    }),
{
    proof {
        let (fs, bytes, files, row, lookup, p) = site;
        crate::front_guard::ordinary_lookup_compare_code(fs, row, lookup);
        render::flow::follow(p, fs, bytes, files, lookup, 41, 42);
        render::flow::follow(p, fs, bytes, files, lookup, 42, 43);
        render::flow::follow(p, fs, bytes, files, lookup, 43, 44);
        render::flow::follow(p, fs, bytes, files, lookup, 43, 47);
        render::flow::follow(p, fs, bytes, files, lookup, 47, 48);
        assert forall |pc: int| (41 <= pc <= 43 || pc == 47) implies #[trigger] p.emit[pc] by {
            assert(pc == 41 || pc == 42 || pc == 43 || pc == 47);
            render::flow::emitted(p, fs, bytes, files, lookup, pc);
            ordinary_guard_statement(p, fs, bytes, files, lookup, pc);
        }
    }
    let _ = h.p(word);
    let ghost loaded = (h.stack@, h.fuel);
    proof { assert(h.ordinary_same_input()); }
    let _ = h.op(20);
    let ghost compared = (h.stack@, h.fuel);
    let matched = h.take() != 0;
    let ghost steps = seq![loaded, compared, (h.stack@, h.fuel)];
    (matched, Ghost(steps))
}

// The four emitted statements update the cursor on the current receiver.
// The closing brace has no H operation, including no tick.
#[verifier::spinoff_prover]
pub(super) fn ordinary_parse_advance_read(
    h: &mut H, stop: u64, cursor: &mut u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
) -> (out: Ghost<Seq<H>>)
    requires ({
        let (fs, bytes, files, id, p) = site;
        &&& id < fs.len() && 42 < fs[id as int].code@.len()
        &&& procedure::valid_function(fs, PRIMITIVES@, id as int)
        &&& p.located(fs, bytes, id, files) && p.at[38].live
        &&& fs[id as int].code@[38].kind == Kind::Local(crate::control::Local::Get(5))
        &&& fs[id as int].code@[39].kind == Kind::Local(crate::control::Local::Push(1))
        &&& fs[id as int].code@[40].kind == Kind::Op(0)
        &&& fs[id as int].code@[41].kind == Kind::Local(crate::control::Local::Set(3))
        &&& fs[id as int].code@[42].kind == Kind::End(Some(4))
    }),
    stop < u64::MAX,
    old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel >= 7,
    ensures ({
        let states = out@;
        &&& states.len() == 4 && states[3] == *final(h)
        &&& states[0].stack@ == seq![stop] && states[0].fuel + 1 == old(h).fuel
        &&& states[1].stack@ == seq![stop, 1u64] && states[1].fuel + 2 == old(h).fuel
        &&& states[2].stack@ == seq![*final(cursor)] && states[2].fuel + 6 == old(h).fuel
        &&& physical_binary(0, states[1].stack@, states[1].fuel,
            states[2].stack@, states[2].fuel, states[2].fault)
        &&& *final(cursor) as int == stop as int + 1
        &&& final(h).stack@.len() == 0 && final(h).fuel + 7 == old(h).fuel
        &&& final(h).fault == 0 && old(h).env(final(h)) && old(h).heap@ == final(h).heap@
        &&& site.4.at[4].live
    }),
{
    proof {
        let (fs, bytes, files, id, p) = site;
        render::flow::follow(p, fs, bytes, files, id, 38, 39);
        render::flow::follow(p, fs, bytes, files, id, 39, 40);
        render::flow::follow(p, fs, bytes, files, id, 40, 41);
        render::flow::follow(p, fs, bytes, files, id, 41, 42);
        render::flow::follow(p, fs, bytes, files, id, 42, 4);
        assert forall |pc: int| 38 <= pc <= 42 implies #[trigger] p.emit[pc] by {
            assert(p.at[pc].live);
            render::flow::emitted(p, fs, bytes, files, id, pc);
            ordinary_guard_statement(p, fs, bytes, files, id, pc);
        }
    }
    let _ = h.p(stop);
    let ghost read = *h;
    let _ = h.p(1);
    let ghost one = *h;
    let _ = h.op(0);
    let ghost added = *h;
    proof {
        assert(one.stack@ =~= seq![stop, 1u64]);
        assert(word_result(0, stop, 1, added.stack@.last()));
        assert((stop as int + 1) % 0x10000000000000000 == stop as int + 1);
    }
    *cursor = h.take();
    let ghost states = seq![read, one, added, *h];
    Ghost(states)
}

// Execute the original fields_of Slice once and carry its observed result.
// Load the real Slice operands. The table word remains under the subtraction.
#[verifier::spinoff_prover]
pub(super) fn ordinary_field_slice_arguments(
    h: &mut H, table: u64, source: u64, start: u64, cursor: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
) -> (out: Ghost<Seq<(Seq<u64>, u64)>>)
    requires ({
        let (fs, bytes, files, fields, p) = site;
        let code = fs[fields as int].code@;
        &&& fields < fs.len() && procedure::valid_function(fs, PRIMITIVES@, fields as int)
        &&& 72 < code.len() && p.located(fs, bytes, fields, files) && p.at[66].live
        &&& code[66].kind == Kind::Local(crate::control::Local::Get(4))
        &&& code[67].kind == Kind::Local(crate::control::Local::Get(0))
        &&& code[68].kind == Kind::Local(crate::control::Local::Get(6))
        &&& code[69].kind == Kind::Local(crate::control::Local::Get(1))
        &&& code[70].kind == Kind::Local(crate::control::Local::Get(6))
        &&& code[71].kind == Kind::Op(1)
    }),
    start <= cursor,
    old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel >= 9,
    ensures ({
        let s = out@;
        let fuel = old(h).fuel;
        let count = (cursor as int-start) as u64;
        &&& s.len() == 6
        &&& s[0].0 == seq![table] && s[0].1+1 == fuel
        &&& s[1].0 == seq![table, source] && s[1].1+2 == fuel
        &&& s[2].0 == seq![table, source, start] && s[2].1+3 == fuel
        &&& s[3].0 == seq![table, source, start, cursor] && s[3].1+4 == fuel
        &&& s[4].0 == seq![table, source, start, cursor, start] && s[4].1+5 == fuel
        &&& s[5].0 == seq![table, source, start, count] && s[5].1+9 == fuel
        &&& s[5].0 == final(h).stack@ && s[5].1 == final(h).fuel && final(h).fault == 0
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@
        &&& site.4.at[72].live
    }),
{
    proof {
        let (fs, bytes, files, fields, p) = site;
        render::flow::follow(p, fs, bytes, files, fields, 66, 67);
        render::flow::follow(p, fs, bytes, files, fields, 67, 68);
        render::flow::follow(p, fs, bytes, files, fields, 68, 69);
        render::flow::follow(p, fs, bytes, files, fields, 69, 70);
        render::flow::follow(p, fs, bytes, files, fields, 70, 71);
        render::flow::follow(p, fs, bytes, files, fields, 71, 72);
        assert forall |i: int| 66 <= i <= 71 implies #[trigger] p.emit[i] by {
            assert(p.at[i].live);
            render::flow::emitted(p, fs, bytes, files, fields, i);
            ordinary_guard_statement(p, fs, bytes, files, fields, i);
        }
    }
    let _ = h.p(table);
    let ghost table_loaded = (h.stack@, h.fuel);
    let _ = h.p(source);
    let ghost source_loaded = (h.stack@, h.fuel);
    let _ = h.p(start);
    let ghost start_loaded = (h.stack@, h.fuel);
    let _ = h.p(cursor);
    let ghost cursor_loaded = (h.stack@, h.fuel);
    let _ = h.p(start);
    let ghost difference_args = (h.stack@, h.fuel);
    let _ = h.op(1);
    proof {
        assert(difference_args.0 =~= seq![table, source, start, cursor, start]);
        assert(word_result(1, cursor, start, h.stack@.last()));
        assert((cursor as int-start) % 0x10000000000000000 == cursor as int-start);
        assert(h.stack@ =~= seq![table, source, start, (cursor as int-start) as u64]);
    }
    let ghost states = seq![table_loaded, source_loaded, start_loaded, cursor_loaded,
        difference_args, (h.stack@, h.fuel)];
    Ghost(states)
}

// Append the already allocated Slice handle on the same receiver.
// Read the count on the live field table and tick the loop only if it continues.
#[verifier::spinoff_prover]
pub(super) fn ordinary_field_count_read(
    h: &mut H, table: u64,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
) -> (out: ((u64, bool), Ghost<Seq<(Seq<u64>, u64)>>))
    requires ({
        let (fs, bytes, files, fields, p) = site;
        &&& crate::front_guard::ordinary_field_count_site(fs, fields)
        &&& p.located(fs, bytes, fields, files) && p.at[74].live
    }),
    old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
    old(h).stack@.len() == 0 && old(h).valid(table) && !crate::buffer_rules::is_stream_spec(0, table),
    old(h).fuel >= if old(h).view_cells(table).len() == 5 { 10u64 } else { 11u64 },
    ensures ({
        let ((length, full), view) = out;
        let measured = view@;
        let fuel = old(h).fuel;
        &&& length == old(h).heap@[table as int]@.len() && full == (length == 5)
        &&& measured.len() == 6
        &&& measured[0].0 == seq![table] && measured[0].1 + 1 == fuel
        &&& measured[1].0 == seq![length] && measured[1].1 + 4 == fuel
        &&& measured[2].0 == seq![length, 5u64] && measured[2].1 + 5 == fuel
        &&& measured[3].0 == seq![full as u64] && measured[3].1 + 9 == fuel
        &&& measured[4].0.len() == 0 && measured[4].1 + 10 == fuel
        &&& measured[5] == (final(h).stack@, final(h).fuel)
        &&& final(h).stack@.len() == 0 && final(h).fuel + (if full { 10int } else { 11int }) == fuel
        &&& final(h).fault == 0 && old(h).env(final(h)) && final(h).heap@ == old(h).heap@
        &&& site.4.at[if full { 83int } else { 3int }].live
    }),
{
    proof {
        let (fs, bytes, files, fields, p) = site;
        render::flow::follow(p, fs, bytes, files, fields, 74, 75);
        render::flow::follow(p, fs, bytes, files, fields, 75, 76);
        render::flow::follow(p, fs, bytes, files, fields, 76, 77);
        render::flow::follow(p, fs, bytes, files, fields, 77, 78);
        render::flow::follow(p, fs, bytes, files, fields, 78, 79);
        render::flow::follow(p, fs, bytes, files, fields, 78, 81);
        render::flow::follow(p, fs, bytes, files, fields, 79, 83);
        render::flow::follow(p, fs, bytes, files, fields, 81, 82);
        render::flow::follow(p, fs, bytes, files, fields, 82, 2);
        render::flow::follow(p, fs, bytes, files, fields, 2, 3);
        assert forall |pc: int| 74 <= pc <= 79 || pc == 81 || pc == 82 || pc == 2
            implies #[trigger] p.emit[pc] by {
            assert(p.at[pc].live);
            render::flow::emitted(p, fs, bytes, files, fields, pc);
            ordinary_guard_statement(p, fs, bytes, files, fields, pc);
        }
    }
    let _ = h.p(table);
    let ghost loaded = (h.stack@, h.fuel);
    proof { assert(h.ordinary_len_input()); }
    let _ = h.op(13);
    let length = h.stack[0];
    let ghost read = (h.stack@, h.fuel);
    let _ = h.p(5);
    let ghost operands = (h.stack@, h.fuel);
    let _ = h.op(10);
    let ghost equal = (h.stack@, h.fuel);
    let full = h.take() != 0;
    let ghost branch = (h.stack@, h.fuel);
    if !full {
        let _ = h.tick();
    }
    let ghost states = seq![loaded, read, operands, equal, branch, (h.stack@, h.fuel)];
    ((length, full), Ghost(states))
}

#[verifier::spinoff_prover]
pub(super) fn ordinary_word_append(
    h: &mut H,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions, int)>,
    Ghost(heap): Ghost<crate::mode_heap::ModeHeap>,
) -> (out: Ghost<crate::mode_heap::ModeHeap>)
    requires ({
        let (fs, bytes, files, fields, p, pc) = site;
        &&& fields < fs.len() && 0 <= pc && pc + 1 < fs[fields as int].code@.len()
        &&& procedure::valid_function(fs, PRIMITIVES@, fields as int)
        &&& p.located(fs, bytes, fields, files) && p.at[pc].live
        &&& fs[fields as int].code@[pc].kind == Kind::Op(16)
    }),
    ({
        let table = old(h).stack@[0] as int;
        &&& old(h).ordinary_word_append_input() && old(h).fault == 0
        &&& old(h).stack@.len() == 2 && old(h).memory >= 8 && old(h).fuel >= 3
        &&& heap.valid() && heap.balanced() && heap.kind() == 0 && heap.handle(table)
        &&& heap.words() == old(h).heap@ && heap.free() == old(h).memory
        &&& heap.active() + 1 <= 32_000_000
    }),
    ensures ({
        let next = out@;
        let table = old(h).stack@[0] as int;
        let word = old(h).stack@[1];
        &&& final(h).fault == 0 && final(h).stack@.len() == 0
        &&& final(h).fuel + 3 == old(h).fuel && final(h).memory + 8 == old(h).memory
        &&& final(h).mode == old(h).mode && final(h).table == old(h).table
        &&& final(h).files == old(h).files && final(h).name == old(h).name && final(h).budget == old(h).budget
        &&& final(h).pending == old(h).pending && final(h).bytes == old(h).bytes
        &&& next.valid() && next.balanced() && next.kind() == 0
        &&& next.words() == final(h).heap@ && next.free() == final(h).memory
        &&& next.active() == heap.active() + 1
        &&& heap.appended(&next, table, seq![word], Ok(()))
        &&& site.4.at[site.5 + 1].live
    }),
{
    proof {
        let (fs, bytes, files, fields, p, pc) = site;
        render::flow::follow(p, fs, bytes, files, fields, pc, pc + 1);
        render::flow::emitted(p, fs, bytes, files, fields, pc);
        ordinary_guard_statement(p, fs, bytes, files, fields, pc);
    }
    let ghost table = old(h).stack@[0] as int;
    let ghost word = old(h).stack@[1];
    let _ = h.op(16);
    proof {
        assert(!crate::mode_heap::streamed(heap.kind(), table));
        assert(old(h).after_args(h).frame(h, table as u64));
        assert forall |i: int| 0 <= i < heap.size() && i != table implies
            #[trigger] h.heap@[i] == heap.words()[i] by {
            assert(h.heap@[i] == old(h).heap@[i]);
        }
    }
    let ghost next = heap.ordinary_word_append_heap(h.heap, h.memory as usize, table, word);
    Ghost(next)
}

#[verifier::spinoff_prover]
pub(super) fn ordinary_field_slice(
    h: &mut H,
    Ghost(site): Ghost<(Seq<Function>, Seq<u8>, Output, usize, Positions)>,
    Ghost(heap): Ghost<crate::mode_heap::ModeHeap>,
) -> (out: Ghost<crate::mode_heap::ModeHeap>)
    requires ({
        let (fs, bytes, files, id, p) = site;
        &&& id < fs.len() && 73 < fs[id as int].code@.len()
        &&& procedure::valid_function(fs, PRIMITIVES@, id as int)
        &&& p.located(fs, bytes, id, files) && p.at[72].live
        &&& fs[id as int].code@[72].kind == Kind::Op(19)
    }), ({
        let s = old(h).stack@;
        let src = s[s.len()-3];
        let start = s[s.len()-2];
        let count = s.last();
        &&& old(h).ordinary_slice_input() && old(h).fuel >= 5
        &&& old(h).heap@.len() <= 2_000_000
        &&& start + count <= old(h).heap@[src as int]@.len()
        &&& 8 * count <= old(h).memory
        &&& heap.valid() && heap.balanced() && heap.kind() == 0
        &&& heap.words() == old(h).heap@ && heap.free() == old(h).memory
        &&& heap.active() + count <= 32_000_000
    }),
    ensures ({
        let next = out@;
        let s = old(h).stack@;
        let src = s[s.len()-3];
        let start = s[s.len()-2];
        let count = s.last();
        &&& final(h).fault == 0 && final(h).fuel + 5 == old(h).fuel
        &&& final(h).stack@ == s.take(s.len()-3).push(heap.size() as u64)
        &&& final(h).mode == old(h).mode && final(h).table == old(h).table
        &&& final(h).memory + 8 * count == old(h).memory
        &&& next.valid() && next.balanced() && next.kind() == 0
        &&& next.active() == heap.active() + count
        &&& next.size() == heap.size()+1
        &&& forall |i: int| 0 <= i < heap.size() ==> #[trigger] next.words()[i] == heap.words()[i]
        &&& next.words() == final(h).heap@ && next.free() == final(h).memory
        &&& heap.slice_effect(&next, src as int, start, count, Ok(heap.size() as usize))
    }),
{
    proof {
        let (fs, bytes, files, id, p) = site;
        render::flow::emitted(p, fs, bytes, files, id, 72);
        ordinary_guard_statement(p, fs, bytes, files, id, 72);
    }
    let _ = h.op(19);
    let ghost result = {
        let s = old(h).stack@;
        let src = s[s.len()-3];
        let start = s[s.len()-2];
        let count = s.last();
        crate::buffer_rules::byte_units();
        assert(old(h).copied(h, src, start, count));
        let copied = h.heap@[heap.size() as int]@.len();
        assert(copied == count) by {
            if copied < count {
                assert(h.memory < 8);
                assert(h.memory + 8 * copied == old(h).memory);
            }
        }
        heap.ordinary_slice_heap(h.heap, h.memory as usize, src as usize, start, count)
    };
    Ghost(result)
}

// The local has already been selected by the decoded Get(0). The
// native operations use that same handle and the exact literal bytes.
#[verifier::spinoff_prover]
pub(super) fn ordinary_name_cell_read(
    h: &mut H, compiler: &[u8], start: usize, end: usize, table: u64,
    Ghost(site): Ghost<(Seq<Function>, Output, usize, Positions, int)>,
    Ghost(heap): Ghost<crate::mode_heap::ModeHeap>,
) -> (out: Ghost<(H, H, crate::mode_heap::ModeHeap, crate::mode_heap::ModeHeap)>)
    requires ({
        let (fs, files, id, p, pc) = site;
        &&& p.located(fs, compiler@, id, files) && id < fs.len()
        &&& procedure::valid_function(fs, PRIMITIVES@, id as int)
        &&& 0 <= pc && pc + 3 < fs[id as int].code@.len()
        &&& fs[id as int].code@[pc].kind == Kind::Local(crate::control::Local::Get(0))
        &&& fs[id as int].code@[pc+1].kind == (Kind::Text { start, end })
        &&& fs[id as int].code@[pc+2].kind == Kind::Op(16)
        &&& p.at[pc].live
    }),
        start <= end <= compiler@.len(), end - start <= 9,
        old(h).fault == 0 && old(h).mode == 0 && old(h).table == 0,
        table == 7 && 8 <= old(h).heap@.len() < 2_000_000,
        old(h).heap@[7]@.len() < usize::MAX,
        old(h).fuel >= 5 && old(h).stack@.len() <= 16382,
        8 * (end - start + 1) <= old(h).memory,
        heap.kind() == 0 && heap.valid() && heap.balanced(),
        heap.words() == old(h).heap@ && heap.free() == old(h).memory,
        heap.active() + (end - start) + 1 <= 32_000_000,
    ensures ({
        let (get, text, added, next) = out@;
        let base = old(h).stack@;
        let handle = old(h).heap@.len();
        let literal = compiler@.subrange(start as int, end as int);
        &&& old(h).env(&get) && get.heap@ == old(h).heap@ && get.fault == 0
        &&& get.stack@ == base.push(table) && get.fuel + 1 == old(h).fuel
        &&& text.fault == 0 && text.mode == get.mode && text.table == get.table
        &&& text.memory as int + 8 * literal.len() == get.memory
        &&& text.stack@ == base.push(table).push(handle as u64)
        &&& text.fuel + 1 == get.fuel && text.heap@.len() == handle + 1
        &&& text.heap@[handle as int]@ == Seq::new(literal.len(), |i: int| literal[i] as u64)
        &&& forall |i: int| 0 <= i < handle ==> #[trigger] text.heap@[i] == get.heap@[i]
        &&& final(h).fault == 0 && final(h).stack@ == base && final(h).fuel + 5 == old(h).fuel
        &&& final(h).mode == old(h).mode && final(h).table == old(h).table
        &&& final(h).memory as int + 8 * (literal.len() + 1) == old(h).memory
        &&& final(h).heap@.len() == handle + 1 && final(h).heap@[7]@ == old(h).heap@[7]@.push(handle as u64)
        &&& final(h).heap@[handle as int]@ == text.heap@[handle as int]@
        &&& forall |i: int| 0 <= i < handle && i != 7 ==>
            #[trigger] final(h).heap@[i] == old(h).heap@[i]
        &&& added.valid() && added.balanced() && added.kind() == 0
        &&& next.valid() && next.balanced() && next.kind() == 0
        &&& heap.text_effect(&added, literal, Ok(handle as usize))
        &&& added.appended(&next, 7, seq![handle as u64], Ok(()))
        &&& next.words() == final(h).heap@ && next.free() == final(h).memory
    }),
{
    proof {
        let (fs, files, id, p, pc) = site;
        render::flow::follow(p, fs, compiler@, files, id, pc, pc+1);
        render::flow::follow(p, fs, compiler@, files, id, pc+1, pc+2);
        render::flow::emitted(p, fs, compiler@, files, id, pc);
        render::flow::emitted(p, fs, compiler@, files, id, pc+1);
        render::flow::emitted(p, fs, compiler@, files, id, pc+2);
        ordinary_guard_statement(p, fs, compiler@, files, id, pc);
        ordinary_guard_statement(p, fs, compiler@, files, id, pc+1);
        ordinary_guard_statement(p, fs, compiler@, files, id, pc+2);
    }
    let ghost handle = h.heap@.len();
    let _ = h.p(table);
    let ghost get = *h;
    proof { assert(h.admissible()); }
    let _ = h.text(&compiler[start..end]);
    let ghost text = *h;
    proof {
        assert(h.heap@[7] == old(h).heap@[7]);
        assert(h.ordinary_word_append_input());
        assert(h.stack@ =~= old(h).stack@.push(table).push(handle as u64));
    }
    let _ = h.op(16);
    let ghost literal = compiler@.subrange(start as int, end as int);
    let ghost added = {
        crate::buffer_rules::byte_units();
        heap.ordinary_text_heap(text.heap, text.memory as usize, literal)
    };
    proof {
        assert(text.after_args(h).frame(h, table));
        assert(h.stack@ =~= old(h).stack@);
        assert forall |i: int| 0 <= i < handle && i != 7 implies
            #[trigger] h.heap@[i] == old(h).heap@[i] by {
            assert(h.heap@[i] == text.heap@[i] && text.heap@[i] == get.heap@[i]);
        }
        assert forall |i: int| 0 <= i < added.size() && i != 7 implies
            #[trigger] h.heap@[i] == added.words()[i] by {
            assert(h.heap@[i] == text.heap@[i]);
        }
    }
    let ghost next = added.ordinary_word_append_heap(h.heap, h.memory as usize, 7, handle as u64);
    Ghost((get, text, added, next))
}

#[verifier::spinoff_prover]
proof fn index_ordinary_guard(fs: Seq<Function>, bytes: Seq<u8>, files: Output, id: usize)
    requires render::indexed(fs, bytes, files), ordinary_guard_shape(fs, id),
        procedure::valid_program(fs, PRIMITIVES@),
    ensures ordinary_guard_sites(fs, bytes, files, id),
{
    let code = fs[id as int].code@;
    assert(procedure::valid_function(fs, PRIMITIVES@, id as int));
    assert(render::has_positions(fs, bytes, files, id));
    let p = choose |p: Positions| #[trigger] p.located(fs, bytes, id, files);
    assert(p.at[0].live);
    render::flow::follow(p, fs, bytes, files, id, 0, 1);
    render::flow::follow(p, fs, bytes, files, id, 1, 2);
    render::flow::follow(p, fs, bytes, files, id, 2, 3);
    render::flow::follow(p, fs, bytes, files, id, 3, 8);
    render::flow::emitted(p, fs, bytes, files, id, 0);
    render::flow::emitted(p, fs, bytes, files, id, 1);
    render::flow::emitted(p, fs, bytes, files, id, 2);
    render::flow::emitted(p, fs, bytes, files, id, 3);
    render::flow::emitted(p, fs, bytes, files, id, 8);
    ordinary_guard_statement(p, fs, bytes, files, id, 0);
    ordinary_guard_statement(p, fs, bytes, files, id, 1);
    ordinary_guard_statement(p, fs, bytes, files, id, 2);
    ordinary_guard_statement(p, fs, bytes, files, id, 3);
    ordinary_guard_statement(p, fs, bytes, files, id, 8);
    assert(ordinary_guard_at(fs, bytes, files, id, p));
    assert(ordinary_guard_sites(fs, bytes, files, id));
}

// The physical view has no K5 origins or recording receipts. Construct its
// three successful successors and the corresponding value-only VM edges.
#[verifier::spinoff_prover]
pub(super) proof fn indexed_ordinary_guard(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    first: Seq<RowPoint>, initial: relay::HStateProjection)
    -> (out: (Seq<RowPoint>, Seq<relay::HStateProjection>))
    requires render::indexed(fs, bytes, files), crate::front_guard::vm_prefix(fs, bytes, first),
        first.len() == 2, ordinary_guard_shape(fs, first[1].active.id),
        first[1].active.id == first[0].active.id,
        first[1].active.vm.frame == (crate::control::ReplayFrame { pc: 1, base: 0, depth: 1 }),
        first[1].active.vm.stack == seq![ReplayWord { value: 0, origin: None }],
        first[1].active.vm.fuel == 499999995,
        initial.mode == 0 && initial.fault == 0,
        initial.stack == seq![0u64] && initial.fuel == first[1].active.vm.fuel,
    ensures ({
        let (v, h) = out;
        &&& v.len() == 5 && v.take(2) == first && h.len() == 4 && h[0] == initial
        &&& crate::front_guard::vm_prefix(fs, bytes, v)
        &&& ordinary_guard_sites(fs, bytes, files, first[1].active.id)
        &&& v[2].active.vm.frame.pc == 2 && v[3].active.vm.frame.pc == 3
        &&& v[2].active.vm.stack == crate::control::local_stack(
            crate::control::Local::Push(3), first[1].active.vm.stack, first[1].active.slots)
        &&& v[3].active.vm.frame == (crate::control::ReplayFrame { pc: 3, ..first[1].active.vm.frame })
        &&& v[4].active.vm.frame == (crate::control::ReplayFrame { pc: 8, ..first[1].active.vm.frame })
        &&& v[4].active.vm.frame.pc == 8 && v[4].active.kind(fs) == Kind::Op(27)
        &&& h[1] == (relay::HStateProjection { stack: seq![0u64, 3u64], fuel: 499999994, ..initial })
        &&& h[2] == (relay::HStateProjection { stack: seq![0u64], fuel: 499999990, ..initial })
        &&& h[3] == (relay::HStateProjection { stack: Seq::empty(), fuel: 499999989, ..initial })
        &&& render::local_effect(fs, v[1], v[2])
        &&& render::physical_binary(10, h[1].stack, h[1].fuel, h[2].stack, h[2].fuel, h[2].fault)
        &&& render::flow::action(fs, v[3], v[4])
        &&& v[4].active.vm.stack.len() == 0
        &&& forall |i: int| 0 <= i < 4 ==> {
            let q = #[trigger] v[i+1];
            &&& values(q.active.vm.stack) == h[i].stack && q.active.vm.fuel == h[i].fuel
            &&& q.active.id == v[1].active.id && q.active.slots == v[1].active.slots
            &&& q.active.vm.frame.base == 0 && q.active.vm.frame.depth == 1
            &&& q.callers == v[1].callers && q.heaps == v[1].heaps && q.files == v[1].files
        }
    }),
{
    let q = first[1];
    let a = q.active;
    let id = a.id;
    index_ordinary_guard(fs, bytes, files, id);

    let push = crate::control::Local::Push(3);
    let added = ReplayState {
        stack: crate::control::local_stack(push, a.vm.stack, a.slots),
        fuel: (a.vm.fuel - 1) as usize, ..a.vm
    };
    let at_eq = ReplayState { frame: crate::control::ReplayFrame { pc: 2, ..a.vm.frame }, ..added };
    let cmp = RowPoint { active: crate::front_guard::RowFrame { vm: at_eq, ..a }, ..q };
    assert(added.stack =~= seq![ReplayWord { value: 0, origin: None }, ReplayWord { value: 3, origin: None }]);
    assert(crate::control::local_slots(push, a.vm.stack, a.slots) == a.slots);
    assert(q.data_done(fs, bytes, cmp, added));
    assert(procedure::step_result::<()>(fs, id as int, added, at_eq, Ok(ReplayProgress::Moved)));
    assert(q.vm_step(fs, bytes, cmp));
    crate::control::local_correspondence(push, push, a.vm.stack, a.slots, 0, a.vm.fuel);
    assert(render::local_effect(fs, q, cmp));

    crate::audit_rules::numeric_row(10);
    let operands = at_eq.stack;
    let value = if operands[operands.len() - 2].value == operands.last().value { 1u64 } else { 0u64 };
    let compared = ReplayState {
        stack: operands.take(operands.len() - 2).push(ReplayWord { value, origin: None }),
        fuel: (at_eq.fuel - 4) as usize, ..at_eq
    };
    let at_if = ReplayState { frame: crate::control::ReplayFrame { pc: 3, ..a.vm.frame }, ..compared };
    let test = RowPoint { active: crate::front_guard::RowFrame { vm: at_if, ..a }, ..q };
    assert(value == 0);
    assert(compared.stack =~= seq![ReplayWord { value: 0, origin: None }]);
    assert(crate::audit_rules::word_result(10, at_eq.stack[0].value, at_eq.stack[1].value,
        compared.stack.last().value));
    assert(cmp.data_done(fs, bytes, test, compared));
    assert(procedure::step_result::<()>(fs, id as int, compared, at_if, Ok(ReplayProgress::Moved)));
    assert(cmp.vm_step(fs, bytes, test));

    let kind = test.active.kind(fs);
    let taken = at_if.stack.last().value != 0;
    let edge = procedure::chosen(kind, taken);
    let dst = crate::control::selected_pc(at_if.frame.pc, edge);
    assert(!taken && dst == 8);
    let at_cont = ReplayState {
        frame: crate::control::ReplayFrame { pc: dst as usize, ..at_if.frame },
        stack: at_if.stack.drop_last(),
        fuel: (at_if.fuel - crate::control::replay_control_ticks(at_if.fuel, procedure::decoded(kind))) as usize,
    };
    let cont = RowPoint { active: crate::front_guard::RowFrame { vm: at_cont, ..a }, ..q };
    assert(procedure::step_result::<()>(fs, id as int, at_if, at_cont, Ok(ReplayProgress::Moved)));
    assert(test.vm_step(fs, bytes, cont));
    render::flow::prove_action(fs, bytes, test, cont);

    let v = first.push(cmp).push(test).push(cont);
    let h = seq![initial, relay::stack_fuel_projection(initial, cmp),
        relay::stack_fuel_projection(initial, test), relay::stack_fuel_projection(initial, cont)];
    assert(values(added.stack) =~= seq![0u64, 3u64]);
    assert(values(compared.stack) =~= seq![0u64]);
    assert(values(at_cont.stack) =~= Seq::<u64>::empty());
    assert(render::physical_binary(10, h[1].stack, h[1].fuel, h[2].stack, h[2].fuel, h[2].fault));
    assert(v.take(2) =~= first);
    assert(crate::front_guard::vm_entry(fs, v));
    assert forall |i: int| 0 <= i < v.len()-1 implies #[trigger] v[i].vm_step(fs, bytes, v[i+1]) by {
        if i == 0 {
            assert(v[0] == first[0] && v[1] == first[1]);
            assert(first[0].vm_step(fs, bytes, first[1]));
        } else if i == 1 {
            assert(v[1] == q && v[2] == cmp);
        } else if i == 2 {
            assert(v[2] == cmp && v[3] == test);
        } else {
            assert(v[3] == test && v[4] == cont);
        }
    }
    assert forall |i: int| 0 <= i < 4 implies {
        let p = #[trigger] v[i+1];
        &&& values(p.active.vm.stack) == h[i].stack && p.active.vm.fuel == h[i].fuel
        &&& p.active.id == q.active.id && p.active.slots == q.active.slots
        &&& p.active.vm.frame.base == 0 && p.active.vm.frame.depth == 1
        &&& p.callers == q.callers && p.heaps == q.heaps && p.files == q.files
    } by {
        if i == 0 { assert(values(q.active.vm.stack) =~= initial.stack); }
    }
    (v, h)
}

// The first append belongs to the child entered by main PC20. Carry that
// saved caller through the original buf, Set, Get and Text before dispatch.
#[verifier::spinoff_prover]
proof fn ordinary_names_first_append(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    v: Seq<RowPoint>, names: usize, before: &H, after: &H) -> (next: ReplayState)
    requires render::indexed(fs, bytes, files), crate::front_guard::vm_prefix(fs, bytes, v),
        v.len() == 16, v[10].active.id == v[0].active.id && v[10].callers.len() == 0,
        v[10].active.vm.frame.pc == 20 && v[10].active.kind(fs) == Kind::Call(names),
        names < fs.len() && 5 < fs[names as int].code@.len() <= usize::MAX,
        fs[names as int].args == 0 && fs[names as int].slots == 1, ({
            let code = fs[names as int].code@;
            &&& code[0].kind == Kind::Op(12)
            &&& code[1].kind == Kind::Local(crate::control::Local::Set(0))
            &&& code[2].kind == Kind::Local(crate::control::Local::Get(0))
            &&& code[3].kind is Text && code[4].kind == Kind::Op(16)
        }),
        before.ordinary_word_append_input(), before.edit_result(after, 16),
        3 <= before.fuel, values(v[15].active.vm.stack) == before.stack@,
        before.fuel == v[15].active.vm.fuel && before.files.view() == v[15].files,
        v[15].heaps.len() > 0 && matched(before, &v[15].heaps.last()),
    ensures ({
        let q = v[15];
        let s = q.active.vm.stack;
        let n = s.len()-2;
        let d = s[n].value;
        &&& site(fs, bytes, files, q, 16)
        &&& q.active.id == names && q.active.vm.frame == (crate::control::ReplayFrame {
            pc: 4, ..v[11].active.vm.frame
        })
        &&& v[10].call(fs, v[11]) && q.callers == v[10].callers.push(v[10].active)
        &&& s[n] == q.active.slots[0]
        &&& next.stack == s.take(n) && values(next.stack) == after.stack@
        &&& next.fuel + 3 == q.active.vm.fuel && next.fuel == after.fuel
        &&& after.fault == if before.memory >= 8 { 0u8 } else { 6u8 }
        &&& before.after_args(after).frame(after, d)
        &&& if after.fault == 0 {
            &&& after.memory + 8 == before.memory
            &&& after.heap@[d as int]@ == before.heap@[d as int]@.push(s.last().value)
            &&& next.frame == (crate::control::ReplayFrame { pc: 5, ..q.active.vm.frame })
            &&& procedure::step_result::<()>(fs, names as int,
                ReplayState { frame: q.active.vm.frame, ..next }, next, Ok(ReplayProgress::Moved))
        } else {
            after.heap@ == before.heap@ && after.memory == before.memory
                && next.frame == q.active.vm.frame
        }
    }),
{
    let q = v[15];
    let a = q.active;
    let code = fs[names as int].code@;
    crate::front_guard::RowTrace::launch_vm_step(fs, bytes, v, 10);
    assert(v[10].call(fs, v[11]));
    assert(v[11].active.id == names && v[11].active.vm.frame.pc == 0);
    crate::front_guard::RowTrace::launch_vm_step(fs, bytes, v, 11);
    v[11].launch_vm_data(fs, bytes, v[12]);
    crate::front_guard::RowTrace::launch_vm_step(fs, bytes, v, 12);
    v[12].launch_vm_data(fs, bytes, v[13]);
    crate::front_guard::RowTrace::launch_vm_step(fs, bytes, v, 13);
    v[13].launch_vm_data(fs, bytes, v[14]);
    crate::front_guard::RowTrace::launch_vm_step(fs, bytes, v, 14);
    v[14].launch_vm_data(fs, bytes, q);
    assert(a.id == names && a.vm.frame.pc == 4 && q.callers == v[11].callers);
    assert(a.vm.frame.base == v[11].active.vm.frame.base && a.vm.frame.depth == v[11].active.vm.frame.depth);

    let trace = crate::front_guard::vm_trace(fs, v, 15);
    crate::front_guard::vm_project(fs, bytes, v, 15);
    trace.bounded_execution(fs, bytes, 14);
    trace.bounded_execution(fs, bytes, 15);
    assert(procedure::arrived(fs, PRIMITIVES@, names as int, procedure::point(a.vm)));
    assert(a.vm.frame.base + 2 <= a.vm.stack.len() <= 16384);
    render::stack_visible(fs, bytes, files, v, 15);
    let p = choose |p: Positions| #[trigger] p.located(fs, bytes, names, files) && p.at[4].live;
    assert(procedure::valid_function(fs, PRIMITIVES@, names as int));
    render::flow::emitted(p, fs, bytes, files, names, 4);
    assert(interval(p.at[4], code[4], bytes, true, p.at[5], files));
    assert(statement::rust_line(code[4], bytes, true) == b"h.op("@ + decimal(16u64) + b");\n"@);
    assert(site(fs, bytes, files, q, 16));

    let local = v[13];
    let text = v[14];
    let ready = text.dispatch_input(fs, q);
    let old_heap = text.heaps.last();
    let new_heap = q.heaps.last();
    let k = code[3].kind;
    assert(text.active.vm.stack == local.active.vm.stack.push(local.active.slots[0]));
    assert(text.active.slots == local.active.slots && a.slots == text.active.slots);
    procedure::buffer_arity(k);
    assert(procedure::can_invoke(k, PRIMITIVES@, old_heap.words().len() as usize,
        text.active.vm.frame.base, text.active.vm.stack, text.active.vm.fuel));
    let output = choose |output: procedure::BufferResult|
        #[trigger] procedure::buffer_completion(k, bytes, &old_heap, &new_heap, text.active.vm.stack,
            ready.stack, text.active.vm.fuel, ready.fuel, output, Ok(()));
    assert(output.is_ok() && output.unwrap().is_some());
    assert(a.vm.stack == text.active.vm.stack.push(output.unwrap().unwrap()));

    let n = a.vm.stack.len()-2;
    let stack = a.vm.stack.take(n);
    assert(a.vm.stack[n] == a.slots[0]);
    assert(after.stack@ == before.stack@.take(n));
    assert forall |i: int| 0 <= i < n implies #[trigger] values(stack)[i] == after.stack@[i] by {
        assert(stack[i] == a.vm.stack[i]);
    }
    assert(ext_equal(values(stack), after.stack@));
    assert(after.fuel <= a.vm.fuel <= usize::MAX);
    let ready = ReplayState { stack, fuel: after.fuel as usize, ..a.vm };
    if after.fault == 0 {
        let next = ReplayState { frame: crate::control::ReplayFrame { pc: 5, ..a.vm.frame }, ..ready };
        assert(procedure::step_result::<()>(fs, names as int, ready, next, Ok(ReplayProgress::Moved)));
        next
    } else {
        ready
    }
}

// The indexed Rust interval belongs to the fetched instruction at the last
// point of the ordinary prefix. Static emission does not witness execution.
#[verifier::spinoff_prover]
proof fn ordinary_parse_len_site(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    v: Seq<RowPoint>)
    requires render::indexed(fs, bytes, files), crate::front_guard::vm_prefix(fs, bytes, v),
        v.len() == 129, v[128].active.vm.frame.pc == 7,
        v[128].active.kind(fs) == Kind::Op(13),
        v[128].active.vm.frame.base + 1 <= v[128].active.vm.stack.len() <= 16384,
    ensures site(fs, bytes, files, v[128], 13),
{
    crate::front_guard::vm_project(fs, bytes, v, 128);
    render::stack_visible(fs, bytes, files, v, 128);
    let a = v[128].active;
    let id = a.id;
    let code = fs[id as int].code@;
    let p = choose |p: Positions| #[trigger] p.located(fs, bytes, id, files) && p.at[7].live;
    assert(procedure::valid_function(fs, PRIMITIVES@, id as int));
    render::flow::emitted(p, fs, bytes, files, id, 7);
    ordinary_guard_statement(p, fs, bytes, files, id, 7);
    assert(render::statement::rust_line(code[7], bytes, true)
        == b"h.op("@ + decimal(13u64) + b");\n"@);
}

// Project the original native Len completion at parse PC7 into its decoded
// continuation. The physical stack cannot supply origins for the old words.
#[verifier::spinoff_prover]
proof fn ordinary_parse_len_edge(fs: Seq<Function>, bytes: Seq<u8>, files: Output,
    parse: usize, source: Seq<u8>, v: Seq<RowPoint>, q: RowPoint, seg: ReplaySegment,
    before: &H, after: &H)
    -> (next: RowPoint)
    requires render::indexed(fs, bytes, files), crate::front_guard::vm_prefix(fs, bytes, v),
        v.len() == 129, q == v[128],
        q.active.id == parse, q.active.vm.frame.pc == 7, q.active.kind(fs) == Kind::Op(13),
        q.active.vm.frame.base + 1 <= q.active.vm.stack.len() <= 16384,
        8 < fs[parse as int].code@.len() <= usize::MAX,
        fs[parse as int].code@[8].kind == Kind::Op(11),
        seg.shaped(), before.ordinary_len_input(), before.ordinary_len_read(after),
        q.active.slots.len() > 0 && q.active.slots[0].value == 1,
        q.active.vm.stack.last() == q.active.slots[0],
        q.heaps.len() > 0 && crate::front_guard::token_bytes(&q.heaps.last(), 1, source),
        before.heap@[1]@ == q.heaps.last().words()[1]@,
        values(q.active.vm.stack) == before.stack@,
        before.fuel == q.active.vm.fuel && before.files.view() == q.files,
    ensures q.vm_step(fs, bytes, next),
        site(fs, bytes, files, q, 13),
        relay::h_projection(after) == relay::source_len_projection(relay::h_projection(before)),
        crate::front_guard::RowTrace::ordinary_operation(fs, bytes, q, next, seg, seg),
        next.active.id == q.active.id && next.active.slots == q.active.slots,
        next.active.vm.frame == (crate::control::ReplayFrame { pc: 8, ..q.active.vm.frame }),
        next.callers == q.callers && next.heaps == q.heaps.push(q.heaps.last()),
        crate::front_guard::token_bytes(&next.heaps.last(), next.active.slots[0].value, source),
        next.active.vm.stack == q.active.vm.stack.drop_last()
            .push(ReplayWord { value: source.len() as u64, origin: None }),
        values(next.active.vm.stack) == after.stack@ && next.files == after.files.view(),
        next.active.vm.fuel == after.fuel && next.active.vm.fuel + 3 == q.active.vm.fuel,
{
    ordinary_parse_len_site(fs, bytes, files, v);
    let a = q.active;
    let m = q.heaps.last();
    let n = a.vm.stack.len() - 1;
    let word = ReplayWord { value: source.len() as u64, origin: None };
    let stack = a.vm.stack.drop_last().push(word);
    let ready = ReplayState { stack, fuel: after.fuel as usize, ..a.vm };
    let vm = ReplayState { frame: crate::control::ReplayFrame { pc: 8, ..a.vm.frame }, ..ready };
    let next = RowPoint { active: crate::front_guard::RowFrame { vm, ..a },
        heaps: q.heaps.push(m), ..q };

    assert(before.stack@.len() == a.vm.stack.len() && before.stack@.last() == 1);
    assert(1 < before.heap@.len());
    relay::source_len_projection_matches(before, after);
    assert(after.stack@ == before.stack@.drop_last().push(word.value));
    assert(after.fuel <= a.vm.fuel <= usize::MAX);
    assert forall |i: int| 0 <= i < stack.len() implies
        #[trigger] values(stack)[i] == after.stack@[i] by {
        if i < n {
            assert(stack[i] == a.vm.stack[i]);
            assert(after.stack@[i] == before.stack@[i]);
        }
    }
    assert(ext_equal(values(stack), after.stack@));

    let k = Kind::Op(13);
    let r = procedure::returned(word.value);
    let args = a.vm.stack.subrange(n, a.vm.stack.len() as int);
    assert(a.kind(fs) == k);
    procedure::buffer_arity(k);
    assert(args[0] == a.vm.stack.last());
    assert(a.vm.stack.take(n) =~= a.vm.stack.drop_last());
    assert(procedure::buffer_effect(k, bytes, &m, &m, args, r));
    assert(procedure::can_invoke(k, PRIMITIVES@, m.words().len() as usize,
        a.vm.frame.base, a.vm.stack, a.vm.fuel));
    assert(procedure::buffer_completion(k, bytes, &m, &m, a.vm.stack, stack,
        a.vm.fuel, ready.fuel, r, Ok(())));
    assert(procedure::buffer_transition(k, bytes, &m, &m, a.vm.frame.base, a.vm.stack,
        stack, a.vm.fuel, ready.fuel, Ok(())));
    assert(q.data_done(fs, bytes, next, ready));
    assert(procedure::step_result::<()>(fs, parse as int, ready, vm, Ok(ReplayProgress::Moved)));
    assert(q.vm_step(fs, bytes, next));
    next
}

#[verifier::spinoff_prover]
proof fn from_point(fs:Seq<Function>,bytes:Seq<u8>,files:Output,path:DrivePath,at:int,i:usize,h:&H)
    requires 0<=at<path.v.len(),visit(fs,bytes,files,path,at),
        path.start.initial(fs,bytes,path.budget),path.start.starts(fs,path.v,path.seg),
        input(h,path.v[at]),12<=i<=27,path.v[at].active.kind(fs)==Kind::Op(i),
        path.v[at].active.vm.frame.base+operands(i)<=path.v[at].active.vm.stack.len(),
    ensures site(fs,bytes,files,path.v[at],i),h.bounded(),operands(i)<=h.stack@.len(),
        path.v[at].heaps.len()>0,
{
    let a=path.v[at].active;
    let pc=a.vm.frame.pc as int;
    let code=fs[a.id as int].code@;
    let p=choose |p:Positions| #[trigger] p.located(fs,bytes,a.id,files)
        && p.at[pc].live && p.emit[pc]
        && p.at[pc].out.rust.len()<p.at[pc+1].out.rust.len()
        && interval(p.at[pc],code[pc],bytes,p.emit[pc],p.at[pc+1],files);
    assert(statement::rust_line(code[pc],bytes,true)==b"h.op("@+decimal(i as u64)+b");\n"@);
    let m=path.v[at].heaps.last();
    valid(h,&m,a.vm.stack,a.vm.fuel);
}
spec fn compared(h:&H,end:&H,q:RowPoint,next:&ReplayHeap,t:Seq<ReplayWord>,left:usize,out:Answer,i:usize)->bool {
    let s=q.active.vm.stack;
    let m=q.heaps.last();
    &&& i<=15 ==> h.env(end)
    &&& (end.fault==0)==out.is_ok()
    &&& if i==12 {done(h,end,&m,next,s,t,left,out)}
        else if i<=15 {access_aligned(h,end,&m,next,s,t,left,out,i as u64)}
        else if i==19 {slice_aligned(h,end,&m,next,s,t,left,out)}
        else if i==20 {equal_aligned(h,end,&m,next,s,t,left,out)}
        else if i==21 {print_aligned(h,end,&m,next,s,t,left,out)}
        else {edit_aligned(h,end,&m,next,s,t,left,out,i as u64)}
}
#[verifier::spinoff_prover]
proof fn compare(h:&H,end:&H,q:RowPoint,next:&ReplayHeap,t:Seq<ReplayWord>,left:usize,out:Answer,i:usize,bytes:Seq<u8>)
    requires 12<=i<=21,h.bounded(),input(h,q),q.active.vm.frame.base+operands(i)<=q.active.vm.stack.len(),
        if i==12 {h.op12(end)&&h.env(end)} else if i<=15 {h.ran(end,i as u64)}
        else if i==19 {h.sliced(end)} else if i==20 {h.equal_result(end)}
        else if i==21 {h.printed(end)} else {h.edit_result(end,i as u64)},
        next.valid(),procedure::buffer_transition(Kind::Op(i),bytes,&q.heaps.last(),next,q.active.vm.frame.base,
           q.active.vm.stack,t,q.active.vm.fuel,left,out),
    ensures compared(h,end,q,next,t,left,out,i),
{
    let a=q.active.vm;
    if i==12 {join(h,end,&q.heaps.last(),next,a.stack,t,bytes,a.frame.base,a.fuel,left,out);}
    else if i<=15 {join_access(h,end,&q.heaps.last(),next,a.stack,t,bytes,a.frame.base,a.fuel,left,out,i as u64);}
    else if i==19 {join_slice(h,end,&q.heaps.last(),next,a.stack,t,bytes,a.frame.base,a.fuel,left,out);}
    else if i==20 {join_equal(h,end,&q.heaps.last(),next,a.stack,t,bytes,a.frame.base,a.fuel,left,out);}
    else if i==21 {join_print(h,end,&q.heaps.last(),next,a.stack,t,bytes,a.frame.base,a.fuel,left,out);}
    else {join_edit(h,end,&q.heaps.last(),next,a.stack,t,bytes,a.frame.base,a.fuel,left,out,i as u64);}
}
// Unlike a buffer instruction, drop does not append a heap version.
type IntrinsicResult = Result<(),DataFault<()>>;
spec fn drop_aligned(h:&H,end:&H,s:Seq<ReplayWord>,t:Seq<ReplayWord>,left:usize,out:IntrinsicResult)->bool {
    &&& h.dropped(end) && end.stack@==values(t) && end.fuel==left
    &&& out==if h.fuel<2 {Err(DataFault::Take(Fault::Fuel))}
        else if s.len()==0 {Err(DataFault::Take(Fault::Stack))} else {Ok(())}
    &&& t==if out.is_ok() {s.drop_last()} else {s}
}

#[verifier::spinoff_prover]
proof fn join_drop(h:&H,end:&H,s:Seq<ReplayWord>,t:Seq<ReplayWord>,base:usize,
        slots:Seq<ReplayWord>,locals:Seq<ReplayWord>,f:usize,left:usize,out:IntrinsicResult)
    requires h.dropped(end),h.stack@==values(s),h.fuel==f,
        base<=s.len(),base<s.len() || s.len()==0,
        procedure::intrinsic_result(Kind::Op(22),h.mode,base,s,slots,f,t,locals,left,out),
    ensures drop_aligned(h,end,s,t,left,out),slots==locals,
        crate::control::frame_prefix(s,t,base as nat),
{
    let status=procedure::argument_status::<()>(22,1,0,base,s,f);
    assert(out==status.0);
    if f<2 || s.len()==0 {
        assert(ext_equal(s.take(s.len() as int),s));
    } else {
        assert(base<s.len());
        assert(ext_equal(s.take(s.len()-1),s.drop_last()));
        assert(ext_equal(values(s.drop_last()),values(s).drop_last()));
        assert(ext_equal(s.take(base as int),t.take(base as int)));
    }
}

// H.take sees the physical stack only. In a nonempty caller's frame
// the callee needs its own operand before these two executions agree.
fn drop_step(h:&mut H,s:&mut Vec<ReplayWord>,slots:&mut [ReplayWord],f:&mut usize,base:usize)->(out:IntrinsicResult)
    requires old(h).fault==0,old(h).stack@==values(old(s)@),old(h).fuel==*old(f),
        base<=old(s)@.len()<=16384,base<old(s)@.len() || old(s)@.len()==0,
    ensures drop_aligned(old(h),final(h),old(s)@,final(s)@,*final(f),out),
        final(slots)@==old(slots)@,crate::control::frame_prefix(old(s)@,final(s)@,base as nat),
{
    let _=h.op(22);
    let out=procedure::intrinsic_step(Kind::Op(22),h.mode,s,slots,base,f);
    proof {join_drop(old(h),h,old(s)@,s@,base,old(slots)@,slots@,*old(f),*f,out);}
    out
}

#[verifier::spinoff_prover]
fn empty_local_frame(h:&mut H,s:&mut Vec<ReplayWord>,slots:&mut [ReplayWord],f:&mut usize,b:usize)->(out:IntrinsicResult)
    requires old(h).fault==0,old(h).stack@==values(old(s)@),old(h).fuel==*old(f),*old(f)>=2,
        0<b<=16384,old(s)@.len()==b,
    ensures out==Err(DataFault::Take(Fault::Stack)),*final(f)+2==*old(f),final(h).fuel==*final(f),
        final(s)@==old(s)@,final(h).fault==0,final(h).stack@.len()+1==b,final(h).stack@!=values(final(s)@),
{
    let out=procedure::intrinsic_step(Kind::Op(22),h.mode,s,slots,b,f);
    let _=h.op(22);
    proof {assert(ext_equal(old(s)@.take(b as int),old(s)@));}
    out
}

// Read mode needs no operands, even at an empty entry frame. The native
// stack stores just the value. Replay must also clear the word's origin.
spec fn mode_aligned(h:&H,end:&H,s:Seq<ReplayWord>,t:Seq<ReplayWord>,left:usize,out:IntrinsicResult)->bool {
    &&& h.read_mode(end) && end.stack@==values(t) && end.fuel==left
    &&& out==if h.fuel==0 {Err(DataFault::Take(Fault::Fuel))}
        else if h.fuel==1 {Err(DataFault::Output(Fault::Fuel))}
        else if s.len()==16384 {Err(DataFault::Output(Fault::Stack))}
        else {Ok(())}
    &&& t==if out.is_ok() {s.push(ReplayWord{value:h.mode,origin:None})} else {s}
}

#[verifier::spinoff_prover]
proof fn join_mode(h:&H,end:&H,s:Seq<ReplayWord>,t:Seq<ReplayWord>,base:usize,
        slots:Seq<ReplayWord>,locals:Seq<ReplayWord>,f:usize,left:usize,out:IntrinsicResult)
    requires h.read_mode(end),h.stack@==values(s),h.fuel==f,base<=s.len()<=16384,
        procedure::intrinsic_result(Kind::Op(27),h.mode,base,s,slots,f,t,locals,left,out),
    ensures mode_aligned(h,end,s,t,left,out),slots==locals,
        crate::control::frame_prefix(s,t,base as nat),
{
    if f==0 {
        assert(out==Err(DataFault::Take(Fault::Fuel)));
        assert(ext_equal(s.take(s.len() as int),s));
    } else if f==1 {
        assert(out==Err(DataFault::Output(Fault::Fuel)));
    } else if s.len()==16384 {
        assert(out==Err(DataFault::Output(Fault::Stack)));
    } else {
        assert(out.is_ok());
        assert(ext_equal(out.unwrap(),()));
        assert(ext_equal(values(t),values(s).push(h.mode)));
        assert(ext_equal(s.take(base as int),t.take(base as int)));
    }
}

fn mode_step(h:&mut H,s:&mut Vec<ReplayWord>,slots:&mut [ReplayWord],f:&mut usize,base:usize)->(out:IntrinsicResult)
    requires old(h).fault==0,old(h).stack@==values(old(s)@),old(h).fuel==*old(f),
        base<=old(s)@.len()<=16384,
    ensures mode_aligned(old(h),final(h),old(s)@,final(s)@,*final(f),out),
        final(slots)@==old(slots)@,crate::control::frame_prefix(old(s)@,final(s)@,base as nat),
{
    let _=h.op(27);
    let out=procedure::intrinsic_step(Kind::Op(27),h.mode,s,slots,base,f);
    proof {join_mode(old(h),h,old(s)@,s@,base,old(slots)@,slots@,*old(f),*f,out);}
    out
}

// The local transition allows a full stack. A recorded execution has
// at most 127 suspended callers and at most 128 words in the active frame.
#[verifier::spinoff_prover]
proof fn live_prefix_bound(fs:Seq<Function>,bytes:Seq<u8>,files:Output,path:DrivePath,n:int)
    requires 0<=n<path.v.len(),path.start.initial(fs,bytes,path.budget),path.start.starts(fs,path.v,path.seg),visit(fs,bytes,files,path,n),
    ensures path.v[n].callers.len()<=127,path.v[n].active.vm.frame.base<=16129,
        path.v[n].active.vm.stack.len()<=16257,
{
    assert(path.v[0].active.vm.frame.base==0);
    assert(path.v[n].active.vm.frame.depth==path.v[n].callers.len()+1);
    assert(path.v[n].active.vm.frame.base<=127*path.v[n].callers.len());
}

spec fn moved(fs:Seq<Function>,bytes:Seq<u8>,files:Output,path:DrivePath,at:int,i:usize,h:&H,end:&H)->bool {
    let q=path.v[at];
    let r=path.v[at+1];
    let a=q.active.vm;
    let b=r.active.vm;
    &&& site(fs,bytes,files,q,i)
    &&& q.heaps.len()>0
    &&& r.active.id==q.active.id && r.callers==q.callers && r.active.slots==q.active.slots
    &&& b.frame.pc==a.frame.pc+1 && b.frame.base==a.frame.base && b.frame.depth==a.frame.depth
    &&& r.files==q.files && path.seg[at]==path.seg[at+1]
    &&& end.fault==0 && end.fuel+paid(i)==h.fuel
    &&& if i==22 {
        r.heaps==q.heaps && drop_aligned(h,end,a.stack,b.stack,b.fuel,Ok(()))
    } else if i==27 {
        r.heaps==q.heaps && mode_aligned(h,end,a.stack,b.stack,b.fuel,Ok(()))
    } else {
        r.heaps==q.heaps.push(r.heaps.last()) && compared(h,end,q,&r.heaps.last(),b.stack,b.fuel,Ok(()),i)
    }
}
#[verifier::spinoff_prover]
fn edge(h:&mut H,i:usize,Ghost(fs):Ghost<Seq<Function>>,Ghost(bytes):Ghost<Seq<u8>>,
        Ghost(files):Ghost<Output>,Ghost(path):Ghost<DrivePath>,Ghost(at):Ghost<int>)
    requires (12<=i<=22 || i==27), 0<=at<path.v.len()-1,
        path.start.initial(fs,bytes,path.budget),path.start.starts(fs,path.v,path.seg),
        record_run(fs,bytes,path.v,path.seg),render::indexed(fs,bytes,files),
        path.v[at].active.kind(fs)==Kind::Op(i),input(old(h),path.v[at]),
    ensures moved(fs,bytes,files,path,at,i,old(h),final(h)),input(final(h),path.v[at+1]),
        final(h).files==old(h).files,final(h).budget==old(h).budget,
        final(h).bytes==old(h).bytes,final(h).pending==old(h).pending,final(h).name==old(h).name,
{
    let ghost q=path.v[at];
    let ghost r=path.v[at+1];
    let ghost a=q.active.vm;
    let ghost b=r.active.vm;
    proof {
        render::project(fs,bytes,files,path);
        assert(visit(fs,bytes,files,path,at));
        if i==22 {
            assert(q.record_step(fs,bytes,r,&path.seg[at],&path.seg[at+1]));
            assert(a.frame.base<a.stack.len());
        } else if i==27 {
            assert(a.frame.base<=a.stack.len());
        } else {
            assert(statement::buffer_action(fs,bytes,q,r));
            procedure::buffer_arity(Kind::Op(i));
        }
        assert(a.frame.base+operands(i)<=a.stack.len());
        from_point(fs,bytes,files,path,at,i,h);
    }
    let _=h.op(i as u64);
    if i==27 {
        proof {
            assert(q.record_step(fs,bytes,r,&path.seg[at],&path.seg[at+1]));
            procedure::replay_mode();
            join_mode(old(h),h,a.stack,b.stack,a.frame.base,q.active.slots,r.active.slots,a.fuel,b.fuel,Ok(()));
        }
        return;
    }
    if i==22 {
        proof {
            procedure::replay_mode();
            join_drop(old(h),h,a.stack,b.stack,a.frame.base,q.active.slots,r.active.slots,a.fuel,b.fuel,Ok(()));
        }
        return;
    }
    proof {
        assert(q.record_step(fs,bytes,r,&path.seg[at],&path.seg[at+1]));
        assert(q.vm_step(fs,bytes,r));
        let ready=choose |u:ReplayState| #[trigger] q.data_done(fs,bytes,r,u)
            && procedure::step_result::<()>(fs,q.active.id as int,u,b,Ok(ReplayProgress::Moved));
        assert(ready.frame==a.frame);
        assert(ext_equal(b.stack,ready.stack)&&b.fuel==ready.fuel);
        assert(procedure::buffer_transition(Kind::Op(i),bytes,&q.heaps.last(),&r.heaps.last(),
            a.frame.base,a.stack,b.stack,a.fuel,b.fuel,Ok(())));
        compare(old(h),h,q,&r.heaps.last(),b.stack,b.fuel,Ok(()),i,bytes);
    }
}
spec fn refused(fs:Seq<Function>,bytes:Seq<u8>,files:Output,path:DrivePath,stop:Stopped,
        id:usize,pos:usize,op:Operation,i:usize,h:&H,end:&H)->bool {
    let q=path.v.last();
    let a=q.active.vm;
    &&& q.heaps.len()>0 && site(fs,bytes,files,q,i)
    &&& q.active.id==id && fs[id as int].code@[a.frame.pc as int].pos==pos
    &&& stop.files==q.files && stop.segment==path.seg.last()
    &&& end.fault!=0 && stop.fuel==end.fuel
    &&& match op {
        Operation::Fail(ans)=>i==23 && stop.heap==q.heaps.last()
            && classified(h,end,&stop.heap,a.stack,a.fuel,stop.stack,stop.fuel,ans)
            && (forall |r:RowPoint| !(#[trigger] q.vm_step(fs,bytes,r)))
            && 3+crate::front_guard::vm_spent(fs,path.v,(path.v.len()-1) as nat)
               +(if a.fuel<2 {a.fuel as int}else{2int})+stop.fuel==path.budget,
        Operation::Intrinsic(ans)=>stop.heap==q.heaps.last() && if i==27 {
            a.stack.len()<=16257 && a.fuel<=1 && end.fault==1 && stop.fuel==0
                && mode_aligned(h,end,a.stack,stop.stack,stop.fuel,ans)
        } else {i==22 && ans==Err(DataFault::Take(Fault::Fuel))
            && drop_aligned(h,end,a.stack,stop.stack,stop.fuel,ans)},
        Operation::Buffer(ans)=>i<=21 && ans.is_err() &&
            compared(h,end,q,&stop.heap,stop.stack,stop.fuel,ans,i),
        _=>false,
    }
}
#[verifier::spinoff_prover]
fn stop_at(h:&mut H,i:usize,Ghost(fs):Ghost<Seq<Function>>,Ghost(bytes):Ghost<Seq<u8>>,
        Ghost(files):Ghost<Output>,Ghost(path):Ghost<DrivePath>,Ghost(stop):Ghost<Stopped>,
        Ghost(id):Ghost<usize>,Ghost(pos):Ghost<usize>,Ghost(op):Ghost<Operation>)
    requires (12<=i<=23 || i==27),path.failed(fs,bytes,stop,DriveFault::Data(id,pos,op)),
        render::indexed(fs,bytes,files),
        path.v.last().active.kind(fs)==Kind::Op(i),input(old(h),path.v.last()),
    ensures refused(fs,bytes,files,path,stop,id,pos,op,i,old(h),final(h)),
        same(final(h),&stop.heap,stop.stack,stop.fuel), !input(final(h),path.v.last()),
        final(h).files==old(h).files,final(h).budget==old(h).budget,
{
    let ghost q=path.v.last();
    let ghost a=q.active.vm;
    proof {
        let at=path.v.len()-1;
        render::project(fs,bytes,files,path);
        assert(visit(fs,bytes,files,path,at));
        assert(procedure::valid_function(fs,PRIMITIVES@,q.active.id as int));
        assert(procedure::valid_row(fs,PRIMITIVES@,q.active.id as int,a.frame.pc as int));
        if i==22 {crate::audit_rules::drop_row();}
        else if i==27 {crate::audit_rules::mode_row();live_prefix_bound(fs,bytes,files,path,at);}
        else if i==23 {crate::audit_rules::fail_row();}
        else {crate::audit_rules::buffer_rows(); procedure::buffer_arity(Kind::Op(i));}
        assert(a.frame.base+operands(i)<=a.stack.len());
        from_point(fs,bytes,files,path,at,i,h);
    }
    let _=h.op(i as u64);
    proof {
        if let Operation::Fail(ans)=op {
            assert(i==23);
            crate::front_guard::record_prefix(fs,bytes,path.v,path.seg);
            crate::front_guard::vm_failed(fs,bytes,path.v,stop.stack,stop.fuel,ans);
            join_fail(old(h),h,&q.heaps.last(),a.stack,a.fuel,a.frame.base,stop.stack,stop.fuel,ans);
        } else if let Operation::Intrinsic(ans)=op {
            assert(ans.is_err());
            procedure::replay_mode();
            if i==27 {
                join_mode(old(h),h,a.stack,stop.stack,a.frame.base,q.active.slots,q.active.slots,a.fuel,stop.fuel,ans);
            } else {
                assert(i==22);
                join_drop(old(h),h,a.stack,stop.stack,a.frame.base,q.active.slots,q.active.slots,a.fuel,stop.fuel,ans);
            }
        } else if let Operation::Buffer(ans)=op {
            assert(ans.is_err());
            compare(old(h),h,q,&stop.heap,stop.stack,stop.fuel,ans,i,bytes);
        } else {
            assert(false);
        }
    }
}

spec fn paid(i:usize) -> int {
    if i==12 || i==22 || i==27 {2} else if i==19 {5} else if i==14 || i==15 || i==20 {4} else {3}
}

// Two adjacent instructions use the same mutable state. The first result
// supplies the second input, including the heap after a write or allocation.
#[verifier::spinoff_prover]
fn two(h:&mut H,i:usize,j:usize,Ghost(fs):Ghost<Seq<Function>>,Ghost(bytes):Ghost<Seq<u8>>,
       Ghost(files):Ghost<Output>,Ghost(path):Ghost<DrivePath>,Ghost(at):Ghost<int>)
    requires 12<=i<=22,12<=j<=22,0<=at<path.v.len()-2,
        path.start.initial(fs,bytes,path.budget),path.start.starts(fs,path.v,path.seg),
        record_run(fs,bytes,path.v,path.seg),render::indexed(fs,bytes,files),
        path.v[at].active.kind(fs)==Kind::Op(i),path.v[at+1].active.kind(fs)==Kind::Op(j),
        input(old(h),path.v[at]),
    ensures input(final(h),path.v[at+2]),final(h).fuel+paid(i)+paid(j)==old(h).fuel,
        path.v[at+2].active.vm.frame.pc==path.v[at].active.vm.frame.pc+2,
        path.v[at+2].files==path.v[at].files,path.seg[at+2]==path.seg[at],
        exists |mid:H| #[trigger] moved(fs,bytes,files,path,at,i,old(h),&mid)
            && moved(fs,bytes,files,path,at+1,j,&mid,final(h)),
{
    edge(h,i,Ghost(fs),Ghost(bytes),Ghost(files),Ghost(path),Ghost(at));
    let ghost mid=*h;
    edge(h,j,Ghost(fs),Ghost(bytes),Ghost(files),Ghost(path),Ghost(at+1));
    proof {assert(moved(fs,bytes,files,path,at,i,old(h),&mid));}
}

#[verifier::spinoff_prover]
fn then_stop(h:&mut H,i:usize,j:usize,Ghost(fs):Ghost<Seq<Function>>,Ghost(bytes):Ghost<Seq<u8>>,
        Ghost(files):Ghost<Output>,Ghost(path):Ghost<DrivePath>,Ghost(stop):Ghost<Stopped>,
        Ghost(id):Ghost<usize>,Ghost(pos):Ghost<usize>,Ghost(op):Ghost<Operation>)
    requires 12<=i<=22,12<=j<=23,path.v.len()>=2,
        path.failed(fs,bytes,stop,DriveFault::Data(id,pos,op)),render::indexed(fs,bytes,files),
        path.v[path.v.len()-2].active.kind(fs)==Kind::Op(i),path.v.last().active.kind(fs)==Kind::Op(j),
        input(old(h),path.v[path.v.len()-2]),
    ensures same(final(h),&stop.heap,stop.stack,stop.fuel),!input(final(h),path.v.last()),
        final(h).fuel+paid(i)<=old(h).fuel,
        stop.files==path.v[path.v.len()-2].files,stop.segment==path.seg[path.v.len()-2],
        exists |mid:H| #[trigger] moved(fs,bytes,files,path,path.v.len()-2,i,old(h),&mid)
            && refused(fs,bytes,files,path,stop,id,pos,op,j,&mid,final(h)),
{
    let ghost at=path.v.len()-2;
    edge(h,i,Ghost(fs),Ghost(bytes),Ghost(files),Ghost(path),Ghost(at));
    let ghost mid=*h;
    stop_at(h,j,Ghost(fs),Ghost(bytes),Ghost(files),Ghost(path),Ghost(stop),Ghost(id),Ghost(pos),Ghost(op));
    proof {assert(moved(fs,bytes,files,path,at,i,old(h),&mid));}
}

// A prefix of a recorded execution. Each intermediate state is the output
// of one step and the input of the next, including when a buffer was edited.
spec fn positions(fs:Seq<Function>,path:DrivePath,at:int,ids:Seq<usize>)->bool {
    &&& 0<=at && at+ids.len()<path.v.len()
    &&& forall|k:int| 0<=k<ids.len() ==> (12<=(#[trigger] ids[k])<=22 || ids[k]==27)
        && path.v[at+k].active.kind(fs)==Kind::Op(ids[k])
}
spec fn charges(ids:Seq<usize>,n:nat)->int
    decreases n,
{
    if n==0 {0} else {charges(ids,(n-1) as nat)+paid(ids[n-1])}
}
spec fn linked(fs:Seq<Function>,bytes:Seq<u8>,files:Output,path:DrivePath,at:int,
        ids:Seq<usize>,n:nat,first:&H,end:&H)->bool
    decreases n,
{
    if n==0 {*first==*end}
    else {
        exists |mid:H| #[trigger] moved(fs,bytes,files,path,at+n-1,ids[n-1],&mid,end)
            && linked(fs,bytes,files,path,at,ids,(n-1) as nat,first,&mid)
    }
}

#[verifier::spinoff_prover]
fn run_accesses(h:&mut H,ids:&[usize],Ghost(fs):Ghost<Seq<Function>>,Ghost(bytes):Ghost<Seq<u8>>,
        Ghost(files):Ghost<Output>,Ghost(path):Ghost<DrivePath>,Ghost(at):Ghost<int>)
    requires positions(fs,path,at,ids@),input(old(h),path.v[at]),
        path.start.initial(fs,bytes,path.budget),path.start.starts(fs,path.v,path.seg),
        record_run(fs,bytes,path.v,path.seg),render::indexed(fs,bytes,files),
    ensures linked(fs,bytes,files,path,at,ids@,ids@.len(),old(h),final(h)),
        ids@.len()==0 ==> *final(h)==*old(h),
        input(final(h),path.v[at+ids@.len()]),
        final(h).fuel+charges(ids@,ids@.len())==old(h).fuel,
        path.v[at+ids@.len()].active.vm.frame.pc==path.v[at].active.vm.frame.pc+ids@.len(),
        path.v[at+ids@.len()].files==path.v[at].files,path.seg[at+ids@.len()]==path.seg[at],
{
    let mut k=0usize;
    while k<ids.len()
        invariant k<=ids.len(),positions(fs,path,at,ids@),
            path.start.initial(fs,bytes,path.budget),path.start.starts(fs,path.v,path.seg),
            record_run(fs,bytes,path.v,path.seg),render::indexed(fs,bytes,files),
            linked(fs,bytes,files,path,at,ids@,k as nat,old(h),h),
            input(h,path.v[at+k]),
            h.fuel+charges(ids@,k as nat)==old(h).fuel,
            path.v[at+k].active.vm.frame.pc==path.v[at].active.vm.frame.pc+k,
            path.v[at+k].files==path.v[at].files,path.seg[at+k]==path.seg[at],
        decreases ids.len()-k,
    {
        let ghost mid=*h;
        let i=ids[k];
        edge(h,i,Ghost(fs),Ghost(bytes),Ghost(files),Ghost(path),Ghost(at+k));
        proof {
            assert(moved(fs,bytes,files,path,at+k,i,&mid,h));
            let n=(k+1) as nat;
            assert(linked(fs,bytes,files,path,at,ids@,(n-1) as nat,old(h),&mid));
            assert(moved(fs,bytes,files,path,at+n-1,ids@[n-1],&mid,h));
            assert(exists |q:H| #[trigger] moved(fs,bytes,files,path,at+n-1,ids@[n-1],&q,h)
                && linked(fs,bytes,files,path,at,ids@,(n-1) as nat,old(h),&q));
            assert(linked(fs,bytes,files,path,at,ids@,(k+1) as nat,old(h),h));
        }
        k+=1;
    }
}

#[verifier::spinoff_prover]
fn run_to_stop(h:&mut H,ids:&[usize],last:usize,Ghost(fs):Ghost<Seq<Function>>,Ghost(bytes):Ghost<Seq<u8>>,
        Ghost(files):Ghost<Output>,Ghost(path):Ghost<DrivePath>,Ghost(at):Ghost<int>,Ghost(stop):Ghost<Stopped>,
        Ghost(id):Ghost<usize>,Ghost(pos):Ghost<usize>,Ghost(op):Ghost<Operation>)
    requires positions(fs,path,at,ids@),input(old(h),path.v[at]),
        at+ids@.len()==path.v.len()-1,(12<=last<=23 || last==27),path.v.last().active.kind(fs)==Kind::Op(last),
        path.failed(fs,bytes,stop,DriveFault::Data(id,pos,op)),render::indexed(fs,bytes,files),
    ensures same(final(h),&stop.heap,stop.stack,stop.fuel),final(h).fault!=0,
        stop.files==path.v[at].files,stop.segment==path.seg[at],
        final(h).fuel+charges(ids@,ids@.len())<=old(h).fuel,
        exists |mid:H| #[trigger] refused(fs,bytes,files,path,stop,id,pos,op,last,&mid,final(h))
            && linked(fs,bytes,files,path,at,ids@,ids@.len(),old(h),&mid)
            && input(&mid,path.v.last()) && mid.fuel+charges(ids@,ids@.len())==old(h).fuel,
{
    run_accesses(h,ids,Ghost(fs),Ghost(bytes),Ghost(files),Ghost(path),Ghost(at));
    let ghost mid=*h;
    stop_at(h,last,Ghost(fs),Ghost(bytes),Ghost(files),Ghost(path),Ghost(stop),Ghost(id),Ghost(pos),Ghost(op));
    proof {assert(refused(fs,bytes,files,path,stop,id,pos,op,last,&mid,h));}
}
}
impl H {
verus! {
// The buffer method sees the initial heap after the dispatcher has charged
// and popped its arguments. The method itself preserves this stack and fuel.
spec fn after_args(&self,end:&H)->H {
    H {stack:end.stack, fuel:end.fuel, ..*self}
}
spec fn bounded(&self)->bool {
    self.ready() && forall |j:int| 0<=j<self.heap@.len() ==> #[trigger] self.heap@[j]@.len()<=32000000
}
spec fn edit_result(&self,new:&H,i:u64)->bool {
    let f=self.fuel;
    let n=self.stack@.len();
    let x=self.stack@[n-2];
    let y=self.stack@[n-1];
    let right=i==17 && !self.good(y);
    let drop=if f<2 {0int}else if f==2 || right {1int}else{2int};
    &&& new.stack@==self.stack@.take(n-drop)
    &&& new.fuel as int+(if f<3 {f as int}else if right {2int}else{3int})==f
    &&& new.files==self.files && new.budget==self.budget && new.pending==self.pending
    &&& new.table==self.table && new.mode==self.mode && new.bytes==self.bytes
    &&& if f<3 || right || !self.good(x) {
        &&& new.fault==if f<2 {1u8} else if right {8u8} else if f==2 {1u8} else {8u8}
        &&& new.heap@==self.heap@ && new.memory==self.memory
    } else if i==16 {
        &&& self.after_args(new).frame(new,x)
        &&& if self.memory<8 {new.fault==6 && new.heap@==self.heap@ && new.memory==self.memory}
            else {new.fault==0 && new.memory+8==self.memory && new.heap@[x as int]@==self.heap@[x as int]@.push(y)}
    } else if i==17 {
        self.after_args(new).complete(new,x,y,0,self.heap@[y as int]@.len() as int)
    } else {
        self.after_args(new).cut_paid(new,x,y)
    }
}
}
}
verus! {
spec fn edit_status(h:&H,i:u64)->Answer {
    let x=h.stack@[h.stack@.len()-2];
    let y=h.stack@.last();
    if h.fuel<2 {Err(DataFault::Take(Fault::Fuel))}
    else if i==17 && y>usize::MAX {Err(DataFault::Index)}
    else if i==17 && !h.good(y) {Err(DataFault::Handle(y))}
    else if h.fuel==2 {Err(DataFault::Take(Fault::Fuel))}
    else if x>usize::MAX {Err(DataFault::Host(BufferFault::Index))}
    else if !h.good(x) {Err(DataFault::Host(BufferFault::Handle(x)))}
    else if i==18 && y>usize::MAX {Err(DataFault::Host(BufferFault::Index))}
    else if i==18 && y>h.heap@[x as int]@.len() {Err(DataFault::Host(BufferFault::Cut))}
    else if i==16 && h.memory<8 || i==17 && h.memory<8*h.heap@[y as int]@.len() {
        Err(DataFault::Host(BufferFault::Heap(HeapFault::Cells)))
    } else {Ok(())}
}
spec fn edit_tag(out:Answer,x:u64)->u8 {
    match out {
        Ok(())=>0,
        Err(DataFault::Take(Fault::Fuel))=>1,
        Err(DataFault::Handle(_)) | Err(DataFault::Index) | Err(DataFault::Host(BufferFault::Handle(_)))=>8,
        Err(DataFault::Host(BufferFault::Index))=>if x>usize::MAX {8u8} else {10u8},
        Err(DataFault::Host(BufferFault::Cut))=>10,
        Err(DataFault::Host(BufferFault::Heap(HeapFault::Cells)))=>6,
        _=>255,
    }
}
spec fn edit_aligned(h:&H,end:&H,m:&ReplayHeap,next:&ReplayHeap,s:Seq<ReplayWord>,t:Seq<ReplayWord>,left:usize,out:Answer,i:u64)->bool {
    let x=h.stack@[h.stack@.len()-2];
    let y=h.stack@.last();
    let pops=if h.fuel<2 {0int}else if h.fuel==2 || i==17 && !h.good(y) {1int}else{2int};
    &&& h.edit_result(end,i)
    &&& out==edit_status(h,i) && end.fault==edit_tag(out,x)
    &&& same(end,next,t,left) && t==s.take(s.len()-pops)
    &&& next.used()>=m.used() && next.high()>=m.high()
    &&& next.words().len()==m.words().len()
    &&& if i==18 {
        &&& next.used()==m.used() && next.high()==m.high()
        &&& next.active()<=m.active()
    } else {
        m.grew(next,next.used()-m.used())
    }
}
#[verifier::spinoff_prover]
proof fn grow(h:&H,end:&H,m:&ReplayHeap,next:&ReplayHeap,x:u64)
    requires matched(h,m),h.mode==3,h.good(x),h.after_args(end).frame(end,x),next.valid(),
        m.edited(next,x as usize,end.heap@[x as int]@),end.memory as int+8*next.used()==256000000,
    ensures matched(end,next),
{
    assert forall |j:int| 0<=j<next.words().len() implies #[trigger] end.heap@[j]@==next.words()[j]@ by {
        if j!=x {
            assert(end.heap@[j]==h.heap@[j]);
            assert(next.words()[j]==m.words()[j]);
            assert(h.heap@[j]@==m.words()[j]@);
        }
    }
}
#[verifier::spinoff_prover]
proof fn concat(h:&H,end:&H,m:&ReplayHeap,next:&ReplayHeap,x:u64,y:u64,ok:bool)
    requires matched(h,m),h.mode==3,h.good(x),h.good(y),next.valid(),
        h.after_args(end).complete(end,x,y,0,h.heap@[y as int]@.len() as int),m.cat_effect(next,x as usize,y as usize,ok),
    ensures matched(end,next),end.fault==if ok {0u8}else{6u8},ok==(h.memory>=8*h.heap@[y as int]@.len()),
        next.used()>=m.used(),m.grew(next,next.used()-m.used()),
{
    crate::buffer_rules::replay_limits();
    assert(h.heap@[x as int]@==m.words()[x as int]@);
    assert(h.heap@[y as int]@==m.words()[y as int]@);
    let src=h.heap@[y as int]@;
    let n=end.view_cells(x).len()-h.view_cells(x).len();
    if n<src.len() {assert(end.memory<8);}
    assert(n==next.used()-m.used());
    assert(ext_equal(src.take(n),src.subrange(0,n)));
    assert(m.edited(next,x as usize,end.heap@[x as int]@));
    grow(h,end,m,next,x);
}
#[verifier::spinoff_prover]
proof fn apply_edit(h:&H,end:&H,m:&ReplayHeap,next:&ReplayHeap,i:u64,args:Seq<ReplayWord>,r:procedure::BufferResult,bytes:Seq<u8>)
    requires 16<=i<=18,h.bounded(),2<=h.stack@.len(),matched(h,m),h.edit_result(end,i),next.valid(),
        h.fuel>=3,args.len()==2,args[0].value==h.stack@[h.stack@.len()-2],args[1].value==h.stack@.last(),
        i==17 ==> h.good(args[1].value),
        procedure::buffer_effect(Kind::Op(i as usize),bytes,m,next,args,r),
    ensures matched(end,next),next.used()>=m.used(),next.high()>=m.high(),next.words().len()==m.words().len(),
        if i==18 {next.used()==m.used() && next.high()==m.high() && next.active()<=m.active()}
        else {m.grew(next,next.used()-m.used())},
        r==match edit_status(h,i) {Ok(())=>Ok(None),Err(DataFault::Host(e))=>Err(e),_=>Err(BufferFault::Cut)},
        end.fault==edit_tag(edit_status(h,i),args[0].value),
{
    crate::buffer_rules::replay_limits();
    let x=args[0].value;
    let y=args[1].value;
    if h.good(x) {
        assert(h.heap@[x as int]@==m.words()[x as int]@);
        if i==17 {concat(h,end,m,next,x,y,r.is_ok());}
        else if i==16 && h.memory>=8 || i==18 && y<=h.heap@[x as int]@.len() {
            grow(h,end,m,next,x);
        }
    }
}
#[verifier::spinoff_prover]
proof fn join_edit(h:&H,end:&H,m:&ReplayHeap,next:&ReplayHeap,s:Seq<ReplayWord>,t:Seq<ReplayWord>,
        bytes:Seq<u8>,base:usize,f:usize,left:usize,out:Answer,i:u64)
    requires 16<=i<=18,h.bounded(),same(h,m,s,f),base+2<=s.len(),h.edit_result(end,i),next.valid(),
        procedure::buffer_transition(Kind::Op(i as usize),bytes,m,next,base,s,t,f,left,out),
    ensures edit_aligned(h,end,m,next,s,t,left,out,i),
{
    let op=Kind::Op(i as usize);
    let n=s.len()-2;
    let x=s[n].value;
    let y=s.last().value;
    procedure::buffer_arity(op);
    crate::audit_rules::buffer_rows();
    assert(h.stack@[n]==x && h.stack@.last()==y);
    if f>=3 && (i!=17 || h.good(y)) {
        assert(procedure::can_invoke(op,procedure::PRIMITIVES@,m.words().len() as usize,base,s,f));
        let r=choose |r:procedure::BufferResult| procedure::buffer_completion(op,bytes,m,next,s,t,f,left,r,out);
        let args=s.subrange(n,s.len() as int);
        assert(args[0].value==x && args[1].value==y);
        apply_edit(h,end,m,next,i,args,r,bytes);
        assert(matches!(edit_status(h,i),Ok(()) | Err(DataFault::Host(_))));
    } else {
        assert(!procedure::can_invoke(op,procedure::PRIMITIVES@,m.words().len() as usize,base,s,f));
        assert(*next==*m);
    }
    assert(out==edit_status(h,i));
    assert(end.fault==edit_tag(out,x));
    assert(left==end.fuel);
    let p=s.len()-(if f<2 {0int}else if f==2 || i==17 && !h.good(y) {1int}else{2int});
    assert(t==s.take(p));
    assert(ext_equal(values(s.take(p)),values(s).take(p)));
}
proof fn valid(h:&H,m:&ReplayHeap,s:Seq<ReplayWord>,f:usize)
    requires same(h,m,s,f),s.len()<=16384,h.mode==3,h.fault==0,h.table==0,
    ensures h.bounded(),
{
    crate::buffer_rules::replay_limits();
    assert forall |j:int| 0<=j<h.heap@.len() implies #[trigger] h.heap@[j]@.len()<=32000000 by {
        assert(h.heap@[j]@==m.words()[j]@);
        crate::buffer_rules::buffer_bound(m.words(),j,m.words().len());
    }
}
fn edit_step(h:&mut H,m:&mut ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,base:usize,bytes:&[u8],i:u64)->(result:Option<Answer>)
    requires 16<=i<=18,same(old(h),old(m),old(s)@,*old(f)),base+2<=old(s)@.len()<=16384,
        old(h).mode==3,old(h).fault==0,old(h).table==0,
    ensures result.is_some(),edit_aligned(old(h),final(h),old(m),final(m),old(s)@,final(s)@,*final(f),result.unwrap(),i),
{
    proof {valid(h,m,s@,*f);}
    let _=h.op(i);
    let out=buffer_step(Kind::Op(i as usize),bytes,m,s,base,f);
    proof {join_edit(old(h),h,old(m),m,old(s)@,s@,bytes@,base,*old(f),*f,out.unwrap(),i);}
    out
}
}
verus! {
#[verifier::spinoff_prover]
fn one_remaining_argument(h:&mut H,m:&mut ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,bytes:&[u8],i:u64)->(r:Option<Answer>)
    requires 16<=i<=18,same(old(h),old(m),old(s)@,*old(f)),b+2<=old(s)@.len()<=16384,
        old(h).mode==3,old(h).fault==0,old(h).table==0,*old(f)==2,old(h).stack@.last()==0,
    ensures r==if i==17 {Some(Err(DataFault::Handle(0)))} else {Some(Err(DataFault::Take(Fault::Fuel)))},
        *final(f)==0,final(h).fuel==0,final(h).fault==if i==17 {8u8}else{1u8},
        final(s)@==old(s)@.take(old(s)@.len()-1),
        final(h).heap@==old(h).heap@,final(h).memory==old(h).memory,
{
    edit_step(h,m,s,f,b,bytes,i)
}
#[verifier::spinoff_prover]
fn self_cat(h:&mut H,m:&mut ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,bytes:&[u8],k:u64)->(r:Option<Answer>)
    requires same(old(h),old(m),old(s)@,*old(f)),b+2<=old(s)@.len()<=16384,
        old(h).mode==3,old(h).fault==0,old(h).table==0,*old(f)>=3,
        old(h).good(1),old(h).stack@.last()==1,old(h).stack@[old(h).stack@.len()-2]==1,
        old(h).memory==8*k,k<=old(h).heap@[1]@.len(),
    ensures r==if k==old(h).heap@[1]@.len() {Some(Ok(()))} else {Some(Err(DataFault::Host(BufferFault::Heap(HeapFault::Cells))))},
        *final(f)+3==*old(f),final(h).memory==0,
        final(h).fault==if k==old(h).heap@[1]@.len() {0u8}else{6u8},
        final(m).used()==old(m).used()+k,final(m).active()==old(m).active()+k,
        final(h).heap@[1]@==old(h).heap@[1]@+old(h).heap@[1]@.take(k as int),
        final(m).words()[1]@==final(h).heap@[1]@,
{
    let out=edit_step(h,m,s,f,b,bytes,17);
    proof {
        let src=old(h).heap@[1]@;
        let j=h.heap@[1]@.len()-src.len();
        assert(old(h).after_args(h).complete(h,1,1,0,src.len() as int));
        if j<src.len() {assert(h.memory<8);}
        assert(j==k);
        assert(ext_equal(src.take(j),src.subrange(0,j)));
        assert(h.heap@[1]@==m.words()[1]@);
    }
    out
}
#[verifier::spinoff_prover]
fn cut_without_refund(h:&mut H,m:&mut ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,bytes:&[u8])->(r:Option<Answer>)
    requires same(old(h),old(m),old(s)@,*old(f)),b+2<=old(s)@.len()<=16384,
        old(h).mode==3,old(h).fault==0,old(h).table==0,*old(f)>=3,
        old(h).good(1),old(h).stack@.last()==0,old(h).stack@[old(h).stack@.len()-2]==1,
    ensures r==Some(Ok(())),final(h).memory==old(h).memory,final(h).heap@[1]@.len()==0,
        final(m).used()==old(m).used(),final(m).high()==old(m).high(),*final(f)+3==*old(f),
{
    edit_step(h,m,s,f,b,bytes,18)
}
}
impl H {
verus! {
// Slice allocates before copying. A fault retains the new handle and its
// paid prefix even if the last step cannot push the handle onto the stack.
pub(super) open spec fn ordinary_slice_input(&self) -> bool {
    let s = self.stack@;
    let src = s[s.len()-3];
    &&& self.admissible() && self.mode == 0 && self.table == 0
    &&& 6 <= self.heap@.len() && 3 <= s.len()
    &&& self.valid(src) && !crate::buffer_rules::is_stream_spec(self.mode, src)
    &&& self.heap@[src as int]@.len() <= 32_000_000
}
spec fn copied(&self,after:&H,x:u64,y:u64,z:u64)->bool {
    let d=self.heap@.len() as int;
    let k=after.heap@[d]@.len() as int;
    &&& after.heap@.len()==d+1
    &&& forall|j:int| 0<=j<d ==> #[trigger] after.heap@[j]==self.heap@[j]
    &&& k<=z && after.heap@[d]@==self.heap@[x as int]@.subrange(y as int,y+k)
    &&& after.memory+8*k==self.memory
    &&& k<z ==> after.memory<8
}
spec fn sliced(&self,end:&H)->bool {
    let f=self.fuel;
    let s=self.stack@;
    let n=s.len()-3;
    let x=s[n]; let y=s[n+1]; let z=s[n+2];
    let d=self.heap@.len();
    let src=self.heap@[x as int]@;
    let issue=f>=4 && self.good(x) && y+z<=src.len() && d<=2000000;
    let built=issue && self.memory>=8*z;
    let push=built && f>4;
    &&& end.files==self.files && end.budget==self.budget && end.pending==self.pending && end.name==self.name
    &&& end.mode==self.mode && end.table==self.table && end.bytes==self.bytes
    &&& end.fuel+(if f<4 {f as int} else if push {5int}else{4int})==f
    &&& end.fault==if f<4 {1u8} else if !self.good(x) {8u8} else if y+z>src.len() {12u8}
          else if d>2000000 {7u8} else if !built {6u8} else if !push {1u8} else {0u8}
    &&& end.stack@==if push {s.take(n).push(d as u64)}
          else {s.take(s.len()-(if f==0 {0int}else if f<4 {f-1}else{3int}))}
    &&& if issue {self.copied(end,x,y,z)} else {end.heap@==self.heap@ && end.memory==self.memory}
}
}
}
verus! {
spec fn slice_status(h:&H)->Answer {
    let n=h.stack@.len()-3;
    let x=h.stack@[n];
    let y=h.stack@[n+1];
    let z=h.stack@[n+2];
    if h.fuel<4 {Err(DataFault::Take(Fault::Fuel))}
    else if x>usize::MAX {Err(DataFault::Host(BufferFault::Index))}
    else if !h.good(x) {Err(DataFault::Host(BufferFault::Handle(x)))}
    else if y+z>h.heap@[x as int]@.len() {Err(DataFault::Host(BufferFault::Heap(HeapFault::Range)))}
    else if h.heap@.len()>2000000 {Err(DataFault::Host(BufferFault::Heap(HeapFault::Handles)))}
    else if h.memory<8*z {Err(DataFault::Host(BufferFault::Heap(HeapFault::Cells)))}
    else if h.fuel==4 {Err(DataFault::Output(Fault::Fuel))}
    else {Ok(())}
}
spec fn slice_tag(out:Answer)->u8 {
    match out {
        Ok(())=>0,
        Err(DataFault::Take(Fault::Fuel)) | Err(DataFault::Output(Fault::Fuel))=>1,
        Err(DataFault::Host(BufferFault::Handle(_))) | Err(DataFault::Host(BufferFault::Index))=>8,
        Err(DataFault::Host(BufferFault::Heap(HeapFault::Range)))=>12,
        Err(DataFault::Host(BufferFault::Heap(HeapFault::Handles)))=>7,
        Err(DataFault::Host(BufferFault::Heap(HeapFault::Cells)))=>6,
        _=>255,
    }
}
spec fn slice_aligned(h:&H,end:&H,m:&ReplayHeap,next:&ReplayHeap,s:Seq<ReplayWord>,t:Seq<ReplayWord>,left:usize,out:Answer)->bool {
    let n=s.len()-3;
    let f=h.fuel;
    let base=s.take(n);
    &&& h.sliced(end)
    &&& same(end,next,t,left)
    &&& out==slice_status(h) && end.fault==slice_tag(out)
    &&& t==if out.is_ok(){base.push(ReplayWord{value:h.heap@.len() as u64,origin:None})}
        else{s.take(s.len()-(if f==0 {0int}else if f<4 {f-1}else{3int}))}
    &&& next.used()>=m.used() && m.grew(next,next.used()-m.used())
    &&& forall|j:int| 0<=j<m.words().len() ==> #[trigger] next.words()[j]==m.words()[j]
    &&& next.words().len()==m.words().len()+
        if out.is_ok() || out==Err(DataFault::Output(Fault::Fuel)) ||
            out==Err(DataFault::Host(BufferFault::Heap(HeapFault::Cells))) {1int}else{0int}
}
#[verifier::spinoff_prover]
proof fn slice_state(h:&H,end:&H,m:&ReplayHeap,next:&ReplayHeap,x:u64,y:u64,z:u64,r:Result<usize,HeapFault>)
    requires h.good(x),matched(h,m),h.bounded(),h.fuel>=4,h.sliced(end),next.valid(),
        h.stack@.len()>=3,x==h.stack@[h.stack@.len()-3],y==h.stack@[h.stack@.len()-2],z==h.stack@.last(),
        m.slice_effect(next,x as usize,y,z,r),
    ensures matched(end,next),next.used()>=m.used(),m.grew(next,next.used()-m.used()),
        r==if y+z>h.heap@[x as int]@.len(){Err(HeapFault::Range)}
            else if h.heap@.len()>2000000 {Err(HeapFault::Handles)}
            else if h.memory<8*z {Err(HeapFault::Cells)} else {Ok(h.heap@.len() as usize)},
        forall|j:int| 0<=j<m.words().len() ==> #[trigger] next.words()[j]==m.words()[j],
{
    crate::buffer_rules::replay_limits();
    let d=h.heap@.len() as int;
    let a=h.heap@[x as int]@;
    assert(a==m.words()[x as int]@);
    if y+z<=a.len() && d<=2000000 {
        assert(h.copied(end,x,y,z));
        let k=end.heap@[d]@.len();
        assert(k==next.used()-m.used());
        assert(next.words()[d]@==a.subrange(y as int,y+k));
        assert forall|j:int| 0<=j<next.words().len() implies #[trigger] end.heap@[j]@==next.words()[j]@ by {
            if j<d {
                assert(next.words()[j]==m.words()[j]);
                assert(h.heap@[j]@==m.words()[j]@);
                assert(end.heap@[j]==h.heap@[j]);
            }
        }
    }
}
#[verifier::spinoff_prover]
proof fn join_slice(h:&H,end:&H,m:&ReplayHeap,next:&ReplayHeap,s:Seq<ReplayWord>,t:Seq<ReplayWord>,
        bytes:Seq<u8>,base:usize,f:usize,left:usize,out:Answer)
    requires h.bounded(),same(h,m,s,f),base+3<=s.len(),h.sliced(end),next.valid(),
        procedure::buffer_transition(Kind::Op(19),bytes,m,next,base,s,t,f,left,out),
    ensures slice_aligned(h,end,m,next,s,t,left,out),
{
    let op=Kind::Op(19);
    let n=s.len()-3;
    let x=s[n].value;
    let y=s[n+1].value;
    let z=s.last().value;
    procedure::buffer_arity(op);
    crate::audit_rules::buffer_rows();
    assert(h.stack@[n]==x && h.stack@[n+1]==y && h.stack@.last()==z);
    if h.good(x) {assert(h.heap@[x as int]@==m.words()[x as int]@);}
    if f>=4 {
        assert(procedure::can_invoke(op,procedure::PRIMITIVES@,m.words().len() as usize,base,s,f));
        let r=choose |r:procedure::BufferResult| procedure::buffer_completion(op,bytes,m,next,s,t,f,left,r,out);
        let args=s.subrange(n,s.len() as int);
        assert(args[0].value==x && args[1].value==y && args[2].value==z);
        assert(procedure::buffer_effect(op,bytes,m,next,args,r));
        if h.good(x) {
            let res=choose |v:Result<usize,HeapFault>| #[trigger] procedure::issued(v)==r &&
                m.slice_effect(next,x as usize,y,z,v);
            slice_state(h,end,m,next,x,y,z,res);
        }
    } else {
        assert(out==Err(DataFault::Take(Fault::Fuel)));
    }
    assert(out==slice_status(h));
    assert(left==end.fuel);
    if out.is_ok() {
        assert(t==s.take(n).push(ReplayWord{value:h.heap@.len() as u64,origin:None}));
        assert(ext_equal(values(t),values(s).take(n).push(h.heap@.len() as u64)));
    } else {
        let p=s.len()-(if f==0 {0int}else if f<4 {f-1}else{3int});
        assert(t==s.take(p));
        assert(ext_equal(values(t),values(s).take(p)));
    }
}
fn slice_step(h:&mut H,m:&mut ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,base:usize,bytes:&[u8],i:u64)->(result:Option<Answer>)
    requires i==19,same(old(h),old(m),old(s)@,*old(f)),base+3<=old(s)@.len()<=16384,
        old(h).mode==3,old(h).fault==0,old(h).table==0,
    ensures result.is_some(),slice_aligned(old(h),final(h),old(m),final(m),old(s)@,final(s)@,*final(f),result.unwrap()),
{
    proof {valid(h,m,s@,*f);}
    let _=h.op(i);
    let out=buffer_step(Kind::Op(i as usize),bytes,m,s,base,f);
    proof {join_slice(old(h),h,old(m),m,old(s)@,s@,bytes@,base,*old(f),*f,out.unwrap());}
    out
}
}
verus! {
spec fn slice_input(h:&H,m:&ReplayHeap,s:Seq<ReplayWord>,f:usize,b:usize,y:u64,z:u64)->bool {
    &&& same(h,m,s,f) && b+3<=s.len()<=16384
    &&& h.mode==3 && h.fault==0 && h.table==0 && h.good(1)
    &&& h.stack@.len()==s.len()
    &&& h.stack@[s.len()-3]==1 && h.stack@[s.len()-2]==y && h.stack@[s.len()-1]==z
}
#[verifier::spinoff_prover]
fn paid_four(h:&mut H,m:&mut ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,bytes:&[u8],y:u64,z:u64)->(r:Option<Answer>)
    requires slice_input(old(h),old(m),old(s)@,*old(f),b,y,z),*old(f)==4,
        y+z<=old(h).heap@[1]@.len(),old(h).heap@.len()<=2000000,old(h).memory>=8*z,
    ensures r==Some(Err(DataFault::Output(Fault::Fuel))),*final(f)==0,final(h).fault==1,
        final(s)@==old(s)@.take(old(s)@.len()-3),
        final(m).words().len()==old(m).words().len()+1,
        final(h).heap@[old(h).heap@.len() as int]@==old(h).heap@[1]@.subrange(y as int,y+z),
        final(m).used()==old(m).used()+z,
{
    let out=slice_step(h,m,s,f,b,bytes,19);
    proof {
        assert(old(h).copied(h,1,y,z));
        let k=h.heap@[old(h).heap@.len() as int]@.len();
        assert(k==z);
    }
    out
}
#[verifier::spinoff_prover]
fn at_end(h:&mut H,m:&mut ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,bytes:&[u8],y:u64)->(r:Option<Answer>)
    requires slice_input(old(h),old(m),old(s)@,*old(f),b,y,0),*old(f)>=5,
        y==old(h).heap@[1]@.len(),old(h).heap@.len()<=2000000,
    ensures r==Some(Ok(())),*final(f)+5==*old(f),final(h).fault==0,
        final(s)@==old(s)@.take(old(s)@.len()-3).push(ReplayWord{value:old(m).words().len() as u64,origin:None}),
        final(m).words().len()==old(m).words().len()+1,
        final(h).heap@[old(h).heap@.len() as int]@.len()==0,
        final(m).used()==old(m).used(),final(h).memory==old(h).memory,
{
    slice_step(h,m,s,f,b,bytes,19)
}
#[verifier::spinoff_prover]
fn short_copy(h:&mut H,m:&mut ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,bytes:&[u8],y:u64,z:u64,k:u64)->(r:Option<Answer>)
    requires slice_input(old(h),old(m),old(s)@,*old(f),b,y,z),*old(f)>=4,
        y+z<=old(h).heap@[1]@.len(),old(h).heap@.len()<=2000000,old(h).memory==8*k,k<z,
    ensures r==Some(Err(DataFault::Host(BufferFault::Heap(HeapFault::Cells)))),
        *final(f)+4==*old(f),final(h).fault==6,final(h).memory==0,
        final(s)@==old(s)@.take(old(s)@.len()-3),
        final(m).words().len()==old(m).words().len()+1,
        final(h).heap@[old(h).heap@.len() as int]@==old(h).heap@[1]@.subrange(y as int,y+k),
        final(m).used()==old(m).used()+k,
{
    let out=slice_step(h,m,s,f,b,bytes,19);
    proof {
        assert(old(h).copied(h,1,y,z));
        assert(h.heap@[old(h).heap@.len() as int]@.len()==k);
    }
    out
}
#[verifier::spinoff_prover]
fn range_first(h:&mut H,m:&mut ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,bytes:&[u8])->(r:Option<Answer>)
    requires slice_input(old(h),old(m),old(s)@,*old(f),b,u64::MAX,1),*old(f)>=4,
    ensures r==Some(Err(DataFault::Host(BufferFault::Heap(HeapFault::Range)))),
        *final(f)+4==*old(f),final(h).fault==12,final(h).heap@==old(h).heap@,
        final(m).words().len()==old(m).words().len(),final(m).used()==old(m).used(),
{
    proof {valid(h,m,s@,*f); assert(h.heap@[1]@.len()<=32000000);}
    slice_step(h,m,s,f,b,bytes,19)
}
}
impl H {
verus! {
// Both operations take two arguments. Equality can stop on the right
// handle before consuming the left. Decimal output always takes a value.
spec fn bit(&self)->u64 {
    let s=self.stack@;
    if self.heap@[s[s.len()-2] as int]@==self.heap@[s.last() as int]@ {1} else {0}
}
spec fn equal_pops(&self)->int {
    if self.fuel<2 {0} else if self.fuel==2 || !self.good(self.stack@.last()) {1} else {2}
}
spec fn equal_result(&self,end:&H)->bool {
    let s=self.stack@;
    let x=s[s.len()-2];
    let y=s.last();
    let f=self.fuel;
    let done=f>=4 && self.good(y) && self.good(x);
    &&& self.env(end) && end.heap==self.heap
    &&& end.fault==if f<2 {1u8} else if !self.good(y) {8u8} else if f==2 {1u8}
        else if !self.good(x) {8u8} else if f==3 {1u8} else {0u8}
    &&& end.fuel+(if f<2 {f as int}else if !self.good(y) || f==2 {2int}else if done {4int}else{3int})==f
    &&& end.stack@==if done {s.take(s.len()-2).push(self.bit())} else {s.take(s.len()-self.equal_pops())}
}
spec fn print_pops(&self)->int {
    if self.fuel<2 {0} else if self.fuel==2 {1} else {2}
}
spec fn printed(&self,end:&H)->bool {
    let s=self.stack@;
    let x=s[s.len()-2];
    let y=s.last();
    let f=self.fuel;
    &&& self.files==end.files && self.budget==end.budget && self.pending==end.pending
    &&& self.mode==end.mode && self.bytes==end.bytes && self.table==end.table
    &&& end.fuel+(if f<3 {f as int}else{3int})==f
    &&& end.stack@==s.take(s.len()-self.print_pops())
    &&& end.fault==if f<3 {1u8} else if !self.good(x) {8u8}
        else if 8*decimal(y).len()>self.memory {6u8} else {0u8}
    &&& if f>=3 && self.good(x) {self.after_args(end).output(end,x,y)}
        else {end.heap==self.heap && end.memory==self.memory}
}
}
}
verus! {
spec fn equal_status(h:&H)->Answer {
    let x=h.stack@[h.stack@.len()-2];
    let y=h.stack@.last();
    if h.fuel<2 {Err(DataFault::Take(Fault::Fuel))}
    else if y>usize::MAX {Err(DataFault::Index)}
    else if !h.good(y) {Err(DataFault::Handle(y))}
    else if h.fuel==2 {Err(DataFault::Take(Fault::Fuel))}
    else if x>usize::MAX {Err(DataFault::Host(BufferFault::Index))}
    else if !h.good(x) {Err(DataFault::Host(BufferFault::Handle(x)))}
    else if h.fuel==3 {Err(DataFault::Output(Fault::Fuel))}
    else {Ok(())}
}
spec fn equal_tag(out:Answer)->u8 {
    match out {
        Ok(())=>0,
        Err(DataFault::Take(Fault::Fuel)) | Err(DataFault::Output(Fault::Fuel))=>1,
        Err(DataFault::Handle(_)) | Err(DataFault::Index) |
        Err(DataFault::Host(BufferFault::Handle(_))) | Err(DataFault::Host(BufferFault::Index))=>8,
        _=>255,
    }
}
spec fn equal_aligned(h:&H,end:&H,m:&ReplayHeap,next:&ReplayHeap,s:Seq<ReplayWord>,t:Seq<ReplayWord>,left:usize,out:Answer)->bool {
    let n=s.len()-2;
    &&& h.equal_result(end) && same(end,next,t,left) && *next==*m
    &&& out==equal_status(h) && end.fault==equal_tag(out)
    &&& t==if out.is_ok(){s.take(n).push(ReplayWord{value:h.bit(),origin:None})}
        else{s.take(s.len()-h.equal_pops())}
}
#[verifier::spinoff_prover]
proof fn join_equal(h:&H,end:&H,m:&ReplayHeap,next:&ReplayHeap,s:Seq<ReplayWord>,t:Seq<ReplayWord>,
        bytes:Seq<u8>,base:usize,f:usize,left:usize,out:Answer)
    requires h.bounded(),same(h,m,s,f),base+2<=s.len(),h.equal_result(end),next.valid(),
        procedure::buffer_transition(Kind::Op(20),bytes,m,next,base,s,t,f,left,out),
    ensures equal_aligned(h,end,m,next,s,t,left,out),
{
    let op=Kind::Op(20);
    let n=s.len()-2;
    let x=s[n].value;
    let y=s.last().value;
    procedure::buffer_arity(op);
    crate::audit_rules::buffer_rows();
    assert(h.stack@[n]==x && h.stack@.last()==y);
    if f>=3 && h.good(y) {
        assert(procedure::can_invoke(op,procedure::PRIMITIVES@,m.words().len() as usize,base,s,f));
        let r=choose |r:procedure::BufferResult| procedure::buffer_completion(op,bytes,m,next,s,t,f,left,r,out);
        let args=s.subrange(n,s.len() as int);
        assert(args[0].value==x && args[1].value==y);
        assert(procedure::buffer_effect(op,bytes,m,next,args,r));
        if h.good(x) {
            assert(h.heap@[x as int]@==m.words()[x as int]@);
            assert(h.heap@[y as int]@==m.words()[y as int]@);
            assert(r==procedure::returned(h.bit()));
        }
    } else {
        assert(!procedure::can_invoke(op,procedure::PRIMITIVES@,m.words().len() as usize,base,s,f));
    }
    assert(*next==*m);
    assert(out==equal_status(h));
    assert(left==end.fuel);
    if out.is_ok() {
        assert(t==s.take(n).push(ReplayWord{value:h.bit(),origin:None}));
        assert(ext_equal(values(t),values(s).take(n).push(h.bit())));
    } else {
        let p=s.len()-h.equal_pops();
        assert(t==s.take(p));
        assert(ext_equal(values(t),values(s).take(p)));
    }
}
fn equal_step(h:&mut H,m:&mut ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,base:usize,bytes:&[u8],i:u64)->(result:Option<Answer>)
    requires i==20,same(old(h),old(m),old(s)@,*old(f)),base+2<=old(s)@.len()<=16384,
        old(h).mode==3,old(h).fault==0,old(h).table==0,
    ensures result.is_some(),equal_aligned(old(h),final(h),old(m),final(m),old(s)@,final(s)@,*final(f),result.unwrap()),
{
    proof {valid(h,m,s@,*f);}
    let _=h.op(i);
    let out=buffer_step(Kind::Op(i as usize),bytes,m,s,base,f);
    proof {join_equal(old(h),h,old(m),m,old(s)@,s@,bytes@,base,*old(f),*f,out.unwrap());}
    out
}
}
verus! {
spec fn comparable(h:&H,m:&ReplayHeap,s:Seq<ReplayWord>,f:usize,b:usize,x:u64,y:u64)->bool {
    &&& same(h,m,s,f) && b+2<=s.len()<=16384 && s.len()==h.stack@.len()
    &&& h.mode==3 && h.fault==0 && h.table==0
    &&& h.stack@[s.len()-2]==x && h.stack@[s.len()-1]==y
}
#[verifier::spinoff_prover]
fn equal_two_ticks(h:&mut H,m:&mut ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,bytes:&[u8],x:u64)->(r:Option<Answer>)
    requires comparable(old(h),old(m),old(s)@,*old(f),b,x,0),*old(f)==2,
    ensures r==Some(Err(DataFault::Handle(0))),final(h).fault==8,*final(f)==0,
        final(s)@==old(s)@.take(old(s)@.len()-1),*final(m)==*old(m),
{
    equal_step(h,m,s,f,b,bytes,20)
}
#[verifier::spinoff_prover]
fn left_after_right(h:&mut H,m:&mut ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,bytes:&[u8],y:u64)->(r:Option<Answer>)
    requires comparable(old(h),old(m),old(s)@,*old(f),b,0,y),*old(f)>=2,old(h).good(y),
    ensures r==if *old(f)==2 {Some(Err(DataFault::Take(Fault::Fuel)))}else{Some(Err(DataFault::Host(BufferFault::Handle(0))))},
        *final(f)+(if *old(f)==2 {2int}else{3int})==*old(f),*final(m)==*old(m),
{
    equal_step(h,m,s,f,b,bytes,20)
}
#[verifier::spinoff_prover]
fn last_tick_missing(h:&mut H,m:&mut ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,bytes:&[u8],x:u64,y:u64)->(r:Option<Answer>)
    requires comparable(old(h),old(m),old(s)@,*old(f),b,x,y),*old(f)==3,old(h).good(x),old(h).good(y),
    ensures r==Some(Err(DataFault::Output(Fault::Fuel))),final(h).fault==1,*final(f)==0,
        final(s)@==old(s)@.take(old(s)@.len()-2),*final(m)==*old(m),
{
    equal_step(h,m,s,f,b,bytes,20)
}
#[verifier::spinoff_prover]
fn same_handle(h:&mut H,m:&mut ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,bytes:&[u8],x:u64)->(r:Option<Answer>)
    requires comparable(old(h),old(m),old(s)@,*old(f),b,x,x),*old(f)>=4,old(h).good(x),
    ensures r==Some(Ok(())),final(h).fault==0,*final(f)+4==*old(f),*final(m)==*old(m),
        final(s)@==old(s)@.take(old(s)@.len()-2).push(ReplayWord{value:1,origin:None}),
{
    equal_step(h,m,s,f,b,bytes,20)
}
#[verifier::spinoff_prover]
fn distinct_same(h:&mut H,m:&mut ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,bytes:&[u8],x:u64,y:u64)->(r:Option<Answer>)
    requires comparable(old(h),old(m),old(s)@,*old(f),b,x,y),*old(f)>=4,old(h).good(x),old(h).good(y),x!=y,
        old(m).words()[x as int]@==old(m).words()[y as int]@,
    ensures r==Some(Ok(())),final(h).fault==0,*final(f)+4==*old(f),*final(m)==*old(m),
        final(s)@==old(s)@.take(old(s)@.len()-2).push(ReplayWord{value:1,origin:None}),
{
    proof {assert(h.heap@[x as int]@==m.words()[x as int]@);assert(h.heap@[y as int]@==m.words()[y as int]@);}
    equal_step(h,m,s,f,b,bytes,20)
}
#[verifier::spinoff_prover]
fn different_contents(h:&mut H,m:&mut ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,bytes:&[u8],x:u64,y:u64)->(r:Option<Answer>)
    requires comparable(old(h),old(m),old(s)@,*old(f),b,x,y),*old(f)>=4,old(h).good(x),old(h).good(y),
        old(m).words()[x as int]@!=old(m).words()[y as int]@,
    ensures r==Some(Ok(())),final(h).fault==0,*final(f)+4==*old(f),*final(m)==*old(m),
        final(s)@==old(s)@.take(old(s)@.len()-2).push(ReplayWord{value:0,origin:None}),
{
    proof {assert(h.heap@[x as int]@==m.words()[x as int]@);assert(h.heap@[y as int]@==m.words()[y as int]@);}
    equal_step(h,m,s,f,b,bytes,20)
}
}
#[cfg(verus_keep_ghost)]
use super::{ascii,decimal_law,MEMORY_BYTES,WORD_BYTES};
verus! {
spec fn print_status(h:&H)->Answer {
    let x=h.stack@[h.stack@.len()-2];
    let y=h.stack@.last();
    if h.fuel<3 {Err(DataFault::Take(Fault::Fuel))}
    else if x>usize::MAX {Err(DataFault::Host(BufferFault::Index))}
    else if !h.good(x) {Err(DataFault::Host(BufferFault::Handle(x)))}
    else if h.memory<8*decimal(y).len() {Err(DataFault::Host(BufferFault::Heap(HeapFault::Cells)))}
    else {Ok(())}
}
spec fn print_tag(out:Answer)->u8 {
    match out {
        Ok(())=>0,
        Err(DataFault::Take(Fault::Fuel))=>1,
        Err(DataFault::Host(BufferFault::Handle(_))) | Err(DataFault::Host(BufferFault::Index))=>8,
        Err(DataFault::Host(BufferFault::Heap(HeapFault::Cells)))=>6,
        _=>255,
    }
}
spec fn print_aligned(h:&H,end:&H,m:&ReplayHeap,next:&ReplayHeap,s:Seq<ReplayWord>,t:Seq<ReplayWord>,left:usize,out:Answer)->bool {
    let x=h.stack@[h.stack@.len()-2];
    let y=h.stack@.last();
    &&& h.printed(end) && same(end,next,t,left)
    &&& out==print_status(h) && end.fault==print_tag(out)
    &&& t==s.take(s.len()-h.print_pops())
    &&& if h.fuel>=3 && h.good(x) {m.decimal_effect(next,x as usize,y,out.is_ok())} else {*next==*m}
}
#[verifier::spinoff_prover]
proof fn print_content(h:&H,end:&H,m:&ReplayHeap,next:&ReplayHeap,d:u64,y:u64,ok:bool)
    requires matched(h,m),h.mode==3,h.good(d),h.after_args(end).output(end,d,y),next.valid(),
        m.decimal_effect(next,d as usize,y,ok),
    ensures ok==(end.fault==0),matched(end,next),
{
    crate::buffer_rules::replay_limits();
    let free=MEMORY_BYTES/WORD_BYTES-m.used();
    let k=end.view_cells(d).len()-h.view_cells(d).len();
    let prefix=if decimal(y).len()<=free {decimal(y).len() as int} else {free};
    if k<decimal(y).len() {
        assert(end.memory<8);
        assert(k==free);
    }
    assert(k==prefix);
    assert(h.heap@[d as int]@==m.words()[d as int]@);
    assert(end.heap@[d as int]@==next.words()[d as int]@);
    assert forall|i:int| 0<=i<next.words().len() implies #[trigger] end.heap@[i]@==next.words()[i]@ by {
        if i!=d {
            assert(next.words()[i]==m.words()[i]);
            assert(end.heap@[i]==h.heap@[i]);
        }
    }
}
#[verifier::spinoff_prover]
proof fn join_print(h:&H,end:&H,m:&ReplayHeap,next:&ReplayHeap,s:Seq<ReplayWord>,t:Seq<ReplayWord>,
        bytes:Seq<u8>,base:usize,f:usize,left:usize,out:Answer)
    requires h.bounded(),same(h,m,s,f),base+2<=s.len(),h.printed(end),next.valid(),
        procedure::buffer_transition(Kind::Op(21),bytes,m,next,base,s,t,f,left,out),
    ensures print_aligned(h,end,m,next,s,t,left,out),
{
    let op=Kind::Op(21);
    let n=s.len()-2;
    let x=s[n].value;
    let y=s.last().value;
    procedure::buffer_arity(op);
    crate::audit_rules::buffer_rows();
    assert(h.stack@[n]==x && h.stack@.last()==y);
    if f>=3 {
        assert(procedure::can_invoke(op,procedure::PRIMITIVES@,m.words().len() as usize,base,s,f));
        let r=choose |r:procedure::BufferResult| procedure::buffer_completion(op,bytes,m,next,s,t,f,left,r,out);
        let args=s.subrange(n,s.len() as int);
        assert(args[0].value==x && args[1].value==y);
        assert(procedure::buffer_effect(op,bytes,m,next,args,r));
        if h.good(x) {
            assert(m.decimal_effect(next,x as usize,y,r.is_ok()));
            print_content(h,end,m,next,x,y,r.is_ok());
        } else {
            assert(*m==*next);
        }
    } else {
        assert(!procedure::can_invoke(op,procedure::PRIMITIVES@,m.words().len() as usize,base,s,f));
        assert(*m==*next);
    }
    assert(out==print_status(h));
    assert(left==end.fuel);
    let p=s.len()-h.print_pops();
    assert(t==s.take(p));
    assert(ext_equal(values(t),values(s).take(p)));
}
fn print_step(h:&mut H,m:&mut ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,base:usize,bytes:&[u8],i:u64)->(result:Option<Answer>)
    requires i==21,same(old(h),old(m),old(s)@,*old(f)),base+2<=old(s)@.len()<=16384,
        old(h).mode==3,old(h).fault==0,old(h).table==0,
    ensures result.is_some(),print_aligned(old(h),final(h),old(m),final(m),old(s)@,final(s)@,*final(f),result.unwrap()),
{
    proof {valid(h,m,s@,*f);}
    let _=h.op(i);
    let out=buffer_step(Kind::Op(i as usize),bytes,m,s,base,f);
    proof {join_print(old(h),h,old(m),m,old(s)@,s@,bytes@,base,*old(f),*f,out.unwrap());}
    out
}
}
verus! {
spec fn at_pair(h:&H,m:&ReplayHeap,s:Seq<ReplayWord>,f:usize,b:usize,x:u64,y:u64)->bool {
    &&& same(h,m,s,f) && b+2<=s.len()<=16384 && s.len()==h.stack@.len()
    &&& h.mode==3 && h.fault==0 && h.table==0
    &&& h.stack@[s.len()-2]==x && h.stack@[s.len()-1]==y
}
#[verifier::spinoff_prover]
fn print_two_ticks(h:&mut H,m:&mut ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,bytes:&[u8],x:u64,y:u64)->(r:Option<Answer>)
    requires at_pair(old(h),old(m),old(s)@,*old(f),b,x,y),*old(f)==2,
    ensures r==Some(Err(DataFault::Take(Fault::Fuel))),final(h).fault==1,*final(f)==0,
        final(s)@==old(s)@.take(old(s)@.len()-1),final(h).heap==old(h).heap,final(h).memory==old(h).memory,
{
    print_step(h,m,s,f,b,bytes,21)
}
#[verifier::spinoff_prover]
fn no_target(h:&mut H,m:&mut ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,bytes:&[u8],y:u64)->(r:Option<Answer>)
    requires at_pair(old(h),old(m),old(s)@,*old(f),b,0,y),*old(f)>=3,
    ensures r==Some(Err(DataFault::Host(BufferFault::Handle(0)))),final(h).fault==8,
        *final(f)+3==*old(f),final(s)@==old(s)@.take(old(s)@.len()-2),
        final(h).heap==old(h).heap,final(h).memory==old(h).memory,
{
    print_step(h,m,s,f,b,bytes,21)
}
#[verifier::spinoff_prover]
fn partial_105(h:&mut H,m:&mut ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,bytes:&[u8])->(r:Option<Answer>)
    requires at_pair(old(h),old(m),old(s)@,*old(f),b,1,105),*old(f)>=3,
        old(h).good(1),old(h).memory==16,
    ensures r==Some(Err(DataFault::Host(BufferFault::Heap(HeapFault::Cells)))),
        final(h).fault==6,*final(f)+3==*old(f),final(s)@==old(s)@.take(old(s)@.len()-2),
        final(h).memory==0,final(m).used()==old(m).used()+2,
        final(h).heap@[1]@==old(h).heap@[1]@+seq![49u64,48u64],
        final(m).words()[1]@==final(h).heap@[1]@,
{
    let r=print_step(h,m,s,f,b,bytes,21);
    proof {
        assert(decimal(1)==seq![49u8]);
        assert(decimal(10)==decimal(1).push(48u8));
        assert(decimal(105)==decimal(10).push(53u8));
        assert(decimal(105).len()==3);
        assert(old(h).after_args(h).output(h,1,105));
        assert(h.heap@[1]@.len()==old(h).heap@[1]@.len()+2);
        assert(decimal(105)[0]==49 && decimal(105)[1]==48);
        assert(ext_equal(ascii(105,2),seq![49u64,48u64]));
        assert(h.heap@[1]@==m.words()[1]@);
    }
    r
}
#[verifier::spinoff_prover]
fn zero_input(h:&mut H,m:&mut ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,bytes:&[u8])->(r:Option<Answer>)
    requires at_pair(old(h),old(m),old(s)@,*old(f),b,1,0),*old(f)>=3,
        old(h).good(1),old(h).memory==8,
    ensures r==Some(Ok(())),final(h).fault==0,*final(f)+3==*old(f),final(m).used()==old(m).used()+1,
        final(h).heap@[1]@==old(h).heap@[1]@+seq![48u64],final(h).memory==0,
{
    let r=print_step(h,m,s,f,b,bytes,21);
    proof {
        decimal_law(0);
        assert(old(h).after_args(h).output(h,1,0));
        assert(h.heap@[1]@.len()==old(h).heap@[1]@.len()+1);
        assert(ext_equal(ascii(0,1),seq![48u64]));
    }
    r
}
#[verifier::spinoff_prover]
proof fn max_length()
    ensures decimal(u64::MAX).len()==20
{
    assert(decimal(1).len()==1);
    assert(decimal(18446744073709551615).len()==decimal(1844674407370955161).len()+1);
    assert(decimal(1844674407370955161).len()==decimal(184467440737095516).len()+1);
    assert(decimal(184467440737095516).len()==decimal(18446744073709551).len()+1);
    assert(decimal(18446744073709551).len()==decimal(1844674407370955).len()+1);
    assert(decimal(1844674407370955).len()==decimal(184467440737095).len()+1);
    assert(decimal(184467440737095).len()==decimal(18446744073709).len()+1);
    assert(decimal(18446744073709).len()==decimal(1844674407370).len()+1);
    assert(decimal(1844674407370).len()==decimal(184467440737).len()+1);
    assert(decimal(184467440737).len()==decimal(18446744073).len()+1);
    assert(decimal(18446744073).len()==decimal(1844674407).len()+1);
    assert(decimal(1844674407).len()==decimal(184467440).len()+1);
    assert(decimal(184467440).len()==decimal(18446744).len()+1);
    assert(decimal(18446744).len()==decimal(1844674).len()+1);
    assert(decimal(1844674).len()==decimal(184467).len()+1);
    assert(decimal(184467).len()==decimal(18446).len()+1);
    assert(decimal(18446).len()==decimal(1844).len()+1);
    assert(decimal(1844).len()==decimal(184).len()+1);
    assert(decimal(184).len()==decimal(18).len()+1);
    assert(decimal(18).len()==decimal(1).len()+1);
}
#[verifier::spinoff_prover]
fn maximum_input(h:&mut H,m:&mut ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,b:usize,bytes:&[u8])->(r:Option<Answer>)
    requires at_pair(old(h),old(m),old(s)@,*old(f),b,1,u64::MAX),*old(f)>=3,
        old(h).good(1),old(h).memory==160,
    ensures r==Some(Ok(())),final(h).fault==0,*final(f)+3==*old(f),final(m).used()==old(m).used()+20,
        final(h).heap@[1]@==old(h).heap@[1]@+ascii(u64::MAX,20),final(h).memory==0,
        crate::business_render::decimal_value(decimal(u64::MAX))==u64::MAX,
{
    let r=print_step(h,m,s,f,b,bytes,21);
    proof {
        max_length();
        decimal_law(u64::MAX);
        assert(old(h).after_args(h).output(h,1,u64::MAX));
        assert(h.heap@[1]@.len()==old(h).heap@[1]@.len()+20);
    }
    r
}
}
mod literal {
use super::*;
// For a validated literal range the physical and replay calls use the same bytes.
impl H {
verus! {
pub(super) open spec fn text_result(&self,l:Seq<u8>,end:&H)->bool {
    let paid=8*l.len()<=self.memory;
    let made=paid && self.heap@.len()<=2000000;
    &&& end.files==self.files && end.name==self.name && end.budget==self.budget
    &&& end.pending==self.pending && end.table==self.table && end.mode==self.mode && end.bytes==self.bytes
    &&& end.memory as int==if paid {self.memory-8*l.len()}else{self.memory as int}
    &&& end.fault==if !paid {6u8} else if !made {7u8} else if self.fuel==0 {1u8}
        else if self.stack@.len()==16384 {2u8} else {0u8}
    &&& end.fuel as int==if made && self.fuel>0 {self.fuel-1}else{self.fuel as int}
    &&& if made {
        &&& end.heap@.len()==self.heap@.len()+1
        &&& end.heap@[self.heap@.len() as int]@==Seq::new(l.len(),|i:int|l[i] as u64)
        &&& forall |i:int| 0<=i<self.heap@.len() ==> #[trigger] end.heap@[i]==self.heap@[i]
    }else{end.heap@==self.heap@}
    &&& end.stack@==if end.fault==0 {self.stack@.push(self.heap@.len() as u64)}else{self.stack@}
}
}
}
verus! {
pub(super) open spec fn text_status(h:&H,n:nat)->Answer {
    if h.memory<8*n {Err(DataFault::Host(BufferFault::Heap(HeapFault::Cells)))}
    else if h.heap@.len()>2000000 {Err(DataFault::Host(BufferFault::Heap(HeapFault::Handles)))}
    else if h.fuel==0 {Err(DataFault::Output(Fault::Fuel))}
    else if h.stack@.len()==16384 {Err(DataFault::Output(Fault::Stack))}
    else {Ok(())}
}
pub(super) open spec fn text_done(h:&H,end:&H,m:&ReplayHeap,next:&ReplayHeap,s:Seq<ReplayWord>,t:Seq<ReplayWord>,left:usize,out:Answer,l:Seq<u8>)->bool {
    let paid=8*l.len()<=h.memory;
    let made=paid && m.words().len()<=2000000;
    &&& h.text_result(l,end)
    &&& out==text_status(h,l.len()) && end.fault==projected(out)
    &&& same(end,next,t,left)
    &&& next.used()==m.used()+if paid {l.len() as int}else{0int}
    &&& next.active()==m.active()+if made {l.len() as int}else{0int}
    &&& next.high()==if next.active()>m.high(){next.active()}else{m.high()}
    &&& t==if out.is_ok() {s.push(ReplayWord{value:m.words().len() as u64,origin:None})}else{s}
    &&& next.words().len()==m.words().len()+if made {1int}else{0int}
}
#[verifier::spinoff_prover]
proof fn text_heap_agrees(h:&H,end:&H,m:&ReplayHeap,next:&ReplayHeap,a:Result<usize,HeapFault>,l:Seq<u8>)
    requires h.admissible(),matched(h,m),h.text_result(l,end),next.valid(),m.allocate_effect(next,l,a),
    ensures matched(end,next),
        next.used()==m.used()+if 8*l.len()<=h.memory {l.len() as int}else{0int},
        next.active()==m.active()+if 8*l.len()<=h.memory && m.words().len()<=2000000 {l.len() as int}else{0int},
        next.high()==if next.active()>m.high(){next.active()}else{m.high()},
        a==if 8*l.len()>h.memory {Err(HeapFault::Cells)} else if m.words().len()<=2000000
            {Ok(m.words().len() as usize)}else{Err(HeapFault::Handles)},
{
    crate::buffer_rules::replay_limits();
    if 8*l.len()>h.memory {
        assert(a==Err(HeapFault::Cells));
    }else if m.words().len()<=2000000 {
        if let Err(e)=a { match e { HeapFault::Cells=>{},HeapFault::Range=>{},HeapFault::Handles=>{} } assert(false); }
        assert(a.is_ok());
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
pub(super) proof fn text_join(h:&H,end:&H,m:&ReplayHeap,next:&ReplayHeap,s:Seq<ReplayWord>,t:Seq<ReplayWord>,
              bytes:Seq<u8>,start:usize,stop:usize,base:usize,f:usize,left:usize,out:Answer)
    requires h.admissible(),same(h,m,s,f),base<=s.len(),start<=stop<=bytes.len(),
        h.text_result(bytes.subrange(start as int,stop as int),end),next.valid(),
        procedure::buffer_transition(Kind::Text{start,end:stop},bytes,m,next,base,s,t,f,left,out),
    ensures text_done(h,end,m,next,s,t,left,out,bytes.subrange(start as int,stop as int)),
{
    let k=Kind::Text{start,end:stop};
    let l=bytes.subrange(start as int,stop as int);
    procedure::buffer_arity(k);
    assert(ext_equal(s.take(s.len() as int),s));
    assert(procedure::can_invoke(k,procedure::PRIMITIVES@,m.words().len() as usize,base,s,f));
    let r=choose |r:procedure::BufferResult| procedure::buffer_completion(k,bytes,m,next,s,t,f,left,r,out);
    assert(procedure::buffer_effect(k,bytes,m,next,s.subrange(s.len() as int,s.len() as int),r));
    let a=choose |a:Result<usize,HeapFault>| #[trigger] procedure::issued(a)==r && m.allocate_effect(next,l,a);
    text_heap_agrees(h,end,m,next,a,l);
    if 8*l.len()<=h.memory && m.words().len()<=2000000 {
        assert(r==procedure::returned(m.words().len() as u64));
    }
    assert(out==text_status(h,l.len()));
    assert(t==if out.is_ok(){s.push(ReplayWord{value:m.words().len() as u64,origin:None})}else{s});
    if out.is_ok() {assert(ext_equal(values(t),values(s).push(m.words().len() as u64)));}
}
#[verifier::spinoff_prover]
fn text_step(h:&mut H,m:&mut ReplayHeap,s:&mut Vec<ReplayWord>,f:&mut usize,base:usize,
        bytes:&[u8],start:usize,stop:usize)->(result:Option<Answer>)
    requires old(h).admissible(),same(old(h),old(m),old(s)@,*old(f)),base<=old(s)@.len(),
        start<=stop<=bytes.len(),stop-start<=524288,
    ensures result.is_some(),text_done(old(h),final(h),old(m),final(m),old(s)@,final(s)@,*final(f),
        result.unwrap(),bytes@.subrange(start as int,stop as int)),
{
    let _=h.text(&bytes[start..stop]);
    let out=buffer_step(Kind::Text{start,end:stop},bytes,m,s,base,f);
    proof {text_join(old(h),h,old(m),m,old(s)@,s@,bytes@,start,stop,base,*old(f),*f,out.unwrap());}
    out
}

#[verifier::spinoff_prover]
proof fn text_limits(q:&H,r:&H,l:Seq<u8>)
    requires q.admissible(),q.text_result(l,r),
    ensures
        l.len()==0 && q.heap@.len()<=2000000 ==> r.memory==q.memory
            && r.heap@.len()==q.heap@.len()+1 && r.heap@[q.heap@.len() as int]@.len()==0,
        q.memory<8*l.len() ==> r.fault==6 && r.memory==q.memory && r.fuel==q.fuel,
        q.memory==8*l.len() && q.heap@.len()==2000001 ==> r.fault==7
            && r.memory==0 && r.fuel==q.fuel && r.heap@==q.heap@,
        q.memory==8*l.len() && q.heap@.len()<=2000000 && q.fuel==0 ==>
            r.memory==0 && r.fault==1 && r.stack@==q.stack@ && r.heap@.len()==q.heap@.len()+1,
        q.memory>=8*l.len() && q.heap@.len()==2000000 && q.fuel==1 && q.stack@.len()==16384 ==>
            r.fault==2 && r.fuel==0 && r.stack@==q.stack@ && r.heap@.len()==2000001,
{}
}
}

verus! {
// Same mode, input, heap, operand stack, fuel and output state before a
// user statement. In particular saving a file is visible to the next op.
spec fn state_linked(h:&H,q:RowPoint)->bool {
    &&& input(h,q)
    &&& h.files.view()==q.files && save::valid_files(q.files,h.budget)
}
spec fn route(fs:Seq<Function>,bytes:Seq<u8>,files:Output,path:DrivePath)->bool {
    &&& path.start.initial(fs,bytes,path.budget) && path.start.starts(fs,path.v,path.seg)
    &&& record_run(fs,bytes,path.v,path.seg) && render::indexed(fs,bytes,files)
}
}

#[path = "relay.rs"]
pub(super) mod relay;

// The host wrapper supplies empty standard-library values. The one
// sentinel word vector is present before the first call to fresh.
pub(super) mod startup {
use super::*;
use crate::procedure::{Function, ReplayStart, ReplayOutputs, FinishFault};
use crate::scalar_closure::{ReplaySegment, Seal};

// Begin run constructor
#[cfg_attr(verus_keep_ghost, verus_spec(h => ensures h.launch_initial(),h.fuel==0,h.memory==0,h.budget==0,))]
fn start_machine()->H{
let mut heap=Vec::new();
heap.push(Vec::new());
H{
mode: 0,
fuel: 0,
memory: 0,
budget: 0,
table: 0,
stack: Vec::new(),
heap: heap,
bytes: [Vec::new(),Vec::new()],
pending: Vec::new(),
name: Vec::new(),
files: ReplayOutputs{rust:None,nodes:None},
fault: 0,
}
}
// End run constructor

#[cfg(verus_keep_ghost)]
verus! {
pub(in super::super) fn ordinary_start_machine() -> (h: H)
    ensures h.launch_initial(), h.fuel == 0, h.memory == 0, h.budget == 0,
{
    start_machine()
}
}

verus! {
// No entry state is supplied for the generated machine. Compare the result
// of actually running its startup with any successful replay initialization
// for these same bytes. Slot zero is the sentinel on both sides.
#[verifier::spinoff_prover]
pub(super) fn start_self(fs:&[Function], source:&[u8], Ghost(root):Ghost<ReplayStart>) -> (h:H)
    requires source@.len() <= 524288, root.initial(fs@,source@,500000000),
    ensures h.boot_loaded(source@), h.ready(),
        same(&h,&root.heap,root.stack@,root.fuel),
        h.files.view()==root.files.view(), h.budget==50331648,
{
    let mut machine=start_machine();
    machine.launch_self(source);
    proof {
        assert(ext_equal(values(root.stack@),machine.stack@));
        assert forall |i:int| 0<=i<root.heap.words().len() implies
            #[trigger] machine.heap@[i]@==root.heap.words()[i]@ by {
            if i!=1 {
                assert(machine.heap@[i]@.len()==0 && root.heap.words()[i]@.len()==0);
                assert(ext_equal(machine.heap@[i]@,root.heap.words()[i]@));
            }
        }
        assert forall |i:int| 0<=i<machine.heap@.len() implies
            #[trigger] machine.heap@[i]@.len()<=usize::MAX by {
            if i==1 { assert(machine.heap@[1]@.len()==source@.len()); }
        }
    }
    machine
}

// The caller must still establish that the user's code returns the same
// stack and files. The generated machine has no seal operation. A failed
// seal in replay cannot justify accepting a generated result.
#[verifier::spinoff_prover]
fn return_self(h:&mut H, end:&ReplayStart, prior:&ReplaySegment,
    result: &Result<Option<Seal>,FinishFault>) -> (request:bool)
    requires
        old(h).mode==3, old(h).fault==0,
        same(old(h),&end.heap,end.stack@,end.fuel),
        old(h).files.view()==end.files.view(),
        procedure::completed(end.stack@,prior,&end.segment,*result),
    ensures
        request == ((end.files.rust.is_some() || end.files.nodes.is_some()) &&
            end.stack@.len()==1 && end.stack@[0].value==0),
        result.is_ok() ==> request == (end.files.rust.is_some() || end.files.nodes.is_some()),
        matches!(*result,Err(FinishFault::Stack) | Err(FinishFault::Nonzero(_))) ==> !request,
        final(h).fault == if request { 0u8 } else { 25u8 },
        request ==> final(h).stack@.len()==0,
        final(h).files.view()==end.files.view(),final(h).fuel==end.fuel,
{
    h.launch_self_return()
}
}
}

impl H {
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).fault==0, ensures old(self).env(final(self)),final(self).heap==old(self).heap,final(self).heap@==old(self).heap@,final(self).memory==old(self).memory,final(self).fault==(if old(self).fuel==0 {1u8}else{0u8}),final(self).fuel as int==if old(self).fuel==0 {0int}else{old(self).fuel-1},final(self).stack@==old(self).stack@,out==0,))]
pub(super)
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
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).fault==0,old(self).stack@.len()<=16384, ensures old(self).env(final(self)),final(self).heap==old(self).heap,final(self).heap@==old(self).heap@,final(self).memory==old(self).memory,final(self).fault==(if old(self).fuel==0 {1u8} else if old(self).stack@.len()==16384 {2u8}else{0u8}),final(self).fuel as int==if old(self).fuel==0 {0int}else{old(self).fuel-1},final(self).stack@==(if final(self).fault==0 {old(self).stack@.push(r0)}else{old(self).stack@}),out==0,))]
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
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).fault==0, ensures old(self).env(final(self)),final(self).heap==old(self).heap,final(self).heap@==old(self).heap@,final(self).memory==old(self).memory,final(self).fault==(if old(self).fuel==0 {1u8} else if old(self).stack@.len()==0 {3u8}else{0u8}),final(self).fuel as int==if old(self).fuel==0 {0int}else{old(self).fuel-1},final(self).fault==0 ==> out==old(self).stack@.last(),final(self).stack@==(if final(self).fault==0 {old(self).stack@.drop_last()}else{old(self).stack@}),))]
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
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires r0<12, old(self).fault==0, ensures old(self).env(final(self)),final(self).heap==old(self).heap,final(self).heap@==old(self).heap@,final(self).memory==old(self).memory,final(self).fault==(if (r0==3 || r0==4) && r2==0 {4u8}else{0u8}),final(self).fault==0 ==> word_result(r0 as usize,r1,r2,out),final(self).stack@==old(self).stack@,final(self).fuel==old(self).fuel,))]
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
pub(super)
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
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).admissible(), l@.len()<=524288, ensures old(self).text_result(l@,final(self)),out==0,))]
fn text(&mut self,l:&[u8],)->u64{
let mut r0=0u64;
let s0=l.len() as u64;
let s1=8u64;
let a=s0;let b=s1;let s0=a.wrapping_mul(b);
let s0=self.charge(s0,);
if self.fault!=0 {return 0;}
let a=s0;let _=a;
let s0=self.fresh();
if self.fault!=0 {return 0;}
r0=s0;
let s0=r0;
let a=s0;crate::buffer_rules::append_bytes(&mut self.heap[a as usize],l);
let s0=r0;
let s0=self.p(s0,);
let a=s0;let _=a;
let s0=0u64;
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).ready() || old(self).ordinary_len_input(),old(self).stack@.len()>0, ensures old(self).env(final(self)), final(self).heap==old(self).heap,final(self).heap@==old(self).heap@, final(self).fault==(if old(self).fuel==0 {1u8} else if old(self).good(old(self).stack@.last()) {0u8} else {8u8}), final(self).fuel as int==if old(self).fuel==0 {0int}else{old(self).fuel-1}, final(self).fault==0 ==> out==old(self).stack@.last() && old(self).valid(out), final(self).stack@==(if old(self).fuel==0 {old(self).stack@}else{old(self).stack@.drop_last()}), ))]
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
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires r0<=27,25<=r0<=26 ==> 4<=old(self).stack@.len(),r0==24 ==> old(self).save_ready(),r0==23 ==> (old(self).ready() || old(self).ordinary_fail_input()) && 0<old(self).stack@.len(),r0==19 ==> (old(self).bounded() || old(self).ordinary_slice_input()) && 3<=old(self).stack@.len(),16<=r0<=21 ==> 2<=old(self).stack@.len() && (old(self).bounded() || (r0==16 && old(self).ordinary_word_append_input()) || (r0==17 && old(self).ordinary_cat_input()) || (r0==19 && old(self).ordinary_slice_input()) || (r0==20 && old(self).ordinary_same_input()) || (r0==21 && old(self).ordinary_num_input())),13<=r0<=15 ==> arity(r0)<=old(self).stack@.len() && (old(self).ready() || (r0==13 && old(self).ordinary_len_input() && 3<=old(self).fuel) || (r0==14 && old(self).ordinary_at_input())),old(self).fault==0,old(self).stack@.len()<=16384,r0==12 ==> old(self).admissible(),ensures r0==27 ==> old(self).read_mode(final(self)),25<=r0<=26 ==> old(self).changed(final(self),r0),r0==24 ==> old(self).stored(final(self)),r0==23 ==> old(self).halted(final(self)),r0==22 ==> old(self).dropped(final(self)),r0==21 ==> old(self).printed(final(self)),r0==20 ==> old(self).equal_result(final(self)),r0==19 ==> old(self).sliced(final(self)),16<=r0<=18 ==> old(self).edit_result(final(self),r0),r0<=15 ==> old(self).env(final(self)),13<=r0<=15 && old(self).ready() ==> old(self).ran(final(self),r0),r0==13 && old(self).ordinary_len_input() ==> old(self).ordinary_len_read(final(self)),r0==14 && old(self).ordinary_at_input() ==> old(self).ran(final(self),14),r0<12 ==> effect(r0,old(self).stack@,old(self).fuel,final(self).stack@,final(self).fuel,final(self).fault),r0<12 && old(self).stack@.len()>=2 ==> physical_binary(r0 as usize,old(self).stack@,old(self).fuel,final(self).stack@,final(self).fuel,final(self).fault),r0<12 ==> final(self).heap@==old(self).heap@ && final(self).memory==old(self).memory,r0==12 ==> old(self).op12(final(self)),out==0,))]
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
let s0=r0;
let s1=16u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=self.take();
if self.fault!=0 {return 0;}
r3=s0;
let s0=self.handle();
if self.fault!=0 {return 0;}
let s1=r3;
let s0=self.append(s0,s1,);
let a=s0;let _=a;
let s0=0u64;
return s0;
}
let s0=r0;
let s1=17u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=self.handle();
if self.fault!=0 {return 0;}
r2=s0;
let s0=self.handle();
if self.fault!=0 {return 0;}
r1=s0;
let s0=r2;
let s0=self.stream(s0,);
let s1=r1;
let s1=self.stream(s1,);
let s2=0u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a&b;
proof! {assert(s0==0) by(bit_vector) requires a==0,s0==a&b;}
if s0!=0{
proof! { assert(false); }
{self.fault=11;return 0;}
}
let s0=r1;
let s1=r2;
let s2=0u64;
let s3=r2;
let s3=self.size(s3,);
let s0=self.copy(s0,s1,s2,s3,);
let a=s0;let _=a;
let s0=0u64;
return s0;
}
let s0=r0;
let s1=18u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=self.take();
if self.fault!=0 {return 0;}
r3=s0;
let s0=self.handle();
if self.fault!=0 {return 0;}
let s1=r3;
let s0=self.shorten(s0,s1,);
let a=s0;let _=a;
let s0=0u64;
return s0;
}
let s0=r0;
let s1=19u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=self.take();
if self.fault!=0 {return 0;}
r4=s0;
let s0=self.take();
if self.fault!=0 {return 0;}
r3=s0;
let s0=self.handle();
if self.fault!=0 {return 0;}
r2=s0;
let s0=r2;
let s0=self.size(s0,);
let s1=r3;
let s2=r4;
let s0=self.valid_range(s0,s1,s2,);
let s1=0u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
{self.fault=12;return 0;}
}
let s0=self.fresh();
if self.fault!=0 {return 0;}
r1=s0;
let s0=r1;
let s1=r2;
let s2=r3;
let s3=r4;
proof! { assert(self.heap@[r2 as int]==old(self).heap@[r2 as int]); }
let s0=self.copy(s0,s1,s2,s3,);
proof! { assert(old(self).copied(self,r2,r3,r4)); assert((self.fault==0)==(old(self).memory>=8*r4)); }
if self.fault!=0 {return 0;}
let a=s0;let _=a;
let s0=r1;
let s0=self.p(s0,);
let a=s0;let _=a;
let s0=0u64;
return s0;
}
let s0=r0;
let s1=20u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=self.handle();
if self.fault!=0 {return 0;}
r2=s0;
let s0=self.handle();
if self.fault!=0 {return 0;}
let s1=r2;
let s0=self.equal(s0,s1,);
let s0=self.p(s0,);
let a=s0;let _=a;
let s0=0u64;
return s0;
}
let s0=r0;
let s1=21u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=self.take();
if self.fault!=0 {return 0;}
r3=s0;
let s0=self.handle();
if self.fault!=0 {return 0;}
let s1=r3;
let s0=self.decimal(s0,s1,);
proof! { let d=old(self).stack@[old(self).stack@.len()-2]; let y=old(self).stack@.last(); assert(old(self).after_args(self).output(self,d,y)); assert((self.fault==0)==(old(self).memory>=8*decimal(y).len())); }
let a=s0;let _=a;
let s0=0u64;
return s0;
}
let s0=r0;
let s1=22u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=self.take();
if self.fault!=0 {return 0;}
let a=s0;let _=a;
let s0=0u64;
return s0;
}
let s0=r0;
let s1=23u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=self.handle();
if self.fault!=0 {return 0;}
let s0=self.pack(s0,);
if self.fault!=0 {return 0;}
let a=s0;let _=a;
{self.fault=23;return 0;}
}
let s0=r0;
let s1=24u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=self.handle();
if self.fault!=0 {return 0;}
let s0=self.save_file(s0,);
if self.fault!=0 {return 0;}
let a=s0;let _=a;
let s0=0u64;
return s0;
}
let s0=r0;
let s1=25u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
let s1=r0;
let s2=26u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a|b;
proof! {assert((s0!=0)==(a!=0||b!=0)) by(bit_vector) requires s0==a|b;}
if s0!=0{
let s0=self.take();
if self.fault!=0 {return 0;}
r5=s0;
let s0=self.take();
if self.fault!=0 {return 0;}
r4=s0;
let s0=self.take();
if self.fault!=0 {return 0;}
r3=s0;
let s0=self.take();
if self.fault!=0 {return 0;}
r6=s0;
proof! {let s=old(self).stack@;assert(ext_equal(self.stack@,s.take(s.len()-4)));}
let s0=r0;
let s1=25u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r6;
let s1=r3;
let s2=r4;
let s3=r5;
let a=s0;let b=s1;let c=s2;let d=s3;let s0=m_eval(a,b,c,d);
r7=s0;
}else{
let s0=r6;
let s1=r3;
let s2=r4;
let s3=r5;
let a=s0;let b=s1;let c=s2;let d=s3;let s0=m_valid(a,b,c,d);
r7=s0;
}
let s0=r7;
proof! {assert(raw::accepts(r0,old(self).stack@,r7));}
let s0=self.p(s0,);
let a=s0;let _=a;
let s0=0u64;
return s0;
}
let s0=r0;
let s1=27u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=self.mode;
let s0=self.p(s0,);
let a=s0;let _=a;
let s0=0u64;
return s0;
}
let s0=27u64;
let s1=r0;
let a=s0;let b=s1;let s0=if a<b {1u64}else{0u64};
if s0!=0{
{self.fault=14;return 0;}
}
let s0=0u64;
s0}
}
