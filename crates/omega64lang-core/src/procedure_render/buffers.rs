//! Logical views and contracts for the generated stream_slot through equal.
//! The auditor projects the final methods into the self compiler’s text.
#![allow(unused_mut, dead_code)]
use alloc::vec::Vec;
use crate::buffer_rules::{is_stream_spec, logical_buffer, logical_heap, slice_end};
use crate::buffer_rules::{ReplayHeap, WORD_BYTES, MEMORY_BYTES, buffer_bound, cat_alias_read, slice_copy_index};
use vstd::prelude::*;
use vstd::std_specs::cmp::PartialEqSpec;

struct H { mode:u64, heap:Vec<Vec<u64>>,bytes:[Vec<u8>;2],memory:u64,fault:u8 }
impl H {
verus! {
spec fn unit_cost(&self,h:u64)->int { if is_stream_spec(self.mode,h) {1} else {8} }
spec fn first_fault(&self,h:u64,v:u64)->u8 {
    if is_stream_spec(self.mode,h) && v>255 {5}
    else if self.memory < self.unit_cost(h) {6}
    else {0}
}
spec fn frame(&self,end:&H,d:u64)->bool {
    &&& end.mode == self.mode
    &&& end.heap@.len() == self.heap@.len()
    &&& if is_stream_spec(self.mode,d) {
        end.heap == self.heap && end.bytes@[5-d] == self.bytes@[5-d]
    } else {
        end.bytes == self.bytes &&
        forall|j:int| 0 <= j < self.heap@.len() && j!=d ==> #[trigger] end.heap@[j] == self.heap@[j]
    }
}
spec fn prefix(&self,end:&H,d:u64,s:u64,first:int,pos:int)->bool {
    &&& self.frame(end,d)
    &&& end.valid(d)
    &&& end.valid(s)
    &&& end.view_cells(d)==self.view_cells(d) + self.view_cells(s).subrange(first,pos)
    &&& end.memory as int + (if is_stream_spec(self.mode,d) {pos-first} else {8*(pos-first)}) == self.memory
}
spec fn complete(&self,end:&H,d:u64,s:u64,first:int,n:int)->bool {
    let pos = first + end.view_cells(d).len() - self.view_cells(d).len();
    &&& first <= pos <= first+n
    &&& self.prefix(end,d,s,first,pos)
    &&& if pos == first+n { end.fault==0 }
        else {end.fault!=0 && end.fault==end.first_fault(d,self.view_cells(s)[pos])}
}
}
verus! {
spec fn valid(&self,h:u64)->bool { 0 < h < self.heap@.len() <= usize::MAX && self.view_cells(h).len() <= usize::MAX }
spec fn view_cells(&self,h:u64)-> Seq<u64> {
    if is_stream_spec(self.mode,h) {
        let b = self.bytes@[h-4]@;
        Seq::new(b.len(),|i:int| b[i] as u64)
    } else {self.heap@[h as int]@}
}
}
}
verus! {
impl H {
    spec fn words(&self) -> Seq<Seq<u64>> {
        Seq::new(self.heap@.len(), |j:int| self.heap@[j]@)
    }
    spec fn streams(&self) -> Seq<Seq<u8>> {
        Seq::new(self.bytes@.len(), |j:int| self.bytes@[j]@)
    }
    spec fn logical(&self,h:u64) -> Seq<u64> {
        logical_buffer(self.mode,self.words(),self.streams(),h as int)
    }
    proof fn bridge(&self,h:u64)
        requires h < self.heap@.len(),
        ensures self.logical(h) == self.view_cells(h),
    {
        if self.mode!=3 && (h==4 || h==5) {
            assert(self.streams()[h-4] == self.bytes@[h-4]@);
        } else {
            assert(self.words()[h as int] == self.heap@[h as int]@);
        }
    }
    proof fn heap_bridge(&self)
        requires self.heap@.len()<=usize::MAX,
        ensures logical_heap(self.mode,self.words(),self.streams(),
            Seq::new(self.heap@.len(), |j:int| self.view_cells(j as u64))),
    {
        let heap = Seq::new(self.heap@.len(), |j:int| self.view_cells(j as u64));
        assert forall |j:int| 0<=j<heap.len() implies
            #[trigger] heap[j] == logical_buffer(self.mode,self.words(),self.streams(),j) by {
            self.bridge(j as u64);
        }
    }
}
}
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires old(h).valid(a),old(h).valid(b),
    ensures *old(h)==*final(h), out==(old(h).logical(a)==old(h).logical(b)),
))]
fn compare(h:&mut H,a:u64,b:u64)->bool {
    proof!{h.bridge(a); h.bridge(b);}
    h.equal(a,b)==1
}
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out,))]
fn range_agrees(h:&mut H,n:usize,a:u64,b:u64)->bool {
    (h.valid_range(n as u64,a,b)==1)==slice_end(n,a,b).is_some()
}
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires old(h).fault==0, old(h).valid(b), at < old(h).view_cells(b).len(),
    ensures
        out == 0, final(h).fault==(if is_stream_spec(old(h).mode,b) && v>255 { 5u8 } else { 0u8 }),
        final(h).fault==5 ==> final(h).logical(b)==old(h).logical(b),
        final(h).fault==0 ==> final(h).logical(b)==old(h).logical(b).update(at as int,v),
))]
fn put(h:&mut H,b:u64,at:u64,v:u64)->u64 {
    proof!{ h.bridge(b); }
    proof_decl!{ let ghost before=h.view_cells(b); }
    let r=h.replace(b,at,v);
    proof!{
        h.bridge(b);
        if h.fault==0 && is_stream_spec(h.mode,b) {
            assert(v<=255);
            let w=h.view_cells(b);
            assert(w.len()==before.len());
            assert forall |j:int| 0<=j<w.len() implies
                #[trigger] w[j] == before.update(at as int,v)[j] by {
                if j==at {}
            }
            assert(ext_equal(w,before.update(at as int,v)));
        }
    }
    r
}
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires old(h).fault==0,old(h).valid(b),old(h).valid(other),other!=b, at < old(h).view_cells(b).len(),
    ensures out == 0, final(h).logical(other)==old(h).logical(other),
))]
fn keep_other(h:&mut H,b:u64,other:u64,at:u64,v:u64)->u64 {
    proof!{ h.bridge(other); }
    let r=h.replace(b,at,v);
    proof!{
        h.bridge(other);
        if is_stream_spec(h.mode,b) && is_stream_spec(h.mode,other) {
            assert(other as int == 9-b);
        }
    }
    r
}
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires old(h).valid(b), at < old(h).view_cells(b).len(),
    ensures *old(h)==*final(h),
      out.0 as int==old(h).logical(b).len(),out.1==old(h).logical(b)[at as int],
))]
fn read(h:&mut H,b:u64,at:u64)->(u64,u64) {
    proof!{h.bridge(b);}
    (h.size(b),h.raw(b,at))
}
verus! {
proof fn matched_count(h:&H, new:&H, d:u64, s:u64, paid:usize)
    requires h.mode==3, h.valid(d),h.valid(s),
        h.memory as int+8*paid==MEMORY_BYTES,
        h.complete(new,d,s,0,h.view_cells(s).len() as int),
    ensures ({
        let room=MEMORY_BYTES/WORD_BYTES-paid;
        let n=h.view_cells(s).len();
        let k=if n<=room {n as int} else {room};
        &&& (new.fault==0)==(n<=room)
        &&& new.fault==0 || new.fault==6
        &&& new.memory as int+8*(paid+k)==MEMORY_BYTES
        &&& new.view_cells(d)==h.view_cells(d)+h.view_cells(s).take(k)
    }),
{
    crate::buffer_rules::byte_units();
    let pos=new.view_cells(d).len()-h.view_cells(d).len();
    let room=MEMORY_BYTES/WORD_BYTES-paid;
    let n=h.view_cells(s).len();
    if pos<n {
        assert(new.memory < 8);
        assert(pos==room);
    }
    assert(ext_equal(h.view_cells(s).subrange(0,pos),h.view_cells(s).take(pos)));
}

}
verus! {
spec fn aligned(h:&H,m:&ReplayHeap)->bool {
    &&& m.valid()
    &&& h.mode==3
    &&& h.heap@.len()==m.words().len()
    &&& forall|j:int| 0<=j<m.words().len() ==> #[trigger] h.heap@[j]@==m.words()[j]@
    &&& h.memory as int+8*m.used()==MEMORY_BYTES
}

fn actual_pair(h:&mut H, m:&mut ReplayHeap, d:usize, s:usize)->(ok:bool)
    requires aligned(old(h),old(m)),old(h).fault==0,old(m).handle(d),old(m).handle(s),
    ensures aligned(final(h),final(m)),ok==(final(h).fault==0),!ok==>(final(h).fault==6),
        final(m).handle(d),final(m).handle(s),
        old(m).cat_effect(final(m),d,s,ok),
{
    proof {
        crate::buffer_rules::byte_units();
        buffer_bound(m.words(),d as int,m.words().len());
        buffer_bound(m.words(),s as int,m.words().len());
        assert(h.heap@[d as int]@==m.words()[d as int]@);
        assert(h.heap@[s as int]@==m.words()[s as int]@);
        assert(h.valid(d as u64));
        assert(h.valid(s as u64));
    }
    let n=h.size(s as u64);
    h.copy(d as u64,s as u64,0,n);
    proof { matched_count(old(h),h,d as u64,s as u64,old(m).used()); }
    let ok=m.cat(d,s);
    assert(h.heap@[d as int]@==m.words()[d as int]@);
    assert forall|i:int| 0<=i<m.words().len() implies #[trigger] h.heap@[i]@==m.words()[i]@ by {
        if i!=d {
            assert(m.words()[i]==old(m).words()[i]);
            assert(h.heap@[i]==old(h).heap@[i]);
        }
    }
    ok
}

fn repeat_same(h:&mut H, m:&mut ReplayHeap,d:usize)->(ok:bool)
    requires aligned(old(h),old(m)),old(h).fault==0,old(m).handle(d),
    ensures aligned(final(h),final(m)),ok==(final(h).fault==0),!ok==>(final(h).fault==6),
        final(m).handle(d),
        ok ==> final(m).words()[d as int]@.len()==4*old(m).words()[d as int]@.len(),
{
    if !actual_pair(h,m,d,d) {return false;}
    actual_pair(h,m,d,d)
}
}
impl H {
#[cfg_attr(verus_keep_ghost, verus_spec(out =>  ensures *final(self) == *old(self),out == (if is_stream_spec(r0,r1) {1u64}else{0u64}),))]
fn stream_slot(&mut self,mut r0:u64,mut r1:u64,)->u64{
let s0=r0;
let s1=3u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
let s1=0u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
let s1=r1;
let s2=4u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let s2=r1;
let s3=5u64;
let a=s2;let b=s3;let s2=if a==b {1u64}else{0u64};
let a=s1;let b=s2;let s1=a|b;
let a=s0;let b=s1;let s0=a&b;
proof! { assert(s0 == if r0!=3 && (r1==4 || r1==5) {1u64}else{0u64}) by(bit_vector) requires s0==(if r0!=3{1u64}else{0u64}) & (if r1==4{1u64}else{0u64} | if r1==5{1u64}else{0u64}); }
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out =>  ensures *final(self) == *old(self),out == (if is_stream_spec(old(self).mode,r0) {1u64}else{0u64}),))]
fn stream(&mut self,mut r0:u64,)->u64{
let s0=self.mode;
let s1=r0;
let s0=self.stream_slot(s0,s1,);
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).valid(r0), ensures *final(self) == *old(self),out as int==old(self).view_cells(r0).len(),))]
fn size(&mut self,mut r0:u64,)->u64{
let s0=r0;
let s0=self.stream(s0,);
if s0!=0{
let s0=r0;
let s1=4u64;
let a=s0;let b=s1;let s0=a.wrapping_sub(b);
let a=s0;let s0=self.bytes[a as usize].len() as u64;
return s0;
}
let s0=r0;
let a=s0;let s0=self.heap[a as usize].len() as u64;
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).valid(r0),r1<old(self).view_cells(r0).len(), ensures *final(self) == *old(self),out==old(self).view_cells(r0)[r1 as int],))]
fn raw(&mut self,mut r0:u64,mut r1:u64,)->u64{
let s0=r0;
let s0=self.stream(s0,);
if s0!=0{
let s0=r0;
let s1=4u64;
let a=s0;let b=s1;let s0=a.wrapping_sub(b);
let s1=r1;
let a=s0;let b=s1;let s0=u64::from(self.bytes[a as usize][b as usize]);
return s0;
}
let s0=r0;
let s1=r1;
let a=s0;let b=s1;let s0=self.heap[a as usize][b as usize];
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).fault==0,old(self).valid(r0),r1<old(self).view_cells(r0).len(), ensures out==0,final(self).memory==old(self).memory,final(self).mode==old(self).mode,final(self).fault==(if is_stream_spec(old(self).mode,r0) && r2>255 {5u8}else{0u8}),final(self).fault!=0 ==> *final(self)==(H{memory:old(self).memory,mode:old(self).mode,heap:old(self).heap,bytes:old(self).bytes,fault:5}),final(self).fault==0 ==> if is_stream_spec(old(self).mode,r0) {final(self).heap==old(self).heap && final(self).bytes@[r0-4]@==old(self).bytes@[r0-4]@.update(r1 as int,r2 as u8) && final(self).bytes@[9-r0-4]==old(self).bytes@[9-r0-4]}else{final(self).bytes==old(self).bytes && final(self).heap@.len()==old(self).heap@.len() && final(self).heap@[r0 as int]@==old(self).heap@[r0 as int]@.update(r1 as int,r2) && forall|j:int| 0<=j<old(self).heap@.len() && j!=r0 ==> final(self).heap@[j]==old(self).heap@[j]},))]
fn replace(&mut self,mut r0:u64,mut r1:u64,mut r2:u64,)->u64{
let s0=r0;
let s0=self.stream(s0,);
if s0!=0{
let s0=255u64;
let s1=r2;
let a=s0;let b=s1;let s0=if a<b {1u64}else{0u64};
if s0!=0{
{self.fault=5;return 0;}
}
let s0=r0;
let s1=4u64;
let a=s0;let b=s1;let s0=a.wrapping_sub(b);
let s1=r1;
let s2=r2;
let a=s0;let b=s1;let c=s2;self.bytes[a as usize][b as usize]=c as u8;
}else{
let s0=r0;
let s1=r1;
let s2=r2;
let a=s0;let b=s1;let c=s2;self.heap[a as usize][b as usize]=c;
}
let s0=0u64;
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out =>  ensures *final(self) == *old(self),out == (if r1 as int+r2<=r0 {1u64}else{0u64}),))]
fn valid_range(&mut self,mut r0:u64,mut r1:u64,mut r2:u64,)->u64{
let s0=r0;
let s1=r1;
let a=s0;let b=s1;let s0=if a<b {1u64}else{0u64};
let s1=0u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
let s1=r0;
let s2=r1;
let a=s1;let b=s2;let s1=a.wrapping_sub(b);
let s2=r2;
let a=s1;let b=s2;let s1=if a<b {1u64}else{0u64};
let s2=0u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a&b;
proof! { assert(s0 == if a==1 && b==1 {1u64}else{0u64}) by(bit_vector) requires a<=1,b<=1,s0==a&b; }
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).valid(r0),old(self).valid(r1), ensures *final(self) == *old(self),out == (if old(self).view_cells(r0)==old(self).view_cells(r1) {1u64}else{0u64}),))]
fn equal_cells(&mut self,mut r0:u64,mut r1:u64,)->u64{
let mut r2=0u64;
let mut r3=0u64;
let s0=r0;
let s0=self.size(s0,);
r2=s0;
let s0=r1;
let s0=self.size(s0,);
let s1=r2;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
let s1=0u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=0u64;
return s0;
}
#[cfg_attr(verus_keep_ghost, verus_spec(invariant *self == *old(self),self.valid(r0),self.valid(r1), r3 <= r2 == self.view_cells(r0).len() == self.view_cells(r1).len(), self.view_cells(r0).take(r3 as int)==self.view_cells(r1).take(r3 as int), ensures r3==r2, decreases r2-r3,))]
loop{
let s0=r3;
let s1=r2;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
break;
}
let s0=r0;
let s1=r3;
let s0=self.raw(s0,s1,);
let s1=r1;
let s2=r3;
let s1=self.raw(s1,s2,);
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
let s1=0u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=0u64;
return s0;
}
let s0=r3;
let s1=1u64;
let a=s0;let b=s1;let s0=a.wrapping_add(b);
r3=s0;
proof! { assert(ext_equal(self.view_cells(r0).take(r3 as int),self.view_cells(r1).take(r3 as int))); }
}
let s0=1u64;
proof! { assert(r3==r2); assert(ext_equal(self.view_cells(r0),self.view_cells(r0).take(r3 as int))); assert(ext_equal(self.view_cells(r1),self.view_cells(r1).take(r3 as int))); }
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).valid(r0),old(self).valid(r1), ensures *final(self) == *old(self),out == (if old(self).view_cells(r0)==old(self).view_cells(r1) {1u64}else{0u64}),))]
fn equal(&mut self,mut r0:u64,mut r1:u64,)->u64{
let s0=r0;
let s1=r1;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=1u64;
return s0;
}
let s0=r0;
let s0=self.stream(s0,);
let s1=r1;
let s1=self.stream(s1,);
let a=s0;let b=s1;let s0=a|b;
proof! { assert(s0==0 ==> a==0 && b==0) by(bit_vector) requires s0==a|b; }
let s1=0u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r0;
let s1=r1;
proof! { let x=self.heap@[r0 as int]; let y=self.heap@[r1 as int]; assert(x.eq_spec(&y)==(x@==y@)) by { if x.eq_spec(&y) { assert(ext_equal(x@,y@)); } } }
let a=s0;let b=s1;let s0=(self.heap[a as usize]==self.heap[b as usize]) as u64;
proof! { assert((s0==1)==(self.heap@[r0 as int]@==self.heap@[r1 as int]@)); assert(s0==0 || s0==1); }
return s0;
}
let s0=r0;
let s1=r1;
let s0=self.equal_cells(s0,s1,);
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).fault==0, ensures out==0, final(self).mode==old(self).mode,final(self).heap==old(self).heap,final(self).bytes==old(self).bytes, if old(self).memory<r0 {final(self).fault==6 && final(self).memory==old(self).memory} else {final(self).fault==0 && final(self).memory as int+r0==old(self).memory}, ))]
fn charge(&mut self,mut r0:u64,)->u64{
let s0=self.memory;
let s1=r0;
let a=s0;let b=s1;let s0=if a<b {1u64}else{0u64};
if s0!=0{
{self.fault=6;return 0;}
}
let s0=self.memory;
let s1=r0;
let a=s0;let b=s1;let s0=a.wrapping_sub(b);
let a=s0;self.memory=a;
let s0=0u64;
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).fault==0, old(self).valid(r0),old(self).view_cells(r0).len()<usize::MAX, ensures out==0,old(self).frame(final(self),r0),final(self).fault==old(self).first_fault(r0,r1), if final(self).fault==0 { final(self).memory as int+old(self).unit_cost(r0)==old(self).memory && final(self).view_cells(r0)==old(self).view_cells(r0).push(r1) } else {final(self).memory==old(self).memory && final(self).heap==old(self).heap && final(self).bytes==old(self).bytes}, ))]
fn append(&mut self,mut r0:u64,mut r1:u64,)->u64{
let s0=r0;
let s0=self.stream(s0,);
if s0!=0{
let s0=255u64;
let s1=r1;
let a=s0;let b=s1;let s0=if a<b {1u64}else{0u64};
if s0!=0{
{self.fault=5;return 0;}
}
let s0=1u64;
let s0=self.charge(s0,);
if self.fault!=0 {return 0;}
let a=s0;let _=a;
let s0=r0;
let s1=4u64;
let a=s0;let b=s1;let s0=a.wrapping_sub(b);
let s1=r1;
let a=s0;let b=s1;self.bytes[a as usize].push(b as u8);
}else{
let s0=8u64;
let s0=self.charge(s0,);
if self.fault!=0 {return 0;}
let a=s0;let _=a;
let s0=r0;
let s1=r1;
let a=s0;let b=s1;self.heap[a as usize].push(b);
}
let s0=0u64;
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).fault==0,old(self).valid(r0),old(self).valid(r1), r2 as int+r3<=old(self).view_cells(r1).len(), old(self).view_cells(r0).len()+r3<=usize::MAX, ensures out==0,old(self).complete(final(self),r0,r1,r2 as int,r3 as int), ))]
fn copy(&mut self,mut r0:u64,mut r1:u64,mut r2:u64,mut r3:u64,)->u64{
let mut r4=0u64;
let s0=r2;
let s1=r3;
let a=s0;let b=s1;let s0=a.wrapping_add(b);
r4=s0;
#[cfg_attr(verus_keep_ghost, verus_spec( invariant_except_break old(self).valid(r0),old(self).valid(r1),self.fault==0, r3<=r4<=old(self).view_cells(r1).len(), r4-r3<=r2<=r4, old(self).view_cells(r0).len()+r3<=usize::MAX, old(self).prefix(self,r0,r1,r4-r3,r2 as int), ensures old(self).complete(self,r0,r1,r4-r3,r3 as int), decreases r4-r2, ))]
loop{
let s0=r2;
let s1=r4;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
break;
}
let s0=r0;
let s1=r1;
let s2=r2;
let s1=self.raw(s1,s2,);
proof! { let a=old(self); let start=r4-r3; let k=r2 as int; let src=a.view_cells(r1); assert(self.view_cells(r1)[k]==src[k]) by { if r0==r1 { cat_alias_read(src,src.subrange(start,k),k); } else { if is_stream_spec(a.mode,r1) && is_stream_spec(a.mode,r0) { assert(r1-4 == 5-r0); } assert(self.view_cells(r1)==src); } } slice_copy_index(src,start,r3 as int,k-start); assert(s1==src[k]); assert(ext_equal((a.view_cells(r0)+src.subrange(start,k)).push(s1), a.view_cells(r0)+src.subrange(start,k+1))); }
let s0=self.append(s0,s1,);
proof! { let a=old(self); let start=r4-r3; let k=r2 as int; assert(a.frame(self,r0)); if self.fault!=0 { assert(a.prefix(self,r0,r1,start,k)); assert(self.fault==self.first_fault(r0,a.view_cells(r1)[k])); assert(a.complete(self,r0,r1,start,r3 as int)); } else { assert(self.view_cells(r0)==a.view_cells(r0)+a.view_cells(r1).subrange(start,k+1)); assert(self.valid(r0)); if r0!=r1 { assert(self.view_cells(r1)==a.view_cells(r1)); } assert(self.valid(r1)); assert(a.prefix(self,r0,r1,start,k+1)); } }
if self.fault!=0 {break;}
let a=s0;let _=a;
let s0=r2;
let s1=1u64;
let a=s0;let b=s1;let s0=a.wrapping_add(b);
r2=s0;
}
let s0=0u64;
s0}
}
