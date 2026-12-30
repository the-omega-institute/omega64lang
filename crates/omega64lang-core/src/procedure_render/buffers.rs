//! Logical buffer views, copying, truncation, decimal output and byte packing.
//! The auditor projects the final methods into the self compiler’s text.
#![allow(unused_mut, dead_code)]
use alloc::vec::Vec;
use crate::buffer_rules::{is_stream_spec, logical_buffer, logical_heap, slice_end};
use crate::buffer_rules::{ReplayHeap, WORD_BYTES, MEMORY_BYTES, buffer_bound, cat_alias_read, slice_copy_index};
use crate::buffer_rules::cut_cells;
use crate::procedure::{byte_cells, byte_values, replay_bytes};
#[cfg(verus_keep_ghost)]
use crate::business_render::{decimal, decimal_law};
#[cfg(verus_keep_ghost)]
use crate::business_bounds::decimal_word;
use vstd::prelude::*;
use vstd::assert_seqs_equal;
use vstd::std_specs::cmp::PartialEqSpec;

#[path = "binary.rs"]
mod binary;
pub use binary::relay::{HStateProjection, erased_step, erased_file_step, erased_prefix, erased_root, audited_erasure, saved_replay_erasure, prove_audited_erasure, prove_saved_replay_erasure};

struct H { table:u64,mode:u64, heap:Vec<Vec<u64>>,bytes:[Vec<u8>;2],pending:Vec<u8>,fuel:u64,memory:u64,budget:u64,name:Vec<u8>,files:crate::procedure::ReplayOutputs,stack:Vec<u64>,fault:u8 }
impl H {
verus! {
spec fn unit_cost(&self,h:u64)->int { if is_stream_spec(self.mode,h) {1} else {8} }
spec fn first_fault(&self,h:u64,v:u64)->u8 {
    if is_stream_spec(self.mode,h) && v>255 {5}
    else if self.memory < self.unit_cost(h) {6}
    else {0}
}
spec fn same_aux(&self,end:&H)->bool {
    self.name==end.name && self.files==end.files &&
    self.table==end.table && self.pending==end.pending && self.fuel==end.fuel && self.stack==end.stack && self.budget==end.budget
}
spec fn frame(&self,end:&H,d:u64)->bool {
    &&& self.same_aux(end)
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
verus! {
spec fn price(m:u64,h:u64,k:int)->int {
    if m==3 {0} else if is_stream_spec(m,h) {k} else {8*k}
}
impl H {
    spec fn cut_result(&self,new:&H,d:u64,k:u64)->bool {
        let orig=self.view_cells(d);
        &&& self.frame(new,d)
        &&& new.valid(d)
        &&& if k>orig.len() {
            new.fault==10 && new.heap==self.heap && new.bytes==self.bytes
        } else {
            new.fault==0 && new.view_cells(d)==orig.take(k as int)
        }
    }
    spec fn cut_paid(&self,new:&H,d:u64,k:u64)->bool {
        self.cut_result(new,d,k) &&
        new.memory as int == self.memory as int + if new.fault==0 {price(self.mode,d,self.view_cells(d).len()-k)}else{0}
    }
}
}
verus! {
fn cut_pair(h:&mut H,m:&mut ReplayHeap,d:usize,k:usize)->(ok:bool)
    requires aligned(old(h),old(m)),old(h).fault==0,old(m).handle(d),
    ensures aligned(final(h),final(m)),ok==(final(h).fault==0),!ok==>(final(h).fault==10),
        final(m).handle(d), final(m).high()==old(m).high(), final(m).used()==old(m).used(),
        ok==(k<=old(m).words()[d as int]@.len()),
        ok==>old(m).edited(final(m),d,old(m).words()[d as int]@.take(k as int)),
        ok==>final(m).active()+old(m).words()[d as int]@.len()==old(m).active()+k,
        !ok==>*final(m)==*old(m),
{
    proof {
        crate::buffer_rules::byte_units();
        buffer_bound(m.words(),d as int,m.words().len());
        assert(h.heap@[d as int]@==m.words()[d as int]@);
        assert(h.valid(d as u64));
    }
    h.shorten(d as u64,k as u64);
    let ok=m.cut(d,k);
    proof {
        assert(h.heap@[d as int]@==m.words()[d as int]@);
        assert forall|i:int| 0<=i<m.words().len() implies #[trigger] h.heap@[i]@==m.words()[i]@ by {
            if i!=d {
                assert(m.words()[i]==old(m).words()[i]);
                assert(h.heap@[i]==old(h).heap@[i]);
            }
        }
    }
    ok
}
fn all_modes(h:&mut H,d:u64,k:usize)->(r:Option<(usize,usize)>)
    requires old(h).fault==0,old(h).valid(d),
        old(h).view_cells(d).len()<=MEMORY_BYTES/WORD_BYTES
            || is_stream_spec(old(h).mode,d) && old(h).view_cells(d).len()<=MEMORY_BYTES,
        old(h).memory as int+price(old(h).mode,d,old(h).view_cells(d).len() as int)<=MEMORY_BYTES,
    ensures
        old(h).cut_paid(final(h),d,k as u64),
        r.is_some()==(final(h).fault==0),
        r.is_some()==>(r.unwrap().0+final(h).view_cells(d).len()==old(h).view_cells(d).len()
            && final(h).memory as int==old(h).memory as int+r.unwrap().1),
{
    proof { crate::buffer_rules::byte_units(); }
    let n=h.size(d);
    let result=cut_cells(h.mode,d,n as usize,k);
    h.shorten(d,k as u64);
    result
}

fn clip_then_add(h:&mut H,m:&mut ReplayHeap,d:usize,s:usize,k:usize)->(ok:bool)
    requires aligned(old(h),old(m)),old(h).fault==0,old(m).handle(d),old(m).handle(s),
    ensures aligned(final(h),final(m)),ok==(final(h).fault==0),
        !ok ==> final(h).fault==10 || final(h).fault==6,
        final(h).fault==10 <==> k>old(m).words()[d as int]@.len(),
{
    if !cut_pair(h,m,d,k) {return false;}
    actual_pair(h,m,d,s)
}
}
verus! {
spec fn power10(x:u64)->bool decreases x {
    x==1 || (x>=10 && x%10==0 && power10(x/10))
}
proof fn bound(n:u64,p:u64)
    requires p>0,n/p<10,
    ensures n<10*p,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n as int,p as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(n as int,p as int);
    vstd::arithmetic::mul::lemma_mul_inequality((n/p) as int,9,p as int);
}
proof fn witness_11()
    ensures 11u64/11u64<10,scaled(11,11),decimal(11)==tail(11,11),!power10(11),
{
    reveal_with_fuel(tail,4);
    reveal_with_fuel(decimal,4);
    assert(ext_equal(decimal(11),tail(11,11)));
    assert(ext_equal(decimal(11),decimal(1).drop_last()+tail(11,11)));
}
spec fn lower_place(scale:u64)->u64 { scale/10 }
spec fn tail(n:u64,p:u64)->Seq<u8> decreases p {
    if p==0 { Seq::empty() }
    else { seq![(48+(n/p)%10) as u8] + tail(n,lower_place(p)) }
}
spec fn scaled(n:u64,p:u64)->bool {
    p>0 && decimal(n)==decimal(n/p).drop_last()+tail(n,p)
}
proof fn base_scale(n:u64)
    ensures scaled(n,1),
{
    reveal_with_fuel(tail,2);
    decimal_law(n);
    assert(decimal(n).last()==(48+n%10) as u8);
    assert(ext_equal(decimal(n),decimal(n).drop_last()+tail(n,1)));
}
proof fn next_scale(n:u64,p:u64)
    requires scaled(n,p), n/p>=10,
    ensures 0<p<10*p<=n,scaled(n,(10*p) as u64),
{
    let q=n/p;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n as int,p as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(n as int,p as int);
    vstd::arithmetic::mul::lemma_mul_inequality(10,q as int,p as int);
    assert(10*p<=n);
    let next=(10*p) as u64;
    vstd::arithmetic::div_mod::lemma_div_denominator(n as int,p as int,10);
    assert(n/next==q/10);
    let a=decimal(q/10);
    decimal_law(q/10);
    assert(a.len()>0);
    assert(decimal(q)==a.push((48+q%10) as u8));
    assert(ext_equal(decimal(q).drop_last(),a));
    assert(next/10==p);
    assert(a.last()==(48+(q/10)%10) as u8);
    assert(tail(n,next)==seq![a.last()]+tail(n,p));
    assert(ext_equal(a.drop_last()+tail(n,next),a+tail(n,p)));
}
proof fn stop_scale(n:u64,p:u64)
    requires scaled(n,p), n/p<10,
    ensures decimal(n)==tail(n,p),
{
    assert(decimal(n/p).len()==1);
    assert(ext_equal(decimal(n/p).drop_last(),Seq::<u8>::empty()));
}
}
verus! {
spec fn ascii(n:u64,k:int)->Seq<u64> {
   Seq::new(k as nat,|i:int| decimal(n)[i] as u64)
}
impl H {
    spec fn written(&self,end:&H,d:u64,n:u64,k:int)->bool {
        &&& 0<=k<=decimal(n).len()
        &&& self.frame(end,d)
        &&& end.valid(d)
        &&& end.view_cells(d)==self.view_cells(d)+ascii(n,k)
        &&& end.memory as int+(if is_stream_spec(self.mode,d) {k} else {8*k})==self.memory
    }
    spec fn output(&self,end:&H,d:u64,n:u64)->bool {
        let k=end.view_cells(d).len()-self.view_cells(d).len();
        &&& self.written(end,d,n,k)
        &&& if k==decimal(n).len() { end.fault==0 }
            else { end.fault==6 && end.memory<self.unit_cost(d) }
    }
}
}
verus! {
fn jointly_write(h:&mut H,m:&mut ReplayHeap,d:usize,n:u64)->(ok:bool)
    requires aligned(old(h),old(m)),old(h).fault==0,old(m).handle(d),
    ensures aligned(final(h),final(m)),final(m).handle(d),old(m).decimal_effect(final(m),d,n,ok),
            ok==(final(h).fault==0),!ok==>(final(h).fault==6),
{
    proof {
        decimal_law(n);
        crate::buffer_rules::byte_units();
        buffer_bound(m.words(),d as int,m.words().len());
        assert(h.heap@[d as int]@==m.words()[d as int]@);
        assert(h.valid(d as u64));
    }
    h.decimal(d as u64,n);
    let ok=m.decimal(d,n);
    proof {
        let free=MEMORY_BYTES/WORD_BYTES-old(m).used();
        let k=h.view_cells(d as u64).len()-old(h).view_cells(d as u64).len();
        let prefix=if decimal(n).len()<=free {decimal(n).len() as int} else {free};
        if k<decimal(n).len() {
            assert(h.memory<8);
            assert(k==free);
        }
        assert(k==prefix);
        assert(h.heap@[d as int]@==m.words()[d as int]@);
        assert forall|i:int| 0<=i<m.words().len() implies #[trigger] h.heap@[i]@==m.words()[i]@ by {
            if i!=d {
                assert(m.words()[i]==old(m).words()[i]);
                assert(h.heap@[i]==old(h).heap@[i]);
            }
        }
    }
    ok
}
}
impl H {
verus!{
spec fn stable(&self,before:&H)->bool {
    self.name==before.name && self.files==before.files &&
    self.table==before.table && self.mode==before.mode && self.heap==before.heap && self.bytes==before.bytes &&
    self.stack==before.stack && self.fuel==before.fuel && self.memory==before.memory && self.budget==before.budget
}
}
}
verus!{
pub open spec fn byte_prefix(c:Seq<u64>,p:Seq<u8>)->bool {
    &&& p.len()<=c.len()
    &&& forall |j:int| 0<=j<p.len() ==> #[trigger] p[j] as u64==c[j]
}
pub open spec fn packed(c:Seq<u64>,p:Seq<u8>,f:u8)->bool {
    &&& byte_prefix(c,p)
    &&& if p.len()==c.len() { f==0 }
        else { f==5 && c[p.len() as int]>255 }
}
pub proof fn correspondence(c:Seq<u64>,p:Seq<u8>,f:u8)
    requires packed(c,p,f),
    ensures (f==0) <==> byte_cells(c),
        f==0 ==> p==byte_values(c),
        f!=0 ==> f==5 && p.len()<c.len() && c[p.len() as int]>255,
        p==byte_values(c.take(p.len() as int)),
        forall|j:int| 0<=j<p.len() ==> #[trigger] c[j]<=255,
{
    assert forall |j:int| 0<=j<p.len() implies #[trigger] c[j]<=255 by {
        assert(p[j] as u64==c[j]);
    }
    assert(ext_equal(p,byte_values(c.take(p.len() as int))));
    if p.len()==c.len() {
        assert(ext_equal(c.take(p.len() as int),c));
    } else {
        assert(c[p.len() as int]>255);
        assert(!byte_cells(c));
    }
}
}
verus!{
pub proof fn deterministic(c:Seq<u64>,p:Seq<u8>,q:Seq<u8>,f:u8,g:u8)
    requires packed(c,p,f), packed(c,q,g),
    ensures p==q, f==g,
{
    correspondence(c,p,f);
    correspondence(c,q,g);
    if p.len()<q.len() {
        assert(c[p.len() as int]<=255);
        assert(false);
    }
    if q.len()<p.len() {
        assert(c[q.len() as int]<=255);
        assert(false);
    }
}
pub proof fn witnesses()
    ensures
        packed(Seq::empty(),Seq::empty(),0),
        !packed(Seq::empty(),seq![9u8],0),
        packed(seq![0u64,255u64],seq![0u8,255u8],0),
        packed(seq![256u64,4u64],Seq::empty(),5),
        packed(seq![7u64,255u64,256u64,12u64,300u64],seq![7u8,255u8],5),
        packed(seq![7u64,255u64,256u64],seq![7u8,255u8],5),
        !packed(seq![7u64,255u64,256u64],seq![7u8,255u8,0u8],0),
        !packed(seq![7u64,255u64,256u64],seq![7u8],5),
{
    assert(byte_prefix(seq![0u64,255u64],seq![0u8,255u8]));
    assert(byte_prefix(seq![7u64,255u64,256u64],seq![7u8,255u8]));
    assert(byte_prefix(seq![7u64,255u64,256u64,12u64,300u64],seq![7u8,255u8]));
    assert(seq![7u8,255u8,0u8][2]==0);
}
}
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires old(h).valid(id), old(h).fault==0,
    ensures final(h).stable(old(h)),
        packed(old(h).view_cells(id),final(h).pending@,final(h).fault),
        (final(h).fault==0) <==> byte_cells(old(h).view_cells(id)),
        final(h).fault==0 ==> final(h).pending@ == byte_values(old(h).view_cells(id)),
        if is_stream_spec(old(h).mode,id) {
            final(h).fault==0 && final(h).pending@==old(h).bytes@[id-4]@ && out.is_none()
        } else {
            (out.is_some() <==> final(h).fault==0)
             && (out.is_some() ==> out.unwrap()@==final(h).pending@)
        },
))]
fn pack_check(h:&mut H,id:u64)->Option<Vec<u8>> {
    h.pack(id);
    #[cfg(verus_keep_ghost)]
    proof!{ correspondence(h.view_cells(id),h.pending@,h.fault); }
    if h.stream(id)!=0 {
        #[cfg(verus_keep_ghost)]
        proof!{
            let b=h.bytes@[id-4]@;
            assert forall |j:int| 0<=j<h.view_cells(id).len() implies
                #[trigger] h.view_cells(id)[j]<=255 by {assert(h.view_cells(id)[j]==b[j] as u64);}
            assert(byte_cells(h.view_cells(id)));
            assert(ext_equal(h.pending@,b));
        }
        None
    } else {
        replay_bytes(&h.heap[id as usize])
    }
}
// The argument slot is supplied by the caller. The host returns the UTF-8 bytes
// from the cleared input (bounded by take), or an I/O or decoding error.
// A fresh cleanup flag records a request, independent of the filesystem result.
mod input {
use super::*;

impl H {
verus! {
spec fn input_frame(&self, end: &H) -> bool {
    self.same_aux(end) && end.mode == self.mode && end.bytes == self.bytes
}
spec fn read_result(&self, end: &H, dst: u64, failed: bool, data: Seq<u8>) -> bool {
    let cost = 8 * data.len();
    &&& self.input_frame(end)
    &&& end.fault == if failed { 15u8 } else if data.len() > 524288 { 16u8 }
        else if self.memory < cost { 6u8 } else { 0u8 }
    &&& if end.fault != 0 {
        end.memory == self.memory && end.heap == self.heap
    } else {
        &&& end.memory as int + cost == self.memory
        &&& end.heap@.len() == self.heap@.len()
        &&& forall |i: int| 0 <= i < self.heap@.len() && i != dst ==>
            #[trigger] end.heap@[i] == self.heap@[i]
        &&& end.heap@[dst as int]@ == self.heap@[dst as int]@
            + Seq::new(data.len(), |i: int| data[i] as u64)
    }
}
}
// Begin input methods
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).fault==0,!*old(cleanup), ensures out==0,old(self).input_frame(final(self)),final(self).memory==old(self).memory,final(self).heap==old(self).heap,final(self).fault==(if failed {15u8}else{0u8}),*final(cleanup)==(failed && r0!=0),))]
fn io_check(&mut self,mut r0:u64,failed:bool,cleanup:&mut bool,)->u64{
let s0=if failed {1u64}else{0u64};
if s0!=0{
let s0=r0;
if s0!=0{
*cleanup=true;
}
{self.fault=15;return 0;}
}
let s0=0u64;
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).fault==0,!*old(cleanup),0<r1<old(self).heap@.len()<=usize::MAX,bytes@.len()<=524289, ensures out==0,!*final(cleanup),old(self).read_result(final(self),r1,failed,bytes@),))]
fn read_into(&mut self,mut r0:u64,mut r1:u64,failed:bool,bytes:&[u8],cleanup:&mut bool,)->u64{
let mut input:&[u8]=&[];
let s0=r0;
let s1=524289u64;
let a=s0;let b=s1;input=bytes;
proof! { assert(a==r0 && b==524289); }
let s0=0u64;
let s0=self.io_check(s0,failed,cleanup,);
if self.fault!=0 {return 0;}
let a=s0;let _=a;
let s0=524288u64;
let s1=input.len() as u64;
let a=s0;let b=s1;let s0=if a<b {1u64}else{0u64};
if s0!=0{
{self.fault=16;return 0;}
}
let s0=input.len() as u64;
let s1=8u64;
let a=s0;let b=s1;let s0=a.wrapping_mul(b);
let s0=self.charge(s0,);
if self.fault!=0 {return 0;}
let a=s0;let _=a;
let s0=r1;
let a=s0;crate::buffer_rules::append_bytes(&mut self.heap[a as usize],input);
let s0=0u64;
s0}
// End input methods
}

// Publish consumes path and I/O observations from the host. The stage trace
// covers the probes actually needed, including a final probe at zero fuel.
// Write results follow the host's ordered snapshot of the file map. The
// selected path and key are host scratch, recorded here by index. A cleanup
// request does not imply that the host removed the directory.
mod publish {
use super::*;

struct Stage { same: bool, exists: bool, failed: bool }
struct Host {
    argc: u64, no_leaf: bool, occupied: bool, stages: Vec<Stage>,
    writes: Vec<bool>, rename_failed: bool,
}
struct Requests {
    dest: u64, stage: u64, writes: Vec<u64>, commit: bool, cleanup: bool,
}

verus! {
spec fn collision(s: Stage) -> bool {
    s.same || s.exists
}
spec fn before_writes(req: &Requests) -> bool {
    req.writes@.len() == 0 && !req.commit && !req.cleanup
}
spec fn supplied(h: &H, host: &Host, req: &Requests) -> bool {
    &&& h.fault == 0 && host.stages@.len() <= usize::MAX
    &&& before_writes(req) && req.stage == u64::MAX
    &&& host.argc > 0 && host.writes@.len() <= usize::MAX
    &&& !host.no_leaf && !host.occupied ==> (
        host.stages@.len() > h.fuel ||
        (host.stages@.len() > 0 && !collision(host.stages@.last())))
    &&& h.mode == 3 ==> host.writes@.len() ==
        (if h.files.rust.is_some() {1int} else {0int}) +
        (if h.files.nodes.is_some() {1int} else {0int})
}
spec fn retained(h: &H, e: &H) -> bool {
    h.env(e) && h.heap == e.heap && h.stack@ == e.stack@
}
spec fn skipped(host: &Host, n: int) -> bool {
    &&& 0 <= n < host.stages@.len()
    &&& forall |k:int| 0 <= k < n ==> collision(#[trigger] host.stages@[k])
}
spec fn inspected(h: &H, e: &H, host: &Host, req: &Requests) -> bool {
    &&& retained(h, e)
    &&& req.dest as int + 1 == host.argc
    &&& skipped(host, req.stage as int)
    &&& req.stage as int + e.fuel == h.fuel
}
spec fn created(h: &H, e: &H, host: &Host, req: &Requests) -> bool {
    &&& !host.no_leaf && !host.occupied
    &&& inspected(h, e, host, req)
    &&& !collision(host.stages@[req.stage as int])
    &&& !host.stages@[req.stage as int].failed
}
spec fn ordered(host: &Host, req: &Requests) -> bool {
    &&& req.writes@.len() <= host.writes@.len()
    &&& forall |i:int| 0 <= i < req.writes@.len() ==> #[trigger] req.writes@[i] == i
}
spec fn done(host: &Host, n: int) -> bool {
    forall |i:int| 0 <= i < n ==> !(#[trigger] host.writes@[i])
}
spec fn publication(h: &H, e: &H, host: &Host, req: &Requests) -> bool {
    let n = req.writes@.len();
    &&& retained(h, e)
    &&& req.dest as int + 1 == host.argc
    &&& if host.no_leaf || host.occupied {
        req.stage == u64::MAX && e.fuel == h.fuel && e.fault == 17 && before_writes(req)
    } else {
        let s = host.stages@[req.stage as int];
        &&& inspected(h, e, host, req)
        &&& if collision(s) {
            e.fuel == 0 && e.fault == 1 && before_writes(req)
        } else if s.failed {
            e.fault == 15 && before_writes(req)
        } else {
            &&& ordered(host, req)
            &&& if req.commit {
                &&& n == host.writes@.len() && done(host, n as int)
                &&& req.cleanup == host.rename_failed
                &&& e.fault == if host.rename_failed {15u8} else {0u8}
            } else {
                &&& 0 < n && done(host, n-1) && host.writes@[n-1]
                &&& e.fault == 15 && req.cleanup
            }
        }
    }
}
}
impl H {
// Begin publish methods
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires supplied(old(self),host,old(req)), ensures out==0,publication(old(self),final(self),host,final(req)),))]
fn publish(&mut self,host:&Host,req:&mut Requests,)->u64{
let mut r0=0u64;
let mut r1=0u64;
let s0=host.argc;
let s1=1u64;
let a=s0;let b=s1;let s0=a.wrapping_sub(b);
let a=s0;req.dest=a;
let s0=if host.no_leaf {1u64}else{0u64};
let s1=if host.occupied {1u64}else{0u64};
let a=s0;let b=s1;let s0=a|b;
proof! { assert((s0!=0)==(a!=0 || b!=0)) by(bit_vector) requires s0==a|b; }
if s0!=0{
{self.fault=17;return 0;}
}
#[cfg_attr(verus_keep_ghost, verus_spec(invariant_except_break supplied(old(self),host,old(req)),!host.no_leaf,!host.occupied,retained(old(self),self),self.fault==0,r1 as int+self.fuel==old(self).fuel,skipped(host,r1 as int),req.dest as int+1==host.argc,before_writes(req), ensures inspected(old(self),self,host,req),!collision(host.stages@[req.stage as int]),before_writes(req),self.fault==0, decreases self.fuel,))]
loop{
let s0=r1;
let a=s0;req.stage=a;
let s0=if host.stages[req.stage as usize].same {1u64}else{0u64};
let s1=0u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let created=&host.stages[req.stage as usize];
let s0=if created.exists {1u64}else{0u64};
let s1=0u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
break;
}
}
let s0=self.tick();
if self.fault!=0 {return 0;}
let a=s0;let _=a;
let s0=r1;
let s1=1u64;
let a=s0;let b=s1;let s0=a.wrapping_add(b);
r1=s0;
}
let s0=0u64;
let s0=self.io_check(s0,host.stages[req.stage as usize].failed,&mut req.cleanup,);
if self.fault!=0 {return 0;}
let a=s0;let _=a;
let keys=&host.writes;
#[cfg_attr(verus_keep_ghost, verus_spec(invariant *keys==host.writes,created(old(self),self,host,req),self.fault==0,!req.commit,!req.cleanup,r0==req.writes@.len(),ordered(host,req),done(host,r0 as int),host.writes@.len()<=usize::MAX, ensures req.writes@.len()==host.writes@.len(), decreases host.writes@.len()-r0,))]
loop{
let s0=r0;
let s1=host.writes.len() as u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
break;
}
let s0=r0;
let a=s0;req.writes.push(a);
let failed=keys[a as usize];
let s0=1u64;
let s0=self.io_check(s0,failed,&mut req.cleanup,);
if self.fault!=0 {return 0;}
let a=s0;let _=a;
let s0=r0;
let s1=1u64;
let a=s0;let b=s1;let s0=a.wrapping_add(b);
r0=s0;
}
req.commit=true;let s0=if host.rename_failed {1u64}else{0u64};
if s0!=0{
let rename_error=true;
let s0=1u64;
let s0=self.io_check(s0,rename_error,&mut req.cleanup,);
if self.fault!=0 {return 0;}
let a=s0;let _=a;
}
let s0=0u64;
s0}
// End publish methods
}

verus! {
// A failed claim (other than AlreadyExists) still ends the name search.
// Only equality with the destination or AlreadyExists spends a step.
#[verifier::spinoff_prover]
proof fn probe_bound(h: &H, e: &H, host: &Host, req: &Requests)
    requires publication(h, e, host, req), !host.no_leaf, !host.occupied,
    ensures
        req.stage <= h.fuel,
        ({
            let stopped = collision(host.stages@[req.stage as int]);
            let collisions = req.stage as nat + if stopped {1nat} else {0nat};
            let probe = crate::business_bounds::publication_probe(h.fuel as nat, collisions);
            &&& probe == (req.stage as nat + 1, e.fuel as nat, !stopped)
            &&& stopped == (e.fault == 1)
            &&& stopped ==> !req.cleanup && !req.commit && e.fuel == 0
        }),
{
    let stopped = collision(host.stages@[req.stage as int]);
    let collisions = req.stage as nat + if stopped {1nat} else {0nat};
    crate::business_bounds::publication_probe_bound(h.fuel as nat, collisions);
}

// Even when the rename would fail, a write error precludes any rename call.
#[verifier::spinoff_prover]
proof fn first_write_error(h: &H, e: &H, host: &Host, req: &Requests, i: int)
    requires publication(h, e, host, req), created(h, e, host, req),
        0 <= i < host.writes@.len(), done(host, i), host.writes@[i],
    ensures
        e.fault == 15, req.cleanup, !req.commit,
        req.writes@.len() == i + 1, req.writes@[i] == i,
{
    let n = req.writes@.len();
    if n > i + 1 || req.commit {
        assert(!host.writes@[i]);
    } else if n <= i {
        assert(!host.writes@[n-1]);
    }
}

// Mode 3 has two keys in the complete snapshot. A collision can consume the
// last tick, yet a fresh candidate is still tried before the next tick.
#[verifier::spinoff_prover]
fn last_tick(h: &mut H, host: &Host, req: &mut Requests)
    requires
        supplied(old(h), host, old(req)), old(h).fuel == 1, old(h).mode == 3,
        old(h).files.nodes.is_some(), old(h).files.rust.is_some(),
        !host.no_leaf, !host.occupied, host.stages@.len() == 2, collision(host.stages@[0]),
        !host.writes@[0], !host.writes@[1],
    ensures
        final(req).stage == 1, final(h).fuel == 0,
        if collision(host.stages@[1]) {
            final(h).fault == 1 && before_writes(final(req))
        } else if host.stages@[1].failed {
            final(h).fault == 15 && before_writes(final(req))
        } else {
            &&& final(req).commit && final(req).cleanup == host.rename_failed
            &&& final(req).writes@ == seq![0u64, 1u64]
            &&& final(h).fault == if host.rename_failed {15u8} else {0u8}
        },
{
    h.publish(host, req);
    proof {
        probe_bound(old(h), h, host, req);
        if !collision(host.stages@[1]) && !host.stages@[1].failed {
            if !req.commit {
                assert(host.writes@[req.writes@.len()-1]);
            }
            assert(req.writes@[0] == 0 && req.writes@[1] == 1);
            assert(ext_equal(req.writes@,seq![0u64, 1u64]));
        }
    }
}
}

// Use the return state supplied by the caller of the user entry. In
// particular no host observation can turn an empty output into a request.
// The model's stack pop has happened before the first publication probe.
verus! {
spec fn can_publish(end: &crate::procedure::ReplayStart) -> bool {
    end.stack@.len() == 1 && end.stack@[0].value == 0 &&
        (end.files.rust.is_some() || end.files.nodes.is_some())
}

#[verifier::spinoff_prover]
fn finish_self(h: &mut H, end: &crate::procedure::ReplayStart, host: &Host, req: &mut Requests)
    -> (entered: bool)
    requires
        old(h).mode == 3, old(h).fault == 0, old(h).fuel == end.fuel,
        old(h).files.view() == end.files.view(),
        old(h).stack@ == crate::control::values(end.stack@),
        host.argc == 4, before_writes(old(req)), old(req).stage == u64::MAX,
        can_publish(end) ==> supplied(old(h), host, old(req)),
    ensures
        entered == can_publish(end),
        old(h).env(final(h)), final(h).heap == old(h).heap,
        final(h).files.view() == end.files.view(),
        if entered {
            &&& final(h).stack@.len() == 0 && final(req).dest == 3
            &&& host.writes@.len() == (if end.files.rust.is_some() {1int} else {0int})
                + (if end.files.nodes.is_some() {1int} else {0int})
            &&& publication(&H { stack: final(h).stack, ..*old(h) }, final(h), host, final(req))
            &&& if host.no_leaf || host.occupied {
                final(h).fuel == end.fuel
            } else {
                final(req).stage as int + final(h).fuel == end.fuel
            }
        } else {
            &&& final(h).fault == 25 && final(h).fuel == end.fuel
            &&& *final(req) == *old(req)
            &&& final(h).stack@ == if end.stack@.len() == 1 &&
                    (end.files.rust.is_some() || end.files.nodes.is_some()) {
                old(h).stack@.drop_last()
            } else {
                old(h).stack@
            }
        },
        end.files.nodes.is_none() && end.files.rust.is_none() ==>
            !entered && before_writes(final(req)) && final(h).stack@ == old(h).stack@,
{
    if h.launch_self_return() {
        h.publish(host, req);
        true
    } else {
        false
    }
}
}
}

verus! {
// Startup reads argument 2 into the fresh heap slot 1. This instance concerns
// that one call and assumes the host outcome, including the byte bound.
#[verifier::spinoff_prover]
fn read_source(h: &mut H, failed: bool, bytes: &[u8]) -> (cleanup: bool)
    requires
        old(h).fault == 0, old(h).memory == 256000000,
        old(h).heap@.len() == 2, old(h).heap@[1]@.len() == 0,
        bytes@.len() <= 524289,
    ensures
        !cleanup, old(h).read_result(final(h), 1, failed, bytes@),
        final(h).heap@.len() == 2, final(h).heap@[0] == old(h).heap@[0],
        final(h).fault == (if failed { 15u8 } else if bytes@.len() > 524288 { 16u8 } else { 0u8 }),
        if failed || bytes@.len() > 524288 {
            final(h).memory == 256000000 && final(h).heap == old(h).heap
        } else {
            final(h).memory as int + 8 * bytes@.len() == 256000000 &&
            final(h).heap@[1]@ == Seq::new(bytes@.len(), |i: int| bytes@[i] as u64)
        },
{
    let mut requested = false;
    h.read_into(2, 1, failed, bytes, &mut requested);
    proof {
        if !failed && bytes@.len() <= 524288 {
            assert(ext_equal(h.heap@[1]@, Seq::new(bytes@.len(), |i: int| bytes@[i] as u64)));
        }
    }
    requested
}

#[verifier::spinoff_prover]
proof fn read_boundaries(h: &H, e: &H, d: u64, failed: bool, data: Seq<u8>)
    requires 0 < d < h.heap@.len(), h.read_result(e, d, failed, data),
    ensures
        failed ==> e.fault == 15 && e.heap == h.heap && e.memory == h.memory,
        !failed && data.len() == 524289 ==> e.fault == 16 && e.heap == h.heap && e.memory == h.memory,
        !failed && data.len() == 524288 && h.memory == 4194304 ==>
            e.fault == 0 && e.memory == 0 && e.heap@[d as int]@.len() == h.heap@[d as int]@.len() + 524288,
        !failed && data.len() == 524288 && h.memory == 4194303 ==>
            e.fault == 6 && e.heap == h.heap && e.memory == h.memory,
        !failed && data.len() == 0 ==>
            e.fault == 0 && e.memory == h.memory && e.heap@[d as int]@ == h.heap@[d as int]@,
        e.fault == 0 ==> forall |i: int| 0 <= i < data.len() ==>
            #[trigger] e.heap@[d as int]@[h.heap@[d as int]@.len()+i] == data[i] as u64,
{
    if !failed && data.len() == 0 {
        assert(ext_equal(e.heap@[d as int]@, h.heap@[d as int]@));
    }
}
}

// External observations used by launch. Argument tags are 3 for --self,
// 1 for --selectors, 2 for --ordered and 0 for all other strings. Inputs
// describe the outcomes of the bounded reads at the selected positions.
impl H {
verus! {
    pub(super) open spec fn launch_clear(&self) -> bool {
        &&& self.stack@.len() == 0 && self.name@.len() == 0 && self.pending@.len() == 0
        &&& self.files.rust.is_none() && self.files.nodes.is_none()
        &&& self.bytes@[0]@.len() == 0 && self.bytes@[1]@.len() == 0
        &&& self.heap@.len() >= 1 && self.heap@[0]@.len() == 0
    }

    pub(super) open spec fn launch_initial(&self) -> bool {
        &&& self.launch_clear() && self.heap@.len() == 1
        &&& self.fault == 0 && self.mode == 0 && self.table == 0
    }

    pub(super) open spec fn boot_loaded(&self, source: Seq<u8>) -> bool {
        &&& self.launch_clear()
        &&& self.fault == 0 && self.mode == 3 && self.table == 0
        &&& self.fuel == 499999997 && self.budget == 50331648
        &&& source.len() <= 524288 && self.memory as int + 8 * source.len() == 256000000
        &&& self.heap@.len() == 4
        &&& self.heap@[1]@ == Seq::new(source.len(), |i: int| source[i] as u64)
        &&& self.heap@[2]@.len() == 0 && self.heap@[3]@.len() == 0
    }

    // The successful ordinary launch immediately before entry(self).
    // Its two inputs are separate from the bytes defining the compiler.
    pub(super) open spec fn ordinary_loaded(&self, source: Seq<u8>, table: Seq<u8>) -> bool {
        &&& self.launch_clear()
        &&& self.fault == 0 && self.mode == 0 && self.table == 0
        &&& self.fuel == 499999997 && self.budget == 50331648
        &&& source.len() <= 524288 && table.len() <= 524288
        &&& self.heap@.len() == 6
        &&& self.heap@[1]@ == Seq::new(source.len(), |i: int| source[i] as u64)
        &&& self.heap@[2]@ == Seq::new(table.len(), |i: int| table[i] as u64)
        &&& self.heap@[3]@.len() == 0 && self.heap@[4]@.len() == 0 && self.heap@[5]@.len() == 0
        &&& self.memory as int + 8 * (source.len() + table.len()) == 256000000
    }
}
}

mod launch {
use super::*;
use crate::procedure_render as render;

struct Arguments<'a> {
    count: u64,
    tag: u8,
    src_error: bool,
    source: &'a [u8],
    aux_error: bool,
    extra: &'a [u8],
}

verus! {
proof fn neither(a: u64, b: u64)
    ensures ((a | b) == 0) == (a == 0 && b == 0),
{
    assert(((a | b) == 0) == (a == 0 && b == 0)) by(bit_vector);
}

impl Arguments<'_> {
    spec fn bounded(&self) -> bool {
        self.tag <= 3 && self.source@.len() <= 524289 && self.extra@.len() <= 524289
    }

    spec fn valid(&self) -> bool {
        self.count == 4 || (self.count == 5 && (self.tag == 1 || self.tag == 2))
    }

    spec fn mode(&self) -> u64 {
        if self.count == 4 && self.tag == 3 { 3 }
        else if self.count == 5 && (self.tag == 1 || self.tag == 2) { self.tag as u64 }
        else { 0 }
    }

    spec fn second(&self) -> bool {
        self.mode() == 0 || self.mode() == 2
    }

    spec fn status(&self) -> u8 {
        if !self.valid() { 24 }
        else if self.src_error { 15 }
        else if self.source@.len() > 524288 { 16 }
        else if self.second() && self.aux_error { 15 }
        else if self.second() && self.extra@.len() > 524288 { 16 }
        else { 0 }
    }

    spec fn started(&self, h: &H) -> bool {
        let source = self.source@;
        let extra = self.extra@;
        &&& h.fault == self.status()
        &&& h.launch_clear() && h.fuel == 499999997 && h.budget == 50331648
        &&& h.mode == self.mode() && h.table == if h.mode == 1 { 3u64 } else { 0u64 }
        &&& if !self.valid() {
            h.heap@.len() == 1 && h.memory == 256000000
        } else if self.src_error || source.len() > 524288 {
            h.heap@.len() == 2 && h.heap@[1]@.len() == 0 && h.memory == 256000000
        } else {
            &&& h.heap@[1]@ == Seq::new(source.len(), |i: int| source[i] as u64)
            &&& if h.fault != 0 {
                h.heap@.len() == 3 && h.heap@[2]@.len() == 0 &&
                h.memory as int + 8 * source.len() == 256000000
            } else {
                &&& h.heap@[3]@.len() == 0
                &&& if h.mode == 3 {
                    h.boot_loaded(source)
                } else {
                    h.heap@.len() == 6 && h.heap@[4]@.len() == 0 && h.heap@[5]@.len() == 0
                }
                &&& if self.second() {
                    h.heap@[2]@ == Seq::new(extra.len(), |i: int| extra[i] as u64) &&
                    h.memory as int + 8 * (source.len() + extra.len()) == 256000000
                } else {
                    h.heap@[2]@.len() == 0 && h.memory as int + 8 * source.len() == 256000000
                }
            }
        }
    }
}

// At the original entry(self), link the successful launch to the indexed
// Rust suffix and precisely the root that the ordinary prefix consumes.
#[verifier::spinoff_prover]
proof fn ordinary_indexed_entry<'a, E, C: FnOnce(&'a [u8]) -> Result<render::RuntimeRun, E>>(
    source: Seq<u8>, table: Seq<u8>, h: &H, fs: Seq<crate::procedure::Function>, bytes: Seq<u8>,
    rust: Seq<u8>, split: usize, nodes: Seq<u8>, check: C,
    root: crate::procedure::ReplayStart,
) -> (out: (Seq<crate::front_guard::RowPoint>, Seq<crate::front_guard::ModeMachine>,
    Seq<crate::front_guard::ModeAnswer>, (HStateProjection, HStateProjection)))
    requires h.ordinary_loaded(source, table),
        render::runtime_checked(rust, split, check),
        render::encoded(fs, bytes, rust.skip(split as int), nodes),
        render::indexed(fs, bytes, render::Output { rust: rust.skip(split as int), nodes }),
        root.initial(fs, bytes, 500_000_000), fs.len() <= usize::MAX,
        fs[root.id as int].slots == 0,
        fs[root.id as int].code@[0].kind == crate::procedure::Kind::Op(27),
    ensures ({
        let files = render::Output { rust: rust.skip(split as int), nodes };
        let (v, w, o, states) = out;
        let main = root.id;
        let heap = w[0].heap;
        let r = crate::mode_transfer::rebased(&heap);
        let first = v[0];
        &&& h.ordinary_loaded(source, table)
        &&& render::has_positions(fs, bytes, files, main)
        &&& files.rust.skip(files.rust.len() - render::entry(fs.len()).len())
            == b"fn main(){run(f"@ + crate::business_render::decimal(main as u64) + b");}\n"@
        &&& fs[main as int].args == 0 && first.active.id == main
        &&& first.active.slots.len() == 0 && first.callers.len() == 0
        &&& binary::site(fs, bytes, files, first, 27)
        &&& first == (crate::front_guard::RowPoint { heaps: seq![r], ..root.first_point(fs) })
        &&& r.valid() && first.heaps.len() == 1 && first.heaps.last().valid()
        &&& v.len() == 2 && crate::front_guard::vm_prefix(fs, bytes, v)
        &&& crate::front_guard::RowTrace::ordinary_edges(fs, bytes, v, seq![root.segment, root.segment])
        &&& render::entry_prefix(fs, bytes, files, main, first.active.vm)
        &&& crate::control::values(first.active.vm.stack) == h.stack@ && first.active.vm.fuel == h.fuel
        &&& first.files == h.files.view()
        &&& h.memory as int + 8 * r.used() == 256000000
        &&& heap.valid() && heap.balanced() && heap.kind() == 0
        &&& heap.words() == r.words() && heap.free() == h.memory
        &&& forall |i: int| 0 <= i < r.words().len() ==>
            #[trigger] h.view_cells(i as u64) == r.words()[i]@
        &&& crate::front_guard::ordinary_first_turn(fs, bytes, w, o)
        &&& w.len() == 2 && o.len() == 1
        &&& o[0].told is Moved && o[0].fault is None
        &&& w[0] == (crate::front_guard::ModeMachine { id: first.active.id, vm: first.active.vm,
            slots: first.active.slots, heap, segment: root.segment, files: first.files, callers: Seq::empty() })
        &&& w[1] == (crate::front_guard::ModeMachine { vm: v[1].active.vm, ..w[0] })
        &&& v[1].active.vm.frame == (crate::control::ReplayFrame { pc: 1, ..first.active.vm.frame })
        &&& v[1].active.vm.stack == seq![crate::control::ReplayWord { value: 0, origin: None }]
        &&& v[1].active.vm.fuel == 499999995
        &&& v[1].active.id == main && v[1].active.slots == first.active.slots
        &&& v[1].callers == first.callers && v[1].heaps == first.heaps && v[1].files == first.files
        &&& states.0.mode == 0 && states.0.stack.len() == 0 && states.0.fuel == 499999997
        &&& binary::relay::ordinary_entry_projection(h, source, table, states.0)
        &&& states.1.mode == 0 && states.1.fault == 0
        &&& states.1.stack == seq![0u64] && states.1.fuel == v[1].active.vm.fuel
        &&& binary::first_mode_physical_result(h, states)
    }),
{
    let files = render::Output { rust: rust.skip(split as int), nodes };
    assert(h.heap@[0]@.len() == 0 && h.memory <= usize::MAX);
    let heap = crate::mode_heap::ordinary_entry_heap(h.heap, h.memory as usize);
    crate::mode_transfer::rebase(&heap);
    let r = crate::mode_transfer::rebased(&heap);
    render::indexed_root(fs, bytes, files, root.id);
    assert(crate::procedure::valid_function(fs, crate::procedure::PRIMITIVES@, root.id as int));
    assert(crate::procedure::valid_row(fs, crate::procedure::PRIMITIVES@, root.id as int, 0));
    assert(1 < fs[root.id as int].code@.len());
    assert(fs[root.id as int].args == 0);
    let first = crate::front_guard::RowPoint { heaps: seq![r], ..root.first_point(fs) };
    assert(crate::front_guard::vm_prefix(fs, bytes, seq![first]));
    assert(first.files == h.files.view());
    assert(first.active.vm.stack.len() == 0 && h.stack@.len() == 0);
    assert(crate::control::values(first.active.vm.stack) =~= h.stack@);
    render::entry_prefix_proof(fs, bytes, files, root.id, first.active.vm);
    assert forall |i: int| 0 <= i < r.words().len() implies
        #[trigger] h.view_cells(i as u64) == r.words()[i]@ by {
        if i == 4 || i == 5 {
            assert(h.bytes@[i - 4]@.len() == 0 && r.words()[i]@.len() == 0);
            assert(h.view_cells(i as u64) =~= r.words()[i]@);
        } else {
            assert(h.heap@[i] == r.words()[i]);
        }
    }
    let out = binary::indexed_first_mode(fs, bytes, files, first, root.segment, h, heap);
    assert(out.1[0].heap == heap);
    binary::relay::project_ordinary_entry(h, source, table, (out.3).0);
    out
}

// The successful audit supplies the checked root for the compiler bytes.
// Only the actual ordinary entry supplies the runtime source and table.
#[verifier::spinoff_prover]
proof fn ordinary_indexed_guard_prefix<'a, E, C: FnOnce(&'a [u8]) -> Result<render::RuntimeRun, E>>(
    source: Seq<u8>, table: Seq<u8>, h: &H, fs: Seq<crate::procedure::Function>, bytes: Seq<u8>,
    rust: Seq<u8>, split: usize, nodes: Seq<u8>, check: C,
    end: crate::procedure::ReplayStart, seal: Option<crate::scalar_closure::Seal>,
    root: crate::procedure::ReplayStart,
) -> (out: (Seq<crate::front_guard::RowPoint>, Seq<HStateProjection>,
    Seq<crate::front_guard::ModeMachine>, Seq<crate::front_guard::ModeAnswer>))
    requires h.ordinary_loaded(source, table), root.initial(fs, bytes, 500_000_000),
        render::runtime_checked(rust, split, check),
        render::audited(fs, bytes, rust, split, nodes, 500_000_000, end, seal),
        fs.len() <= usize::MAX,
        (exists |names: usize, render: usize|
            #[trigger] crate::front_guard::main_render_code(fs, bytes, end.id, names, render)),
    ensures ({
        let files = render::Output { rust: rust.skip(split as int), nodes };
        let (v, states, w, o) = out;
        let id = end.id;
        &&& v.len() == 5 && states.len() == v.len()
        &&& h.ordinary_loaded(source, table)
        &&& binary::relay::ordinary_entry_projection(h, source, table, states[0])
        &&& files.rust.skip(files.rust.len() - render::entry(fs.len()).len())
            == b"fn main(){run(f"@ + crate::business_render::decimal(id as u64) + b");}\n"@
        &&& v[0].active.id == id && v[0].active.slots.len() == 0 && v[0].callers.len() == 0
        &&& v[0].active.vm.frame
            == (crate::control::ReplayFrame { pc: 0, base: 0, depth: 1 })
        &&& render::entry_prefix(fs, bytes, files, id, v[0].active.vm)
        &&& binary::site(fs, bytes, files, v[0], 27)
        &&& binary::first_mode_physical_result(h, (states[0], states[1]))
        &&& crate::front_guard::ordinary_first_turn(fs, bytes, w, o)
        &&& w.len() == 2 && o.len() == 1
        &&& w[0].segment == root.segment && w[1] == (crate::front_guard::ModeMachine { vm: v[1].active.vm, ..w[0] })
        &&& w[0].id == id && w[0].slots == v[0].active.slots && w[0].files == v[0].files
        &&& w[0].callers.len() == 0 && w[0].heap.kind() == 0 && w[0].heap.valid() && w[0].heap.balanced()
        &&& v[0].heaps.len() == 1
        &&& v[0].heaps.last().valid() && v[0].heaps.last().words() == w[0].heap.words()
        &&& v[1].active.vm.frame == (crate::control::ReplayFrame { pc: 1, ..v[0].active.vm.frame })
        &&& v[1].active.vm.stack == seq![crate::control::ReplayWord { value: 0, origin: None }]
        &&& v[2].active.vm.stack == seq![crate::control::ReplayWord { value: 0, origin: None },
            crate::control::ReplayWord { value: 3, origin: None }]
        &&& binary::ordinary_guard_shape(fs, id)
        &&& w[0].vm == v[0].active.vm && w[1].vm == v[1].active.vm
        &&& v[0].heaps == seq![crate::mode_transfer::rebased(&w[0].heap)]
        &&& crate::front_guard::RowTrace::ordinary_edges(fs, bytes, v.take(2),
            seq![w[0].segment, w[0].segment])
        &&& binary::ordinary_guard_sites(fs, bytes, files, id)
        &&& crate::front_guard::vm_prefix(fs, bytes, v)
        &&& v[1].active.vm.frame.pc == 1 && v[2].active.vm.frame.pc == 2
        &&& v[3].active.vm.frame == (crate::control::ReplayFrame { pc: 3, ..v[0].active.vm.frame })
        &&& v[4].active.vm.frame.pc == 8
        &&& states[1].stack == seq![0u64] && states[1].fuel == 499999995
        &&& states[2] == (HStateProjection { stack: seq![0u64, 3u64], fuel: 499999994, ..states[1] })
        &&& states[3] == (HStateProjection { stack: seq![0u64], fuel: 499999990, ..states[1] })
        &&& states[4] == (HStateProjection { stack: Seq::empty(), fuel: 499999989, ..states[1] })
        &&& render::local_effect(fs, v[1], v[2])
        &&& render::physical_binary(10, states[2].stack, states[2].fuel, states[3].stack,
            states[3].fuel, states[3].fault)
        &&& render::flow::action(fs, v[3], v[4])
        &&& v[4].active.kind(fs) == crate::procedure::Kind::Op(27)
        &&& v[4].active.id == id && v[4].callers == v[1].callers
        &&& v[4].active.slots == v[1].active.slots && v[4].heaps == v[1].heaps && v[4].files == v[1].files
        &&& v[4].active.vm.frame == (crate::control::ReplayFrame { pc: 8, ..v[0].active.vm.frame })
        &&& v[4].active.vm.stack.len() == 0 && v[4].active.vm.fuel == states[4].fuel
        &&& forall |i: int| 0 <= i < v.len() ==> {
            let q = #[trigger] v[i];
            &&& q.active.id == id && q.active.slots == v[0].active.slots
            &&& q.active.vm.frame.base == 0 && q.active.vm.frame.depth == 1
            &&& q.callers == v[0].callers && q.heaps == v[0].heaps && q.files == v[0].files
            &&& crate::control::values(q.active.vm.stack) == states[i].stack
            &&& q.active.vm.fuel == states[i].fuel
        }
    }),
{
    let files = render::Output { rust: rust.skip(split as int), nodes };
    assert(root.initial(fs, bytes, 500_000_000) && root.id == end.id);
    let (names, render) = choose |names: usize, render: usize|
        #[trigger] crate::front_guard::main_render_code(fs, bytes, end.id, names, render);
    crate::front_guard::indexed_ordinary_entry_shape(fs, bytes, end.id, names, render);
    assert(binary::ordinary_guard_shape(fs, end.id));
    let (first, w, o, states) = ordinary_indexed_entry(source, table, h, fs, bytes, rust, split, nodes, check, root);
    let (v, guard) = binary::indexed_ordinary_guard(fs, bytes, files, first, states.1);
    assert(v[0] == first[0] && v[1] == first[1]);
    assert(v[0].active.vm.frame == root.frame);
    assert(v[1].active.vm.frame == (crate::control::ReplayFrame { pc: 1, ..root.frame }));
    assert(v[0].heaps.last().words() == w[0].heap.words());
    assert(v.take(2) =~= first);
    assert(w[0].vm == v[0].active.vm && w[1].vm == v[1].active.vm);
    assert(v[0].heaps.last().valid() && w[0].heap.valid() && w[0].heap.balanced());
    assert(binary::site(fs, bytes, files, v[0], 27));
    assert(render::entry_prefix(fs, bytes, files, end.id, v[0].active.vm));
    assert(binary::ordinary_guard_sites(fs, bytes, files, end.id));
    assert(v[1].active.kind(fs) == crate::procedure::Kind::Local(crate::control::Local::Push(3)));
    assert(v[2].active.vm.stack == crate::control::local_stack(
        crate::control::Local::Push(3), v[1].active.vm.stack, v[1].active.slots));
    assert(v[2].active.vm.stack =~= seq![crate::control::ReplayWord { value: 0, origin: None },
        crate::control::ReplayWord { value: 3, origin: None }]);
    assert(v[4].active.id == root.id && v[4].active.vm.fuel == guard[3].fuel);
    // Push and Eq preserve the original slots, and If only consumes the stack word.
    let push = v[1];
    let cmp = v[2];
    let branch = v[3];
    push.launch_vm_data(fs, bytes, cmp);
    cmp.launch_vm_data(fs, bytes, branch);
    assert(cmp.active.slots == push.active.slots && branch.active.slots == cmp.active.slots);
    assert(branch.vm_step(fs, bytes, v[4]));
    assert(v[4].active.slots == branch.active.slots);
    let physical = seq![states.0] + guard;
    assert(physical[0] == states.0 && physical[1] == states.1);
    assert(v[0].heaps == seq![crate::mode_transfer::rebased(&w[0].heap)]);
    assert(crate::front_guard::RowTrace::ordinary_edges(fs, bytes, v.take(2),
        seq![w[0].segment, w[0].segment]));
    assert forall |i: int| 0 <= i < v.len() implies {
        let q = #[trigger] v[i];
        &&& q.active.id == end.id && q.active.slots == v[0].active.slots
        &&& q.active.vm.frame.base == 0 && q.active.vm.frame.depth == 1
        &&& q.callers == v[0].callers && q.heaps == v[0].heaps && q.files == v[0].files
        &&& crate::control::values(q.active.vm.stack) == physical[i].stack
        &&& q.active.vm.fuel == physical[i].fuel
    } by {
        if i > 0 {
            assert(physical[i] == guard[i - 1]);
        } else {
            assert(physical[0] == states.0);
        }
    }
    assert(binary::relay::ordinary_entry_projection(h, source, table, physical[0]));
    assert(binary::first_mode_physical_result(h, (physical[0], physical[1])));
    assert(render::physical_binary(10, physical[2].stack, physical[2].fuel,
        physical[3].stack, physical[3].fuel, physical[3].fault));
    assert(render::flow::action(fs, v[3], v[4]) && render::local_effect(fs, v[1], v[2]));
    assert(v[4].active.vm.fuel == physical[4].fuel && v[4].active.kind(fs) == crate::procedure::Kind::Op(27));
    assert(w[0].id == end.id && w[0].slots == v[0].active.slots && w[0].files == v[0].files);
    assert(v[4].callers == v[1].callers && v[4].heaps == v[1].heaps && v[4].files == v[1].files);
    (v, physical, w, o)
}
}

// Only the verifier builds this adapter. It owns the audited initial
// segment, so both writes go through the real recorder on that segment.
#[cfg(verus_keep_ghost)]
verus! {
use crate::control::{ReplayProgress, ReplayWord, values};
use crate::front_guard::{ModeMachine, RowPoint, RowTrace};
use crate::procedure::{self, Kind, Operation, ReplayState};
use crate::scalar_closure::expansion;

#[verifier::spinoff_prover]
fn ordinary_indexed_guard<'a, E, C: FnOnce(&'a [u8]) -> Result<render::RuntimeRun, E>>(
    program: &[procedure::Function], root: procedure::ReplayStart, h: &mut H,
    Ghost(source): Ghost<Seq<u8>>, Ghost(table): Ghost<Seq<u8>>, Ghost(bytes): Ghost<Seq<u8>>,
    Ghost(rust): Ghost<Seq<u8>>, Ghost(split): Ghost<usize>, Ghost(nodes): Ghost<Seq<u8>>,
    Ghost(check): Ghost<C>, Ghost(end): Ghost<procedure::ReplayStart>,
    Ghost(seal): Ghost<Option<crate::scalar_closure::Seal>>,
    Ghost(witness): Ghost<crate::front_guard::DrivePath>,
) -> (out: Ghost<(Seq<crate::front_guard::RowPoint>, Seq<HStateProjection>,
    Seq<crate::front_guard::ModeMachine>, Seq<crate::front_guard::ModeAnswer>)>)
    requires old(h).ordinary_loaded(source, table),
        render::runtime_checked(rust, split, check),
        render::audited(program@, bytes, rust, split, nodes, 500_000_000, end, seal),
        crate::front_guard::drive_delivered(witness, &end, program@, bytes, seal),
        witness.budget == 500_000_000 && witness.start == root,
        render::root_outcome(program@, bytes, render::Output { rust: rust.skip(split as int), nodes },
            witness, end, Ok(seal)),
        program@.len() <= usize::MAX,
        (exists |names: usize, render: usize|
            #[trigger] crate::front_guard::main_render_code(program@, bytes, end.id, names, render)),
    ensures
      ({
        let (rows, states, turns, answers) = out@;
        &&& rows.len() == 6 && states.len() == 6
        &&& turns.len() == 6 && answers.len() == 5
        &&& crate::front_guard::ordinary_second_turn(program@, bytes, turns, answers)
        &&& states[5] == binary::relay::h_projection(final(h))
        &&& states[5] == binary::relay::read_mode_projection(states[4])
        &&& states[5] == (HStateProjection { stack: seq![0u64], fuel: 499999987, ..states[4] })
        &&& rows[5].active.vm.frame == (crate::control::ReplayFrame { pc: 9, ..rows[4].active.vm.frame })
        &&& rows[5].active.vm.stack == seq![ReplayWord { value: 0, origin: None }]
        &&& rows[5].active.vm.fuel == 499999987
        &&& turns[5] == (ModeMachine { vm: rows[5].active.vm, ..turns[4] })
        &&& rows[4].vm_step(program@, bytes, rows[5])
        &&& RowTrace::ordinary_operation(program@, bytes, rows[4], rows[5],
            turns[4].segment, turns[5].segment)
      }),
      ({
        let (rows, states, turns, answers) = out@;
        let (v, physical, w, o) = (rows.take(5), states.take(5), turns.take(5), answers.take(4));
        &&& v.len() == 5 && physical.len() == 5 && w.len() == 5 && o.len() == 4
        &&& crate::front_guard::ordinary_guard_turns(program@, bytes, w, o)
        &&& crate::front_guard::ordinary_first_turn(program@, bytes, w.take(2), o.take(1))
        &&& w[0].segment == witness.start.segment && w[1].segment == w[0].segment
        &&& w[2].segment == w[1].segment
        &&& w[3].segment.nodes().len() == 5 && w[4].segment.nodes().len() == 8
        &&& w[3].segment.number() == 0 && w[4].segment.number() == 0
        &&& w[3].vm.stack == seq![ReplayWord { value: 0, origin: Some((0, 4)) }]
        &&& w[1].vm.frame.pc == 1 && w[2].vm.frame.pc == 2 && w[3].vm.frame.pc == 3
        &&& w[4].vm.frame.pc == 8 && w[4].vm.stack.len() == 0 && w[4].vm.fuel == 499999989
        &&& w[0].heap.kind() == 0 && w[0].heap.valid() && w[0].heap.balanced()
        &&& v[0].heaps == seq![crate::mode_transfer::rebased(&w[0].heap)]
        &&& v[0].active.id == end.id && v[0].active.slots.len() == 0
        &&& v[0].active.vm.frame == (crate::control::ReplayFrame { pc: 0, base: 0, depth: 1 })
        &&& v[4].active.kind(program@) == Kind::Op(27)
        &&& binary::site(program@, bytes, render::Output { rust: rust.skip(split as int), nodes }, v[0], 27)
        &&& binary::ordinary_guard_sites(program@, bytes, render::Output { rust: rust.skip(split as int), nodes }, end.id)
        &&& render::local_effect(program@, v[1], v[2])
        &&& render::physical_binary(10, physical[2].stack, physical[2].fuel,
            physical[3].stack, physical[3].fuel, physical[3].fault)
        &&& render::flow::action(program@, v[3], v[4])
        &&& RowTrace::ordinary_edges(program@, bytes, v, Seq::new(5, |i: int| w[i].segment))
        &&& crate::front_guard::vm_prefix(program@, bytes, v)
        &&& v[2].record_answer(program@, v[3], &w[2].segment, &w[3].segment)
        &&& v[3].record_answer(program@, v[4], &w[3].segment, &w[4].segment)
        &&& forall |i: int| 0 <= i < 5 ==> {
            let q = #[trigger] v[i];
            &&& q.active.vm == w[i].vm && q.active.id == w[i].id && q.active.slots == w[i].slots
            &&& q.heaps == v[0].heaps && q.files == w[i].files && q.callers.len() == 0
            &&& w[i].heap == w[0].heap && w[i].callers.len() == 0
            &&& values(q.active.vm.stack) == physical[i].stack && q.active.vm.fuel == physical[i].fuel
        }
      }),
      ({
        let (rows, states, _, _) = out@;
        let v = rows.take(5);
        let physical = states.take(5);
        &&& binary::relay::ordinary_entry_projection(old(h), source, table, physical[0])
        &&& binary::first_mode_physical_result(old(h), (physical[0], physical[1]))
        &&& physical[1].stack == seq![0u64] && physical[1].fuel == 499999995
        &&& physical[2] == (HStateProjection { stack: seq![0u64, 3u64], fuel: 499999994, ..physical[1] })
        &&& physical[3] == (HStateProjection { stack: seq![0u64], fuel: 499999990, ..physical[1] })
        &&& physical[4] == (HStateProjection { stack: Seq::empty(), fuel: 499999989, ..physical[1] })
    }),
{
    let ghost fs = program@;
    let ghost prefix = {
        assert(root.initial(fs, bytes, 500_000_000));
        ordinary_indexed_guard_prefix(source, table, h, fs, bytes, rust, split, nodes, check, end, seal, root)
    };
    proof! {
        crate::audit_rules::k5_row_limit();
        crate::audit_rules::mode_row();
        crate::audit_rules::numeric_row(10);
        let id = root.id as int;
        assert(procedure::valid_function(fs, procedure::PRIMITIVES@, id));
        assert(binary::ordinary_guard_shape(fs, id as usize));
        procedure::next_depth(fs, procedure::PRIMITIVES@, id, 0, false, 0, 1);
        procedure::next_depth(fs, procedure::PRIMITIVES@, id, 1, false, 0, 1);
        procedure::next_depth(fs, procedure::PRIMITIVES@, id, 2, false, 2, 1);
        assert(fs[id].code@[1].depth == 1 && fs[id].code@[2].depth == 2 && fs[id].code@[3].depth == 1);
    }
    let ghost points = prefix.0;
    let ghost physical = prefix.1;
    let ghost first = prefix.2;
    let ghost answers = prefix.3;
    let code = &program[root.id].code;
    let mut frame = crate::control::ReplayFrame { pc: 3, ..root.frame };
    let mut stack = root.stack;
    let mut segment = root.segment;
    let mut fuel = root.fuel - 2;
    stack.push(ReplayWord { value: h.mode, origin: None });
    proof! {
        assert(stack@ =~= points[1].active.vm.stack && fuel == points[1].active.vm.fuel);
        assert(segment == first[1].segment);
    }
    let mut slots = Vec::<ReplayWord>::new();
    let push = procedure::intrinsic_step(code[1].kind, h.mode, &mut stack, slots.as_mut_slice(), 0, &mut fuel);
    proof! {
        assert(push.is_ok());
        assert(stack@ == points[2].active.vm.stack && fuel == points[2].active.vm.fuel);
    }
    let eq = procedure::numeric_step(code[2].kind, &mut segment, &mut stack, 0, &mut fuel);
    let ghost compared = segment;
    proof! {
        let a = points[2].active.vm;
        let s = first[1].segment;
        let e = procedure::operands(10, a.stack);
        assert(eq.is_some());
        assert(procedure::can_invoke(Kind::Op(10), procedure::PRIMITIVES@, 0, 0, a.stack, a.fuel));
        let r = choose |r: expansion::Receipt| #[trigger] procedure::numeric_completion(
            10, &s, &compared, a.stack, stack@, a.fuel, fuel, r, eq.unwrap());
        assert(expansion::cost(e) == 5 && s.nodes().len() == 0);
        assert(r.is_ok() && r.unwrap().1.is_some()) by {
            if r.is_err() || r.unwrap().1.is_none() {
                assert(expansion::ready(&s, &compared, expansion::cost(e),
                    if r.is_err() { Err(r.unwrap_err()) } else { Ok(r.unwrap().0) }));
                assert(expansion::defined(e));
            }
        }
        let (seal, written) = r.unwrap();
        let (word, edges) = written.unwrap();
        let base = choose |base: crate::scalar_closure::ReplaySegment|
            #[trigger] expansion::ready(&s, &base, expansion::cost(e), Ok(seal))
            && base.shaped() && expansion::emitted(&base, &compared, e, (word, edges));
        assert(base == s && seal.is_none());
        assert(compared.nodes().len() == 5 && compared.number() == 0);
        assert(expansion::answer(e, word.value));
        assert(edges == 5);
        assert(eq.unwrap().0.is_ok() && fuel == points[3].active.vm.fuel);
        assert(word == expansion::tagged(0, 4, 0));
        assert(stack@ =~= seq![word]);
    }
    let ghost test = ReplayState { frame, stack: stack@, fuel };
    let branch = procedure::dispatch(&mut stack, &mut frame, code.len(), &mut fuel,
        code[3].kind, &mut segment);
    let ghost last = segment;
    let ghost q = points[3];
    let ghost tagged = RowPoint { active: crate::front_guard::RowFrame { vm: test, ..q.active }, ..q };
    let ghost logical = points.update(3, tagged);
    let ghost a = first[1];
    let ghost b = ModeMachine { vm: logical[2].active.vm, ..a };
    let ghost c = ModeMachine { vm: test, segment: compared, ..a };
    let ghost d = ModeMachine { vm: logical[4].active.vm, segment: last, ..a };
    let ghost turns = first.push(b).push(c).push(d);
    let ghost results = answers.push(answers[0]).push(answers[0]).push(answers[0]);
    proof! {
        assert(test.frame == points[3].active.vm.frame);
        assert(test.stack.last().value == 0 && test.fuel == points[3].active.vm.fuel);
        assert(procedure::dispatched(test.stack, test.frame, code@.len() as usize, test.fuel,
            code@[3].kind, stack@, frame, fuel, branch.0));
        assert(branch.0 == Ok(ReplayProgress::Moved) && branch.1.is_some());
        let receipt = branch.1.unwrap();
        let e = expansion::Expansion::Condition(test.stack.last());
        assert(expansion::transition(&compared, &last, e, Ok((receipt.0, Some(receipt.1)))));
        let base = choose |base: crate::scalar_closure::ReplaySegment|
            #[trigger] expansion::ready(&compared, &base, expansion::cost(e), Ok(receipt.0))
            && base.shaped() && expansion::emitted(&base, &last, e, receipt.1);
        assert(base == compared && last.nodes().len() == 8);
        assert(last.number() == 0 && receipt.1.1 == 4);
        assert(expansion::answer(e, receipt.1.0.value) && last.goals().last().out == 0);
        assert(code@[3].kind == Kind::If(8));
        assert(frame == (crate::control::ReplayFrame { pc: 8, ..test.frame }));
        assert(stack@ =~= test.stack.drop_last());
        assert(stack@ =~= points[4].active.vm.stack);
        assert(fuel + 1 == test.fuel && fuel == points[4].active.vm.fuel);
        assert(ReplayState { frame, stack: stack@, fuel } == points[4].active.vm);

        let m = points[0].heaps.last();
        let p = Operation::Intrinsic(push);
        let n = Operation::Numeric(eq.unwrap());
        let done: Option<procedure::DispatchStatus> = Some((Ok(ReplayProgress::Moved), None));
        assert(a.vm.frame.pc == 1 && b.vm.frame.pc == 2 && c.vm.frame.pc == 3);
        assert(a.vm.frame.base == b.vm.frame.base && a.vm.frame.depth == b.vm.frame.depth);
        assert(b.vm.frame.base == c.vm.frame.base && b.vm.frame.depth == c.vm.frame.depth);
        assert(code@[1].kind == Kind::Local(crate::control::Local::Push(3)) && code@[2].kind == Kind::Op(10));
        assert(procedure::recorded_dispatch(b.vm.stack, a.vm.frame, code@.len() as usize,
            b.vm.fuel, code@[1].kind, b.vm.stack, b.vm.frame, b.vm.fuel, &b.segment, &b.segment,
            done.unwrap()));
        assert(a.on(m).b.applied(code@[1].kind, procedure::REPLAY_MODE, bytes, b.on(m).b, p));
        assert(a.on(m).b.control(code@[1].kind, code@.len() as usize, b.on(m).b, p, done));
        assert(b.on(m).b.applied(code@[2].kind, procedure::REPLAY_MODE, bytes, c.on(m).b, n));
        assert(b.on(m).b.control(code@[2].kind, code@.len() as usize, c.on(m).b, n, done));
        assert forall |i: int| 1 <= i <= 4 implies {
            let q = #[trigger] turns[i];
            &&& q.id == turns[0].id && q.callers == turns[0].callers && q.heap == turns[0].heap
            &&& q.vm.frame.base == 0 && q.vm.stack.len() <= 2
        } by {
            if i == 3 { assert(turns[i] == c); }
        }
        assert(turns.take(2) =~= first && results.take(1) =~= answers);
        crate::front_guard::ordinary_guard_rounds(fs, bytes, turns, results, m, p, n, branch);
        assert(logical[2] == points[2] && logical[3] == tagged);
        assert(logical[2].active.id == root.id && logical[2].active.kind(fs) == Kind::Op(10));
        assert(logical[2].dispatch_input(fs, logical[3]) == (ReplayState {
            frame: logical[2].active.vm.frame, ..test
        }));
        let pre = logical[2].active.vm;
        let ready = logical[2].dispatch_input(fs, logical[3]);
        assert(pre == b.vm && ready.stack == c.vm.stack && ready.fuel == c.vm.fuel);
        assert(crate::front_guard::record_result(Kind::Op(10), pre, ready, &b.segment, &c.segment)) by {
            let status = eq.unwrap();
            assert(procedure::numeric_instruction(10, &b.segment, &c.segment, pre.frame.base,
                pre.stack, ready.stack, pre.fuel, ready.fuel, status) && status.0.is_ok());
        }
        assert(logical[3].active.recorded_control(fs, logical[4].active.vm, &c.segment, &d.segment, branch));
        assert(logical[2].record_step(fs, bytes, logical[3], &b.segment, &c.segment));
        assert(logical[3].record_step(fs, bytes, logical[4], &c.segment, &d.segment));
        assert(logical[2].record_answer(fs, logical[3], &b.segment, &c.segment));
        assert(logical[3].record_answer(fs, logical[4], &c.segment, &d.segment));
        let seg = Seq::new(5, |i: int| turns[i].segment);
        assert(seg[0] == first[0].segment && seg[1] == first[1].segment);
        assert(seg[1] == seg[0] && seg[2] == seg[1] && seg[3] == c.segment && seg[4] == d.segment);
        assert(seg[0].shaped() && seg[3].shaped() && seg[4].shaped());
        assert(points.take(2)[0] == points[0] && points.take(2)[1] == points[1]);
        assert(RowTrace::ordinary_operation(fs, bytes, points[0], points[1], seg[0], seg[1]));
        assert(logical[1].active.kind(fs) == code@[1].kind);
        assert(RowTrace::ordinary_operation(fs, bytes, logical[1], logical[2], seg[1], seg[2]));
        assert(b.on(m).b.matches_point(logical[2], seg[2]));
        assert(c.on(m).b.matches_point(logical[3], seg[3]));
        assert(b.on(m).b.applied(code@[2].kind, 0, bytes, c.on(m).b, n));
        assert(RowTrace::ordinary_operation(fs, bytes, logical[2], logical[3], seg[2], seg[3]));
        assert(logical[3].active.kind(fs) == code@[3].kind);
        assert(logical[3].record_step(fs, bytes, logical[4], &seg[3], &seg[4]));
        assert(RowTrace::ordinary_operation(fs, bytes, logical[3], logical[4], seg[3], seg[4]));
        assert forall |i: int| 0 <= i < 4 implies #[trigger]
            RowTrace::ordinary_operation(fs, bytes, logical[i], logical[i+1], seg[i], seg[i+1]) by {
            if i == 0 {
                assert(logical[0] == points[0] && logical[1] == points[1]);
            } else if i == 1 {
                assert(seg[1] == seg[2]);
            } else if i == 2 {
                assert(b.on(m).b.matches_point(logical[2], seg[2]));
                assert(c.on(m).b.matches_point(logical[3], seg[3]));
            }
        }
        let recorded = logical[2].operation_edge(fs, bytes, m, c.files, c.slots, test.stack,
            test.fuel, &b.segment, &c.segment, &c.segment, n, test, done.unwrap());
        assert(recorded == logical[3]);
        assert(logical[2].vm_step(fs, bytes, logical[3]));
        assert(logical[3].vm_step(fs, bytes, logical[4]));
        render::flow::prove_action(fs, bytes, logical[3], logical[4]);
        assert(crate::front_guard::vm_entry(fs, logical));
        assert forall |i: int| 0 <= i < 4 implies #[trigger] logical[i].vm_step(fs, bytes, logical[i+1]) by {
            if i < 2 { assert(points[i].vm_step(fs, bytes, points[i+1])); }
        }
        assert forall |i: int| 0 <= i < 5 implies {
            let q = #[trigger] logical[i];
            &&& q.active.vm == turns[i].vm && q.active.id == turns[i].id && q.active.slots == turns[i].slots
            &&& q.heaps == logical[0].heaps && q.files == turns[i].files && q.callers.len() == 0
            &&& turns[i].heap == turns[0].heap && turns[i].callers.len() == 0
            &&& values(q.active.vm.stack) == physical[i].stack && q.active.vm.fuel == physical[i].fuel
        } by {
            if i == 3 {
                assert(values(test.stack) =~= physical[3].stack);
            } else {
                assert(logical[i] == points[i]);
            }
        }
        let w = turns;
        let o = results;
        let v = logical;
        // The first false test records Eq and its condition on the same prefix.
        assert(w.len() == 5 && o.len() == 4);
        assert(w[2].vm.stack == v[2].active.vm.stack);
        assert(w[3].vm.stack == seq![crate::control::ReplayWord { value: 0, origin: Some((0, 4)) }]);
        assert(w[3].segment.nodes().len() == 5 && w[4].segment.nodes().len() == 8);
        assert(w[4].vm == v[4].active.vm && w[4].vm.frame.pc == 8);
        assert(crate::front_guard::vm_prefix(fs, bytes, v));
        assert(RowTrace::ordinary_edges(fs, bytes, v, seg));
        assert(crate::front_guard::ordinary_first_turn(fs, bytes, w.take(2), o.take(1)));
        assert(v[4].active.kind(fs) == Kind::Op(27));
    }
    let Ghost(after) = binary::ordinary_guard_read(h, Ghost(physical));
    let ghost extended = {
        let p = logical[4];
        let m = turns[4];
        assert(p.heaps == logical[0].heaps && p.heaps.len() == 1);
        assert(p.heaps.last().valid() && p.heaps.last().words() == m.heap.words());
        assert(p.active == (crate::front_guard::RowFrame { id: m.id, vm: m.vm, slots: m.slots }));
        assert(p.files == m.files && p.callers.len() == 0 && m.callers.len() == 0);
        assert(procedure::valid_function(fs, procedure::PRIMITIVES@, root.id as int));
        assert(code@[3].kind == Kind::If(8) && code@[3].depth == 1);
        procedure::next_depth(fs, procedure::PRIMITIVES@, root.id as int, 3, false, 1, 0);
        assert(code@[8].kind == Kind::Op(27));
        procedure::next_depth(fs, procedure::PRIMITIVES@, root.id as int, 8, false, 0, 1);
        assert(9 < code@.len());
        assert(code@[8].depth == 0);
        crate::front_guard::ordinary_second_mode_round(fs, bytes, turns, results, p,
            after.stack.last(), after.fuel as usize)
    };
    let ghost rows = logical.push(extended.0);
    let ghost states = physical.push(after);
    let ghost w = extended.1;
    let ghost o = extended.2;
    proof {
        assert(rows.take(5) =~= logical && states.take(5) =~= physical);
        assert(w.take(5) =~= turns && o.take(4) =~= results);
        assert(rows[4] == logical[4] && rows[5] == extended.0);
        assert(states[4] == physical[4] && states[5] == after);
        assert(w[4] == turns[4] && w[5].segment == w[4].segment);
        assert(states[5] == binary::relay::h_projection(h));
        assert(binary::relay::ordinary_entry_projection(old(h), source, table, physical[0]));
        assert(binary::first_mode_physical_result(old(h), (physical[0], physical[1])));
    }
    Ghost((rows, states, w, o))
}
}

impl H {
verus! {
    spec fn returned(&self, h: &H, count: u64, publish: bool) -> bool {
        let pop = self.stack@.len() == 1 && count != 0;
        &&& self.env(h) && self.heap == h.heap && self.fuel == h.fuel
        &&& h.stack@ == if pop { self.stack@.drop_last() } else { self.stack@ }
        &&& publish == (pop && self.stack@[0] == 0)
        &&& h.fault == if publish { 0u8 } else { 25u8 }
    }
}
// Begin launch methods
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).launch_initial(),args.bounded(), ensures out==0,args.started(final(self)),final(self).mode==0 && final(self).fault==0 ==> final(self).ordinary_loaded(args.source@,args.extra@),))]
fn launch_before(&mut self,args:&Arguments,)->u64{
let mut r0=0u64;
let mut r1=0u64;
let s0=500000000u64;
let s1=3u64;
let a=s0;let b=s1;let s0=a.wrapping_sub(b);
let a=s0;self.fuel=a;
let s0=256000000u64;
let a=s0;self.memory=a;
let s0=50331648u64;
let a=s0;self.budget=a;
let mut cleanup=false;
let s0=args.count as u64;
let s1=4u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=if args.tag==3 {1u64}else{0u64};
if s0!=0{
let s0=3u64;
let a=s0;self.mode=a;
let s0=2u64;
r0=s0;
}else{
let s0=1u64;
r0=s0;
let s0=2u64;
r1=s0;
}
}
let s0=args.count;
let s1=5u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=if args.tag==1 {1u64}else{0u64};
if s0!=0{
let s0=1u64;
let a=s0;self.mode=a;
let s0=2u64;
r0=s0;
let s0=3u64;
let a=s0;self.table=a;
}
let s0=if args.tag==2 {1u64}else{0u64};
if s0!=0{
let s0=2u64;
let a=s0;self.mode=a;
let s0=2u64;
r0=s0;
let s0=3u64;
r1=s0;
}
}
let s0=r0;
let s1=0u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
{self.fault=24;return 0;}
}
let s0=r0;
let s1=self.fresh();
proof! { assert(s0==(if args.mode()==0 {1u64}else{2u64}) && s0<args.count && s1==1); }
let s0=self.read_into(s0,s1,args.src_error,&args.source,&mut cleanup,);
if self.fault!=0 {return 0;}
proof! { assert(ext_equal(self.heap@[1]@,Seq::new(args.source@.len(),|i:int|args.source@[i] as u64))); }
let a=s0;let _=a;
let s0=self.fresh();
let a=s0;let _=a;
let s0=r1;
if s0!=0{
let s0=r1;
let s1=2u64;
proof! { assert(s0==(if args.mode()==0 {2u64}else{3u64}) && s0<args.count && s1==2); }
let s0=self.read_into(s0,s1,args.aux_error,&args.extra,&mut cleanup,);
if self.fault!=0 {return 0;}
proof! { assert(ext_equal(self.heap@[2]@,Seq::new(args.extra@.len(),|i:int|args.extra@[i] as u64))); }
let a=s0;let _=a;
}
let s0=self.fresh();
let a=s0;let _=a;
let s0=self.mode;
let s1=3u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
let s1=0u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=self.fresh();
let a=s0;let _=a;
let s0=self.fresh();
let a=s0;let _=a;
}
return 0u64;}
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).fault==0,!*old(publish), ensures out==0,old(self).returned(final(self),count,*final(publish)),))]
fn launch_after(&mut self,count:u64,publish:&mut bool,)->u64{
let s0=self.stack.len() as u64;
let s1=1u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
let s1=0u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
let s1=count;
let s2=0u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
proof! { neither(s0,s1); }
let a=s0;let b=s1;let s0=a|b;
if s0!=0{
{self.fault=25;return 0;}
}
let s0=self.stack.pop().unwrap();
if s0!=0{
{self.fault=25;return 0;}
}
let s0={*publish=true;0u64};
s0}
// End launch methods
}

// The host supplies the decoded second argument after a successful read.
// No state is supplied by the caller for the two unused input slots.
verus! {
impl H {
    pub(in super::super) fn launch_self(&mut self, source: &[u8])
        requires old(self).launch_initial(), source@.len() <= 524288,
        ensures final(self).boot_loaded(source@),
    {
        let args = Arguments {
            count: 4, tag: 3, src_error: false, source, aux_error: false, extra: &[],
        };
        self.launch_before(&args);
    }

    // The bootstrap's map can only hold the two modeled output keys.
    // True here means the publish call is reached, not that any I/O succeeded.
    pub(in super::super) fn launch_self_return(&mut self) -> (publish: bool)
        requires old(self).fault == 0, old(self).mode == 3,
        ensures
            publish == (old(self).stack@.len() == 1 && old(self).stack@[0] == 0 &&
                        (old(self).files.rust.is_some() || old(self).files.nodes.is_some())),
            final(self).fault == if publish { 0u8 } else { 25u8 },
            final(self).stack@ == if old(self).stack@.len() == 1 &&
                    (old(self).files.rust.is_some() || old(self).files.nodes.is_some()) {
                old(self).stack@.drop_last()
            } else {
                old(self).stack@
            },
            old(self).env(final(self)), final(self).heap == old(self).heap,
            final(self).fuel == old(self).fuel,
    {
        let r = if self.files.rust.is_some() { 1u64 } else { 0u64 };
        let n = if self.files.nodes.is_some() { 1u64 } else { 0u64 };
        let mut requested = false;
        self.launch_after(r + n, &mut requested);
        requested
    }
}
}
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
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).fault==0,old(self).valid(r0),r1<old(self).view_cells(r0).len(), ensures out==0,old(self).same_aux(final(self)),final(self).memory==old(self).memory,final(self).mode==old(self).mode,final(self).fault==(if is_stream_spec(old(self).mode,r0) && r2>255 {5u8}else{0u8}),final(self).fault!=0 ==> *final(self)==(H{name:old(self).name,files:old(self).files,table:old(self).table,pending:old(self).pending,fuel:old(self).fuel,budget:old(self).budget,stack:old(self).stack,memory:old(self).memory,mode:old(self).mode,heap:old(self).heap,bytes:old(self).bytes,fault:5}),final(self).fault==0 ==> if is_stream_spec(old(self).mode,r0) {final(self).heap==old(self).heap && final(self).bytes@[r0-4]@==old(self).bytes@[r0-4]@.update(r1 as int,r2 as u8) && final(self).bytes@[9-r0-4]==old(self).bytes@[9-r0-4]}else{final(self).bytes==old(self).bytes && final(self).heap@.len()==old(self).heap@.len() && final(self).heap@[r0 as int]@==old(self).heap@[r0 as int]@.update(r1 as int,r2) && forall|j:int| 0<=j<old(self).heap@.len() && j!=r0 ==> final(self).heap@[j]==old(self).heap@[j]},))]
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
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).fault==0, ensures out==0, old(self).same_aux(final(self)),final(self).mode==old(self).mode,final(self).heap==old(self).heap,final(self).bytes==old(self).bytes, if old(self).memory<r0 {final(self).fault==6 && final(self).memory==old(self).memory} else {final(self).fault==0 && final(self).memory as int+r0==old(self).memory}, ))]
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
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).fault==0,old(self).valid(r0), ensures old(self).cut_result(final(self),r0,r1),out==0,final(self).memory==old(self).memory, ))]
fn cut_data(&mut self,mut r0:u64,mut r1:u64,)->u64{
let s0=r0;
let s0=self.size(s0,);
let s1=r1;
let a=s0;let b=s1;let s0=if a<b {1u64}else{0u64};
if s0!=0{
{self.fault=10;return 0;}
}
let s0=r0;
let s0=self.stream(s0,);
if s0!=0{
let s0=r0;
let s1=4u64;
let a=s0;let b=s1;let s0=a.wrapping_sub(b);
let s1=r1;
let a=s0;let b=s1;self.bytes[a as usize].truncate(b as usize);
}else{
let s0=r0;
let s1=r1;
let a=s0;let b=s1;self.heap[a as usize].truncate(b as usize);
}
proof! { assert(old(self).frame(self,r0)); assert(ext_equal(self.view_cells(r0),old(self).view_cells(r0).take(r1 as int))); assert(self.valid(r0)); }
let s0=0u64;
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires price(r0,r1,r2 as int)<=u64::MAX, ensures *final(self)==*old(self),out as int==price(r0,r1,r2 as int), ))]
fn refund_cut(&mut self,mut r0:u64,mut r1:u64,mut r2:u64,)->u64{
let s0=r0;
let s1=3u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=0u64;
return s0;
}
let s0=r0;
let s1=r1;
let s0=self.stream_slot(s0,s1,);
if s0!=0{
let s0=r2;
return s0;
}
let s0=r2;
let s1=8u64;
let a=s0;let b=s1;let s0=a.wrapping_mul(b);
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).fault==0,old(self).valid(r0), r1<=old(self).view_cells(r0).len() ==> old(self).memory as int+price(old(self).mode,r0,old(self).view_cells(r0).len()-r1)<=u64::MAX, ensures old(self).cut_paid(final(self),r0,r1),out==0, ))]
fn shorten(&mut self,mut r0:u64,mut r1:u64,)->u64{
let mut r2=0u64;
let s0=r0;
let s0=self.size(s0,);
let s1=r1;
let a=s0;let b=s1;let s0=a.wrapping_sub(b);
r2=s0;
let s0=r0;
let s1=r1;
let s0=self.cut_data(s0,s1,);
if self.fault!=0 {return 0;}
let a=s0;let _=a;
let s0=r0;
let s0=self.stream(s0,);
if s0!=0{
let s0=r0;
let s1=4u64;
let a=s0;let b=s1;let s0=a.wrapping_sub(b);
let a=s0;#[cfg(verus_keep_ghost)] {let _b=&self.bytes[a as usize];} #[cfg(not(verus_keep_ghost))] self.bytes[a as usize].shrink_to_fit();
}else{
let s0=self.mode;
let s1=3u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
let s1=0u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
let s1=r2;
let s2=0u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let s2=0u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a&b;
if s0!=0{
let s0=r0;
let a=s0;#[cfg(verus_keep_ghost)] {let _b=&self.heap[a as usize];} #[cfg(not(verus_keep_ghost))] self.heap[a as usize].shrink_to_fit();
}
}
let s0=self.memory;
let s1=self.mode;
let s2=r0;
let s3=r2;
let s1=self.refund_cut(s1,s2,s3,);
let a=s0;let b=s1;let s0=a.wrapping_add(b);
let a=s0;self.memory=a;
let s0=0u64;
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures *final(self)==*old(self),out>0,scaled(r0,out),power10(out),r0<10*out,(r0==0 ==> out==1),(r0>0 ==> out<=r0),decimal(r0)==tail(r0,out),))]
fn decimal_scale(&mut self,mut r0:u64,)->u64{
let mut r1=0u64;
let s0=1u64;
r1=s0;
proof! {base_scale(r0);}
#[cfg_attr(verus_keep_ghost, verus_spec(invariant *self==*old(self),scaled(r0,r1),power10(r1),r1==1 || r1<=r0,ensures r0<10*r1, decimal(r0)==tail(r0,r1),decreases u64::MAX-r1,))]
loop{
let s0=r0;
let s1=r1;
let a=s0;let b=s1;let s0=a/b;
let s1=10u64;
let a=s0;let b=s1;let s0=if a<b {1u64}else{0u64};
if s0!=0{
proof! {stop_scale(r0,r1); bound(r0,r1);}
break;
}
let s0=r1;
let s1=10u64;
proof! {next_scale(r0,r1); assert(power10((10*r1) as u64));}
let a=s0;let b=s1;let s0=a.wrapping_mul(b);
r1=s0;
}
let s0=r1;
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).valid(r0),old(self).fault==0, old(self).view_cells(r0).len()+20<=usize::MAX, decimal(r1)==tail(r1,r2), ensures out==0, old(self).output(final(self),r0,r1), ))]
fn decimal_digits(&mut self,mut r0:u64,mut r1:u64,mut r2:u64,)->u64{
proof! { decimal_word(r1); assert(ext_equal(self.view_cells(r0),self.view_cells(r0)+ascii(r1,0))); }
#[cfg_attr(verus_keep_ghost, verus_spec( invariant_except_break old(self).valid(r0),self.fault==0, old(self).view_cells(r0).len()+20<=usize::MAX, decimal(r1).len()<=20, old(self).written(self,r0,r1,decimal(r1).len()-tail(r1,r2).len()), decimal(r1)==decimal(r1).take(decimal(r1).len()-tail(r1,r2).len())+tail(r1,r2), ensures old(self).output(self,r0,r1), decreases r2, ))]
loop{
let s0=r2;
let s1=0u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
break;
}
let s0=r0;
let s1=r1;
let s2=r2;
let a=s1;let b=s2;let s1=a/b;
let s2=10u64;
let a=s1;let b=s2;let s1=a%b;
let s2=48u64;
let a=s1;let b=s2;let s1=a.wrapping_add(b);
proof! { let a=old(self); let t=tail(r1,r2); let suffix=tail(r1,lower_place(r2)); let k=decimal(r1).len()-t.len(); assert(t==seq![s1 as u8]+suffix); assert(k<decimal(r1).len()); assert(t[0]==s1); assert(decimal(r1)[k]==s1); assert(ext_equal(decimal(r1).take(k+1)+suffix,decimal(r1))); assert(ext_equal((a.view_cells(r0)+ascii(r1,k)).push(s1), a.view_cells(r0)+ascii(r1,k+1))); }
let s0=self.append(s0,s1,);
proof! { let a=old(self); let k=decimal(r1).len()-tail(r1,r2).len(); assert(a.frame(self,r0)); if self.fault==0 { assert(a.written(self,r0,r1,k+1)); } else { assert(a.output(self,r0,r1)); } }
if self.fault!=0 {break;}
let a=s0;let _=a;
let s0=r2;
let s1=10u64;
let a=s0;let b=s1;let s0=a/b;
r2=s0;
}
let s0=0u64;
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).valid(r0),old(self).fault==0,old(self).view_cells(r0).len()+20<=usize::MAX, ensures out==0, old(self).output(final(self),r0,r1), ))]
fn decimal(&mut self,mut r0:u64,mut r1:u64,)->u64{
let s0=r0;
let s1=r1;
let s2=r1;
let s2=self.decimal_scale(s2,);
let s0=self.decimal_digits(s0,s1,s2,);
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).valid(r0), old(self).fault==0, ensures out==0, final(self).stable(old(self)), packed(old(self).view_cells(r0),final(self).pending@,final(self).fault), ))]
fn pack(&mut self,mut r0:u64,)->u64{
let mut r1=0u64;
let mut r2=0u64;
self.pending.clear();
#[cfg_attr(verus_keep_ghost, verus_spec( invariant self.stable(old(self)),self.fault==0,self.valid(r0), self.view_cells(r0)==old(self).view_cells(r0), self.pending@.len()==r1<=self.view_cells(r0).len(), byte_prefix(self.view_cells(r0),self.pending@), ensures r1 == self.view_cells(r0).len(), decreases self.view_cells(r0).len()-r1, ))]
loop{
let s0=r1;
let s1=r0;
let s1=self.size(s1,);
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
break;
}
let s0=r0;
let s1=r1;
let s0=self.raw(s0,s1,);
r2=s0;
let s0=255u64;
let s1=r2;
let a=s0;let b=s1;let s0=if a<b {1u64}else{0u64};
if s0!=0{
{self.fault=5;return 0;}
}
let s0=r2;
let a=s0;self.pending.push(a as u8);
let s0=r1;
let s1=1u64;
let a=s0;let b=s1;let s0=a.wrapping_add(b);
r1=s0;
proof! { assert forall|j:int| 0<=j<self.pending@.len() implies self.pending@[j] as u64==self.view_cells(r0)[j] by { if j==r1-1 { assert(self.pending@[j] as u64==r2); } } }
}
let s0=0u64;
s0}
}
