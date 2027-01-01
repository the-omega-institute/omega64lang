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
proof fn ordinary_indexed_entry(
    source: Seq<u8>, table: Seq<u8>, h: &H, fs: Seq<crate::procedure::Function>, bytes: Seq<u8>,
    rust: Seq<u8>, split: usize, nodes: Seq<u8>,
    root: crate::procedure::ReplayStart,
) -> (out: (Seq<crate::front_guard::RowPoint>, Seq<crate::front_guard::ModeMachine>,
    Seq<crate::front_guard::ModeAnswer>, (HStateProjection, HStateProjection)))
    requires h.ordinary_loaded(source, table), split <= rust.len(),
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
        &&& heap.words() == r.words() && heap.words() == h.heap@ && heap.free() == h.memory
        &&& heap.active() == source.len() + table.len()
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
proof fn ordinary_indexed_guard_prefix(
    source: Seq<u8>, table: Seq<u8>, h: &H, fs: Seq<crate::procedure::Function>, bytes: Seq<u8>,
    rust: Seq<u8>, split: usize, nodes: Seq<u8>,
    end: crate::procedure::ReplayStart, seal: Option<crate::scalar_closure::Seal>,
    root: crate::procedure::ReplayStart,
) -> (out: (Seq<crate::front_guard::RowPoint>, Seq<HStateProjection>,
    Seq<crate::front_guard::ModeMachine>, Seq<crate::front_guard::ModeAnswer>))
    requires h.ordinary_loaded(source, table), root.initial(fs, bytes, 500_000_000),
        split <= rust.len(),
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
        &&& w[0].heap.words() == h.heap@ && w[0].heap.free() == h.memory
        &&& w[0].heap.active() == source.len() + table.len()
        &&& fs[id as int].args == 0
        &&& v[0] == (crate::front_guard::RowPoint {
            heaps: seq![crate::mode_transfer::rebased(&w[0].heap)], ..root.first_point(fs)
        })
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
    let (first, w, o, states) = ordinary_indexed_entry(source, table, h, fs, bytes, rust, split, nodes, root);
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
use alloc::string::String;
use crate::control::{ReplayProgress, ReplayWord, values};
use crate::front_guard::{ModeMachine, RowPoint, RowTrace};
use crate::procedure::{self, Kind, Operation, ReplayState};
use crate::scalar_closure::expansion;

proof fn ordinary_guard_unsealed_rows(
    before: &crate::scalar_closure::ReplaySegment, after: &crate::scalar_closure::ReplaySegment,
    step: expansion::Expansion, receipt: expansion::Receipt,
)
    requires before.shaped(), expansion::defined(step),
        before.nodes().len() + expansion::cost(step) <= crate::audit_rules::K5_ROWS,
        expansion::transition(before, after, step, receipt),
    ensures receipt.is_ok(), receipt.unwrap().0.is_none(), receipt.unwrap().1.is_some(),
        expansion::emitted(before, after, step, receipt.unwrap().1.unwrap()),
{
    assert(receipt.is_ok());
    let (seal, written) = receipt.unwrap();
    assert(written.is_some());
    let start = choose |start: crate::scalar_closure::ReplaySegment|
        #[trigger] expansion::ready(before, &start, expansion::cost(step), Ok(seal))
        && start.shaped() && expansion::emitted(&start, after, step, written.unwrap());
    assert(start == *before && seal.is_none());
}

// The recorder supplies only the row receipts. The H boundaries determine
// the arithmetic result, fuel and false successor used by the two rules.
#[verifier::spinoff_prover]
proof fn ordinary_guard_recorded_edges(
    states: Seq<HStateProjection>, condition: u64, input: ReplayState, test: ReplayState,
    next: ReplayState, len: usize, start: &crate::scalar_closure::ReplaySegment,
    compared: &crate::scalar_closure::ReplaySegment, last: &crate::scalar_closure::ReplaySegment,
    eq: expansion::Written, branch: expansion::Written,
)
    requires states.len() == 5,
        binary::ordinary_guard_eq_take(states[2], states[3], states[4], condition),
        condition == 0, input.frame.base == 0, input.stack.len() == 2,
        values(input.stack) == states[2].stack && input.fuel == states[2].fuel && input.fuel > 3,
        test.stack == seq![eq.0] && test.fuel == states[3].fuel,
        test.frame.pc == 3 && test.frame.base == 0 && 8 < len,
        next.frame == (crate::control::ReplayFrame { pc: 8, ..test.frame }),
        next.stack.len() == 0 && next.fuel == states[4].fuel,
        start.shaped(), compared.shaped(),
        start.nodes().len() + 5 <= crate::audit_rules::K5_ROWS,
        compared.nodes().len() + 3 <= crate::audit_rules::K5_ROWS,
        expansion::emitted(start, compared, procedure::operands(10, input.stack), eq),
        expansion::emitted(compared, last, expansion::Expansion::Condition(eq.0), branch),
    ensures eq.0.value == condition,
        procedure::numeric_instruction(10, start, compared, input.frame.base,
            input.stack, test.stack, input.fuel, test.fuel, (Ok(()), Some((None, eq.1)))),
        procedure::recorded_dispatch(test.stack, test.frame, len, test.fuel, Kind::If(8),
            next.stack, next.frame, next.fuel, compared, last, (Ok(ReplayProgress::Moved), Some((None, branch)))),
{
    crate::audit_rules::numeric_row(10);
    let e = procedure::operands(10, input.stack);
    let condition_expansion = expansion::Expansion::Condition(eq.0);
    assert(expansion::answer(e, eq.0.value));
    assert(input.stack[0].value == states[2].stack[0] && input.stack[1].value == states[2].stack[1]);
    assert(crate::audit_rules::word_result(10, input.stack[0].value, input.stack[1].value, condition));
    assert(eq.0.value == condition);
    assert(expansion::ready(start, start, 5, Ok(None)));
    assert(expansion::transition(start, compared, e, Ok((None, Some(eq)))));
    assert(expansion::sourced(compared, eq.0));
    assert(procedure::can_invoke(Kind::Op(10), procedure::PRIMITIVES@, 0,
        input.frame.base, input.stack, input.fuel));
    let prefix = input.stack.take(input.stack.len() - 2);
    assert(prefix =~= Seq::<ReplayWord>::empty());
    assert(test.stack =~= prefix.push(eq.0));
    assert(test.fuel + 4 == input.fuel);
    assert(eq.0 == expansion::tagged(compared.number(), compared.nodes().len()-1, eq.0.value));
    assert(eq.1 == expansion::edge_count(compared.number(), e));
    assert(compared.nodes().len() - expansion::cost(e) == start.nodes().len());
    assert(expansion::wiring(compared, compared.nodes().len() - expansion::cost(e), e, eq.0.value));
    assert(procedure::numeric_completion(10, start, compared, input.stack, test.stack,
        input.fuel, test.fuel, Ok((None, Some(eq))), (Ok(()), Some((None, eq.1)))));

    let edge = procedure::chosen(Kind::If(8), condition != 0);
    assert(test.stack.last() == eq.0);
    assert(crate::control::valid_pc_move(test.frame.pc, len, edge));
    assert(crate::control::selected_pc(test.frame.pc, edge) == next.frame.pc);
    assert(next.stack =~= test.stack.drop_last());
    assert(expansion::ready(compared, compared, 3, Ok(None)));
    assert(expansion::transition(compared, last, condition_expansion, Ok((None, Some(branch)))));
    assert(procedure::dispatched::<crate::scalar_closure::SealFault>(
        test.stack, test.frame, len, test.fuel, Kind::If(8), next.stack, next.frame,
        next.fuel, Ok(ReplayProgress::Moved)));
}

#[verifier::spinoff_prover]
fn ordinary_indexed_guard<'a, E, A, P>(
    program: &[procedure::Function], root: procedure::ReplayStart, h: &mut H,
    Ghost(source): Ghost<Seq<u8>>, Ghost(table): Ghost<Seq<u8>>, Ghost(bytes): Ghost<Seq<u8>>,
    Ghost(rust): Ghost<Seq<u8>>, Ghost(split): Ghost<usize>, Ghost(nodes): Ghost<Seq<u8>>,
    Ghost(approve): Ghost<A>, Ghost(project): Ghost<P>, Ghost(end): Ghost<procedure::ReplayStart>,
    Ghost(seal): Ghost<Option<crate::scalar_closure::Seal>>,
    Ghost(witness): Ghost<crate::front_guard::DrivePath>,
    Ghost(positions): Ghost<render::Positions>,
) -> (out: (crate::scalar_closure::ReplaySegment,
    Ghost<(Seq<crate::front_guard::RowPoint>, Seq<HStateProjection>,
        Seq<crate::front_guard::ModeMachine>, Seq<crate::front_guard::ModeAnswer>)>))
where
    A: FnOnce(&'a [u8], (usize, usize), &[crate::audit_rules::RuntimeMark]) -> Result<[String; 14], E>,
    P: FnOnce() -> Result<(String, String), E>,
    requires old(h).ordinary_loaded(source, table), split <= rust.len(),
        binary::ordinary_guard_at(program@, bytes, render::Output { rust: rust.skip(split as int), nodes },
            end.id, positions),
        exists |run: render::RuntimeRun| #[trigger]
            render::runtime_prepared(rust.take(split as int), run, approve, project)
            && run.start <= split && rust.subrange(run.start as int, split as int) == run.bytes@,
        render::audited(program@, bytes, rust, split, nodes, 500_000_000, end, seal),
        crate::front_guard::drive_delivered(witness, &end, program@, bytes, seal),
        witness.budget == 500_000_000 && witness.start == root,
        render::root_outcome(program@, bytes, render::Output { rust: rust.skip(split as int), nodes },
            witness, end, Ok(seal)),
        program@.len() <= usize::MAX,
        (exists |names: usize, render: usize|
            #[trigger] crate::front_guard::main_render_code(program@, bytes, end.id, names, render)),
    ensures
      binary::ordinary_projected_runtime(rust, split, approve, project),
      ({
        let (rows, states, turns, answers) = out.1@;
        &&& out.0 == turns[5].segment
        &&& rows.len() == 6 && states.len() == 6
        &&& turns.len() == 6 && answers.len() == 5
        &&& crate::front_guard::ordinary_second_turn(program@, bytes, turns, answers)
        &&& turns[5].id == root.id && turns[5].callers.len() == 0
        &&& turns[5].slots.len() == 0
        &&& turns[5].heap.kind() == 0 && turns[5].heap.valid() && turns[5].heap.balanced()
        &&& turns[5].heap.words() == final(h).heap@ && turns[5].heap.free() == final(h).memory
        &&& turns[5].heap.active() == source.len() + table.len() && turns[5].segment.shaped()
        &&& turns[5].segment.nodes().len() == 8
        &&& turns[5].vm.stack == seq![ReplayWord { value: 0, origin: None }]
        &&& turns[5].vm.fuel == 499999987
        &&& turns[5].vm.frame == (crate::control::ReplayFrame { pc: 9, base: 0, depth: 1 })
        &&& final(h).mode == 0 && final(h).fault == 0 && final(h).stack@ == seq![0u64]
        &&& final(h).table == 0
        &&& final(h).fuel == turns[5].vm.fuel && final(h).heap@.len() == 6
        &&& final(h).memory as int + 8 * (source.len() + table.len()) == 256000000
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
        let (rows, states, turns, answers) = out.1@;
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
        &&& v[0] == (RowPoint { heaps: v[0].heaps, ..root.first_point(program@) })
        &&& w[0].heap.active() == source.len() + table.len()
        &&& w[0].heap.free() + 8 * (source.len() + table.len()) == 256000000
        &&& w[0].heap.size() == 6
        &&& w[0].vm == v[0].active.vm && w[0].slots == v[0].active.slots && w[0].files == v[0].files
        &&& w[0].heap.words()[1]@ == Seq::new(source.len(), |i: int| source[i] as u64)
        &&& w[0].heap.words()[2]@ == Seq::new(table.len(), |i: int| table[i] as u64)
        &&& w[0].heap.words()[3]@.len() == 0 && w[0].heap.words()[4]@.len() == 0
        &&& w[0].heap.words()[5]@.len() == 0
        &&& v[0].active.id == end.id && v[0].active.slots.len() == 0
        &&& v[0].active.vm.frame == (crate::control::ReplayFrame { pc: 0, base: 0, depth: 1 })
        &&& v[4].active.kind(program@) == Kind::Op(27)
        &&& binary::site(program@, bytes, render::Output { rust: rust.skip(split as int), nodes }, v[0], 27)
        &&& binary::ordinary_guard_at(program@, bytes,
            render::Output { rust: rust.skip(split as int), nodes }, end.id, positions)
        &&& render::local_effect(program@, v[1], v[2])
        &&& binary::ordinary_guard_eq_take(physical[2], physical[3], physical[4], 0)
        &&& expansion::extends(&w[2].segment, &w[3].segment, 5)
        &&& expansion::extends(&w[3].segment, &w[4].segment, 3)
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
        let (rows, states, _, _) = out.1@;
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
    hide(binary::ordinary_guard_at);
    let ghost fs = program@;
    let ghost files = render::Output { rust: rust.skip(split as int), nodes };
    let ghost prefix = {
        binary::ordinary_guard_runtime_spans(rust, split, approve, project);
        assert(root.initial(fs, bytes, 500_000_000));
        ordinary_indexed_guard_prefix(source, table, h, fs, bytes, rust, split, nodes, end, seal, root)
    };
    proof {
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
    let entry_mode = h.mode;
    let Ghost(observed) = binary::ordinary_guard_read(h, Ghost(physical),
        Ghost((fs, bytes, files, end.id, positions)));
    let ghost after = observed.0;
    let ghost condition = observed.1;
    let ghost input = points[2].active.vm;
    let mut segment = root.segment;
    let request = expansion::Expansion::Numeric(10,
        ReplayWord { value: entry_mode, origin: None }, ReplayWord { value: 3, origin: None });
    let receipt = segment.expand(request);
    let ghost compared = segment;
    proof {
        let start = first[1].segment;
        assert(request == procedure::operands(10, input.stack));
        assert(start == root.segment);
        assert(expansion::cost(request) == 5);
        ordinary_guard_unsealed_rows(&start, &compared, request, receipt);
        assert(compared.nodes().len() == 5 && compared.number() == 0);
    }
    let eq = receipt.unwrap().1.unwrap();
    proof {
        assert(expansion::answer(request, eq.0.value) && entry_mode == 0);
        assert(eq.0 == expansion::tagged(0, 4, condition) && eq.1 == 5);
    }
    let branch_request = expansion::Expansion::Condition(eq.0);
    let receipt = segment.expand(branch_request);
    let ghost last = segment;
    proof {
        assert(expansion::cost(branch_request) == 3);
        ordinary_guard_unsealed_rows(&compared, &last, branch_request, receipt);
        assert(last.nodes().len() == 8 && last.number() == 0);
        assert(receipt.unwrap().1.unwrap().1 == 4);
        assert(last.goals().last().out == 0);
    }
    let recorded_branch = receipt.unwrap().1.unwrap();
    let ghost test = ReplayState { stack: seq![eq.0], ..points[3].active.vm };
    let ghost next = points[4].active.vm;
    let ghost branch: procedure::DispatchStatus = (Ok(ReplayProgress::Moved), Some((None, recorded_branch)));
    let ghost eq_status: procedure::NumericStatus = (Ok(()), Some((None, eq.1)));
    let ghost q = points[3];
    let ghost tagged = RowPoint { active: crate::front_guard::RowFrame { vm: test, ..q.active }, ..q };
    let ghost logical = points.update(3, tagged);
    let ghost a = first[1];
    let ghost b = ModeMachine { vm: logical[2].active.vm, ..a };
    let ghost c = ModeMachine { vm: test, segment: compared, ..a };
    let ghost d = ModeMachine { vm: logical[4].active.vm, segment: last, ..a };
    let ghost turns = first.push(b).push(c).push(d);
    let ghost results = answers.push(answers[0]).push(answers[0]).push(answers[0]);
    proof {
        let start = first[1].segment;
        assert(test.fuel == physical[3].fuel && next.fuel == physical[4].fuel);
        assert(input.frame.base == 0 && input.fuel == physical[2].fuel);
        assert(next.frame == (crate::control::ReplayFrame { pc: 8, ..test.frame }));
        ordinary_guard_recorded_edges(physical, condition, input, test, next, code@.len() as usize,
            &start, &compared, &last, eq, recorded_branch);
        let m = points[0].heaps.last();
        let p = Operation::Intrinsic(Ok(()));
        let n = Operation::Numeric(eq_status);
        let done: Option<procedure::DispatchStatus> = Some((Ok(ReplayProgress::Moved), None));
        assert(a.vm.frame.pc == 1 && b.vm.frame.pc == 2 && c.vm.frame.pc == 3);
        assert(a.vm.frame.base == b.vm.frame.base && a.vm.frame.depth == b.vm.frame.depth);
        assert(b.vm.frame.base == c.vm.frame.base && b.vm.frame.depth == c.vm.frame.depth);
        let push = crate::control::Local::Push(3);
        assert(code@[1].kind == Kind::Local(push) && code@[2].kind == Kind::Op(10));
        assert(b.vm.stack == crate::control::local_stack(push, a.vm.stack, a.slots));
        assert(b.slots == crate::control::local_slots(push, a.vm.stack, a.slots));
        assert(b.vm.fuel + 1 == a.vm.fuel);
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
            let status = eq_status;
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
        assert(w[5].heap == first[0].heap);
        assert(old(h).env(h) && h.heap@ == old(h).heap@);
        assert(segment == w[5].segment);
        assert(states[5] == binary::relay::h_projection(h));
        assert(binary::relay::ordinary_entry_projection(old(h), source, table, physical[0]));
        assert(binary::first_mode_physical_result(old(h), (physical[0], physical[1])));
    }
    (segment, Ghost((rows, states, w, o)))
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

// Project the pre-entry state after this launch's own two reads.
#[cfg(verus_keep_ghost)]
verus! {
#[verifier::spinoff_prover]
fn ordinary_launch_entry(
    h: &mut H, args: &Arguments,
    Ghost(fs): Ghost<Seq<crate::procedure::Function>>,
    Ghost(compiler_bytes): Ghost<Seq<u8>>, Ghost(rust): Ghost<Seq<u8>>,
    Ghost(split): Ghost<usize>, Ghost(nodes): Ghost<Seq<u8>>,
    Ghost(root): Ghost<crate::procedure::ReplayStart>,
    Ghost(end): Ghost<crate::procedure::ReplayStart>,
    Ghost(seal): Ghost<Option<crate::scalar_closure::Seal>>,
    Ghost(witness): Ghost<crate::front_guard::DrivePath>,
) -> (entry: Ghost<Option<(crate::front_guard::RowPoint, crate::front_guard::ModeMachine,
    HStateProjection, render::Positions)>>)
    requires old(h).launch_initial(), args.bounded(), fs.len() <= usize::MAX,
        split <= rust.len(),
        render::audited(fs, compiler_bytes, rust, split, nodes, 500_000_000, end, seal),
        crate::front_guard::drive_delivered(witness, &end, fs, compiler_bytes, seal),
        witness.budget == 500_000_000 && witness.start == root,
        (exists |names: usize, renderer: usize|
            #[trigger] crate::front_guard::main_render_code(fs, compiler_bytes, end.id, names, renderer)),
    ensures
        args.started(final(h)),
        entry@.is_some() == (args.mode() == 0 && args.status() == 0),
        entry@.is_some() ==> ({
            let source = args.source@;
            let table = args.extra@;
            let (first, start, projection, positions) = entry@.unwrap();
            let files = render::Output { rust: rust.skip(split as int), nodes };
            &&& root.initial(fs, compiler_bytes, 500_000_000)
            &&& final(h).ordinary_loaded(source, table)
            &&& binary::relay::ordinary_entry_projection(final(h), source, table, projection)
            &&& first == (crate::front_guard::RowPoint { heaps: seq![crate::mode_transfer::rebased(&start.heap)],
                ..root.first_point(fs) })
            &&& start.id == root.id && start.id == end.id && start.vm == first.active.vm
            &&& start.slots == first.active.slots && start.files == first.files
            &&& start.callers.len() == 0 && start.segment == root.segment
            &&& start.heap.kind() == 0 && start.heap.valid() && start.heap.balanced()
            &&& start.heap.words() == final(h).heap@ && start.heap.free() == final(h).memory
            &&& start.heap.active() == source.len() + table.len()
            &&& first.heaps.last().valid() && first.heaps.last().words() == start.heap.words()
            &&& first.heaps.last().used() == start.heap.active()
            &&& crate::mode_heap::covered(&first.heaps.last(), &start.heap)
            &&& binary::ordinary_guard_at(fs, compiler_bytes, files, start.id, positions)
            &&& fs[start.id as int].args == 0
            &&& files.rust.skip(files.rust.len() - render::entry(fs.len()).len())
                == b"fn main(){run(f"@ + crate::business_render::decimal(start.id as u64) + b");}\n"@
        }),
{
    h.launch_before(args);
    let ghost entry = if h.mode == 0 && h.fault == 0 {
        let source = args.source@;
        let table = args.extra@;
        let (rows, states, turns, _) = ordinary_indexed_guard_prefix(source, table, h, fs, compiler_bytes,
            rust, split, nodes, end, seal, root);
        let files = render::Output { rust: rust.skip(split as int), nodes };
        let positions = choose |p: render::Positions|
            #[trigger] binary::ordinary_guard_at(fs, compiler_bytes, files, root.id, p);
        let heap = turns[0].heap;
        crate::mode_transfer::rebase(&heap);
        assert(rows[0].heaps.last() == crate::mode_transfer::rebased(&heap));
        Some((rows[0], turns[0], states[0], positions))
    } else {
        None
    };
    Ghost(entry)
}
}

#[cfg(verus_keep_ghost)]
verus! {
// The input methods and the call are cut from one approved runtime prefix.
#[verifier::prophetic]
spec fn native_entry_sources<'a, E, A, P>(
    rust: Seq<u8>, split: usize, approve: A, project: P,
) -> bool
where
    A: FnOnce(&'a [u8], (usize, usize), &[crate::audit_rules::RuntimeMark]) -> Result<[String; 14], E>,
    P: FnOnce() -> Result<(String, String), E>,
{
    use crate::audit_rules::{native_entry_projected, runtime_method_boundary, RuntimeMark};
    use vstd::utf8::encode_utf8;

    let prefix = rust.take(split as int);
    exists |input: &'a [u8], reference: (usize, usize), marks: &[RuntimeMark],
        methods: [String; 14], startup: (String, String), run: render::RuntimeRun| {
        let io = runtime_method_boundary(prefix, marks@, 4);
        let read = runtime_method_boundary(prefix, marks@, 5);
        let read_end = runtime_method_boundary(prefix, marks@, 6);
        let launch = runtime_method_boundary(prefix, marks@, 14) + encode_utf8(startup.0@).len();
        &&& #[trigger] approve.ensures((input, reference, marks), Ok(methods))
        &&& #[trigger] project.ensures((), Ok(startup))
        &&& input@ == prefix
        &&& 0 <= io <= read <= read_end <= launch <= run.start <= split <= rust.len()
        &&& rust.subrange(io, read) == encode_utf8(methods[4]@)
        &&& rust.subrange(read, read_end) == encode_utf8(methods[5]@)
        &&& rust.subrange(launch, run.start as int) == encode_utf8(startup.1@)
        &&& rust.subrange(run.start as int, split as int) == run.bytes@
        &&& #[trigger] native_entry_projected(encode_utf8(startup.1@), run.bytes@)
    }
}

// Recover the source of the input methods and the call from the same check.
#[verifier::spinoff_prover]
proof fn native_entry_read_sites<'a, E, A, P>(
    rust: Seq<u8>, split: usize, approve: A, project: P,
)
where
    A: FnOnce(&'a [u8], (usize, usize), &[crate::audit_rules::RuntimeMark]) -> Result<[String; 14], E>,
    P: FnOnce() -> Result<(String, String), E>,
    requires split <= rust.len(),
        exists |run: render::RuntimeRun| #[trigger]
            render::runtime_prepared(rust.take(split as int), run, approve, project)
            && run.start <= split && rust.subrange(run.start as int, split as int) == run.bytes@,
    ensures native_entry_sources(rust, split, approve, project),
{
    use crate::audit_rules::{native_entry_projected, runtime_method_boundary, runtime_method_matched, RuntimeMark};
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
            encode_utf8(startup.0@), encode_utf8(startup.1@))
        && native_entry_projected(encode_utf8(startup.1@), run.bytes@);
    binary::ordinary_guard_method_order(prefix, marks@, methods@, 6, 14);
    let io = runtime_method_boundary(prefix, marks@, 4);
    let read = runtime_method_boundary(prefix, marks@, 5);
    let read_end = runtime_method_boundary(prefix, marks@, 6);
    let launch_start = runtime_method_boundary(prefix, marks@, 14) + encode_utf8(startup.0@).len();
    assert(runtime_method_matched(prefix, marks@, methods@, 4));
    assert(runtime_method_matched(prefix, marks@, methods@, 5));
    assert(rust.subrange(io, read) =~= prefix.subrange(io, read));
    assert(rust.subrange(read, read_end) =~= prefix.subrange(read, read_end));
    assert(rust.subrange(launch_start, run.start as int) =~= prefix.subrange(launch_start, run.start as int));
    assert(native_entry_sources(rust, split, approve, project));
}

use vstd::string::StringSliceAdditionalSpecFns;

// A returned string is the UTF-8 result of the original bounded read.
// None means the native control flow never reached that read.
type NativeRead<'a> = Option<Result<&'a str, ()>>;

spec fn native_read_error(read: NativeRead) -> bool {
    matches!(read, Some(Err(())))
}

spec fn native_read_bytes(read: NativeRead) -> Seq<u8> {
    match read {
        Some(Ok(text)) => text.spec_bytes(),
        _ => Seq::empty(),
    }
}

spec fn native_ordinary_reads(argv: Seq<String>, source: NativeRead, table: NativeRead) -> bool {
    &&& argv.len() == 4 ==> argv[1]@ != "--self"@
    &&& argv.len() == 5 ==> argv[1]@ != "--selectors"@ && argv[1]@ != "--ordered"@
    &&& source.is_some() == (argv.len() == 4)
    &&& table.is_some() == (source.is_some() && !native_read_error(source)
        && native_read_bytes(source).len() <= 524288)
    &&& native_read_bytes(source).len() <= 524289 && native_read_bytes(table).len() <= 524289
}

spec fn native_ordinary_status(source: NativeRead, table: NativeRead) -> u8 {
    if !source.is_some() { 24 }
    else if native_read_error(source) { 15 }
    else if !table.is_some() { 16 }
    else if native_read_error(table) { 15 }
    else if native_read_bytes(table).len() > 524288 { 16 }
    else { 0 }
}

fn native_read_arguments<'a>(read: NativeRead<'a>) -> (result: (bool, &'a [u8]))
    ensures result.0 == native_read_error(read), result.1@ == native_read_bytes(read),
{
    match read {
        Some(Ok(text)) => (false, text.as_bytes()),
        Some(Err(())) => (true, &[]),
        None => (false, &[]),
    }
}

fn native_launch_arguments<'a>(argv: &[String], source: NativeRead<'a>, table: NativeRead<'a>)
    -> (args: Arguments<'a>)
    requires native_ordinary_reads(argv@, source, table),
    ensures args.bounded(), args.mode() == 0,
        args.count == argv@.len(), args.valid() == source.is_some(),
        args.src_error == native_read_error(source), args.source@ == native_read_bytes(source),
        args.aux_error == native_read_error(table), args.extra@ == native_read_bytes(table),
        args.status() == native_ordinary_status(source, table),
{
    let (src_error, source_bytes) = native_read_arguments(source);
    let (aux_error, extra) = native_read_arguments(table);
    // Only the ordinary and usage paths reach this adapter. Their argument
    // branches are exactly the branches reached with the unflagged tag.
    Arguments { count: argv.len() as u64, tag: 0, src_error, source: source_bytes, aux_error, extra }
}

struct NativeEntryObservation {
    function: usize,
    mode: u64,
    stack: Seq<u64>,
    fuel: u64,
    memory: u64,
    heap: Seq<Seq<u64>>,
}

impl NativeEntryObservation {
    spec fn from_reads(function: usize, source: Seq<u8>, table: Seq<u8>) -> Self {
        let empty = Seq::<u64>::empty();
        Self {
            function,
            mode: 0,
            stack: empty,
            fuel: 499_999_997,
            memory: (256_000_000 - 8 * (source.len() + table.len())) as u64,
            heap: seq![empty, Seq::new(source.len(), |i: int| source[i] as u64),
                Seq::new(table.len(), |i: int| table[i] as u64), empty, empty, empty],
        }
    }

    spec fn agrees(self, id: usize, model: HStateProjection) -> bool {
        &&& self.function == id && self.mode == model.mode && self.stack == model.stack
        &&& self.fuel == model.fuel && self.memory == model.memory && self.heap == model.heap
    }
}

#[verifier::spinoff_prover]
proof fn bind_native_entry_observation(
    function: usize, h: &H, model: HStateProjection, source: Seq<u8>, table: Seq<u8>,
)
    requires binary::relay::ordinary_entry_projection(h, source, table, model),
    ensures NativeEntryObservation::from_reads(function, source, table).agrees(function, model),
        render::ordinary_native_load_states(source, table).3 == model,
{
    render::ordinary_native_load_state_effect(source, table);
    let entry = render::ordinary_native_load_states(source, table).3;
    let observed = NativeEntryObservation::from_reads(function, source, table);
    assert(observed.stack =~= model.stack);
    assert(observed.memory == model.memory);
    assert_seqs_equal!(observed.heap, model.heap, i => {
        if i != 1 && i != 2 {
            assert(observed.heap[i] =~= model.heap[i]);
        }
    });
    assert(entry.heap == observed.heap);
    assert(entry.stack =~= model.stack);
    assert(entry.bytes.0 =~= model.bytes.0 && entry.bytes.1 =~= model.bytes.1);
    assert(entry.pending =~= model.pending && entry.name =~= model.name);
    assert(entry == model);
}

// Use the receiver from run and the outcomes of the original launch reads.
// Its fault is determined before the indirect call and survives a rejected launch.
struct OrdinaryParseSites {
    names: usize,
    renderer: usize,
    parse: usize,
    parent: usize,
    caller_pc: int,
    line: usize,
    fields: usize,
    row: usize,
    neg: usize,
}

#[verifier::spinoff_prover]
fn native_ordinary_entry_model<'a, E, A, P>(
    h: &mut H, argv: &[String], source: NativeRead, table: NativeRead, compiler: &[u8],
    program: &[crate::procedure::Function], root: crate::procedure::ReplayStart,
    Ghost(rust): Ghost<Seq<u8>>,
    Ghost(split): Ghost<usize>, Ghost(nodes): Ghost<Seq<u8>>,
    Ghost(approve): Ghost<A>, Ghost(project): Ghost<P>, Ghost(end): Ghost<crate::procedure::ReplayStart>,
    Ghost(seal): Ghost<Option<crate::scalar_closure::Seal>>,
    Ghost(witness): Ghost<crate::front_guard::DrivePath>,
    Ghost(target): Ghost<usize>,
    Ghost(sites): Ghost<OrdinaryParseSites>,
) -> (out: Option<(crate::scalar_closure::ReplaySegment,
    Ghost<(render::Positions, Seq<crate::front_guard::RowPoint>,
        Seq<HStateProjection>, Seq<crate::front_guard::ModeMachine>, Seq<crate::front_guard::ModeAnswer>,
        crate::front_guard::DrivePath, crate::front_guard::RowTrace, crate::front_guard::ParseLines)>)>)
where
    A: FnOnce(&'a [u8], (usize, usize), &[crate::audit_rules::RuntimeMark]) -> Result<[String; 14], E>,
    P: FnOnce() -> Result<(String, String), E>,
    requires old(h).launch_initial(), native_ordinary_reads(argv@, source, table),
        program@.len() <= usize::MAX,
        target == root.id,
        split <= rust.len(),
        exists |run: render::RuntimeRun| #[trigger]
            render::runtime_prepared(rust.take(split as int), run, approve, project)
            && run.start <= split && rust.subrange(run.start as int, split as int) == run.bytes@,
        render::audited(program@, compiler@, rust, split, nodes, 500_000_000, end, seal),
        crate::front_guard::drive_delivered(witness, &end, program@, compiler@, seal),
        witness.budget == 500_000_000 && witness.start == root,
        render::root_outcome(program@, compiler@, render::Output { rust: rust.skip(split as int), nodes },
            witness, end, Ok(seal)),
        crate::front_guard::main_render_code(program@, compiler@, end.id, sites.names, sites.renderer),
        crate::front_guard::render_rows(program@, sites.parse, sites.renderer, sites.parent, sites.caller_pc),
        crate::front_guard::field_sites(program@, sites.parse, sites.line, sites.fields, sites.row),
    ensures native_entry_sources(rust, split, approve, project),
        out.is_some() == (native_ordinary_status(source, table) == 0),
        out.is_none() ==> ({
            &&& final(h).fault == native_ordinary_status(source, table)
            &&& final(h).mode == 0 && final(h).stack@.len() == 0
            &&& final(h).heap@.len() == if !source.is_some() { 1nat }
                else if !table.is_some() { 2nat }
                else { 3nat }
        }),
        out.is_some() ==> ({
            let (segment, view) = out.unwrap();
            let (positions, rows, states, turns, answers, path, trace, scan) = view@;
            let files = render::Output { rust: rust.skip(split as int), nodes };
            &&& segment == turns[120].segment && segment.shaped() && segment.nodes().len() == 16
            &&& rows.len() == 6 && states.len() == 6 && turns.len() == 121 && answers.len() == 120
            &&& final(h).fault == 0 && final(h).fuel == 499999798
            &&& turns[120].heap.words() == final(h).heap@ && turns[120].heap.free() == final(h).memory
            &&& turns[120].vm.fuel == final(h).fuel && values(turns[120].vm.stack) == final(h).stack@
            &&& final(h).mode == 0 && final(h).table == 0 && final(h).stack@ == seq![42u64]
            &&& crate::front_guard::ordinary_guard_turns(program@, compiler@, turns.take(5), answers.take(4))
            &&& binary::ordinary_guard_at(program@, compiler@, files, root.id, positions)
            &&& rows[0].active.id == root.id
            &&& files.rust.skip(files.rust.len() - render::entry(program@.len()).len())
                == b"fn main(){run(f"@ + crate::business_render::decimal(root.id as u64) + b");}\n"@
            &&& NativeEntryObservation::from_reads(target, native_read_bytes(source),
                native_read_bytes(table)).agrees(rows[0].active.id, states[0])
            &&& render::ordinary_native_load_states(native_read_bytes(source), native_read_bytes(table)).3 == states[0]
            &&& binary::ordinary_guard_eq_take(states[2], states[3], states[4], 0)
            &&& rows[2].record_answer(program@, rows[3], &turns[2].segment, &turns[3].segment)
            &&& rows[3].record_answer(program@, rows[4], &turns[3].segment, &turns[4].segment)
            &&& turns[0].segment == root.segment
            &&& rows[5].active.vm.frame.pc == 9
            &&& crate::front_guard::ordinary_second_turn(program@, compiler@, turns.take(6), answers.take(5))
            &&& crate::front_guard::ordinary_after_second_mode(program@, compiler@, turns, answers, 5, 120)
            &&& path.start == root && path.budget == 500_000_000 && path.v.len() == 121
            &&& crate::front_guard::vm_prefix(program@, compiler@, path.v)
            &&& RowTrace::ordinary_edges(program@, compiler@, path.v, path.seg)
            &&& trace == crate::front_guard::vm_trace(program@, path.v, 120) && trace.from_entry(program@, compiler@)
            &&& scan.ordinary_parse_at(path.v) && scan.render_input(program@, sites.renderer, sites.parse, native_read_bytes(source))
            &&& ordinary_parse_launch_scan(program@, sites.parse, native_read_bytes(source), path, scan)
            &&& path.v[119].callers == path.v[120].callers
            &&& path.v[120].active.id == sites.parse && path.v[120].active.vm == turns[120].vm
            &&& path.v[120].active.vm.frame.pc == 1 && path.v[120].active.slots == turns[120].slots
            &&& path.v[120].heaps.last().words() == final(h).heap@ && path.seg[120] == segment
            &&& ordinary_launch_names(path, final(h).heap@)
            &&& ordinary_parse_ready(program@, compiler@, sites.parse, turns, path, native_read_bytes(source))
        }),
{
    hide(native_entry_sources);
    hide(binary::ordinary_projected_runtime);
    hide(ordinary_parse_ready);
    let ghost compiler_bytes = compiler@;
    let ghost fs = program@;
    let main = root.id;
    let ghost files = render::Output { rust: rust.skip(split as int), nodes };
    let ghost names = sites.names;
    let ghost renderer = sites.renderer;
    let ghost parse = sites.parse;
    proof { native_entry_read_sites(rust, split, approve, project); }
    let args = native_launch_arguments(argv, source, table);
    let Ghost(entry) = ordinary_launch_entry(h, &args, Ghost(program@), Ghost(compiler_bytes),
        Ghost(rust), Ghost(split), Ghost(nodes), Ghost(root), Ghost(end), Ghost(seal), Ghost(witness));
    if h.fault != 0 {
        proof {
            assert(entry.is_none());
            assert(h.fault == native_ordinary_status(source, table));
            assert(h.heap@.len() == if !source.is_some() { 1nat }
                else if !table.is_some() { 2nat } else { 3nat });
        }
        return None;
    }
    let ghost positions = entry.unwrap().3;
    let ghost entry_h = *h;
    proof {
        bind_native_entry_observation(target, &entry_h, entry.unwrap().2, args.source@, args.extra@);
    }
    let (mut segment, Ghost(guard)) = ordinary_indexed_guard::<E, A, P>(program, root, h, Ghost(args.source@), Ghost(args.extra@),
        Ghost(compiler_bytes), Ghost(rust), Ghost(split), Ghost(nodes), Ghost(approve), Ghost(project),
        Ghost(end), Ghost(seal), Ghost(witness), Ghost(positions));
    let ghost (rows, states, turns, answers) = guard;
    proof {
        assert(states[0] == entry.unwrap().2);
        assert(root.initial(fs, compiler_bytes, 500_000_000));
        assert(main == end.id && turns[5].id == main);
        crate::front_guard::ordinary_names_code(fs, compiler_bytes, main, names, renderer);
        assert(args.source@.len() <= 524288 && args.extra@.len() <= 524288);
        assert(h.memory as int + 8 * (args.source@.len() + args.extra@.len()) == 256000000);
        assert(h.memory >= 2696 && turns[5].heap.active() + 337 <= 32_000_000);
        crate::mode_transfer::rebase(&turns[5].heap);
    }
    let ghost heaps = seq![crate::mode_transfer::rebased(&turns[5].heap)];
    let (start, stop) = match program[main].code[19].kind {
        Kind::Text { start, end } => (start, end),
        _ => { assert(false); (0, 0) },
    };
    let Ghost(next) = ordinary_guard_through_names(h, &mut segment, program, compiler, main, start, stop,
        Ghost(fs), Ghost(files), Ghost(positions),
        Ghost(names), Ghost(renderer), Ghost(turns), Ghost(answers), Ghost(heaps), Ghost(states[5]));
    let ghost (continued, results, entered) = next;
    proof {
        crate::front_guard::ordinary_launch_tail_code(fs, compiler_bytes, main, names, renderer);
        binary::ordinary_second_guard_sites(fs, compiler_bytes, files, main, positions);
        render::flow::follow(positions, fs, compiler_bytes, files, main, 18, 19);
        render::flow::follow(positions, fs, compiler_bytes, files, main, 19, 20);
        render::flow::follow(positions, fs, compiler_bytes, files, main, 20, 21);
        crate::front_guard::ordinary_launch_tail_parse_code(fs, renderer, parse, sites.parent, sites.caller_pc,
            sites.line, sites.fields, sites.row);
        assert(render::has_positions(fs, compiler_bytes, files, renderer));
        assert(render::has_positions(fs, compiler_bytes, files, parse));
    }
    let ghost render_pos = choose |p: render::Positions| #[trigger] p.located(fs, compiler_bytes, renderer, files);
    let ghost parse_pos = choose |p: render::Positions| #[trigger] p.located(fs, compiler_bytes, parse, files);
    let (slots, Ghost(rendered)) = ordinary_render_call_model(h, compiler, Ghost(fs), Ghost(files),
        Ghost(main), Ghost(names), Ghost(renderer), Ghost(positions), Ghost(render_pos),
        Ghost(continued), Ghost(results), Ghost(entered));
    let ghost (w, o, point) = rendered;
    let Ghost(parsed) = ordinary_parse_call_model(h, compiler, &slots, Ghost(fs), Ghost(files),
        Ghost(renderer), Ghost(parse), Ghost(sites.parent), Ghost(sites.caller_pc), Ghost(sites.line),
        Ghost(sites.fields), Ghost(sites.row), Ghost(render_pos), Ghost(parse_pos), Ghost(w), Ghost(o), Ghost(point));
    let ghost (continued, results, parse_point) = parsed;
    proof {
        assert(continued.take(6) =~= turns && results.take(5) =~= answers);
        assert(continued[120].segment == w[116].segment && w[116].segment == segment);
        assert(continued.take(6) == turns && results.take(5) == answers);
        assert(continued.take(5) =~= turns.take(5) && results.take(4) =~= answers.take(4));
        assert(continued[0] == turns[0] && continued[2] == turns[2]);
        assert(continued[3] == turns[3] && continued[4] == turns[4]);
    }
    let ghost (path, trace, scan) = crate::front_guard::ordinary_loaded_launch_path(
        fs, compiler_bytes, args.source@, args.extra@, root, continued, results,
        main, names, renderer, parse, sites.parent, sites.caller_pc, sites.line, sites.fields, sites.row, files);
    proof {
        ordinary_launch_names_entered(path, parse_point, h.heap@);
        ordinary_parse_setup_capacity(fs, compiler_bytes, parse, path, continued, args.source@, args.extra@);
        assert(ordinary_parse_launch_scan(fs, parse, args.source@, path, scan)) by {
            reveal(ordinary_parse_launch_scan);
            assert(path.v.take(121) =~= path.v);
        }
    }
    Some((segment, Ghost((positions, rows, states, continued, results, path, trace, scan))))
}

spec fn ordinary_parse_ready(
    fs: Seq<procedure::Function>, bytes: Seq<u8>, parse: usize,
    turns: Seq<ModeMachine>, path: crate::front_guard::DrivePath, source: Seq<u8>,
) -> bool {
    let a = turns[120];
    let heaps = path.v[120].heaps;
    &&& crate::front_guard::mode_zero_parse_prefix(fs, bytes, turns, path)
    &&& path.seg.len() == 121
    &&& a.id == parse && parse < fs.len() && procedure::valid_program(fs, procedure::PRIMITIVES@)
    &&& a.vm.frame == (crate::control::ReplayFrame { pc: 1, base: 0, depth: 3 })
    &&& a.vm.stack == seq![expansion::lit(42)] && a.slots.len() == 8
    &&& a.slots[0] == expansion::lit(1) && a.slots[1] == expansion::lit(7)
    &&& a.slots[3] == expansion::lit(0) && a.slots[4] == expansion::lit(0)
    &&& a.heap.kind() == 0 && a.heap.valid() && a.heap.balanced() && a.heap.size() == 43
    &&& heaps.len() > 0 && heaps.last().valid() && crate::mode_heap::covered(&heaps.last(), &a.heap)
    &&& crate::front_guard::token_bytes(&heaps.last(), 1, source) && a.heap.words()[42]@.len() == 0
    &&& heaps.last().used() + 64 <= 32_000_000
    &&& heaps.last().used() <= ordinary_initial_replay_charge()
    &&& a.heap.active() + 64 <= 32_000_000 && a.heap.free() >= 512
}

// Two admitted reads and the original launch receipt through w[120].
spec fn ordinary_initial_replay_charge() -> int { 2int*524288 + 9*120 }

#[verifier::spinoff_prover]
proof fn ordinary_parse_setup_capacity(
    fs: Seq<procedure::Function>, bytes: Seq<u8>, parse: usize,
    path: crate::front_guard::DrivePath, turns: Seq<ModeMachine>, source: Seq<u8>, table: Seq<u8>,
)
    requires path.v.len() == 121 && turns.len() == 121 && path.seg.len() == 121,
        crate::front_guard::mode_zero_parse_prefix(fs, bytes, turns, path),
        turns[120].id == parse && parse < fs.len() && procedure::valid_program(fs, procedure::PRIMITIVES@),
        turns[120].vm.frame == (crate::control::ReplayFrame { pc: 1, base: 0, depth: 3 }),
        turns[120].vm.stack == seq![expansion::lit(42)] && turns[120].slots.len() == 8,
        turns[120].slots[0] == expansion::lit(1) && turns[120].slots[1] == expansion::lit(7)
            && turns[120].slots[3] == expansion::lit(0) && turns[120].slots[4] == expansion::lit(0),
        turns[120].heap.kind() == 0 && turns[120].heap.balanced() && turns[120].heap.size() == 43,
        path.v[120].heaps.len() > 0 && path.v[120].heaps.last().valid(),
        path.v[120].heaps.last().words() == turns[120].heap.words(),
        crate::front_guard::token_bytes(&path.v[120].heaps.last(), 1, source),
        turns[120].heap.words()[42]@.len() == 0,
        turns[120].heap.valid() && crate::mode_heap::covered(&path.v[120].heaps.last(), &turns[120].heap),
        path.v[120].heaps.last().used() + 64 <= 32_000_000,
        path.v[120].heaps.last().used() <= source.len() + table.len() + 9*120,
        source.len() <= 524288 && table.len() <= 524288,
    ensures ordinary_parse_ready(fs, bytes, parse, turns, path, source),
{
    reveal(ordinary_parse_ready);
    let physical = turns[120].heap;
    let replay = path.v[120].heaps.last();
    crate::buffer_rules::byte_units();
    assert(physical.words() == replay.words());
    assert(physical.active() == replay.active());
}

#[verifier::opaque]
spec fn ordinary_parse_launch_scan(
    fs: Seq<procedure::Function>, parse: usize, source: Seq<u8>,
    path: crate::front_guard::DrivePath, scan: crate::front_guard::ParseLines,
) -> bool {
    let launch = path.v.take(121);
    &&& RowTrace::ordinary_walk_entry(path.v, launch, parse)
    &&& scan.ordinary_parse_at(launch) && scan.render_input(fs, scan.render.active.id, parse, source)
    &&& launch[120].active.vm.stack == seq![expansion::lit(42)]
    &&& fs[parse as int].code@[19].kind == Kind::Call(scan.line)
    &&& fs[parse as int].code@[25].kind == Kind::Call(scan.fields)
}

// The parser launch and its saved caller survive each same-frame prefix.
#[verifier::spinoff_prover]
proof fn ordinary_keep_parse_launch_scan(
    fs: Seq<procedure::Function>, bytes: Seq<u8>, parse: usize, source: Seq<u8>,
    scan: crate::front_guard::ParseLines, w: Seq<ModeMachine>, path: crate::front_guard::DrivePath,
    turns: Seq<ModeMachine>, extended: crate::front_guard::DrivePath,
)
    requires ordinary_parse_launch_scan(fs, parse, source, path, scan),
        121 <= w.len() && path.v.len() == w.len() && extended.v.len() == turns.len(),
        crate::front_guard::mode_zero_parse_prefix(fs, bytes, w, path),
        crate::front_guard::mode_zero_parse_prefix(fs, bytes, turns, extended),
        extended.v.take(121) == path.v.take(121) && extended.v.len() >= 121,
        path.v.last().callers == path.v[119].callers && turns.last().callers == w.last().callers,
    ensures ordinary_parse_launch_scan(fs, parse, source, extended, scan),
        extended.v.last().callers == extended.v[119].callers,
{
    reveal(ordinary_parse_launch_scan);
    crate::front_guard::ordinary_parse_path_same_callers(fs, bytes, w, path, turns, extended);
    assert(extended.v[119] == path.v[119]);
}

type NativeOrdinaryInitialized = (crate::scalar_closure::ReplaySegment, [u64; 2],
    Ghost<(OrdinaryLineTrace, render::Positions, crate::front_guard::ParseLines)>);

#[verifier::opaque]
spec fn ordinary_native_initialized(
    fs: Seq<procedure::Function>, bytes: Seq<u8>, files: render::Output, root: crate::procedure::ReplayStart,
    parse: usize, input: Seq<u8>, h: &H, initialized: NativeOrdinaryInitialized,
) -> bool {
    let (segment, handles, view) = initialized;
    let ((turns, answers, path), p, scan) = view@;
    let a = turns[125];
    &&& procedure::valid_program(fs, procedure::PRIMITIVES@) && fs[parse as int].code@.len() <= usize::MAX
    &&& segment == a.segment && segment.shaped() && segment.nodes().len() == 16
    &&& handles@ == seq![42u64, 43u64]
    &&& turns.len() == 126 && answers.len() == 125
    &&& crate::front_guard::ordinary_after_second_mode(fs, bytes, turns, answers, 5, 125)
    &&& crate::front_guard::mode_zero_parse_prefix(fs, bytes, turns, path)
    &&& path.start == root && path.budget == 500_000_000
    &&& path.v.len() == 126 && path.seg.len() == 126
    &&& ordinary_launch_names(path, h.heap@)
    &&& ordinary_parse_launch_scan(fs, parse, input, path, scan)
    &&& path.v.last().callers == path.v[119].callers
    &&& RowTrace::ordinary_shallower(path.v, 122).index_of_first(true) == Some(2)
    &&& a.id == parse && a.vm.frame == (crate::control::ReplayFrame { pc: 4, base: 0, depth: 3 })
    &&& a.vm.stack.len() == 0
    &&& a.slots[2] == expansion::lit(handles[0]) && a.slots[7] == expansion::lit(handles[1])
    &&& a.slots.len() == 8 && a.slots[0] == expansion::lit(1) && a.slots[1] == expansion::lit(7)
    &&& a.slots[3] == expansion::lit(0) && a.slots[4] == expansion::lit(0)
    &&& a.heap.words() == h.heap@ && a.heap.free() == h.memory
    &&& a.heap.kind() == 0 && a.heap.valid() && a.heap.balanced() && a.heap.size() == 44
    &&& path.v.last().heaps.last().used() <= ordinary_initial_replay_charge()+64
    &&& crate::front_guard::token_bytes(&path.v.last().heaps.last(), 1, input)
    &&& a.heap.words()[42]@.len() == 0 && input.len() <= 524288
    &&& h.heap@[43]@.len() == 64 && h.heap@[43]@ == ordinary_index_cells(fs, bytes, parse)
    &&& render::indexed(fs, bytes, files) && p.located(fs, bytes, parse, files) && p.at[4].live
    &&& h.mode == 0 && h.table == 0 && h.fault == 0
    &&& a.vm.fuel == h.fuel && h.fuel == 499999795 && h.stack@.len() == 0
}

// Continue the admitted launch on its original receiver and path.
#[verifier::spinoff_prover]
fn native_ordinary_parse_setup<'a, E, A, P>(
    h: &mut H, argv: &[String], source: NativeRead, table: NativeRead, compiler: &[u8],
    program: &[procedure::Function], root: crate::procedure::ReplayStart, parse: usize,
    Ghost(rust): Ghost<Seq<u8>>, Ghost(split): Ghost<usize>, Ghost(nodes): Ghost<Seq<u8>>,
    Ghost(approve): Ghost<A>, Ghost(project): Ghost<P>, Ghost(end): Ghost<crate::procedure::ReplayStart>,
    Ghost(seal): Ghost<Option<crate::scalar_closure::Seal>>,
    Ghost(witness): Ghost<crate::front_guard::DrivePath>, Ghost(target): Ghost<usize>,
    Ghost(sites): Ghost<OrdinaryParseSites>,
) -> (out: Option<NativeOrdinaryInitialized>)
where
    A: FnOnce(&'a [u8], (usize, usize), &[crate::audit_rules::RuntimeMark]) -> Result<[String; 14], E>,
    P: FnOnce() -> Result<(String, String), E>,
    requires old(h).launch_initial(), native_ordinary_reads(argv@, source, table),
        program@.len() <= usize::MAX, target == root.id,
        split <= rust.len(),
        exists |run: render::RuntimeRun| #[trigger]
            render::runtime_prepared(rust.take(split as int), run, approve, project)
            && run.start <= split && rust.subrange(run.start as int, split as int) == run.bytes@,
        render::audited(program@, compiler@, rust, split, nodes, 500_000_000, end, seal),
        crate::front_guard::drive_delivered(witness, &end, program@, compiler@, seal),
        witness.budget == 500_000_000 && witness.start == root,
        render::root_outcome(program@, compiler@, render::Output { rust: rust.skip(split as int), nodes },
            witness, end, Ok(seal)),
        crate::front_guard::main_render_code(program@, compiler@, end.id, sites.names, sites.renderer),
        crate::front_guard::render_rows(program@, sites.parse, sites.renderer, sites.parent, sites.caller_pc),
        crate::front_guard::field_sites(program@, sites.parse, sites.line, sites.fields, sites.row),
        parse == sites.parse && crate::front_guard::lookup_index(program@, compiler@, parse),
    ensures native_entry_sources(rust, split, approve, project),
        out.is_some() == (native_ordinary_status(source, table) == 0),
        out.is_none() ==> ({
            &&& final(h).fault == native_ordinary_status(source, table)
            &&& final(h).mode == 0 && final(h).stack@.len() == 0
            &&& final(h).heap@.len() == if !source.is_some() { 1nat }
                else if !table.is_some() { 2nat } else { 3nat }
        }),
        out.is_some() ==> ordinary_native_initialized(program@, compiler@,
            render::Output { rust: rust.skip(split as int), nodes }, root, parse, native_read_bytes(source), final(h), out.unwrap()),
{
    hide(ordinary_parse_ready);
    reveal(ordinary_native_initialized);
    let launched = native_ordinary_entry_model::<E, A, P>(h, argv, source, table, compiler, program, root,
        Ghost(rust), Ghost(split), Ghost(nodes), Ghost(approve), Ghost(project), Ghost(end),
        Ghost(seal), Ghost(witness), Ghost(target), Ghost(sites));
    let Some((segment, view)) = launched else {
        return None;
    };
    let ghost (_, _, _, turns, answers, path, _, scan) = view@;
    let ghost files = render::Output { rust: rust.skip(split as int), nodes };
    proof {
        reveal(ordinary_parse_ready);
        crate::front_guard::ordinary_parse_index_call(program@, compiler@, parse,
            sites.line, sites.fields, sites.row);
        let data = match program@[parse as int].code@[2].kind {
            Kind::Call(id) => id,
            _ => arbitrary(),
        };
        crate::front_guard::ordinary_parse_init_code(program@, compiler@, parse, data,
            sites.line, sites.fields, sites.row);
        assert(render::has_positions(program@, compiler@, files, parse));
        assert(path.v.last() == path.v[120] && path.seg.last() == path.seg[120]);
    }
    let ghost p = choose |p: render::Positions| #[trigger] p.located(program@, compiler@, parse, files);
    let ghost launch_words = h.heap@;
    let (handles, Ghost(view)) = ordinary_parse_init_model(h, program, compiler, parse,
        Ghost(files), Ghost(p), Ghost(sites.line), Ghost(sites.fields), Ghost(sites.row),
        Ghost(turns), Ghost(answers), Ghost(path));
    proof {
        crate::front_guard::ordinary_parse_path_heap(program@, compiler@, view.0, view.2);
        let before = path.v.last().heaps.last();
        let after = view.2.v.last().heaps.last();
        assert(h.heap@.take(41) =~= launch_words.take(41));
        ordinary_launch_names_keep(path, view.2, launch_words, h.heap@);
        assert(before.words()[1] == after.words()[1]);
        assert(crate::front_guard::token_bytes(&after, 1, native_read_bytes(source)));
        assert(view.2.v.take(121) =~= path.v.take(121));
        ordinary_keep_parse_launch_scan(program@, compiler@, parse, native_read_bytes(source),
            scan, turns, path, view.0, view.2);
    }
    Some((segment, handles, Ghost((view, p, scan))))
}

type NativeOrdinaryGuarded = (crate::scalar_closure::ReplaySegment, [u64; 2], bool,
    Ghost<(OrdinaryLineTrace, render::Positions, crate::front_guard::ParseLines)>);

#[verifier::opaque]
spec fn ordinary_native_guarded(
    fs: Seq<procedure::Function>, bytes: Seq<u8>, files: render::Output, root: crate::procedure::ReplayStart,
    parse: usize, input: Seq<u8>, h: &H, guarded: NativeOrdinaryGuarded,
) -> bool {
    let (segment, handles, at_end, view) = guarded;
    let ((turns, answers, path), p, scan) = view@;
    let a = turns.last();
    &&& input.len() <= 524288 && at_end == (input.len() == 0)
    &&& render::indexed(fs, bytes, files) && p.located(fs, bytes, parse, files)
    &&& (if at_end { p.at[43].live } else { p.at[13].live })
    &&& segment == a.segment && segment.shaped() && segment.nodes().len() == 32
    &&& handles@ == seq![42u64, 43u64]
    &&& turns.len() == (if at_end { 138nat } else { 137nat }) && answers.len()+1 == turns.len()
    &&& crate::front_guard::ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
    &&& crate::front_guard::mode_zero_parse_prefix(fs, bytes, turns, path)
    &&& path.start == root && path.budget == 500_000_000 && path.v.len() == turns.len() && path.seg.len() == turns.len()
    &&& ordinary_launch_names(path, h.heap@)
    &&& ordinary_parse_launch_scan(fs, parse, input, path, scan)
    &&& path.v.last().callers == path.v[119].callers
    &&& a.id == parse && a.vm.frame == (crate::control::ReplayFrame {
        pc: if at_end { 43 } else { 13 }, base: 0, depth: 3 })
    &&& a.slots.len() == 8 && a.slots[0] == expansion::lit(1) && a.slots[1] == expansion::lit(7)
    &&& a.slots[2] == expansion::lit(handles[0]) && a.slots[7] == expansion::lit(handles[1])
    &&& a.slots[3] == expansion::lit(0) && a.slots[4] == expansion::lit(0)
    &&& a.heap.words() == h.heap@ && a.heap.free() == h.memory
    &&& a.heap.kind() == 0 && a.heap.valid() && a.heap.balanced() && a.heap.size() == 44
    &&& crate::front_guard::token_bytes(&path.v.last().heaps.last(), 1, input)
    &&& path.v.last().heaps.last().used() <= ordinary_initial_replay_charge()+64
    &&& a.heap.words()[42]@.len() == 0
    &&& h.heap@[43]@.len() == 64 && h.heap@[43]@ == ordinary_index_cells(fs, bytes, parse)
    &&& h.mode == 0 && h.table == 0 && h.fault == 0
    &&& a.vm.fuel == h.fuel && h.fuel == 499999777 && h.stack@.len() == 0 && a.vm.stack.len() == 0
}

// Execute the same loop guard for both empty and nonempty loaded source.
#[verifier::spinoff_prover]
fn ordinary_guard_initialized_parser(
    h: &mut H, initialized: NativeOrdinaryInitialized, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(root): Ghost<crate::procedure::ReplayStart>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(input): Ghost<Seq<u8>>,
) -> (out: Result<NativeOrdinaryGuarded, crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        ordinary_native_initialized(fs, compiler@, files, root, sites.parse, input, old(h), initialized),
    ensures out.is_ok(), ordinary_native_guarded(fs, compiler@, files, root, sites.parse, input, final(h), out.unwrap()),
{
    reveal(ordinary_native_initialized);
    reveal(ordinary_native_guarded);
    let (mut segment, handles, Ghost(view)) = initialized;
    let ghost ((turns, answers, path), p, scan) = view;
    proof {
        let a = turns.last();
        assert(a == turns[125] && a.heap.handle(1));
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, turns, path);
        assert(h.heap@[1]@.len() == input.len());
        crate::audit_rules::k5_row_limit();
        assert(segment.nodes().len()+16 <= crate::audit_rules::K5_ROWS);
    }
    let (at_end, Ghost(guarded)) = ordinary_repeat_guard_model(h, &mut segment, crate::control::literal(0),
        compiler, Ghost(fs), Ghost(files), Ghost(p), Ghost(sites), Ghost(turns), Ghost(answers), Ghost(path))?;
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, guarded.0, guarded.2);
        assert(crate::front_guard::token_bytes(&guarded.2.v.last().heaps.last(), 1, input));
        assert(guarded.0.last() == guarded.0[guarded.0.len()-1]);
        ordinary_launch_names_keep(path, guarded.2, old(h).heap@, h.heap@);
        assert(guarded.2.v.take(121) =~= path.v.take(121));
        ordinary_keep_parse_launch_scan(fs, compiler@, sites.parse, input,
            scan, turns, path, guarded.0, guarded.2);
    }
    Ok((segment, handles, at_end, Ghost((guarded, p, scan))))
}

// Continue the admitted startup through the first physical line.
#[verifier::spinoff_prover]
fn native_ordinary_parse_first_visit<'a, E, A, P>(
    h: &mut H, argv: &[String], source: NativeRead, table: NativeRead, compiler: &[u8],
    program: &[procedure::Function], root: crate::procedure::ReplayStart, parse: usize,
    Ghost(rust): Ghost<Seq<u8>>, Ghost(split): Ghost<usize>, Ghost(nodes): Ghost<Seq<u8>>,
    Ghost(approve): Ghost<A>, Ghost(project): Ghost<P>, Ghost(end): Ghost<crate::procedure::ReplayStart>,
    Ghost(seal): Ghost<Option<crate::scalar_closure::Seal>>,
    Ghost(witness): Ghost<crate::front_guard::DrivePath>, Ghost(target): Ghost<usize>,
    Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(parser): Ghost<crate::front_guard::Parser>,
) -> (out: Result<Option<NativeOrdinaryFirstVisit>, crate::scalar_closure::SealFault>)
where
    A: FnOnce(&'a [u8], (usize, usize), &[crate::audit_rules::RuntimeMark]) -> Result<[String; 14], E>,
    P: FnOnce() -> Result<(String, String), E>,
    requires old(h).launch_initial(), native_ordinary_reads(argv@, source, table),
        program@.len() <= usize::MAX, target == root.id, split <= rust.len(),
        exists |run: render::RuntimeRun| #[trigger] render::runtime_prepared(rust.take(split as int), run, approve, project)
            && run.start <= split && rust.subrange(run.start as int, split as int) == run.bytes@,
        render::audited(program@, compiler@, rust, split, nodes, 500_000_000, end, seal),
        crate::front_guard::drive_delivered(witness, &end, program@, compiler@, seal),
        witness.budget == 500_000_000 && witness.start == root,
        render::root_outcome(program@, compiler@, render::Output { rust: rust.skip(split as int), nodes },
            witness, end, Ok(seal)),
        crate::front_guard::main_render_code(program@, compiler@, end.id, sites.names, sites.renderer),
        crate::front_guard::render_rows(program@, sites.parse, sites.renderer, sites.parent, sites.caller_pc),
        crate::front_guard::field_sites(program@, sites.parse, sites.line, sites.fields, sites.row),
        crate::front_guard::parser_code(program@, compiler@, parser)
            && parser.parse == sites.parse && parser.line == sites.line
            && parser.fields == sites.fields && parser.row == sites.row,
        parse == sites.parse && crate::front_guard::lookup_index(program@, compiler@, parse),
        crate::front_guard::parse_write_code(program@, sites.row),
        sites.row < program@.len() && crate::front_guard::lookup_body(program@, sites.row),
        crate::front_guard::operation_site(program@[sites.row as int].code@),
        20 < program@[sites.row as int].code@.len()
            && program@[sites.row as int].code@[19].kind == Kind::Local(crate::control::Local::Get(6)),
        crate::front_guard::name_branch(program@, sites.row, sites.neg) && crate::front_guard::neg_code(program@, sites.neg),
        program@[parse as int].code@.len() <= usize::MAX
            && program@[sites.row as int].code@.len() <= usize::MAX,
    ensures native_entry_sources(rust, split, approve, project),
        native_ordinary_status(source, table) != 0 ==> out.is_ok(),
        out.is_ok() ==> out.unwrap().is_some() == (native_ordinary_status(source, table) == 0),
        out.is_ok() && out.unwrap().is_none() ==> ({
            &&& final(h).fault == native_ordinary_status(source, table)
            &&& final(h).mode == 0 && final(h).stack@.len() == 0
            &&& final(h).heap@.len() == if !source.is_some() { 1nat }
                else if !table.is_some() { 2nat } else { 3nat }
        }),
        out.is_ok() && out.unwrap().is_some() ==> ordinary_native_first_visit(program@, compiler@,
            render::Output { rust: rust.skip(split as int), nodes }, root, sites, native_read_bytes(source),
            final(h), out.unwrap().unwrap()),
{
    hide(native_entry_sources);
    let ghost initial = root;
    let initialized = native_ordinary_parse_setup::<E, A, P>(h, argv, source, table, compiler, program, root, parse,
        Ghost(rust), Ghost(split), Ghost(nodes), Ghost(approve), Ghost(project), Ghost(end),
        Ghost(seal), Ghost(witness), Ghost(target), Ghost(sites));
    let Some(initialized) = initialized else {
        return Ok(None);
    };
    let ghost files = render::Output { rust: rust.skip(split as int), nodes };
    let guarded = ordinary_guard_initialized_parser(h, initialized, compiler, Ghost(program@), Ghost(files),
        Ghost(initial), Ghost(sites), Ghost(native_read_bytes(source)))?;
    let (_, input) = native_read_arguments(source);
    let visit = if guarded.2 {
        assert(native_read_bytes(source) =~= Seq::<u8>::empty()) by { reveal(ordinary_native_guarded); }
        ordinary_native_empty_source_rejection(h, guarded, program, compiler, parse,
            Ghost(files), Ghost(initial), Ghost(sites), Ghost(parser))?
    } else {
        ordinary_first_visit_from_native_guard(h, guarded, compiler, input,
            Ghost(program@), Ghost(files), Ghost(initial), Ghost(sites))?
    };
    let visit = match visit {
        NativeOrdinaryFirstVisit::Operation(operation) => {
            if operation.3.value == 0 {
                let prefix = ordinary_native_unknown_message_prefix(h, operation, program, compiler, parse,
                    Ghost(files), Ghost(initial), Ghost(sites), Ghost(native_read_bytes(source)), Ghost(parser));
                let call = ordinary_native_unknown_message_enter(h, prefix, compiler,
                    Ghost(program@), Ghost(files), Ghost(initial), Ghost(sites),
                    Ghost(native_read_bytes(source)), Ghost(parser));
                let terminal = ordinary_native_unknown_message_complete(h, call, program, compiler, parse,
                    Ghost(files), Ghost(initial), Ghost(sites), Ghost(native_read_bytes(source)), Ghost(parser));
                NativeOrdinaryFirstVisit::UnknownTerminal(terminal)
            } else {
                let width = ordinary_native_width_enter(h, operation, compiler,
                    Ghost(program@), Ghost(files), Ghost(initial), Ghost(sites),
                    Ghost(native_read_bytes(source)), Ghost(parser));
                NativeOrdinaryFirstVisit::WidthEntry(width)
            }
        },
        other => other,
    };
    Ok(Some(visit))
}

// Extend the modeled second mode read with both original receipts.
#[verifier::spinoff_prover]
fn ordinary_second_guard_continue(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(bytes): Ghost<Seq<u8>>,
    Ghost(files): Ghost<render::Output>, Ghost(p): Ghost<render::Positions>,
    Ghost(w): Ghost<Seq<ModeMachine>>, Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>,
    Ghost(heaps): Ghost<Seq<crate::buffer_rules::ReplayHeap>>, Ghost(before): Ghost<HStateProjection>,
) -> (out: Ghost<((RowPoint, Seq<ModeMachine>, Seq<crate::front_guard::ModeAnswer>),
    (HStateProjection, HStateProjection, HStateProjection))>)
    requires crate::front_guard::ordinary_second_turn(fs, bytes, w, o),
        w[5].id < fs.len(), 18 < fs[w[5].id as int].code@.len() <= usize::MAX,
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[w[5].id as int].code@[8].kind == Kind::Op(27),
        fs[w[5].id as int].code@[9].kind == Kind::Local(crate::control::Local::Push(2)),
        fs[w[5].id as int].code@[9].depth == 1,
        fs[w[5].id as int].code@[10].kind == Kind::Op(10),
        fs[w[5].id as int].code@[11].kind == Kind::If(18),
        binary::ordinary_guard_at(fs, bytes, files, w[5].id, p),
        w[5].vm.frame.pc == 9 && w[5].vm.frame.base == 0,
        w[5].vm.stack == seq![ReplayWord { value: 0, origin: None }],
        w[5].vm.fuel == 499999987,
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == w[5].heap.words(),
        w[5].heap.kind() == 0 && w[5].segment.shaped(),
        *old(segment) == w[5].segment && old(segment).nodes().len() == 8,
        before == binary::relay::h_projection(old(h)), before.fault == 0,
        old(h).fault == 0, old(h).stack@ == seq![0u64], old(h).fuel == 499999987,
    ensures ({
        let ((q, turns, answers), (pushed, compared, taken)) = out@;
        &&& turns.len() == 9 && answers.len() == 8 && turns.take(6) == w && answers.take(5) == o
        &&& crate::front_guard::ordinary_after_second_mode(fs, bytes, turns, answers, 5, 8)
        &&& turns[6] == (ModeMachine { vm: turns[6].vm, ..w[5] })
        &&& turns[6].vm.frame == (crate::control::ReplayFrame { pc: 10, ..w[5].vm.frame })
        &&& values(turns[6].vm.stack) == pushed.stack && turns[6].vm.fuel == pushed.fuel
        &&& q.active.vm.frame == (crate::control::ReplayFrame { pc: 18, ..w[5].vm.frame })
        &&& q.active.vm.stack.len() == 0 && q.active.vm.fuel == taken.fuel
        &&& turns[8] == (ModeMachine { vm: q.active.vm, segment: *final(segment), ..w[5] })
        &&& final(segment).shaped()
        &&& turns[7].segment.nodes().len() == 13 && final(segment).nodes().len() == 16
        &&& expansion::extends(old(segment), &turns[7].segment, 5)
        &&& expansion::extends(&turns[7].segment, final(segment), 3)
        &&& pushed == (HStateProjection { stack: seq![0u64, 2u64], fuel: 499999986, ..before })
        &&& compared == (HStateProjection { stack: seq![0u64], fuel: 499999982, ..before })
        &&& taken == (HStateProjection { stack: Seq::empty(), fuel: 499999981, ..before })
        &&& binary::ordinary_guard_eq_take(pushed, compared, taken, 0)
        &&& taken == binary::relay::h_projection(final(h))
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@
        &&& final(h).fault == 0 && final(h).stack@ == taken.stack && final(h).fuel == taken.fuel
    }),
{
    proof {
        let id = w[5].id;
        binary::ordinary_second_guard_sites(fs, bytes, files, id, p);
        crate::audit_rules::numeric_row(10);
        procedure::next_depth(fs, procedure::PRIMITIVES@, id as int, 9, false, 0, 1);
        procedure::next_depth(fs, procedure::PRIMITIVES@, id as int, 10, false, 2, 1);
        crate::audit_rules::k5_row_limit();
    }
    let Ghost(steps) = binary::ordinary_second_guard_read(h, Ghost(before),
        Ghost((fs, bytes, files, w[5].id, p)));
    let ghost pushed = steps.0;
    let ghost (q, turns, answers) = crate::front_guard::ordinary_second_push_round(fs, bytes, w, o, heaps,
        pushed.stack.last(), pushed.fuel as usize);
    proof {
        assert(q.active.vm == turns[6].vm);
        assert(values(turns[6].vm.stack) =~= pushed.stack);
        assert(turns[6].vm.fuel == pushed.fuel);
    }
    let ghost start = *segment;
    let eq = expansion::Expansion::Numeric(10, ReplayWord { value: 0, origin: None },
        ReplayWord { value: 2, origin: None });
    let receipt = segment.expand(eq);
    let ghost compared = *segment;
    proof {
        assert(eq == procedure::operands(10, turns[6].vm.stack));
        ordinary_guard_unsealed_rows(&start, &compared, eq, receipt);
    }
    let written = receipt.unwrap().1.unwrap();
    let condition = expansion::Expansion::Condition(written.0);
    let receipt = segment.expand(condition);
    let ghost last = *segment;
    proof {
        ordinary_guard_unsealed_rows(&compared, &last, condition, receipt);
    }
    let branch = receipt.unwrap().1.unwrap();
    let ghost (_, taken, extended, results) = ordinary_second_guard_finish(fs, bytes, turns, answers,
        heaps, steps, compared, last, written, branch);
    proof {
        assert(extended.take(6) =~= w && results.take(5) =~= o);
        assert(extended[6] == turns[6]);
        assert(taken.active.vm.frame == (crate::control::ReplayFrame { pc: 18, ..w[5].vm.frame }));
        assert(expansion::extends(&start, &compared, 5) && expansion::extends(&compared, &last, 3));
    }
    Ghost(((taken, extended, results), steps))
}

// The two receipts must come from the segment that reached PC10. The
// physical stack decides the ordinary branch and pays its original cost.
#[verifier::spinoff_prover]
proof fn ordinary_second_guard_recorded_status(
    input: ReplayState, test: ReplayState, next: ReplayState, len: usize,
    start: &crate::scalar_closure::ReplaySegment, compared: &crate::scalar_closure::ReplaySegment,
    last: &crate::scalar_closure::ReplaySegment, eq: expansion::Written, branch: expansion::Written,
    steps: (HStateProjection, HStateProjection, HStateProjection),
)
    requires binary::ordinary_guard_eq_take(steps.0, steps.1, steps.2, 0),
        input.frame.base == 0 && input.stack.len() == 2 && input.fuel > 3,
        values(input.stack) == steps.0.stack && input.fuel == steps.0.fuel,
        test.stack == seq![eq.0] && test.fuel == steps.1.fuel,
        test.frame.pc == 11 && test.frame.base == 0 && 18 < len,
        next.frame == (crate::control::ReplayFrame { pc: 18, ..test.frame }),
        next.stack.len() == 0 && next.fuel == steps.2.fuel,
        start.shaped(), compared.shaped(),
        start.nodes().len() + 5 <= crate::audit_rules::K5_ROWS,
        compared.nodes().len() + 3 <= crate::audit_rules::K5_ROWS,
        expansion::emitted(start, compared, procedure::operands(10, input.stack), eq),
        expansion::emitted(compared, last, expansion::Expansion::Condition(eq.0), branch),
    ensures eq.0.value == 0,
        procedure::numeric_instruction(10, start, compared, 0, input.stack, test.stack,
            input.fuel, test.fuel, (Ok(()), Some((None, eq.1)))),
        procedure::recorded_dispatch(test.stack, test.frame, len, test.fuel, Kind::If(18),
            next.stack, next.frame, next.fuel, compared, last, (Ok(ReplayProgress::Moved), Some((None, branch)))),
{
    crate::audit_rules::numeric_row(10);
    let e = procedure::operands(10, input.stack);
    assert(expansion::answer(e, eq.0.value));
    assert(input.stack[0].value == steps.0.stack[0] && input.stack[1].value == steps.0.stack[1]);
    assert(steps.1.stack.last() == 0);
    assert(crate::audit_rules::word_result(10, input.stack[0].value, input.stack[1].value, 0));
    assert(eq.0.value == 0);
    assert(expansion::ready(start, start, 5, Ok(None)));
    assert(expansion::transition(start, compared, e, Ok((None, Some(eq)))));
    assert(expansion::sourced(compared, eq.0));
    assert(procedure::can_invoke(Kind::Op(10), procedure::PRIMITIVES@, 0, 0, input.stack, input.fuel));
    assert(input.stack.take(0) =~= Seq::<ReplayWord>::empty());
    assert(test.fuel + 4 == input.fuel);
    assert(eq.0 == expansion::tagged(compared.number(), compared.nodes().len()-1, eq.0.value));
    assert(eq.1 == expansion::edge_count(compared.number(), e));
    assert(compared.nodes().len() - expansion::cost(e) == start.nodes().len());
    assert(expansion::wiring(compared, compared.nodes().len() - expansion::cost(e), e, eq.0.value));
    assert(procedure::numeric_completion(10, start, compared, input.stack, test.stack,
        input.fuel, test.fuel, Ok((None, Some(eq))), (Ok(()), Some((None, eq.1)))));

    let edge = procedure::chosen(Kind::If(18), false);
    assert(crate::control::valid_pc_move(test.frame.pc, len, edge));
    assert(crate::control::selected_pc(test.frame.pc, edge) == next.frame.pc);
    assert(next.stack =~= test.stack.drop_last());
    assert(expansion::ready(compared, compared, 3, Ok(None)));
    assert(expansion::transition(compared, last, expansion::Expansion::Condition(eq.0), Ok((None, Some(branch)))));
    assert(procedure::dispatched::<crate::scalar_closure::SealFault>(
        test.stack, test.frame, len, test.fuel, Kind::If(18), next.stack, next.frame,
        next.fuel, Ok(ReplayProgress::Moved)));
}

#[verifier::spinoff_prover]
proof fn ordinary_second_guard_finish(
    fs: Seq<procedure::Function>, bytes: Seq<u8>,
    w: Seq<ModeMachine>, o: Seq<crate::front_guard::ModeAnswer>,
    heaps: Seq<crate::buffer_rules::ReplayHeap>, steps: (HStateProjection, HStateProjection, HStateProjection),
    compared: crate::scalar_closure::ReplaySegment, last: crate::scalar_closure::ReplaySegment,
    eq: expansion::Written, branch: expansion::Written,
) -> (out: (RowPoint, RowPoint, Seq<ModeMachine>, Seq<crate::front_guard::ModeAnswer>))
    requires w.len() == 7 && o.len() == 6,
        crate::front_guard::ordinary_after_second_mode(fs, bytes, w, o, 5, 6),
        w[6].id < fs.len(), 18 < fs[w[6].id as int].code@.len() <= usize::MAX,
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[w[6].id as int].code@[10].kind == Kind::Op(10) && fs[w[6].id as int].code@[10].depth == 2,
        fs[w[6].id as int].code@[11].kind == Kind::If(18) && fs[w[6].id as int].code@[11].depth == 1,
        w[6].vm.frame.pc == 10 && w[6].vm.frame.base == 0 && w[6].vm.stack.len() == 2,
        values(w[6].vm.stack) == steps.0.stack && w[6].vm.fuel == 499999986,
        w[6].vm.fuel == steps.0.fuel && steps.1.fuel == 499999982 && steps.2.fuel == 499999981,
        binary::ordinary_guard_eq_take(steps.0, steps.1, steps.2, 0),
        w[6].heap.kind() == 0 && w[6].segment.shaped() && compared.shaped() && last.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == w[6].heap.words(),
        w[6].segment.nodes().len() + 5 <= crate::audit_rules::K5_ROWS,
        compared.nodes().len() + 3 <= crate::audit_rules::K5_ROWS,
        expansion::emitted(&w[6].segment, &compared, procedure::operands(10, w[6].vm.stack), eq),
        expansion::emitted(&compared, &last, expansion::Expansion::Condition(eq.0), branch),
    ensures ({
        let (tested, taken, turns, answers) = out;
        &&& turns.len() == 9 && answers.len() == 8
        &&& turns.take(7) == w && answers.take(6) == o
        &&& crate::front_guard::ordinary_after_second_mode(fs, bytes, turns, answers, 5, 8)
        &&& tested.active.vm.frame.pc == 11 && tested.active.vm.stack == seq![eq.0] && eq.0.value == 0
        &&& tested.active.vm.fuel == 499999982
        &&& taken.active.vm.frame == (crate::control::ReplayFrame { pc: 18, ..w[6].vm.frame })
        &&& taken.active.vm.stack.len() == 0
        &&& taken.active.vm.fuel == 499999981
        &&& turns[7] == (ModeMachine { vm: tested.active.vm, segment: compared, ..w[6] })
        &&& turns[8] == (ModeMachine { vm: taken.active.vm, segment: last, ..w[6] })
    }),
{
    let a = w[6];
    let test = ReplayState { frame: crate::control::ReplayFrame { pc: 11, ..a.vm.frame },
        stack: seq![eq.0], fuel: steps.1.fuel as usize };
    let next = ReplayState { frame: crate::control::ReplayFrame { pc: 18, ..test.frame },
        stack: Seq::empty(), fuel: steps.2.fuel as usize };
    ordinary_second_guard_recorded_status(a.vm, test, next, fs[a.id as int].code@.len() as usize,
        &a.segment, &compared, &last, eq, branch, steps);
    let b = ModeMachine { vm: test, segment: compared, ..a };
    let c = ModeMachine { vm: next, segment: last, ..a };
    let (tested, eq_answer) = crate::front_guard::ordinary_second_eq_round(fs, bytes, a, heaps,
        b, (Ok(()), Some((None, eq.1))));
    let (taken, if_answer) = crate::front_guard::ordinary_second_if_round(fs, bytes, b, c, heaps,
        (Ok(ReplayProgress::Moved), Some((None, branch))));
    crate::front_guard::ordinary_second_guard_append(fs, bytes, w, o, b, c, eq_answer, if_answer);
    let turns = w.push(b).push(c);
    let answers = o.push(eq_answer).push(if_answer);
    assert(turns.take(7) =~= w && answers.take(6) =~= o);
    (tested, taken, turns, answers)
}

// Carry the old root prefix into the zero-argument names call. Only the
// native push and literal mutate H. The callee frame is a proof projection.
#[verifier::spinoff_prover]
fn ordinary_names_entry_model(
    h: &mut H, compiler: &[u8], start: usize, end: usize,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(main): Ghost<usize>,
    Ghost(names): Ghost<usize>, Ghost(renderer): Ghost<usize>,
    Ghost(w): Ghost<Seq<ModeMachine>>, Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>,
    Ghost(heaps): Ghost<Seq<crate::buffer_rules::ReplayHeap>>,
) -> (out: Ghost<(Seq<ModeMachine>, Seq<crate::front_guard::ModeAnswer>, RowPoint,
    HStateProjection, HStateProjection)>)
    requires w.len() == 9 && o.len() == 8,
        crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, 8),
        crate::front_guard::main_render_code(fs, compiler@, main, names, renderer),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        render::indexed(fs, compiler@, files),
        binary::ordinary_second_guard_at(fs, compiler@, files, main, p),
        main < fs.len() && 20 < fs[main as int].code@.len(),
        fs[main as int].code@[19].kind == (Kind::Text { start, end }),
        w[8].id == main && w[8].callers.len() == 0 && w[8].slots.len() == 0,
        w[8].vm.frame == (crate::control::ReplayFrame { pc: 18, base: 0, depth: 1 }),
        w[8].vm.stack.len() == 0 && w[8].vm.fuel == 499999981,
        w[8].segment.shaped(), w[8].heap.kind() == 0 && w[8].heap.valid() && w[8].heap.balanced(),
        w[8].heap.active() + 7 <= 32_000_000,
        w[8].heap.words() == old(h).heap@ && w[8].heap.free() == old(h).memory,
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == w[8].heap.words(),
        crate::mode_heap::covered(&heaps.last(), &w[8].heap), heaps.last().used() + 7 <= 32_000_000,
        old(h).mode == 0 && old(h).fault == 0 && old(h).stack@.len() == 0,
        old(h).fuel == w[8].vm.fuel && old(h).heap@.len() == 6 && old(h).memory >= 56,
    ensures ({
        let (turns, answers, entry, pushed, text) = out@;
        &&& turns.len() == 12 && answers.len() == 11 && turns.take(9) == w && answers.take(8) == o
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, 11)
        &&& answers[8].told is Moved && answers[9].told is Moved && answers[10].told is Moved
        &&& answers[8].fault is None && answers[9].fault is None && answers[10].fault is None
        &&& turns[9].vm.frame.pc == 19 && turns[10].vm.frame.pc == 20
        &&& turns[10].vm.frame.base == 0 && turns[10].vm.frame.depth == 1
        &&& values(turns[9].vm.stack) == pushed.stack && turns[9].vm.fuel == pushed.fuel
        &&& values(turns[10].vm.stack) == text.stack && turns[10].vm.fuel == text.fuel
        &&& turns[9].segment == w[8].segment && turns[10].segment == w[8].segment
        &&& turns[11].segment == w[8].segment && turns[11].heap == turns[10].heap
        &&& turns[9].heap == w[8].heap && turns[10].heap.words() == final(h).heap@
        &&& turns[11].id == names && turns[11].vm.frame.pc == 0
        &&& turns[11].vm.frame.base == 2 && turns[11].vm.frame.depth == 2
        &&& turns[11].vm.stack == turns[10].vm.stack && turns[11].vm.fuel == turns[10].vm.fuel
        &&& turns[11].vm.stack.len() == 2
        &&& turns[11].vm.stack == seq![expansion::lit(1), expansion::lit(6)]
        &&& turns[11].slots == seq![ReplayWord { value: 0, origin: None }]
        &&& turns[11].callers.len() == 1 && turns[11].callers[0].id == main
        &&& turns[11].callers[0].vm == turns[10].vm
        &&& turns[11].callers[0].slots.len() == 0
        &&& turns[11].heap.free() == final(h).memory && turns[11].heap.balanced()
        &&& turns[11].heap.valid() && turns[11].heap.kind() == 0
        &&& turns[11].heap.active() <= w[8].heap.active() + 7
        &&& entry.active.id == names && entry.active.vm == turns[11].vm
        &&& entry.active.slots == turns[11].slots
        &&& values(entry.active.slots) == seq![0u64]
        &&& entry.callers.len() == 1 && entry.callers[0].id == main && entry.callers[0].vm == turns[10].vm
        &&& entry.callers[0].slots == turns[10].slots
        &&& ({
            let caller = RowPoint { active: entry.callers[0], callers: Seq::empty(),
                heaps: entry.heaps, files: entry.files };
            &&& caller.call(fs, entry) && render::entry_done(fs, compiler@, files, caller, entry)
        })
        &&& entry.heaps.last().words() == turns[11].heap.words() && entry.heaps.last().valid()
        &&& entry.heaps.len() > 0 && entry.heaps.last().used() <= heaps.last().used() + 7
        &&& crate::mode_heap::covered(&entry.heaps.last(), &turns[11].heap)
        &&& pushed.stack == seq![1u64] && pushed.fuel == 499999980
        &&& text.stack == seq![1u64, 6u64] && text.fuel == 499999979
        &&& text == binary::relay::h_projection(final(h))
        &&& final(h).fault == 0 && final(h).memory + 56 == old(h).memory
        &&& final(h).stack@ == text.stack && final(h).fuel == text.fuel
        &&& final(h).mode == old(h).mode && final(h).heap@.len() == 7
        &&& final(h).table == old(h).table
    }),
{
    proof {
        crate::front_guard::ordinary_names_code(fs, compiler@, main, names, renderer);
        binary::ordinary_names_sites(fs, compiler@, files, main, p, start, end, names);
    }
    let Ghost(steps) = binary::ordinary_names_read(h, compiler, start, end,
        Ghost((fs, files, main, p, names)), Ghost(w[8].heap));
    let ghost (pushed, text, heap) = steps;
    let ghost (a, _, r) = crate::front_guard::ordinary_names_push(fs, compiler@, w[8], heaps,
        pushed.stack.last(), pushed.fuel as usize);
    let ghost (b, caller, s) = crate::front_guard::ordinary_names_text(fs, compiler@, a, heaps,
        start, end, heap, text.stack.last(), text.fuel as usize);
    proof {
        assert(b.vm.frame == (crate::control::ReplayFrame { pc: 20, base: 0, depth: 1 }));
        assert(b.vm.stack.len() == 2 && b.id == main && b.callers.len() == 0);
        assert(values(b.vm.stack) =~= text.stack && b.vm.fuel == text.fuel);
        assert(caller.heaps.last().words() == b.heap.words());
    }
    let ghost (c, entry, t) = crate::front_guard::ordinary_names_call(fs, compiler@, b, caller.heaps, names);
    proof {
        assert(caller.active == (crate::front_guard::RowFrame { id: b.id, vm: b.vm, slots: b.slots }));
        assert(caller == (RowPoint { active: entry.callers[0], callers: Seq::empty(),
            heaps: entry.heaps, files: entry.files }));
        assert(caller.call(fs, entry));
        assert(caller.vm_step(fs, compiler@, entry));
        render::flow::prove_action(fs, compiler@, caller, entry);
        render::entry_done_proof(fs, compiler@, files, caller, entry);
        assert(values(entry.active.slots) =~= seq![0u64]);
    }
    let ghost (turns, answers) = crate::front_guard::ordinary_names_append(fs, compiler@, w, o,
        (a, r), (b, s), (c, t));
    Ghost((turns, answers, entry, pushed, text))
}

// The same native receiver and stored segment continue into op_names.
#[verifier::spinoff_prover]
fn ordinary_guard_through_names(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    program: &[procedure::Function], compiler: &[u8], main: usize, start: usize, end: usize,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>,
    Ghost(names): Ghost<usize>, Ghost(renderer): Ghost<usize>,
    Ghost(w): Ghost<Seq<ModeMachine>>, Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>,
    Ghost(heaps): Ghost<Seq<crate::buffer_rules::ReplayHeap>>, Ghost(before): Ghost<HStateProjection>,
) -> (out: Ghost<(Seq<ModeMachine>, Seq<crate::front_guard::ModeAnswer>, RowPoint)>)
    requires crate::front_guard::ordinary_second_turn(fs, compiler@, w, o),
        crate::front_guard::main_render_code(fs, compiler@, main, names, renderer),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        render::indexed(fs, compiler@, files),
        program@ == fs,
        binary::ordinary_guard_at(fs, compiler@, files, main, p),
        main < fs.len() && 20 < fs[main as int].code@.len() <= usize::MAX,
        fs[main as int].code@[8].kind == Kind::Op(27),
        fs[main as int].code@[9].kind == Kind::Local(crate::control::Local::Push(2)),
        fs[main as int].code@[9].depth == 1,
        fs[main as int].code@[10].kind == Kind::Op(10),
        fs[main as int].code@[11].kind == Kind::If(18),
        fs[main as int].code@[19].kind == (Kind::Text { start, end }),
        fs[main as int].code@[20].kind == Kind::Call(names),
        w[5].id == main && w[5].callers.len() == 0 && w[5].slots.len() == 0,
        w[5].vm.frame == (crate::control::ReplayFrame { pc: 9, base: 0, depth: 1 }),
        w[5].vm.stack == seq![ReplayWord { value: 0, origin: None }],
        w[5].vm.fuel == 499999987,
        w[5].segment.shaped() && *old(segment) == w[5].segment && old(segment).nodes().len() == 8,
        w[5].heap.kind() == 0 && w[5].heap.valid() && w[5].heap.balanced(),
        w[5].heap.active() + 337 <= 32_000_000,
        w[5].heap.words() == old(h).heap@ && w[5].heap.free() == old(h).memory,
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == w[5].heap.words(),
        crate::mode_heap::covered(&heaps.last(), &w[5].heap), heaps.last().used() + 337 <= 32_000_000,
        before == binary::relay::h_projection(old(h)), before.fault == 0,
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).stack@ == seq![0u64],
        old(h).fuel == w[5].vm.fuel && old(h).heap@.len() == 6 && old(h).memory >= 2696,
    ensures ({
        let (turns, answers, entry) = out@;
        &&& turns.len() == 115 && answers.len() == 114
        &&& turns.take(6) == w && answers.take(5) == o
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, 114)
        &&& turns[8].segment == *final(segment) && turns[114].segment == *final(segment)
        &&& final(segment).shaped() && final(segment).nodes().len() == 16
        &&& turns[114].id == main && turns[114].vm.frame.pc == 21
        &&& turns[114].vm.frame.base == 0 && turns[114].vm.frame.depth == 1
        &&& turns[114].heap.words() == final(h).heap@ && turns[114].heap.free() == final(h).memory
        &&& turns[114].heap.kind() == 0 && turns[114].heap.valid() && turns[114].heap.balanced()
        &&& turns[114].heap.size() == 41 && turns[114].heap.active() <= 32_000_000
        &&& turns[114].vm.stack == seq![expansion::lit(1), expansion::lit(6), expansion::lit(7)]
        &&& turns[114].slots.len() == 0 && turns[114].callers.len() == 0
        &&& turns[114].vm.fuel == final(h).fuel && values(turns[114].vm.stack) == final(h).stack@
        &&& final(h).mode == 0 && final(h).table == 0 && final(h).stack@ == seq![1u64, 6u64, 7u64]
        &&& entry.active.id == main && entry.active.vm == turns[114].vm
        &&& entry.active.slots == turns[114].slots && entry.callers.len() == 0
        &&& crate::front_guard::op_names_table(entry.heaps.last(), 7)
        &&& entry.heaps.len() > 0 && entry.heaps.last().used() <= 32_000_000
        &&& entry.heaps.last().words() == turns[114].heap.words()
        &&& crate::mode_heap::covered(&entry.heaps.last(), &turns[114].heap)
        &&& final(h).fault == 0 && final(h).fuel == 499999810
    }),
{
    let Ghost(guard) = ordinary_second_guard_continue(h, segment,
        Ghost(fs), Ghost(compiler@), Ghost(files), Ghost(p), Ghost(w), Ghost(o), Ghost(heaps), Ghost(before));
    let ghost (taken, turns, answers) = guard.0;
    proof {
        binary::ordinary_second_guard_sites(fs, compiler@, files, main, p);
        assert(turns[8].vm.frame == (crate::control::ReplayFrame { pc: 18, base: 0, depth: 1 }));
        assert(turns[8].heap == w[5].heap);
        assert(taken.active.vm.fuel == h.fuel && h.stack@.len() == 0);
        assert(old(h).env(h) && h.heap@ == old(h).heap@);
    }
    let Ghost(next) = ordinary_names_entry_model(h, compiler, start, end,
        Ghost(fs), Ghost(files), Ghost(p), Ghost(main), Ghost(names), Ghost(renderer),
        Ghost(turns), Ghost(answers), Ghost(heaps));
    let ghost (continued, results, entered, _, _) = next;
    proof {
        crate::front_guard::ordinary_table_code(fs, compiler@, main, names, renderer);
        assert(render::has_positions(fs, compiler@, files, names));
    }
    let ghost p = choose |p: render::Positions| #[trigger] p.located(fs, compiler@, names, files);
    let callee = match program[main].code[20].kind {
        Kind::Call(id) => id,
        _ => { assert(false); 0 },
    };
    let mut slot = 0u64;
    let Ghost(table) = ordinary_table_model(h, &mut slot, compiler, Ghost(fs), Ghost(files),
        Ghost(main), Ghost(names), Ghost(renderer), Ghost(p), Ghost(continued), Ghost(results), Ghost(entered));
    let ghost (w, o, pc2, _, _) = table;
    proof {
        binary::ordinary_table_sites(fs, compiler@, files, names, p);
        render::flow::follow(p, fs, compiler@, files, names, 1, 2);
    }
    let Ghost(filled) = ordinary_names_fill(h, slot, &program[callee].code, compiler,
        Ghost(fs), Ghost(files), Ghost(main), Ghost(names), Ghost(renderer), Ghost(p), Ghost(w), Ghost(o), Ghost(pc2));
    let ghost (before_return, replies, pc101) = filled;
    let Ghost(returned) = ordinary_names_finish(h, slot, compiler, Ghost(fs), Ghost(files),
        Ghost(main), Ghost(names), Ghost(renderer), Ghost(p), Ghost(before_return), Ghost(replies), Ghost(pc101.heaps));
    proof {
        assert(returned.0.take(6) =~= turns.take(6) && returned.1.take(5) =~= answers.take(5));
        assert(returned.0[8] == turns[8]);
        assert(returned.0[112] == before_return[112] && returned.0[114].segment == w[13].segment);
    }
    Ghost(returned)
}

closed spec fn ordinary_name_contents(z: crate::buffer_rules::ReplayHeap, i: int) -> bool {
    &&& z.valid() && z.words().len() == 8+i && z.words()[7]@.len() == i
    &&& forall |j: int| 0 <= j < i ==> (#[trigger] z.words()[7]@[j]) == 8+j
        && crate::front_guard::token_bytes(&z, (8+j) as u64, crate::business_verdict::names()[j])
}

#[verifier::spinoff_prover]
proof fn ordinary_name_contents_append(
    before: crate::buffer_rules::ReplayHeap, after: crate::buffer_rules::ReplayHeap, i: int,
)
    requires 0 <= i < 33, ordinary_name_contents(before, i), after.valid(),
        after.words().len() == 9+i, after.words()[7]@ == before.words()[7]@.push((8+i) as u64),
        after.words()[8+i]@ == crate::front_guard::ascii_column(crate::business_verdict::names()[i]),
        forall |j: int| 0 <= j < i ==> #[trigger] after.words()[8+j] == before.words()[8+j],
    ensures ordinary_name_contents(after, i+1),
{
    reveal(ordinary_name_contents);
    let spelling = crate::business_verdict::names()[i];
    crate::business_input::mnemonic_at(i);
    assert(crate::front_guard::token_bytes(&after, (8+i) as u64, spelling));
    assert forall |j: int| 0 <= j < i+1 implies (#[trigger] after.words()[7]@[j]) == 8+j
        && crate::front_guard::token_bytes(&after, (8+j) as u64, crate::business_verdict::names()[j]) by {
        if j < i {
            assert(before.words()[7]@[j] == 8+j);
            assert(crate::front_guard::token_bytes(&before, (8+j) as u64, crate::business_verdict::names()[j]));
            assert(after.words()[8+j] == before.words()[8+j]);
        }
    }
}

// Run the literal regions selected by the decoded names function. Each
// iteration records the states returned by the same physical receiver.
#[verifier::spinoff_prover]
fn ordinary_names_fill(
    h: &mut H, slot: u64, code: &[procedure::Instruction], compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(main): Ghost<usize>, Ghost(names): Ghost<usize>, Ghost(renderer): Ghost<usize>,
    Ghost(p): Ghost<render::Positions>,
    Ghost(initial): Ghost<Seq<ModeMachine>>, Ghost(replies): Ghost<Seq<crate::front_guard::ModeAnswer>>,
    Ghost(entry): Ghost<RowPoint>,
) -> (out: Ghost<(Seq<ModeMachine>, Seq<crate::front_guard::ModeAnswer>, RowPoint)>)
    requires crate::front_guard::main_render_code(fs, compiler@, main, names, renderer),
        procedure::valid_program(fs, procedure::PRIMITIVES@), names < fs.len(),
        code@ == fs[names as int].code@ && code@.len() == 103,
        p.located(fs, compiler@, names, files), p.at[2].live,
        initial.len() == 14 && replies.len() == 13,
        crate::front_guard::ordinary_after_second_mode(fs, compiler@, initial, replies, 5, 13),
        slot == 7 && old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@ == seq![1u64, 6u64] && old(h).fuel == 499999976 && old(h).memory >= 2640,
        ({
            let a = initial[13];
            &&& a.id == names && a.vm.frame == (crate::control::ReplayFrame { pc: 2, base: 2, depth: 2 })
            &&& a.vm.stack.len() == 2 && values(a.vm.stack) == old(h).stack@ && a.vm.fuel == old(h).fuel
            &&& a.slots == seq![ReplayWord { value: slot, origin: None }]
            &&& a.segment.shaped() && a.heap.kind() == 0 && a.heap.valid() && a.heap.balanced()
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.heap.size() == 8 && a.heap.words()[7]@.len() == 0
            &&& a.heap.active() + 330 <= 32_000_000
            &&& a.callers.len() == 1 && a.callers[0].id == main
            &&& a.callers[0].vm.frame == (crate::control::ReplayFrame { pc: 20, base: 0, depth: 1 })
            &&& entry.heaps.len() > 0 && entry.heaps.last().valid()
            &&& entry.heaps.last().words() == a.heap.words() && entry.heaps.last().used() + 330 <= 32_000_000
            &&& crate::mode_heap::covered(&entry.heaps.last(), &a.heap)
        }),
    ensures ({
        let (w, o, row) = out@;
        let a = w[112];
        &&& w.len() == 113 && o.len() == 112 && w.take(14) == initial && o.take(13) == replies
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, 112)
        &&& a.id == names && a.vm.frame == (crate::control::ReplayFrame { pc: 101, base: 2, depth: 2 })
        &&& a.vm.stack == initial[13].vm.stack && values(a.vm.stack) == final(h).stack@
        &&& a.vm.stack.len() == 2
        &&& a.vm.fuel == final(h).fuel && final(h).fuel == 499999811
        &&& a.slots == initial[13].slots && a.callers == initial[13].callers
        &&& a.segment == initial[13].segment && a.heap.kind() == 0
        &&& a.heap.valid() && a.heap.balanced() && a.heap.size() == 41
        &&& a.heap.active() <= 32_000_000
        &&& a.heap.words() == final(h).heap@ && a.heap.free() == final(h).memory
        &&& row.heaps.len() > 0 && row.heaps.last().words() == a.heap.words()
        &&& crate::front_guard::op_names_table(row.heaps.last(), slot as int)
        &&& row.heaps.last().used() <= 32_000_000
        &&& crate::mode_heap::covered(&row.heaps.last(), &a.heap)
        &&& p.at[101].live && final(h).fault == 0 && final(h).stack@ == seq![1u64, 6u64]
        &&& final(h).mode == 0 && final(h).table == 0
    }),
{
    hide(ordinary_name_contents);
    let mut i = 0usize;
    let ghost mut w = initial;
    let ghost mut o = replies;
    let ghost mut row = entry;
    proof {
        reveal(ordinary_name_contents);
        assert(ordinary_name_contents(row.heaps.last(), 0));
    }
    while i < 33
        invariant
            crate::front_guard::main_render_code(fs, compiler@, main, names, renderer),
            procedure::valid_program(fs, procedure::PRIMITIVES@),
            names < fs.len() && code@ == fs[names as int].code@ && code@.len() == 103,
            p.located(fs, compiler@, names, files),
            initial.len() == 14 && replies.len() == 13,
            initial[13].vm.stack.len() == 2 && initial[13].segment.shaped(),
            initial[13].slots == seq![ReplayWord { value: slot, origin: None }],
            0 <= i <= 33, slot == 7, p.at[2 + 3*(i as int)].live,
            w.len() == 14 + 3*i && o.len() == 13 + 3*i,
            w.take(14) == initial && o.take(13) == replies,
            crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, 13 + 3*i),
            h.mode == 0 && h.table == 0 && h.fault == 0 && h.stack@ == seq![1u64, 6u64],
            h.fuel + 5*i == 499999976 && h.memory >= 80*(33-i),
            ({
                let a = w[13 + 3*(i as int)];
                let z = row.heaps.last();
                &&& a.id == names && a.vm.frame == (crate::control::ReplayFrame {
                    pc: (2+3*i) as usize, base: 2, depth: 2
                })
                &&& a.vm.stack == initial[13].vm.stack && values(a.vm.stack) == h.stack@ && a.vm.fuel == h.fuel
                &&& a.slots == initial[13].slots && a.callers == initial[13].callers
                &&& a.segment == initial[13].segment && a.heap.kind() == 0 && a.heap.valid() && a.heap.balanced()
                &&& a.heap.words() == h.heap@ && a.heap.free() == h.memory
                &&& a.heap.size() == 8 + i && z.words()[7]@.len() == i
                &&& a.heap.active() + 10*(33-i) <= 32_000_000
                &&& row.heaps.len() > 0 && z.valid() && z.words() == a.heap.words()
                &&& crate::mode_heap::covered(&z, &a.heap)
                &&& z.used() + 10*(33-i) <= 32_000_000
                &&& ordinary_name_contents(z, i as int)
            }),
        decreases 33 - i,
    {
        proof { crate::front_guard::ordinary_name_cell_at(fs, compiler@, main, names, renderer, i as int); }
        let pc = 2 + 3*i;
        let (start, end) = match code[pc + 1].kind {
            Kind::Text { start, end } => (start, end),
            _ => { assert(false); (0, 0) },
        };
        let ghost before = w[13 + 3*(i as int)];
        let ghost prev = row.heaps.last();
        let Ghost(physical) = binary::ordinary_name_cell_read(h, compiler, start, end, slot,
            Ghost((fs, files, names, p, pc as int)), Ghost(before.heap));
        let ghost (get, text, added, appended) = physical;
        let ghost next = crate::front_guard::ordinary_name_cell_iteration(fs, compiler@, main, names,
            renderer, i as int, w, o, row.heaps, start, end, (get.stack@, get.fuel), (text.stack@, text.fuel),
            (h.stack@, h.fuel), added, appended);
        proof {
            render::flow::follow(p, fs, compiler@, files, names, pc as int, pc as int + 1);
            render::flow::follow(p, fs, compiler@, files, names, pc as int + 1, pc as int + 2);
            render::flow::follow(p, fs, compiler@, files, names, pc as int + 2, pc as int + 3);
            let z = next.2[3].heaps.last();
            assert forall |j: int| 0 <= j < i implies #[trigger] z.words()[8+j] == prev.words()[8+j] by {
                assert(8+j != 7 && 8+j < 8+i);
                assert(z.words()[8+j] == before.heap.words()[8+j]);
            }
            ordinary_name_contents_append(prev, z, i as int);
            assert(next.0.take(14) =~= initial && next.1.take(13) =~= replies);
            w = next.0;
            o = next.1;
            row = next.2[3];
        }
        i += 1;
    }
    proof {
        reveal(ordinary_name_contents);
        assert(crate::front_guard::op_names_table(row.heaps.last(), slot as int));
    }
    Ghost((w, o, row))
}

// Get(0) returns the stored handle. Finish resumes the original caller
// without a second host operation or a fresh projection of the table.
#[verifier::spinoff_prover]
fn ordinary_names_finish(
    h: &mut H, slot: u64, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(main): Ghost<usize>, Ghost(names): Ghost<usize>, Ghost(renderer): Ghost<usize>,
    Ghost(p): Ghost<render::Positions>,
    Ghost(w): Ghost<Seq<ModeMachine>>, Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>,
    Ghost(heaps): Ghost<Seq<crate::buffer_rules::ReplayHeap>>,
) -> (out: Ghost<(Seq<ModeMachine>, Seq<crate::front_guard::ModeAnswer>, RowPoint)>)
    requires crate::front_guard::main_render_code(fs, compiler@, main, names, renderer),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        w.len() == 113 && o.len() == 112,
        crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, 112),
        p.located(fs, compiler@, names, files), p.at[101].live,
        slot == 7 && old(h).fault == 0 && old(h).stack@ == seq![1u64, 6u64],
        old(h).fuel == 499999811,
        ({
            let a = w[112];
            &&& a.id == names && a.vm.frame == (crate::control::ReplayFrame { pc: 101, base: 2, depth: 2 })
            &&& a.vm.stack.len() == 2 && values(a.vm.stack) == old(h).stack@ && a.vm.fuel == old(h).fuel
            &&& a.slots == seq![ReplayWord { value: slot, origin: None }]
            &&& a.segment.shaped() && a.heap.kind() == 0 && a.heap.words() == old(h).heap@
            &&& a.heap.free() == old(h).memory
            &&& a.callers.len() == 1 && a.callers[0].id == main
            &&& a.callers[0].vm.frame == (crate::control::ReplayFrame { pc: 20, base: 0, depth: 1 })
            &&& heaps.len() > 0 && heaps.last().words() == a.heap.words()
            &&& crate::front_guard::op_names_table(heaps.last(), slot as int)
        }),
    ensures ({
        let (turns, answers, row) = out@;
        let c = turns[114];
        &&& turns.len() == 115 && answers.len() == 114 && turns.take(113) == w && answers.take(112) == o
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, 114)
        &&& turns[113].id == names && turns[113].vm.frame.pc == 102
        &&& c.id == main && c.vm.frame == (crate::control::ReplayFrame { pc: 21, base: 0, depth: 1 })
        &&& c.callers.len() == 0
        &&& c.heap == w[112].heap && c.segment == w[112].segment && c.files == w[112].files
        &&& c.slots == w[112].callers[0].slots && c.vm.stack == w[112].vm.stack.push(w[112].slots[0])
        &&& row.active.id == main && row.active.vm == c.vm && row.heaps == heaps
        &&& row.active.slots == c.slots && row.callers.len() == 0
        &&& crate::front_guard::op_names_table(row.heaps.last(), slot as int)
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0
        &&& final(h).stack@ == seq![1u64, 6u64, 7u64] && values(c.vm.stack) == final(h).stack@
        &&& c.vm.fuel == final(h).fuel && final(h).fuel == 499999810
    }),
{
    proof { crate::front_guard::ordinary_names_exit_code(fs, compiler@, main, names, renderer); }
    binary::ordinary_names_last_read(h, slot, Ghost((fs, compiler@, files, names, p)));
    let ghost (b, c, answer, row) = crate::front_guard::ordinary_names_resume(fs, compiler@, main, names,
        renderer, w[112], heaps, slot, h.fuel as usize);
    let ghost (turns, answers) = crate::front_guard::ordinary_names_resume_prefix(fs, compiler@,
        w, o, b, c, answer);
    proof {
        assert(h.stack@ =~= seq![1u64, 6u64, 7u64]);
        assert(values(c.vm.stack) =~= h.stack@);
    }
    Ghost((turns, answers, row))
}

// Consume the original callee entry and carry its handle into the first
// local. The same H has the two suspended caller words throughout.
#[verifier::spinoff_prover]
fn ordinary_table_model(
    h: &mut H, slot: &mut u64, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(main): Ghost<usize>, Ghost(names): Ghost<usize>, Ghost(renderer): Ghost<usize>,
    Ghost(p): Ghost<render::Positions>,
    Ghost(w): Ghost<Seq<ModeMachine>>, Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>,
    Ghost(entry): Ghost<RowPoint>,
) -> (out: Ghost<(Seq<ModeMachine>, Seq<crate::front_guard::ModeAnswer>, RowPoint,
    HStateProjection, HStateProjection)>)
    requires w.len() == 12 && o.len() == 11,
        crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, 11),
        crate::front_guard::main_render_code(fs, compiler@, main, names, renderer),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        render::indexed(fs, compiler@, files),
        p.located(fs, compiler@, names, files),
        w[11].id == names && w[11].vm.frame == (crate::control::ReplayFrame { pc: 0, base: 2, depth: 2 }),
        w[11].vm.stack.len() == 2 && values(w[11].vm.stack) == old(h).stack@,
        w[11].vm.fuel == old(h).fuel && w[11].slots == seq![ReplayWord { value: 0, origin: None }],
        w[11].segment.shaped() && w[11].heap.valid() && w[11].heap.balanced() && w[11].heap.kind() == 0,
        w[11].heap.active() <= 32_000_000 && w[11].heap.words() == old(h).heap@,
        w[11].heap.free() == old(h).memory,
        entry.active.id == names && entry.active.vm == w[11].vm && entry.active.slots == w[11].slots,
        entry.heaps.len() > 0 && entry.heaps.last().valid() && entry.heaps.last().words() == w[11].heap.words(),
        crate::mode_heap::covered(&entry.heaps.last(), &w[11].heap),
        entry.heaps.last().used() <= 32_000_000,
        old(h).mode == 0 && old(h).fault == 0 && old(h).stack@ == seq![1u64, 6u64],
        old(h).fuel == 499999979 && old(h).heap@.len() == 7 && *old(slot) == 0,
    ensures ({
        let (turns, answers, q, opened, saved) = out@;
        &&& turns.len() == 14 && answers.len() == 13 && turns.take(12) == w && answers.take(11) == o
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, 13)
        &&& answers[11].told is Moved && answers[12].told is Moved
        &&& answers[11].fault is None && answers[12].fault is None
        &&& turns[12].vm.frame == (crate::control::ReplayFrame { pc: 1, ..w[11].vm.frame })
        &&& turns[13].vm.frame == (crate::control::ReplayFrame { pc: 2, ..w[11].vm.frame })
        &&& turns[12].vm.stack == w[11].vm.stack.push(ReplayWord { value: 7, origin: None })
        &&& turns[13].vm.stack == w[11].vm.stack && turns[12].slots == w[11].slots
        &&& turns[13].slots == seq![ReplayWord { value: *final(slot), origin: None }]
        &&& *final(slot) == 7 && turns[13].id == names
        &&& turns[12].segment == w[11].segment && turns[13].segment == w[11].segment
        &&& turns[12].callers == w[11].callers && turns[13].callers == w[11].callers
        &&& turns[12].heap == turns[13].heap && turns[13].heap.words() == final(h).heap@
        &&& turns[13].heap.words().len() == 8 && turns[13].heap.words()[7]@.len() == 0
        &&& turns[13].heap.valid() && turns[13].heap.balanced() && turns[13].heap.kind() == 0
        &&& turns[13].heap.free() == old(h).memory && turns[13].heap.active() == w[11].heap.active()
        &&& q.active.id == names && q.active.slots == turns[13].slots && q.active.vm == turns[13].vm
        &&& q.heaps.last().valid() && q.heaps.last().words() == turns[13].heap.words()
        &&& q.heaps.len() > 0
        &&& q.heaps.last().used() == entry.heaps.last().used()
        &&& crate::mode_heap::covered(&q.heaps.last(), &turns[13].heap)
        &&& opened.stack == seq![1u64, 6u64, 7u64] && opened.fuel == 499999977
        &&& saved.stack == seq![1u64, 6u64] && saved.fuel == 499999976
        &&& saved == binary::relay::h_projection(final(h))
        &&& saved.heap == binary::relay::h_projection(old(h)).heap.push(Seq::empty())
        &&& final(h).memory == old(h).memory && final(h).fault == 0
        &&& final(h).stack@ == saved.stack && final(h).fuel == saved.fuel
        &&& turns[13].vm.fuel == final(h).fuel && values(turns[13].vm.stack) == final(h).stack@
        &&& final(h).mode == 0
        &&& final(h).table == old(h).table
    }),
{
    proof { crate::front_guard::ordinary_table_code(fs, compiler@, main, names, renderer); }
    proof { binary::ordinary_table_sites(fs, compiler@, files, names, p); }
    let Ghost(steps) = binary::ordinary_table_read(h, slot, Ghost((fs, compiler@, files, names, p)),
        Ghost(w[11].heap));
    let ghost (opened, saved, heap) = steps;
    let ghost (a, point, r) = crate::front_guard::ordinary_table_open(fs, compiler@, w[11], entry.heaps,
        heap, opened.stack.last(), opened.fuel as usize);
    let ghost (b, q, s) = crate::front_guard::ordinary_table_set(fs, compiler@, a, point.heaps,
        *slot, saved.fuel as usize);
    let ghost (turns, answers) = crate::front_guard::ordinary_table_append(fs, compiler@, w, o,
        (a, r), (b, s));
    proof {
        let input = w[11];
        assert(turns[12] == a && turns[13] == b);
        assert(answers[11] == r && answers[12] == s);
        assert(answers[11].told is Moved && answers[12].told is Moved);
        assert(answers[11].fault is None && answers[12].fault is None);
        assert(crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, 13));
        assert(a == (ModeMachine { vm: point.active.vm, heap, ..input }));
        assert(b == (ModeMachine { vm: q.active.vm, slots: q.active.slots, ..a }));
        assert(a.vm.frame == (crate::control::ReplayFrame { pc: 1, ..input.vm.frame }));
        assert(b.vm.frame == (crate::control::ReplayFrame { pc: 2, ..input.vm.frame }));
        assert(opened.stack.last() == 7 && *slot == 7);
        assert(a.vm.stack == input.vm.stack.push(ReplayWord { value: 7, origin: None }));
        assert(b.slots == seq![ReplayWord { value: *slot, origin: None }]);
        assert(a.slots == input.slots && b.id == names);
        assert(b.vm.stack =~= input.vm.stack);
        assert(a.segment == input.segment && b.segment == a.segment);
        assert(a.callers == input.callers && b.callers == a.callers);
        assert(b.heap == heap && heap.active() == input.heap.active());
        assert(heap.words().len() == 8 && heap.words()[7]@.len() == 0);
        assert(heap.valid() && heap.balanced() && heap.kind() == 0);
        assert(heap.words() == h.heap@ && heap.free() == old(h).memory);
        assert(q.active.id == names && q.active.slots == b.slots && q.active.vm == b.vm);
        assert(q.heaps == point.heaps && q.heaps.last().used() == entry.heaps.last().used());
        assert(q.heaps.last().valid() && q.heaps.last().words() == b.heap.words());
        assert(crate::mode_heap::covered(&q.heaps.last(), &b.heap));
        assert(opened.stack == seq![1u64, 6u64, 7u64] && opened.fuel == 499999977);
        assert(saved.stack == seq![1u64, 6u64] && saved.fuel == 499999976);
        assert(saved == binary::relay::h_projection(h));
        assert(saved.heap == binary::relay::h_projection(old(h)).heap.push(Seq::empty()));
        assert(h.memory == old(h).memory && h.fault == 0);
        assert(h.stack@ == saved.stack && h.fuel == saved.fuel);
    }
    Ghost((turns, answers, q, opened, saved))
}

// The physical entries return just the written argument prefix. The
// rest of each decoded function's zeroed locals are still untouched.
closed spec fn ordinary_call_slots(args: Seq<u64>, count: nat) -> Seq<u64> {
    Seq::new(count, |i: int| if i < args.len() { args[i] } else { 0u64 })
}

#[verifier::spinoff_prover]
fn ordinary_render_call_model(
    h: &mut H, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(main): Ghost<usize>, Ghost(names): Ghost<usize>, Ghost(renderer): Ghost<usize>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>,
    Ghost(w): Ghost<Seq<ModeMachine>>, Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>,
    Ghost(entry): Ghost<RowPoint>,
) -> (out: ([u64; 4], Ghost<(Seq<ModeMachine>, Seq<crate::front_guard::ModeAnswer>, RowPoint)>))
    requires crate::front_guard::main_render_code(fs, compiler@, main, names, renderer),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        p.located(fs, compiler@, main, files), p.at[21].live,
        q.located(fs, compiler@, renderer, files),
        w.len() == 115 && o.len() == 114,
        crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, 114),
        old(h).fault == 0 && old(h).mode == 0 && old(h).table == 0,
        old(h).stack@ == seq![1u64, 6u64, 7u64] && old(h).fuel == 499999810,
        ({
            let a = w[114];
            &&& a.id == main && a.vm.frame == (crate::control::ReplayFrame { pc: 21, base: 0, depth: 1 })
            &&& a.vm.stack == seq![expansion::lit(1), expansion::lit(6), expansion::lit(7)]
            &&& a.vm.fuel == old(h).fuel && a.slots.len() == 0 && a.callers.len() == 0
            &&& a.segment.shaped() && a.heap.kind() == 0 && a.heap.valid() && a.heap.balanced()
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.heap.size() == 41 && a.heap.active() <= 32_000_000
            &&& entry.heaps.len() > 0 && entry.heaps.last().words() == a.heap.words()
            &&& crate::mode_heap::covered(&entry.heaps.last(), &a.heap)
            &&& crate::front_guard::op_names_table(entry.heaps.last(), 7)
        }),
    ensures ({
        let (slots, result) = out;
        let (turns, answers, row) = result@;
        let a = turns[115];
        let b = turns[116];
        &&& turns.len() == 117 && answers.len() == 116 && turns.take(115) == w && answers.take(114) == o
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, 116)
        &&& slots@ == seq![1u64, 6u64, 7u64, 41u64]
        &&& b.id == renderer && b.vm.frame == (crate::control::ReplayFrame { pc: 0, base: 0, depth: 2 })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel && b.vm.fuel == 499999804
        &&& b.segment == w[114].segment && b.files == w[114].files
        &&& b.slots.len() == 12 && b.slots.take(4) == a.vm.stack && values(b.slots) == ordinary_call_slots(slots@, 12)
        &&& a.vm.stack == seq![expansion::lit(1), expansion::lit(6), expansion::lit(7), expansion::lit(41)]
        &&& b.callers.len() == 1 && b.callers[0].id == main && a.id == main
        &&& b.callers[0].vm == a.vm && b.callers[0].slots == a.slots
        &&& b.heap.kind() == 0 && b.heap.valid() && b.heap.balanced() && b.heap.active() <= 32_000_000
        &&& b.heap.size() == 42 && b.heap.words() == final(h).heap@ && b.heap.free() == final(h).memory
        &&& row.active.id == renderer && row.active.vm == b.vm && row.active.slots == b.slots
        &&& row.heaps.len() > 0 && row.heaps.last().words() == b.heap.words()
        &&& crate::mode_heap::covered(&row.heaps.last(), &b.heap) && crate::front_guard::op_names_table(row.heaps.last(), 7)
        &&& final(h).fault == 0 && final(h).mode == 0 && final(h).table == 0 && final(h).stack@.len() == 0
    }),
{
    proof { crate::front_guard::ordinary_launch_tail_code(fs, compiler@, main, names, renderer); }
    let ghost before = *h;
    let (slots, Ghost(opened)) = binary::ordinary_render_arguments(h,
        Ghost((fs, compiler@, files, main, renderer, p, q)));
    let ghost heap = binary::ordinary_tail_open_heap(&before, &opened, w[114].heap);
    let ghost words = ordinary_call_slots(slots@, 12);
    proof {
        assert(slots@ =~= seq![1u64, 6u64, 7u64, 41u64]);
        assert(words =~= seq![1u64, 6u64, 7u64, 41u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64]);
        assert(values(w[114].vm.stack) =~= before.stack@);
        assert(opened.stack@ =~= before.stack@.push(41));
    }
    let ghost result = crate::front_guard::ordinary_launch_tail_render(fs, compiler@, main, names, renderer,
        w, o, entry.heaps, (opened.stack@, opened.fuel), (h.stack@, h.fuel), words, heap);
    (slots, Ghost(result))
}

#[verifier::spinoff_prover]
fn ordinary_parse_call_model(
    h: &mut H, compiler: &[u8], render_slots: &[u64; 4],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(renderer): Ghost<usize>, Ghost(parse): Ghost<usize>, Ghost(parent): Ghost<usize>, Ghost(pc): Ghost<int>,
    Ghost(line): Ghost<usize>, Ghost(fields): Ghost<usize>, Ghost(row): Ghost<usize>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>,
    Ghost(w): Ghost<Seq<ModeMachine>>, Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>,
    Ghost(entry): Ghost<RowPoint>,
) -> (out: Ghost<(Seq<ModeMachine>, Seq<crate::front_guard::ModeAnswer>, RowPoint)>)
    requires crate::front_guard::render_rows(fs, parse, renderer, parent, pc),
        crate::front_guard::field_sites(fs, parse, line, fields, row),
        procedure::valid_program(fs, procedure::PRIMITIVES@), parse < renderer < fs.len(),
        fs[renderer as int].code@.len() <= usize::MAX && fs[parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, renderer, files) && p.at[0].live,
        q.located(fs, compiler@, parse, files) && q.at[0].live,
        w.len() == 117 && o.len() == 116,
        crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, 116),
        render_slots@ == seq![1u64, 6u64, 7u64, 41u64],
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).fuel == 499999804,
        ({
            let a = w[116];
            let caller = w[115];
            &&& a.id == renderer && a.vm.frame == (crate::control::ReplayFrame { pc: 0, base: 0, depth: 2 })
            &&& a.vm.stack.len() == 0 && a.vm.fuel == old(h).fuel
            &&& a.slots.len() == 12 && a.slots.take(4) == caller.vm.stack
            &&& caller.vm.stack == seq![expansion::lit(1), expansion::lit(6), expansion::lit(7), expansion::lit(41)]
            &&& a.callers.len() == 1 && a.callers[0].id == caller.id
            &&& a.callers[0].vm == caller.vm && a.callers[0].slots == caller.slots
            &&& a.segment.shaped() && a.heap.valid() && a.heap.balanced() && a.heap.kind() == 0
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.heap.size() == 42 && a.heap.active() <= 32_000_000
            &&& entry.heaps.len() > 0 && entry.heaps.last().words() == a.heap.words()
            &&& crate::mode_heap::covered(&entry.heaps.last(), &a.heap)
            &&& crate::front_guard::op_names_table(entry.heaps.last(), 7)
        }),
    ensures ({
        let (turns, answers, point) = out@;
        let a = turns[120];
        &&& turns.len() == 121 && answers.len() == 120 && turns.take(117) == w && answers.take(116) == o
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, 120)
        &&& a.id == parse && a.vm.frame == (crate::control::ReplayFrame { pc: 1, base: 0, depth: 3 })
        &&& a.vm.stack == seq![expansion::lit(42)] && a.vm.fuel == final(h).fuel
        &&& a.segment == w[116].segment && a.files == w[116].files
        &&& a.slots.len() == 8 && values(a.slots).take(2) == seq![1u64, 7u64]
        &&& a.slots[0].value == 1 && a.slots[3] == expansion::lit(0) && a.slots[4] == expansion::lit(0)
        &&& a.heap.kind() == 0 && a.heap.valid() && a.heap.balanced() && a.heap.words() == final(h).heap@
        &&& a.heap.free() == final(h).memory && a.heap.size() == 43 && a.heap.words()[42]@.len() == 0
        &&& point.active.id == parse && point.active.vm == a.vm && point.active.slots == a.slots
        &&& point.heaps.len() > 0 && point.heaps.last().words() == a.heap.words()
        &&& crate::mode_heap::covered(&point.heaps.last(), &a.heap) && crate::front_guard::op_names_table(point.heaps.last(), 7)
        &&& final(h).fault == 0 && final(h).mode == 0 && final(h).table == 0
        &&& final(h).stack@ == seq![42u64] && final(h).fuel == 499999798
    }),
{
    proof { crate::front_guard::ordinary_launch_tail_parse_code(fs, renderer, parse, parent, pc, line, fields, row); }
    let (args, Ghost(view)) = binary::ordinary_parse_arguments(h, render_slots,
        Ghost((fs, compiler@, files, renderer, parse, p, q)));
    let ghost (one, two, entered) = view;
    let ghost heap = binary::ordinary_tail_open_heap(&entered, h, w[116].heap);
    let ghost words = ordinary_call_slots(args@, 8);
    proof {
        assert(words =~= seq![1u64, 7u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64]);
        let waiting = w[116].callers;
        assert(waiting =~= seq![waiting[0]]);
    }
    let ghost result = crate::front_guard::ordinary_launch_tail_parse(fs, compiler@, renderer, parse,
        parent, pc, line, fields, row, w, o, entry.heaps,
        (one.stack@, one.fuel), (two.stack@, two.fuel), (entered.stack@, entered.fuel), (h.stack@, h.fuel),
        words, heap);
    proof {
        assert(values(result.0[120].slots).take(2) =~= seq![1u64, 7u64]);
        assert(values(result.0[120].slots)[0] == result.0[120].slots[0].value);
    }
    Ghost(result)
}

// Continue the same receiver at parse PC1. The index literal is read
// from the audited compiler graph while the business source stays in slot 1.
#[verifier::spinoff_prover]
fn ordinary_parse_init_model(
    h: &mut H, program: &[procedure::Function], compiler: &[u8], parse: usize,
    Ghost(files): Ghost<render::Output>, Ghost(p): Ghost<render::Positions>,
    Ghost(line): Ghost<usize>, Ghost(fields): Ghost<usize>, Ghost(row): Ghost<usize>,
    Ghost(w): Ghost<Seq<ModeMachine>>, Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>,
    Ghost(path): Ghost<crate::front_guard::DrivePath>,
) -> (out: ([u64; 2], Ghost<(Seq<ModeMachine>, Seq<crate::front_guard::ModeAnswer>, crate::front_guard::DrivePath)>))
    requires crate::front_guard::field_sites(program@, parse, line, fields, row),
        crate::front_guard::lookup_index(program@, compiler@, parse),
        procedure::valid_program(program@, procedure::PRIMITIVES@),
        parse < program@.len() && 4 < program@[parse as int].code@.len() <= usize::MAX,
        render::indexed(program@, compiler@, files),
        p.located(program@, compiler@, parse, files),
        w.len() == 121 && o.len() == 120,
        crate::front_guard::ordinary_after_second_mode(program@, compiler@, w, o, 5, 120),
        path.v.len() == 121 && path.seg.len() == 121,
        crate::front_guard::mode_zero_parse_prefix(program@, compiler@, w, path),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@ == seq![42u64] && old(h).fuel == 499999798,
        ({
            let a = w[120];
            let tail = path.v.last().heaps;
            &&& a.id == parse && a.vm.frame == (crate::control::ReplayFrame { pc: 1, base: 0, depth: 3 })
            &&& a.vm.stack == seq![expansion::lit(42)] && a.vm.fuel == old(h).fuel && a.slots.len() == 8
            &&& a.slots[0].value == 1 && a.slots[3] == expansion::lit(0) && a.slots[4] == expansion::lit(0)
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.heap.kind() == 0 && a.heap.valid() && a.heap.balanced() && a.heap.size() == 43
            &&& a.segment.shaped() && path.seg.last() == a.segment
            &&& tail.len() > 0 && tail.last().valid() && tail.last().words() == a.heap.words()
            &&& crate::mode_heap::covered(&tail.last(), &a.heap) && tail.last().used() + 64 <= 32_000_000
            &&& a.heap.active() + 64 <= 32_000_000 && a.heap.free() >= 512
        }),
    ensures ({
        let (handles, result) = out;
        let (turns, answers, extended) = result@;
        let a = turns[125];
        &&& handles@ == seq![42u64, 43u64]
        &&& turns.len() == 126 && answers.len() == 125 && turns.take(121) == w && answers.take(120) == o
        &&& crate::front_guard::ordinary_after_second_mode(program@, compiler@, turns, answers, 5, 125)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.len() == 126 && extended.v.take(121) == path.v
        &&& extended.seg.len() == 126 && extended.seg.take(121) == path.seg
        &&& crate::front_guard::mode_zero_parse_prefix(program@, compiler@, turns, extended)
        &&& RowTrace::ordinary_shallower(extended.v, 122).index_of_first(true) == Some(2)
        &&& a.id == parse && a.vm.frame == (crate::control::ReplayFrame { pc: 4, base: 0, depth: 3 })
        &&& a.vm.stack.len() == 0
        &&& a.slots[2].value == handles[0] && a.slots[7].value == handles[1]
        &&& a.slots == w[120].slots.update(2, expansion::lit(handles[0])).update(7, expansion::lit(handles[1]))
        &&& a.slots.len() == 8 && a.slots[0].value == 1
        &&& a.slots[3] == expansion::lit(0) && a.slots[4] == expansion::lit(0)
        &&& a.segment == w[120].segment && a.callers == w[120].callers
        &&& a.heap.words() == final(h).heap@ && a.heap.free() == final(h).memory
        &&& a.heap.kind() == 0 && a.heap.valid() && a.heap.balanced() && a.heap.size() == 44
        &&& final(h).heap@[43]@.len() == 64
        &&& final(h).heap@[43]@ == ordinary_index_cells(program@, compiler@, parse)
        &&& forall |i: int| 0 <= i < 43 ==> #[trigger] final(h).heap@[i] == old(h).heap@[i]
        &&& p.at[4].live
        &&& extended.v.last().heaps.last().used() == path.v.last().heaps.last().used()+64
        &&& final(h).mode == 0 && final(h).table == 0
        &&& a.vm.fuel == final(h).fuel && final(h).fuel == 499999795
        &&& final(h).fault == 0 && final(h).stack@.len() == 0
    }),
{
    proof { crate::front_guard::ordinary_parse_index_call(program@, compiler@, parse, line, fields, row); }
    let function = match program[parse].code[2].kind {
        Kind::Call(id) => id,
        _ => { assert(false); 0 },
    };
    let ghost fs = program@;
    proof {
        crate::front_guard::ordinary_parse_init_code(fs, compiler@, parse, function, line, fields, row);
        assert(render::has_positions(fs, compiler@, files, function));
        render::flow::follow(p, fs, compiler@, files, parse, 0, 1);
    }
    let ghost child = choose |q: render::Positions| #[trigger] q.located(fs, compiler@, function, files);
    let (start, end) = match program[function].code[0].kind {
        Kind::Text { start, end } => (start, end),
        _ => { assert(false); (0, 0) },
    };
    let mut output = 0u64;
    let mut index = 0u64;
    let ghost before = *h;
    let Ghost(cuts) = binary::ordinary_parse_index(h, &mut output, &mut index, compiler, start, end,
        Ghost((fs, files, parse, function, p, child)));
    let ghost (stored, copied) = cuts;
    let ghost literal = compiler@.subrange(start as int, end as int);
    let ghost heap = {
        let heap = w[120].heap;
        crate::buffer_rules::byte_units();
        assert(literal.len() == 64 && copied.memory + 512 == before.memory);
        assert(copied.heap@.len() == 44);
        assert forall |j: int| 0 <= j < 43 implies #[trigger] copied.heap@[j] == before.heap@[j] by {
            assert(copied.heap@[j] == h.heap@[j]);
        }
        heap.ordinary_text_heap(copied.heap, copied.memory as usize, literal)
    };
    let ghost (turns, answers, point) = crate::front_guard::ordinary_parse_init(
        fs, compiler@, parse, function, line, fields, row, w, o, path.v.last().heaps, start, end,
        (stored.stack@, stored.fuel), (copied.stack@, copied.fuel), (h.stack@, h.fuel), output, index, heap);
    proof { assert(turns.take(121) == w); }
    let ghost extended = crate::front_guard::ordinary_parse_init_path(fs, compiler@, turns, path, point);
    proof {
        assert(extended.v.last() == point);
        assert(literal == crate::front_guard::lookup_index_payload(fs, compiler@, parse));
        assert(h.heap@[43]@ =~= ordinary_index_cells(fs, compiler@, parse));
    }
    ([output, index], Ghost((turns, answers, extended)))
}

type OrdinaryGuardRecords = (
    crate::front_guard::OrdinaryRecordedWrite,
    crate::front_guard::OrdinaryRecordedWrite,
    crate::front_guard::OrdinaryRecordedWrite,
);
type OrdinaryGuardSegments = (crate::scalar_closure::ReplaySegment, crate::scalar_closure::ReplaySegment);

// Record the three operations against the same replay segment, including each actual seal.
#[verifier::spinoff_prover]
fn ordinary_record_parse_guard(
    segment: &mut crate::scalar_closure::ReplaySegment, cursor: ReplayWord, length: u64,
) -> (out: Result<Ghost<(OrdinaryGuardSegments, OrdinaryGuardRecords)>, crate::scalar_closure::SealFault>)
    requires old(segment).shaped(), expansion::sourced(old(segment), cursor),
    ensures final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        old(segment).nodes().len()+16 <= crate::audit_rules::K5_ROWS ==> out.is_ok(),
        out.is_ok() ==> ({
            let ((compared, negated), (lt, eq, branch)) = out.unwrap()@;
            let test = expansion::Expansion::Numeric(11, cursor, expansion::lit(length));
            let negate = expansion::Expansion::Numeric(10, lt.1.0, expansion::lit(0));
            let decide = expansion::Expansion::Condition(eq.1.0);
            let less = if cursor.value < length { 1u64 } else { 0u64 };
            &&& expansion::transition(old(segment), &compared, test, Ok((lt.0, Some(lt.1))))
            &&& expansion::transition(&compared, &negated, negate, Ok((eq.0, Some(eq.1))))
            &&& expansion::transition(&negated, final(segment), decide, Ok((branch.0, Some(branch.1))))
            &&& compared.shaped() && negated.shaped()
            &&& lt.1.0.value == less && eq.1.0.value == (1-less) as u64 && branch.1.0.value == eq.1.0.value
            &&& old(segment).nodes().len()+16 <= crate::audit_rules::K5_ROWS ==> ({
                &&& lt.0.is_none() && eq.0.is_none() && branch.0.is_none()
                &&& expansion::emitted(old(segment), &compared, test, lt.1)
                &&& expansion::emitted(&compared, &negated, negate, eq.1)
                &&& expansion::emitted(&negated, final(segment), decide, branch.1)
                &&& compared.nodes().len() == old(segment).nodes().len()+8
                &&& negated.nodes().len() == compared.nodes().len()+5
                &&& final(segment).nodes().len() == negated.nodes().len()+3
            })
        }),
{
    let ghost start = *segment;
    let test = expansion::Expansion::Numeric(11, cursor, crate::control::literal(length));
    let receipt = segment.expand(test);
    let ghost compared = *segment;
    proof {
        if start.nodes().len()+16 <= crate::audit_rules::K5_ROWS {
            ordinary_guard_unsealed_rows(&start, &compared, test, receipt);
        }
    }
    let (lt_seal, lt) = receipt?;
    let lt = lt.unwrap();
    let negate = expansion::Expansion::Numeric(10, lt.0, crate::control::literal(0));
    let receipt = segment.expand(negate);
    let ghost negated = *segment;
    proof {
        if start.nodes().len()+16 <= crate::audit_rules::K5_ROWS {
            assert(compared.nodes().len() == start.nodes().len()+8);
            ordinary_guard_unsealed_rows(&compared, &negated, negate, receipt);
        }
        assert forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            implies expansion::sourced(segment, word) by {
            assert(expansion::sourced(&compared, word));
        }
    }
    let (eq_seal, eq) = receipt?;
    let eq = eq.unwrap();
    let decide = expansion::Expansion::Condition(eq.0);
    let receipt = segment.expand(decide);
    proof {
        if start.nodes().len()+16 <= crate::audit_rules::K5_ROWS {
            assert(negated.nodes().len() == compared.nodes().len()+5);
            ordinary_guard_unsealed_rows(&negated, segment, decide, receipt);
        }
        assert forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            implies expansion::sourced(segment, word) by {
            assert(expansion::sourced(&compared, word));
            assert(expansion::sourced(&negated, word));
        }
    }
    let (branch_seal, branch) = receipt?;
    Ok(Ghost(((compared, negated), ((lt_seal, lt), (eq_seal, eq), (branch_seal, branch.unwrap())))))
}

// Record the scalar instructions of the same physical loop guard.
#[verifier::spinoff_prover]
fn ordinary_parse_test_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, cursor: ReplayWord,
    Ghost(site): Ghost<(Seq<procedure::Function>, Seq<u8>, render::Output,
        usize, usize, render::Positions, render::Positions)>,
) -> (out: (bool, Ghost<((H, H, H, H, H),
    (crate::scalar_closure::ReplaySegment, crate::scalar_closure::ReplaySegment),
    OrdinaryGuardRecords)>))
    requires ({
        let (fs, bytes, files, parse, neg, p, q) = site;
        &&& parse < fs.len() && crate::front_guard::neg_code(fs, neg)
        &&& procedure::valid_program(fs, procedure::PRIMITIVES@)
        &&& 13 < fs[parse as int].code@.len() && p.located(fs, bytes, parse, files) && p.at[8].live
        &&& q.located(fs, bytes, neg, files) && q.at[0].live
        &&& fs[parse as int].code@[8].kind == Kind::Op(11)
        &&& fs[parse as int].code@[9].kind == Kind::Call(neg)
        &&& fs[parse as int].code@[10].kind == Kind::If(13)
    }),
    old(h).fault == 0 && old(h).mode == 0 && old(h).table == 0 && old(h).fuel >= 12,
    old(h).stack@ == seq![cursor.value, old(h).heap@[1]@.len() as u64],
    1 < old(h).heap@.len() && old(h).heap@[1]@.len() <= 524288,
    old(segment).shaped() && old(segment).nodes().len() + 16 <= crate::audit_rules::K5_ROWS,
    expansion::sourced(old(segment), cursor),
    ensures ({
        let (at_end, observation) = out;
        let (observed, stages, written) = observation@;
        let (lt, entered, read, zero, eq) = observed;
        let (compared, negated) = stages;
        let (less, equal, condition) = (written.0.1, written.1.1, written.2.1);
        let flags = if cursor.value < old(h).heap@[1]@.len() { (1u64, 0u64) } else { (0u64, 1u64) };
        &&& at_end == (flags.0 == 0)
        &&& lt.stack@ == seq![flags.0] && lt.fuel + 4 == old(h).fuel
        &&& entered.stack@.len() == 0 && entered.fuel + 1 == lt.fuel
        &&& read.stack@ == seq![flags.0] && read.fuel + 1 == entered.fuel
        &&& zero.stack@ == seq![flags.0, 0u64] && zero.fuel + 1 == read.fuel
        &&& eq.stack@ == seq![flags.1] && eq.fuel + 4 == zero.fuel
        &&& final(h).stack@.len() == 0 && final(h).fuel + 1 == eq.fuel
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0
        &&& expansion::emitted(old(segment), &compared,
            expansion::Expansion::Numeric(11, cursor, expansion::lit(old(h).heap@[1]@.len() as u64)), less)
        &&& expansion::emitted(&compared, &negated,
            expansion::Expansion::Numeric(10, less.0, expansion::lit(0)), equal)
        &&& expansion::emitted(&negated, final(segment), expansion::Expansion::Condition(equal.0), condition)
        &&& written.0.0.is_none() && written.1.0.is_none() && written.2.0.is_none()
        &&& expansion::transition(old(segment), &compared,
            expansion::Expansion::Numeric(11, cursor, expansion::lit(old(h).heap@[1]@.len() as u64)), Ok((written.0.0, Some(less))))
        &&& expansion::transition(&compared, &negated, expansion::Expansion::Numeric(10, less.0, expansion::lit(0)),
            Ok((written.1.0, Some(equal))))
        &&& expansion::transition(&negated, final(segment), expansion::Expansion::Condition(equal.0),
            Ok((written.2.0, Some(condition))))
        &&& compared.shaped() && negated.shaped() && final(segment).shaped()
        &&& less.0.value == flags.0 && equal.0.value == flags.1 && condition.0.value == flags.1
        &&& compared.nodes().len() == old(segment).nodes().len() + 8
        &&& negated.nodes().len() == compared.nodes().len() + 5
        &&& final(segment).nodes().len() == negated.nodes().len() + 3
        &&& forall |w: ReplayWord| #[trigger] expansion::sourced(old(segment), w)
            ==> expansion::sourced(final(segment), w)
    }),
{
    let length = h.stack[1];
    let (at_end, Ghost(observed)) = binary::ordinary_parse_test(h, Ghost(site));
    let Ghost(recorded) = ordinary_record_parse_guard(segment, cursor, length).unwrap();
    let ghost (stages, records) = recorded;
    (at_end, Ghost((observed, stages, records)))
}

#[verifier::spinoff_prover]
fn ordinary_parse_record_line_count(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    count: &mut u64, previous: ReplayWord, source: u64, cursor: u64,
    Ghost(site): Ghost<(Seq<procedure::Function>, Seq<u8>, render::Output, usize, render::Positions)>,
) -> (out: Result<(ReplayWord, Ghost<((H, H, H, H, H), crate::front_guard::OrdinaryRecordedWrite)>),
    crate::scalar_closure::SealFault>)
    requires ({
        let (fs, bytes, files, id, p) = site;
        &&& id < fs.len() && procedure::valid_function(fs, procedure::PRIMITIVES@, id as int)
        &&& 19 < fs[id as int].code@.len() && p.located(fs, bytes, id, files) && p.at[13].live
        &&& fs[id as int].code@[13].kind == Kind::Local(crate::control::Local::Get(4))
        &&& fs[id as int].code@[14].kind == Kind::Local(crate::control::Local::Push(1))
        &&& fs[id as int].code@[15].kind == Kind::Op(0)
        &&& fs[id as int].code@[16].kind == Kind::Local(crate::control::Local::Set(4))
        &&& fs[id as int].code@[17].kind == Kind::Local(crate::control::Local::Get(0))
        &&& fs[id as int].code@[18].kind == Kind::Local(crate::control::Local::Get(3))
    }),
    previous.value == *old(count) && *old(count) < u64::MAX,
    old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
    old(h).stack@.len() == 0 && old(h).fuel >= 9,
    old(segment).shaped(),
    expansion::sourced(old(segment), previous),
    ensures final(segment).shaped() && old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(h).stack@ == seq![source, cursor] && final(h).fuel + 9 == old(h).fuel,
        *final(count) as int == previous.value as int + 1 && site.4.at[19].live,
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        old(segment).nodes().len()+1 <= crate::audit_rules::K5_ROWS
            ==> out.is_ok() && final(segment).nodes().len() == old(segment).nodes().len()+1,
        out.is_ok() ==> ({
        let (current, observation) = out.unwrap();
        let ((read, one, added, stored, input), recorded) = observation@;
        &&& read.stack@ == seq![previous.value] && read.fuel + 1 == old(h).fuel
        &&& one.stack@ == seq![previous.value, 1u64] && one.fuel + 2 == old(h).fuel
        &&& added.stack@ == seq![*final(count)] && added.fuel + 6 == old(h).fuel
        &&& stored.stack@.len() == 0 && stored.fuel + 7 == old(h).fuel
        &&& input.stack@ == seq![source] && input.fuel + 8 == old(h).fuel
        &&& expansion::transition(old(segment), final(segment),
            expansion::Expansion::Numeric(0, previous, expansion::lit(1)),
            Ok((recorded.0, Some(recorded.1))))
        &&& current == recorded.1.0 && expansion::sourced(final(segment), current)
        &&& current == expansion::tagged(final(segment).number(), final(segment).nodes().len()-1, *final(count))
        &&& current.value == *final(count) && current.value as int == previous.value as int + 1
    }),
{
    let Ghost(observed) = binary::ordinary_parse_line_count(h, count, source, cursor, Ghost(site));
    let ghost start = *segment;
    let add = expansion::Expansion::Numeric(0, previous, ReplayWord { value: 1, origin: None });
    let receipt = segment.expand(add);
    proof {
        if start.nodes().len()+1 <= crate::audit_rules::K5_ROWS {
            ordinary_guard_unsealed_rows(&start, segment, add, receipt);
        }
    }
    let (seal, written) = receipt?;
    let written = written.unwrap();
    proof { assert(expansion::sourced(segment, written.0)); }
    Ok((written.0, Ghost((observed, (seal, written)))))
}

// Consume the first guard on the receiver returned by parse initialization.
#[verifier::spinoff_prover]
fn ordinary_parse_first_guard_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(w): Ghost<Seq<ModeMachine>>, Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>,
    Ghost(path): Ghost<crate::front_guard::DrivePath>,
) -> (out: Ghost<(Seq<ModeMachine>, Seq<crate::front_guard::ModeAnswer>, crate::front_guard::DrivePath)>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        render::indexed(fs, compiler@, files) && p.located(fs, compiler@, sites.parse, files) && p.at[4].live,
        w.len() == 126 && o.len() == 125 && path.v.len() == 126,
        crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, 125),
        crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path),
        RowTrace::ordinary_shallower(path.v, 122).index_of_first(true) == Some(2),
        ({
            let a = w[125];
            &&& a.id == sites.parse && a.vm.frame == (crate::control::ReplayFrame { pc: 4, base: 0, depth: 3 })
            &&& a.vm.stack.len() == 0 && a.vm.fuel == 499999795 && a.slots.len() == 8
            &&& a.slots[0].value == 1 && a.slots[3] == expansion::lit(0) && a.slots[4] == expansion::lit(0)
            &&& a.heap.kind() == 0 && a.heap.valid() && a.heap.size() == 44
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.segment.shaped() && *old(segment) == a.segment
            &&& a.segment.nodes().len() + 17 <= crate::audit_rules::K5_ROWS
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).fuel == 499999795,
        0 < old(h).heap@[1]@.len() <= 524288,
    ensures ({
        let (turns, answers, extended) = out@;
        let a = turns[136];
        &&& turns.len() == 137 && answers.len() == 136 && turns.take(126) == w && answers.take(125) == o
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, 136)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.len() == 137 && extended.v.take(126) == path.v && extended.seg.take(126) == path.seg
        &&& extended.v.last().heaps.last() == path.v.last().heaps.last()
        &&& RowTrace::ordinary_shallower(extended.v, 122).index_of_first(true) == Some(2)
        &&& RowTrace::ordinary_shallower(extended.v, 131).index_of_first(true) == Some(4)
        &&& a.id == sites.parse && a.vm.frame == (crate::control::ReplayFrame { pc: 13, base: 0, depth: 3 })
        &&& a.vm.stack.len() == 0 && a.vm.fuel == final(h).fuel && final(h).fuel == 499999777
        &&& a.slots == w[125].slots && a.callers == w[125].callers && a.heap == w[125].heap
        &&& a.segment == *final(segment) && a.segment.shaped()
        &&& a.segment.nodes().len() == old(segment).nodes().len() + 16
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0 && final(h).stack@.len() == 0
    }),
{
    let ghost parse = sites.parse;
    let ghost neg = crate::front_guard::ordinary_parse_guard_code(fs, parse, sites.line, sites.fields, sites.row);
    let ghost heaps = path.v.last().heaps;
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        assert(render::has_positions(fs, compiler@, files, neg));
    }
    let ghost q = choose |q: render::Positions| #[trigger] q.located(fs, compiler@, neg, files);
    let ghost site = (fs, compiler@, files, parse, p);
    binary::ordinary_parse_loop_tick(h, Ghost(site));
    let ghost looped = *h;
    proof { render::flow::follow(p, fs, compiler@, files, parse, 4, 5); }
    let Ghost(view) = binary::ordinary_parse_guard_len(h, 1, 0, Ghost(site));
    let ghost (cursor, input) = view;
    let ghost head = seq![(looped.stack@, looped.fuel), (cursor.stack@, cursor.fuel),
        (input.stack@, input.fuel), (h.stack@, h.fuel)];
    let ghost (before, answers) = crate::front_guard::ordinary_parse_guard_head(
        fs, compiler@, parse, sites.line, sites.fields, sites.row, w, o, heaps, head);
    proof {
        let a = w[125];
        let b = before[129];
        assert(b == (ModeMachine { vm: b.vm, ..a }));
        assert(b.vm.frame.pc == 8 && b.vm.fuel == h.fuel);
        assert(b.vm.stack == seq![expansion::lit(0), expansion::lit(a.heap.words()[1]@.len() as u64)]);
        assert(a.heap.words() == h.heap@);
        render::flow::follow(p, fs, compiler@, files, parse, 5, 6);
        render::flow::follow(p, fs, compiler@, files, parse, 6, 7);
        render::flow::follow(p, fs, compiler@, files, parse, 7, 8);
    }
    let (_, Ghost(view)) =
        ordinary_parse_test_model(h, segment, ReplayWord { value: 0, origin: None }, Ghost((fs, compiler@, files, parse, neg, p, q)));
    let ghost ((lt, entered, read, zero, eq), (compared, negated), written) = view;
    let ghost steps = seq![(lt.stack@, lt.fuel), (entered.stack@, entered.fuel),
        (read.stack@, read.fuel), (zero.stack@, zero.fuel), (eq.stack@, eq.fuel), (h.stack@, h.fuel)];
    proof {
        let b = before[129];
        assert(b.segment == *old(segment));
        assert(b.vm.frame == (crate::control::ReplayFrame { pc: 8, base: 0, depth: 3 }));
        assert(b.vm.stack[0] == expansion::lit(0));
        assert(b.vm.stack.last() == expansion::lit(b.heap.words()[1]@.len() as u64));
        assert(expansion::emitted(&b.segment, &compared, procedure::operands(11, b.vm.stack), written.0.1));
        assert(steps[0].1 + 4 == b.vm.fuel);
        assert(steps[1].1 + 1 == steps[0].1 && steps[2].1 + 1 == steps[1].1);
        assert(steps[3].1 + 1 == steps[2].1 && steps[4].1 + 4 == steps[3].1);
        assert(steps[5].1 + 1 == steps[4].1);
    }
    let ghost (turns, answers) = crate::front_guard::ordinary_parse_guard_test(
        fs, compiler@, parse, sites.line, sites.fields, sites.row, before, answers, heaps,
        steps, (compared, negated, *segment), written);
    proof {
        assert(turns.take(126) =~= w && answers.take(125) =~= o);
        assert forall |i: int| 125 <= i <= 130 implies ({
            let a = #[trigger] turns[i];
            a.id == parse && a.vm.frame.pc == i-121 && a.callers == turns[125].callers
        }) by {
            if i == 125 {
                assert(turns[i] == w[i]);
            } else if i < 130 {
                let a = before[i];
                assert(before[i] == turns[i]);
                assert(a == (ModeMachine { vm: a.vm, ..w[125] }));
                assert(a.vm.frame.pc == 5 + (i-126));
            } else {
                let a = turns[130];
                let b = before[129];
                assert(b == (ModeMachine { vm: b.vm, ..w[125] }));
                assert(a == (ModeMachine { vm: a.vm, segment: compared, ..b }));
                assert(a.vm.frame.pc == 9);
            }
        }
    }
    let ghost extended = crate::front_guard::ordinary_parse_guard_path(
        fs, compiler@, parse, sites.line, sites.fields, sites.row, turns, answers, path);
    Ghost((turns, answers, extended))
}

// Consume another loop head on the same H and reuse the checked guard.
#[verifier::spinoff_prover]
fn ordinary_repeat_guard_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, cursor: ReplayWord,
    compiler: &[u8], Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(w): Ghost<Seq<ModeMachine>>, Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>,
    Ghost(path): Ghost<crate::front_guard::DrivePath>,
) -> (out: Result<(bool, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX && render::indexed(fs, compiler@, files),
        p.located(fs, compiler@, sites.parse, files) && p.at[4].live,
        126 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int),
        crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path),
        ({
            let a = w.last();
            &&& a.id == sites.parse && a.vm.frame == (crate::control::ReplayFrame { pc: 4, base: 0, depth: 3 })
            &&& a.vm.stack.len() == 0 && a.vm.fuel == old(h).fuel && a.slots.len() == 8
            &&& a.slots[0].value == 1 && a.slots[3] == cursor
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.heap.kind() == 0 && a.heap.valid() && a.heap.handle(1)
            &&& *old(segment) == a.segment && a.segment.shaped()
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).fuel >= 18,
        1 < old(h).heap@.len() <= usize::MAX && old(h).heap@[1]@.len() <= 524288,
        expansion::sourced(old(segment), cursor),
    ensures final(segment).shaped(), old(h).env(final(h)), final(h).heap@ == old(h).heap@,
        final(h).fault == 0 && final(h).stack@.len() == 0 && final(h).fuel + 18 == old(h).fuel,
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        old(segment).nodes().len()+16 <= crate::audit_rules::K5_ROWS
            ==> out.is_ok() && final(segment).nodes().len() == old(segment).nodes().len()+16,
        out.is_ok() ==> ({
            let (at_end, result) = out.unwrap();
            let (turns, answers, extended) = result@;
            let a = w.last();
            let b = extended.v.last();
            let t = turns.last();
            &&& at_end == (cursor.value >= old(h).heap@[1]@.len())
            &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
            &&& extended.start == path.start && extended.budget == path.budget
            &&& extended.v.take(w.len() as int) == path.v && extended.seg.take(w.len() as int) == path.seg
            &&& turns.len() == w.len() + (if at_end { 12nat } else { 11nat })
            &&& answers.len()+1 == turns.len() && extended.v.len() == turns.len()
            &&& extended.seg.len() == extended.v.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& b.active.id == sites.parse && b.active.vm.frame.pc == (if at_end { 43usize } else { 13usize })
            &&& b.active.vm.fuel == final(h).fuel && b.active.slots == a.slots
            &&& b.heaps.last().words() == final(h).heap@
            &&& b.heaps.last().used() <= path.v.last().heaps.last().used()
            &&& t == (ModeMachine { vm: t.vm, segment: *final(segment), ..a })
            &&& t.vm.frame == (crate::control::ReplayFrame { pc: if at_end { 43 } else { 13 }, ..a.vm.frame })
            &&& t.vm.stack.len() == 0 && t.vm.fuel == final(h).fuel
            &&& extended.seg.last() == *final(segment)
            &&& if at_end { p.at[43].live } else { p.at[13].live }
        }),
{
    let ghost parse = sites.parse;
    let ghost neg = crate::front_guard::ordinary_parse_guard_code(fs, parse, sites.line, sites.fields, sites.row);
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        assert(render::has_positions(fs, compiler@, files, neg));
    }
    let ghost q = choose |q: render::Positions| #[trigger] q.located(fs, compiler@, neg, files);
    let ghost heaps = path.v.last().heaps;
    let ghost site = (fs, compiler@, files, parse, p);
    binary::ordinary_parse_loop_tick(h, Ghost(site));
    let ghost looped = *h;
    proof { render::flow::follow(p, fs, compiler@, files, parse, 4, 5); }
    let Ghost(view) = binary::ordinary_parse_guard_len(h, 1, cursor.value, Ghost(site));
    let ghost (read, input) = view;
    let ghost head = seq![(looped.stack@, looped.fuel), (read.stack@, read.fuel),
        (input.stack@, input.fuel), (h.stack@, h.fuel)];
    let ghost (before, answers) = crate::front_guard::ordinary_parse_guard_head(
        fs, compiler@, parse, sites.line, sites.fields, sites.row, w, o, heaps, head);
    proof {
        render::flow::follow(p, fs, compiler@, files, parse, 5, 6);
        render::flow::follow(p, fs, compiler@, files, parse, 6, 7);
        render::flow::follow(p, fs, compiler@, files, parse, 7, 8);
        assert(before.last() == before[w.len() as int+3]);
        assert(before.last().vm.stack == seq![cursor, expansion::lit(h.heap@[1]@.len() as u64)]);
    }
    let length = h.stack[1];
    let (at_end, Ghost(observed)) = binary::ordinary_parse_test(
        h, Ghost((fs, compiler@, files, parse, neg, p, q)));
    proof {
        if at_end {
            render::flow::follow(p, fs, compiler@, files, parse, 10, 11);
            render::flow::follow(p, fs, compiler@, files, parse, 11, 43);
        } else {
            render::flow::follow(p, fs, compiler@, files, parse, 10, 13);
        }
    }
    let Ghost(recorded) = ordinary_record_parse_guard(segment, cursor, length)?;
    let ghost ((compared, negated), written) = recorded;
    let ghost (lt, entered, read, zero, eq) = observed;
    let ghost steps = seq![(lt.stack@, lt.fuel), (entered.stack@, entered.fuel),
        (read.stack@, read.fuel), (zero.stack@, zero.fuel), (eq.stack@, eq.fuel), (h.stack@, h.fuel)];
    let ghost (turns, answers) = crate::front_guard::ordinary_parse_guard_test(
        fs, compiler@, parse, sites.line, sites.fields, sites.row, before, answers, heaps, steps,
        (compared, negated, *segment), written);
    let ghost j = w.len()-1;
    proof {
        assert(turns.take(w.len() as int) =~= w && answers.take(o.len() as int) =~= o);
        assert forall |i: int| j <= i <= j+5 implies ({
            let a = #[trigger] turns[i];
            a.id == parse && a.vm.frame.pc == i-j+4
        }) by {
            if i == j {
                assert(turns[i] == w[i] && w[i] == w.last());
            } else if i < j+5 {
                assert(turns[i] == before[i]);
            }
        }
    }
    let ghost result = crate::front_guard::ordinary_repeat_guard_path(
        fs, compiler@, parse, sites.line, sites.fields, sites.row, turns, answers, path, at_end);
    Ok((at_end, Ghost(result)))
}

#[verifier::spinoff_prover]
proof fn ordinary_next_line_prefix(
    a: crate::front_guard::DrivePath, b: crate::front_guard::DrivePath, start: crate::front_guard::DrivePath,
)
    requires a.v.len() == 184 && a.seg.len() == 184,
        b.v.len() >= 184 && b.seg.len() >= 184,
        start.v.len() == 179 && start.seg.len() == 179,
        b.v.take(184) == a.v && b.seg.take(184) == a.seg,
        a.v.take(179) == start.v && a.seg.take(179) == start.seg,
    ensures b.v.take(179) == start.v && b.seg.take(179) == start.seg,
{
    assert(b.v.take(179) =~= b.v.take(184).take(179));
    assert(b.seg.take(179) =~= b.seg.take(184).take(179));
}

// Advance the physical cursor and use the very same tagged word in Lt.
#[verifier::spinoff_prover]
fn ordinary_next_line_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, stop: ReplayWord,
    cursor: &mut u64, compiler: &[u8], Ghost(fs): Ghost<Seq<procedure::Function>>,
    Ghost(files): Ghost<render::Output>, Ghost(p): Ghost<render::Positions>,
    Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(w): Ghost<Seq<ModeMachine>>,
    Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>, Ghost(path): Ghost<crate::front_guard::DrivePath>,
) -> (out: (bool, ReplayWord, Ghost<(Seq<ModeMachine>, Seq<crate::front_guard::ModeAnswer>, crate::front_guard::DrivePath)>))
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX && render::indexed(fs, compiler@, files),
        p.located(fs, compiler@, sites.parse, files) && p.at[38].live && p.at[4].live,
        w.len() == 179 && o.len() == 178 && path.v.len() == 179,
        crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, 178),
        crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path),
        ({
            let a = w[178];
            &&& a.id == sites.parse && a.vm.frame == (crate::control::ReplayFrame { pc: 38, base: 0, depth: 3 })
            &&& a.vm.stack.len() == 0 && a.slots.len() == 8 && a.slots[0].value == 1
            &&& a.slots[5] == stop && a.slots[3].value == *old(cursor) && stop.value < u64::MAX
            &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.heap.kind() == 0 && a.heap.valid() && a.heap.handle(1)
            &&& *old(segment) == a.segment && expansion::sourced(old(segment), stop)
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).fuel >= 26,
        1 < old(h).heap@.len() <= usize::MAX && old(h).heap@[1]@.len() <= 524288,
        old(segment).shaped() && old(segment).nodes().len() + 17 <= crate::audit_rules::K5_ROWS,
    ensures ({
        let (at_end, current, result) = out;
        let (turns, answers, extended) = result@;
        let more = stop.value as int + 1 < old(h).heap@[1]@.len();
        let b = extended.v.last();
        let t = turns.last();
        &&& at_end == !more
        &&& current == turns[183].slots[3] && current.value == *final(cursor)
        &&& t == (ModeMachine { vm: t.vm, slots: w[178].slots.update(3, current), segment: *final(segment), ..w[178] })
        &&& t.vm.frame == (crate::control::ReplayFrame { pc: if more { 13 } else { 43 }, ..w[178].vm.frame })
        &&& t.vm.stack.len() == 0 && t.vm.fuel == final(h).fuel
        &&& turns.take(179) == w && answers.take(178) == o
        &&& extended.v.take(179) == path.v && extended.seg.take(179) == path.seg
        &&& turns.len() == (if more { 195nat } else { 196nat })
        &&& answers.len() + 1 == turns.len() && extended.v.len() == turns.len()
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
        &&& b.active.id == sites.parse && b.active.vm.frame.pc == (if more { 13usize } else { 43usize })
        &&& b.active.vm.fuel == final(h).fuel && final(h).fuel + 25 == old(h).fuel
        &&& b.active.slots[3] == turns[183].slots[3] && turns[183].slots[3].value == *final(cursor)
        &&& *final(cursor) as int == stop.value as int + 1
        &&& b.heaps.last().words() == final(h).heap@
        &&& extended.seg.last() == *final(segment) && final(segment).shaped()
        &&& final(segment).nodes().len() == old(segment).nodes().len() + 17
        &&& forall |w: ReplayWord| #[trigger] expansion::sourced(old(segment), w)
            ==> expansion::sourced(final(segment), w)
        &&& old(h).env(final(h)) && old(h).heap@ == final(h).heap@
        &&& final(h).fault == 0 && final(h).stack@.len() == 0
    }),
{
    let (current, Ghost(view)) = ordinary_parse_advance_model(h, segment, stop, cursor, compiler,
        Ghost(fs), Ghost(files), Ghost(p), Ghost(sites), Ghost(w), Ghost(o), Ghost(path));
    let ghost (head, receipts, advanced) = view;
    let ghost intermediate = *segment;
    let (at_end, Ghost(result)) = ordinary_repeat_guard_model(h, segment, current, compiler, Ghost(fs),
        Ghost(files), Ghost(p), Ghost(sites), Ghost(head), Ghost(receipts), Ghost(advanced)).unwrap();
    proof {
        let (turns, answers, extended) = result;
        assert(turns.take(179) =~= w && answers.take(178) =~= o);
        assert(extended.v.take(184) == advanced.v && extended.seg.take(184) == advanced.seg);
        ordinary_next_line_prefix(advanced, extended, path);
        assert forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            implies expansion::sourced(segment, word) by {
            assert(expansion::sourced(&intermediate, word));
        }
        assert(turns[183] == head[183]);
    }
    (at_end, current, Ghost(result))
}

// Consume either admitted guard with the previous count's actual receipt.
#[verifier::spinoff_prover]
fn ordinary_parse_count_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    count: &mut u64, previous: ReplayWord, source: u64, cursor: u64, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(w): Ghost<Seq<ModeMachine>>, Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>,
    Ghost(path): Ghost<crate::front_guard::DrivePath>,
) -> (out: Result<(ReplayWord, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.parse, files) && p.at[13].live,
        137 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int),
        crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path),
        previous.value == *old(count) && previous.value < u64::MAX,
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).fuel >= 9,
        expansion::sourced(old(segment), previous),
        ({
            let a = w.last();
            &&& a.id == sites.parse && a.vm.frame == (crate::control::ReplayFrame { pc: 13, base: 0, depth: 3 })
            &&& a.vm.stack.len() == 0 && a.vm.fuel == old(h).fuel && a.slots.len() == 8
            &&& a.slots[0].value == source && a.slots[3].value == cursor && a.slots[4] == previous
            &&& a.heap.kind() == 0 && a.heap.valid() && a.heap.words() == old(h).heap@
            &&& a.heap.free() == old(h).memory && a.segment == *old(segment) && a.segment.shaped()
        }),
    ensures final(segment).shaped() && old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(h).stack@ == seq![source, cursor] && final(h).fuel + 9 == old(h).fuel,
        *final(count) as int == previous.value as int + 1 && p.at[19].live,
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        old(segment).nodes().len()+1 <= crate::audit_rules::K5_ROWS
            ==> out.is_ok() && final(segment).nodes().len() == old(segment).nodes().len()+1,
        out.is_ok() ==> ({
        let (current, observation) = out.unwrap();
        let (turns, answers, extended) = observation@;
        let a = w.last();
        let b = turns.last();
        &&& turns.len() == w.len()+6 && answers.len() == o.len()+6
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& extended.v.take(w.len() as int) == path.v && extended.seg.take(w.len() as int) == path.seg
        &&& (RowTrace::ordinary_shallower(path.v, 122).index_of_first(true) == Some(2)
            && RowTrace::ordinary_shallower(path.v, 131).index_of_first(true) == Some(4)) ==> {
            &&& RowTrace::ordinary_shallower(extended.v, 122).index_of_first(true) == Some(2)
            &&& RowTrace::ordinary_shallower(extended.v, 131).index_of_first(true) == Some(4)
        }
        &&& b.id == sites.parse && b.vm.frame == (crate::control::ReplayFrame { pc: 19, base: 0, depth: 3 })
        &&& extended.v.last().active.kind(fs) == Kind::Call(sites.line)
        &&& extended.v.last().heaps == path.v.last().heaps
        &&& b.vm.stack == seq![a.slots[0], a.slots[3]] && values(b.vm.stack) == final(h).stack@
        &&& final(h).stack@ == seq![source, cursor]
        &&& b.slots == a.slots.update(4, current) && current.value == *final(count)
        &&& current == expansion::tagged(final(segment).number(), final(segment).nodes().len() - 1, *final(count))
        &&& current.value as int == previous.value as int + 1 && expansion::sourced(final(segment), current)
        &&& b.vm.fuel == final(h).fuel && final(h).fuel + 9 == old(h).fuel
        &&& b.heap == a.heap && b.files == a.files && b.callers == a.callers
        &&& b.segment == *final(segment) && b.segment.shaped()
    }),
{
    let ghost parse = sites.parse;
    proof {
        crate::front_guard::ordinary_parse_count_code(fs, parse, sites.line, sites.fields, sites.row);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
    }
    let (current, Ghost(view)) = ordinary_parse_record_line_count(h, segment, count, previous, source, cursor,
        Ghost((fs, compiler@, files, parse, p)))?;
    let ghost ((read, one, added, stored, input), recorded) = view;
    let ghost steps = seq![(read.stack@, read.fuel), (one.stack@, one.fuel), (added.stack@, added.fuel),
        (stored.stack@, stored.fuel), (input.stack@, input.fuel), (h.stack@, h.fuel)];
    proof {
        let a = w.last();
        let f = a.vm.fuel;
        let n = previous.value;
        assert(stored.stack@ =~= Seq::<u64>::empty());
        assert(steps =~= seq![(seq![n], (f-1) as u64), (seq![n, 1u64], (f-2) as u64),
            (seq![(n+1) as u64], (f-6) as u64), (Seq::<u64>::empty(), (f-7) as u64),
            (seq![source], (f-8) as u64), (seq![source, cursor], (f-9) as u64)]);
    }
    let ghost (turns, answers) = crate::front_guard::ordinary_parse_count_turns(
        fs, compiler@, parse, sites.line, sites.fields, sites.row, w, o, path.v.last().heaps,
        steps, *segment, recorded);
    let ghost extended = crate::front_guard::ordinary_parse_count_path(
        fs, compiler@, parse, sites.line, sites.fields, sites.row, turns, answers, path);
    Ok((current, Ghost((turns, answers, extended))))
}

// The actual guard determines whether the original count statements run.
#[verifier::spinoff_prover]
fn ordinary_next_counted_line(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, stop: ReplayWord,
    cursor: &mut u64, count: &mut u64, previous: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(w): Ghost<Seq<ModeMachine>>, Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>,
    Ghost(path): Ghost<crate::front_guard::DrivePath>,
) -> (out: (ReplayWord, Option<ReplayWord>, Ghost<(Seq<ModeMachine>, Seq<crate::front_guard::ModeAnswer>,
    crate::front_guard::DrivePath)>))
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX && render::indexed(fs, compiler@, files),
        p.located(fs, compiler@, sites.parse, files) && p.at[38].live && p.at[4].live && p.at[13].live,
        w.len() == 179 && o.len() == 178 && path.v.len() == 179,
        crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, 178),
        crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path),
        previous.value == *old(count) && previous.value < u64::MAX,
        ({
            let a = w[178];
            &&& a.id == sites.parse && a.vm.frame == (crate::control::ReplayFrame { pc: 38, base: 0, depth: 3 })
            &&& a.vm.stack.len() == 0 && a.slots.len() == 8 && a.slots[0].value == 1
            &&& a.slots[5] == stop && a.slots[3].value == *old(cursor) && stop.value < u64::MAX
            &&& a.slots[4] == previous && expansion::sourced(old(segment), previous)
            &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.heap.kind() == 0 && a.heap.valid() && a.heap.handle(1)
            &&& *old(segment) == a.segment && expansion::sourced(old(segment), stop)
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).fuel >= 34,
        1 < old(h).heap@.len() <= usize::MAX && old(h).heap@[1]@.len() <= 524288,
        old(segment).shaped() && old(segment).nodes().len() + 18 <= crate::audit_rules::K5_ROWS,
    ensures ({
        let (actual_cursor, counted, result) = out;
        let (turns, answers, extended) = result@;
        let more = stop.value as int + 1 < old(h).heap@[1]@.len();
        let b = turns.last();
        let current = turns[183].slots[3];
        &&& actual_cursor == current && counted.is_some() == more
        &&& current.value == *final(cursor) && *final(cursor) as int == stop.value as int + 1
        &&& turns.take(179) == w && answers.take(178) == o
        &&& extended.v.take(179) == path.v && extended.seg.take(179) == path.seg
        &&& turns.len() == (if more { 201nat } else { 196nat })
        &&& answers.len() + 1 == turns.len() && extended.v.len() == turns.len()
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
        &&& b.id == sites.parse && b.vm.frame == (crate::control::ReplayFrame {
            pc: if more { 19 } else { 43 }, ..w[178].vm.frame
        })
        &&& b.vm.fuel == final(h).fuel && final(h).fuel + (if more { 34int } else { 25int }) == old(h).fuel
        &&& b.slots[3] == current && b.heap.words() == final(h).heap@ && b.heap.free() == final(h).memory
        &&& b.segment == *final(segment) && final(segment).shaped()
        &&& final(segment).nodes().len() == old(segment).nodes().len() + (if more { 18int } else { 17int })
        &&& old(h).env(final(h)) && old(h).heap@ == final(h).heap@ && final(h).fault == 0
        &&& if let Some(word) = counted {
            &&& b.vm.stack == seq![w[178].slots[0], current] && final(h).stack@ == seq![1u64, current.value]
            &&& b.slots[4] == word && word.value == *final(count)
            &&& word.value as int == previous.value as int + 1 && expansion::sourced(final(segment), word)
        } else {
            &&& b.vm.stack.len() == 0 && final(h).stack@.len() == 0
            &&& b.slots[4] == previous && *final(count) == *old(count)
        }
    }),
{
    let (at_end, current, Ghost(guarded)) = ordinary_next_line_model(h, segment, stop, cursor, compiler,
        Ghost(fs), Ghost(files), Ghost(p), Ghost(sites), Ghost(w), Ghost(o), Ghost(path));
    if at_end {
        return (current, None, Ghost(guarded));
    }
    let ghost (head, receipts, guard_path) = guarded;
    let (counted, Ghost(result)) = ordinary_parse_count_model(h, segment, count, previous,
        1, current.value, compiler, Ghost(fs), Ghost(files), Ghost(p), Ghost(sites),
        Ghost(head), Ghost(receipts), Ghost(guard_path)).unwrap();
    proof {
        let (turns, answers, extended) = result;
        assert(turns.take(179) =~= w && answers.take(178) =~= o);
        assert(extended.v.take(179) =~= path.v && extended.seg.take(179) =~= path.seg);
        assert(turns[183] == head[183]);
    }
    (current, Some(counted), Ghost(result))
}

spec fn ordinary_field_read_receiver(
    h: &H, segment: &crate::scalar_closure::ReplaySegment, a: ModeMachine,
    source: u64, cursor: ReplayWord, comments: ReplayWord,
) -> bool {
    &&& a.slots[0].value == source && a.slots[1] == cursor && a.slots[3] == comments
    &&& a.vm.fuel == h.fuel && a.heap.words() == h.heap@ && a.heap.free() == h.memory
    &&& a.segment == *segment && expansion::sourced(segment, comments)
    &&& h.mode == 0 && h.table == 0 && h.fault == 0 && h.stack@.len() == 0
}

// Keep the actual byte and the actual Eq receipt, including any seal.
#[verifier::spinoff_prover]
fn ordinary_field_read_hash_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    source: u64, cursor: ReplayWord, comments: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(w): Ghost<Seq<ModeMachine>>, Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>,
    Ghost(path): Ghost<crate::front_guard::DrivePath>,
) -> (out: Result<(u64, (Option<crate::scalar_closure::Seal>, expansion::Written), Ghost<OrdinaryLineTrace>),
    crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        p.located(fs, compiler@, sites.fields, files) && p.at[9].live,
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int),
        crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path),
        crate::front_guard::ordinary_field_read_start(w.last(), sites.fields),
        ordinary_field_read_receiver(old(h), old(segment), w.last(), source, cursor, comments),
        old(h).fuel >= 14,
    ensures final(h).fuel + 14 == old(h).fuel && final(h).fault == 0,
        old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(segment).shaped(),
        forall |origin: ReplayWord| #[trigger] expansion::sourced(old(segment), origin)
            ==> expansion::sourced(final(segment), origin),
        out.is_ok() ==> ({
            let (byte, recorded, view) = out.unwrap();
            let (turns, answers, extended) = view@;
            let a = w.last();
            let b = turns.last();
            let j = w.len()-1;
            let v = extended.v;
            let s = extended.seg;
            &&& byte == old(h).view_cells(source)[cursor.value as int]
            &&& recorded.1.0.value == if byte == 35 { 1u64 } else { 0u64 }
            &&& expansion::sourced(final(segment), recorded.1.0)
            &&& expansion::transition(old(segment), final(segment), expansion::Expansion::Numeric(10,
                expansion::lit(byte), expansion::lit(35)), Ok((recorded.0, Some(recorded.1))))
            &&& turns.len() == w.len()+8 && answers.len() == o.len()+8
            &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
            &&& ordinary_line_keeps_frame((w, o, path), view@, false)
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& extended.start == path.start && extended.budget == path.budget
            &&& v.len() == turns.len() && s.len() == turns.len()
            &&& v.take(w.len() as int) == path.v && s.take(w.len() as int) == path.seg
            &&& b == (ModeMachine { vm: b.vm, slots: a.slots.update(5, expansion::lit(byte)),
                segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 17, ..a.vm.frame })
            &&& b.vm.stack == seq![recorded.1.0, comments] && b.vm.fuel == final(h).fuel
            &&& final(h).stack@ == seq![recorded.1.0.value, comments.value]
            &&& v[j+2].active.vm.stack == seq![a.slots[0], cursor]
            &&& v[j+3].active.vm.stack == seq![expansion::lit(byte)]
            &&& v[j+3].heaps == path.v.last().heaps.push(path.v.last().heaps.last())
            &&& v.last().heaps == v[j+3].heaps && v.last().callers == path.v.last().callers
            &&& s[j+6] == *old(segment) && s[j+7] == *final(segment) && s.last() == *final(segment)
            &&& RowTrace::ordinary_operation(fs, compiler@, v[j+6], v[j+7], s[j+6], s[j+7])
            &&& p.at[17].live
        }),
{
    let ghost a = w.last();
    proof {
        crate::front_guard::ordinary_field_read_code(fs, sites.parse, sites.line, sites.fields, sites.row);
        crate::buffer_rules::byte_units();
        assert(h.view_cells(source) == a.heap.words()[source as int]@);
        assert(h.valid(source));
    }
    let (byte, Ghost(states)) = binary::ordinary_field_read_hash(h, source, cursor.value, comments.value,
        Ghost((fs, compiler@, files, sites.fields, p)));
    let (seal, written) = segment.expand(expansion::Expansion::Numeric(10,
        crate::control::literal(byte), crate::control::literal(35)))?;
    let receipt = (seal, written.unwrap());
    let ghost s = Seq::new(states.len(), |i: int| (states[i].stack@, states[i].fuel));
    proof { assert(crate::front_guard::ordinary_field_read_states(a, byte, s)); }
    let ghost result = crate::front_guard::ordinary_field_read_path(fs, compiler@,
        sites.parse, sites.line, sites.fields, sites.row, w, o, path, byte, s, *segment, receipt);
    Ok((byte, receipt, Ghost(result)))
}

// Consume exactly the words already loaded by f51 PC15 and PC16.
#[verifier::spinoff_prover]
fn ordinary_field_comment_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    hash: ReplayWord, comments: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(w): Ghost<Seq<ModeMachine>>, Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>,
    Ghost(path): Ghost<crate::front_guard::DrivePath>,
) -> (out: Result<(bool, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        p.located(fs, compiler@, sites.fields, files) && p.at[17].live,
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int),
        crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path),
        ({
            let a = w.last();
            &&& a.id == sites.fields && a.vm.frame.pc == 17 && a.vm.frame.base == 0
            &&& a.slots.len() == 7 && a.slots[3] == comments && a.vm.stack == seq![hash, comments]
            &&& a.vm.fuel == old(h).fuel && a.heap.kind() == 0 && a.heap.valid()
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.segment == *old(segment) && a.segment.shaped()
            &&& expansion::sourced(old(segment), hash) && expansion::sourced(old(segment), comments)
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).fuel >= 5,
        old(h).stack@ == seq![hash.value, comments.value] && hash.value <= 1 && comments.value <= 1,
    ensures final(h).fuel + 5 == old(h).fuel && final(h).fault == 0 && final(h).stack@.len() == 0,
        old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(segment).shaped(),
        forall |origin: ReplayWord| #[trigger] expansion::sourced(old(segment), origin)
            ==> expansion::sourced(final(segment), origin),
        out.is_ok() ==> ({
            let (taken, view) = out.unwrap();
            let (turns, answers, extended) = view@;
            let a = w.last();
            let b = turns.last();
            let j = w.len()-1;
            let v = extended.v;
            let s = extended.seg;
            let n = if taken { 3int } else { 2int };
            &&& taken == (hash.value == 1 && comments.value == 1)
            &&& turns.len() == w.len()+n && answers.len() == o.len()+n
            &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
            &&& ordinary_line_keeps_frame((w, o, path), view@, false)
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& extended.start == path.start && extended.budget == path.budget
            &&& v.len() == turns.len() && s.len() == turns.len()
            &&& v.take(w.len() as int) == path.v && s.take(w.len() as int) == path.seg
            &&& b == (ModeMachine { vm: b.vm, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: if taken { 83 } else { 21 }, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel
            &&& turns[j+1].vm.frame.pc == 18 && turns[j+1].vm.stack.len() == 1
            &&& turns[j+1].vm.stack.last().value == (hash.value & comments.value)
            &&& turns[j+1].vm.fuel + 4 == a.vm.fuel
            &&& turns[j+2].vm.frame.pc == if taken { 19usize } else { 21usize }
            &&& v.last().callers == path.v.last().callers && v.last().heaps == path.v.last().heaps
            &&& s[j+2] == *final(segment) && s.last() == *final(segment)
            &&& RowTrace::ordinary_operation(fs, compiler@, v[j], v[j+1], s[j], s[j+1])
            &&& RowTrace::ordinary_operation(fs, compiler@, v[j+1], v[j+2], s[j+1], s[j+2])
            &&& p.at[21].live && p.at[83].live
        }),
{
    proof { crate::front_guard::ordinary_field_comment_code(fs, sites.parse, sites.line, sites.fields, sites.row); }
    let (taken, Ghost(test)) = binary::ordinary_field_comment_read(h,
        Ghost((fs, compiler@, files, sites.fields, p)));
    let (seal, written) = segment.expand(expansion::Expansion::Numeric(7, hash, comments))?;
    let word = written.unwrap();
    let ghost middle = *segment;
    let (if_seal, if_word) = segment.expand(expansion::Expansion::Condition(word.0))?;
    proof {
        let x = hash.value;
        let y = comments.value;
        assert(x <= 1 && y <= 1 ==> ((x & y) != 0) == (x == 1 && y == 1)) by (bit_vector);
        assert forall |origin: ReplayWord| #[trigger] expansion::sourced(old(segment), origin)
            implies expansion::sourced(segment, origin) by {
            assert(expansion::sourced(&middle, origin));
        }
    }
    let ghost result = crate::front_guard::ordinary_field_comment_path(fs, compiler@,
        sites.parse, sites.line, sites.fields, sites.row, w, o, path, (test.stack@, test.fuel), h.fuel,
        middle, *segment, (seal, word), (if_seal, if_word.unwrap()));
    Ok((taken, Ghost(result)))
}

// One nonempty field read through the comment decision on the original receiver.
#[verifier::spinoff_prover]
fn ordinary_field_read_visit_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    source: u64, cursor: ReplayWord, comments: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(w): Ghost<Seq<ModeMachine>>, Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>,
    Ghost(path): Ghost<crate::front_guard::DrivePath>,
) -> (out: Result<(u64, bool, (Option<crate::scalar_closure::Seal>, expansion::Written), Ghost<OrdinaryLineTrace>),
    crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        p.located(fs, compiler@, sites.fields, files) && p.at[9].live,
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int),
        crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path),
        crate::front_guard::ordinary_field_read_start(w.last(), sites.fields),
        ordinary_field_read_receiver(old(h), old(segment), w.last(), source, cursor, comments),
        old(h).fuel >= 19,
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(segment).shaped(),
        forall |origin: ReplayWord| #[trigger] expansion::sourced(old(segment), origin)
            ==> expansion::sourced(final(segment), origin),
        out.is_ok() ==> ({
            let (byte, taken, eq, view) = out.unwrap();
            let (turns, answers, extended) = view@;
            let a = w.last();
            let b = turns.last();
            let j = w.len()-1;
            let v = extended.v;
            let s = extended.seg;
            let n = if taken { 11int } else { 10int };
            &&& byte == old(h).view_cells(source)[cursor.value as int]
            &&& taken == (byte == 35 && comments.value == 1)
            &&& turns.len() == w.len()+n && answers.len() == o.len()+n
            &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
            &&& ordinary_line_keeps_frame((w, o, path), view@, false)
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& extended.start == path.start && extended.budget == path.budget
            &&& v.len() == turns.len() && s.len() == turns.len()
            &&& v.take(w.len() as int) == path.v && s.take(w.len() as int) == path.seg
            &&& b == (ModeMachine { vm: b.vm, slots: a.slots.update(5, expansion::lit(byte)),
                segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: if taken { 83 } else { 21 }, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel
            &&& final(h).stack@.len() == 0 && final(h).fault == 0 && final(h).fuel + 19 == old(h).fuel
            &&& v[j+2].active.vm.stack == seq![a.slots[0], cursor]
            &&& v[j+3].active.vm.stack == seq![expansion::lit(byte)]
            &&& v[j+3].heaps == path.v.last().heaps.push(path.v.last().heaps.last())
            &&& v.last().heaps == v[j+3].heaps && v.last().callers == path.v.last().callers
            &&& p.at[83].live && p.at[21].live
            &&& turns[j+8].vm.frame.pc == 17 && turns[j+8].vm.stack == seq![eq.1.0, comments]
            &&& s[j+6] == *old(segment) && s[j+7] == s[j+8] && s.last() == *final(segment)
            &&& expansion::transition(&s[j+6], &s[j+7], expansion::Expansion::Numeric(10,
                expansion::lit(byte), expansion::lit(35)), Ok((eq.0, Some(eq.1))))
            &&& RowTrace::ordinary_operation(fs, compiler@, v[j+6], v[j+7], s[j+6], s[j+7])
            &&& RowTrace::ordinary_operation(fs, compiler@, v[j+8], v[j+9], s[j+8], s[j+9])
            &&& RowTrace::ordinary_operation(fs, compiler@, v[j+9], v[j+10], s[j+9], s[j+10])
        }),
{
    let (byte, eq, Ghost(read)) = ordinary_field_read_hash_model(h, segment, source, cursor, comments, compiler,
        Ghost(fs), Ghost(files), Ghost(p), Ghost(sites), Ghost(w), Ghost(o), Ghost(path))?;
    let ghost (head, receipts, prefix) = read;
    let ghost compared = *segment;
    let (taken, Ghost(result)) = ordinary_field_comment_model(h, segment, eq.1.0, comments, compiler,
        Ghost(fs), Ghost(files), Ghost(p), Ghost(sites), Ghost(head), Ghost(receipts), Ghost(prefix))?;
    proof {
        let (turns, answers, extended) = result;
        let j = w.len()-1;
        ordinary_line_join((w, o, path), read, result, false);
        assert(turns[j+8] == head[j+8] && head[j+8] == head.last());
        assert(extended.v[j+6] == prefix.v[j+6] && extended.v[j+7] == prefix.v[j+7]);
        assert(extended.seg[j+6] == prefix.seg[j+6] && extended.seg[j+7] == prefix.seg[j+7]);
        assert(extended.seg[j+8] == prefix.seg[j+8] && prefix.seg[j+8] == compared);
        assert forall |origin: ReplayWord| #[trigger] expansion::sourced(old(segment), origin)
            implies expansion::sourced(segment, origin) by {
            assert(expansion::sourced(&compared, origin));
        }
    }
    Ok((byte, taken, eq, Ghost(result)))
}

// Retain the actual seal and output word at each numeric instruction.
#[verifier::spinoff_prover]
fn ordinary_field_space_record(
    segment: &mut crate::scalar_closure::ReplaySegment, op: usize, x: ReplayWord, y: ReplayWord,
) -> (out: Result<(Option<crate::scalar_closure::Seal>, expansion::Written), crate::scalar_closure::SealFault>)
    requires old(segment).shaped(), op == 8 || op == 10,
    ensures final(segment).shaped(),
        forall |w: ReplayWord| #[trigger] expansion::sourced(old(segment), w) ==> expansion::sourced(final(segment), w),
        out.is_ok() ==> ({
            let (seal, written) = out.unwrap();
            &&& crate::front_guard::ordinary_space_numeric(*old(segment), op, x, y, (seal, written, *final(segment)))
            &&& written.0.value == if op == 8 { x.value | y.value } else { (x.value == y.value) as u64 }
        }),
{
    let (seal, written) = segment.expand(expansion::Expansion::Numeric(op, x, y))?;
    Ok((seal, written.unwrap()))
}

#[verifier::spinoff_prover]
fn ordinary_field_space_round_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, byte: ReplayWord, literal: u64,
    previous: Option<ReplayWord>, Ghost(fs): Ghost<Seq<procedure::Function>>, compiler: &[u8],
    Ghost(a): Ghost<ModeMachine>, Ghost(heaps): Ghost<Seq<ReplayHeap>>,
) -> (out: Result<(ReplayWord, Ghost<Seq<ModeMachine>>), crate::scalar_closure::SealFault>)
    requires ({
        let fold = previous.is_some();
        let i = a.vm.frame.pc as int;
        let code = fs[a.id as int].code@;
        &&& crate::front_guard::space_code(fs, a.id)
        &&& crate::front_guard::ordinary_space_round_start(a.vm.frame.pc, literal, fold)
        &&& code[i].depth == if fold { 1int } else { 0int }
        &&& code[i+1].depth == code[i].depth+1 && code[i+2].depth == code[i].depth+2
        &&& fold ==> code[i+3].depth == 2
        &&& a.vm.frame.base == 0 && a.slots == seq![byte]
        &&& a.vm.stack == if fold { seq![previous.unwrap()] } else { Seq::<ReplayWord>::empty() }
        &&& a.heap.kind() == 0 && a.segment == *old(segment) && old(segment).shaped()
        &&& heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words()
        &&& a.vm.fuel == old(h).fuel && values(a.vm.stack) == old(h).stack@
        &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
        &&& old(h).fault == 0 && old(h).fuel >= if fold { 10int } else { 6int }
    }),
    ensures final(segment).shaped(),
        old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(h).fuel + (if previous.is_some() { 10int } else { 6int }) == old(h).fuel,
        forall |w: ReplayWord| #[trigger] expansion::sourced(old(segment), w) ==> expansion::sourced(final(segment), w),
        out.is_ok() ==> ({
            let (word, path) = out.unwrap();
            let b = path@.last();
            let fold = previous.is_some();
            let n = if fold { 4int } else { 3int };
            let eq = (byte.value == literal) as u64;
            &&& crate::front_guard::ordinary_space_piece(fs, compiler@, path@, a, n)
            &&& path@.len() == n+1
            &&& word.value == if fold { previous.unwrap().value | eq } else { eq }
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc+n) as usize, ..a.vm.frame })
            &&& b.vm.stack == seq![word] && final(h).stack@ == seq![word.value] && b.vm.fuel == final(h).fuel
            &&& b.heap == a.heap && b.slots == a.slots && b.callers == a.callers && b.files == a.files && b.id == a.id
            &&& b.segment == *final(segment) && expansion::sourced(final(segment), word)
        }),
{
    let fold = previous.is_some();
    let Ghost(states) = binary::ordinary_field_space_digit(h, byte.value, literal, fold);
    let (seal, equal) = ordinary_field_space_record(segment, 10, byte, crate::control::literal(literal))?;
    let ghost compared = *segment;
    let ghost eq = (seal, equal, compared);
    let (result, Ghost(or)): (ReplayWord, Ghost<Option<crate::front_guard::OrdinarySpaceReceipt>>) =
        if let Some(prior) = previous {
        let combined = ordinary_field_space_record(segment, 8, prior, equal.0);
        proof {
            assert forall |w: ReplayWord| #[trigger] expansion::sourced(old(segment), w)
                implies expansion::sourced(segment, w) by {
                assert(expansion::sourced(&compared, w));
            }
        }
        let (seal, word) = combined?;
        let ghost receipt = Some((seal, word, *segment));
        (word.0, Ghost(receipt))
    } else {
        (equal.0, Ghost(None))
    };
    proof {
        assert(crate::front_guard::ordinary_space_measured(values(a.vm.stack), a.vm.fuel as int,
            byte.value, literal, fold, states));
    }
    let ghost path = crate::front_guard::ordinary_space_round_path(fs, compiler@, a, heaps, literal, states, eq, or);
    proof {
        let b = path.last();
        assert(b.vm.stack == seq![result]);
        assert(b.segment == *segment);
        assert(expansion::sourced(segment, result));
        assert(h.stack@ =~= seq![result.value]);
    }
    Ok((result, Ghost(path)))
}

#[verifier::spinoff_prover]
fn ordinary_field_space_digits_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, byte: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(child): Ghost<ModeMachine>, Ghost(heaps): Ghost<Seq<ReplayHeap>>,
) -> (out: Result<(ReplayWord, Ghost<(Seq<ModeMachine>, Seq<ModeMachine>, Seq<ModeMachine>, Seq<ModeMachine>)>),
    crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        child.id == crate::front_guard::ordinary_field_space_id(fs, sites.fields),
        child.vm.frame.pc == 0 && child.vm.frame.base == 0 && child.slots == seq![byte],
        child.vm.stack.len() == 0 && old(h).stack@.len() == 0 && child.vm.fuel == old(h).fuel,
        old(h).fault == 0 && old(h).fuel >= 36 && child.heap.kind() == 0,
        child.heap.words() == old(h).heap@ && child.heap.free() == old(h).memory,
        child.segment == *old(segment) && old(segment).shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == child.heap.words(),
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(segment).shaped(),
        forall |w: ReplayWord| #[trigger] expansion::sourced(old(segment), w) ==> expansion::sourced(final(segment), w),
        out.is_ok() ==> ({
            let (word, view) = out.unwrap();
            let (a, b, c, d) = view@;
            let end = d.last();
            &&& crate::front_guard::ordinary_space_piece(fs, compiler@, a, child, 3)
            &&& crate::front_guard::ordinary_space_piece(fs, compiler@, b, a.last(), 4)
            &&& crate::front_guard::ordinary_space_piece(fs, compiler@, c, b.last(), 4)
            &&& crate::front_guard::ordinary_space_piece(fs, compiler@, d, c.last(), 4)
            &&& word.value == ((byte.value == 32 || byte.value == 9 || byte.value == 10 || byte.value == 13) as u64)
            &&& end.vm.stack == seq![word] && final(h).stack@ == seq![word.value] && end.vm.fuel == final(h).fuel
            &&& final(h).fuel + 36 == old(h).fuel && end.segment == *final(segment)
            &&& expansion::sourced(final(segment), word)
        }),
{
    proof { crate::front_guard::ordinary_field_space_code(fs, sites.parse, sites.line, sites.fields, sites.row); }
    proof {
        let code = fs[child.id as int].code@;
        assert(child.vm.stack =~= Seq::<ReplayWord>::empty());
        assert(values(child.vm.stack) =~= h.stack@);
        assert(code[0].depth == 0 && code[1].depth == 1 && code[2].depth == 2);
    }
    let r0 = ordinary_field_space_round_model(h, segment, byte, 32, None, Ghost(fs), compiler, Ghost(child), Ghost(heaps));
    let (space, Ghost(a)) = r0?;
    let ghost s0 = *segment;
    proof { assert(values(a.last().vm.stack) =~= h.stack@); }
    let r1 = ordinary_field_space_round_model(h, segment, byte, 9, Some(space), Ghost(fs), compiler, Ghost(a.last()), Ghost(heaps));
    proof { ordinary_field_space_source_chain(*old(segment), s0, *segment); }
    let (tab, Ghost(b)) = r1?;
    let ghost s1 = *segment;
    proof { assert(values(b.last().vm.stack) =~= h.stack@); }
    let r2 = ordinary_field_space_round_model(h, segment, byte, 10, Some(tab), Ghost(fs), compiler, Ghost(b.last()), Ghost(heaps));
    proof { ordinary_field_space_source_chain(*old(segment), s1, *segment); }
    let (lf, Ghost(c)) = r2?;
    let ghost s2 = *segment;
    proof { assert(values(c.last().vm.stack) =~= h.stack@); }
    let r3 = ordinary_field_space_round_model(h, segment, byte, 13, Some(lf), Ghost(fs), compiler, Ghost(c.last()), Ghost(heaps));
    proof { ordinary_field_space_source_chain(*old(segment), s2, *segment); }
    let (word, Ghost(d)) = r3?;
    proof {
        let x = byte.value;
        let s = (x == 32) as u64;
        let t = (x == 9) as u64;
        let l = (x == 10) as u64;
        let c = (x == 13) as u64;
        assert((s | t | l | c) == (s != 0 || t != 0 || l != 0 || c != 0) as u64)
            by (bit_vector) requires s <= 1, t <= 1, l <= 1, c <= 1;
    }
    Ok((word, Ghost((a, b, c, d))))
}

proof fn ordinary_field_space_source_chain(
    a: crate::scalar_closure::ReplaySegment, b: crate::scalar_closure::ReplaySegment,
    c: crate::scalar_closure::ReplaySegment,
)
    requires forall |w: ReplayWord| #[trigger] expansion::sourced(&a, w) ==> expansion::sourced(&b, w),
        forall |w: ReplayWord| #[trigger] expansion::sourced(&b, w) ==> expansion::sourced(&c, w),
    ensures forall |w: ReplayWord| #[trigger] expansion::sourced(&a, w) ==> expansion::sourced(&c, w),
{
    assert forall |w: ReplayWord| #[trigger] expansion::sourced(&a, w) implies expansion::sourced(&c, w) by {
        assert(expansion::sourced(&b, w));
    }
}

// One real f4 visit on the H at either original fields Get(5) site.
#[verifier::spinoff_prover]
fn ordinary_field_space_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, byte: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(ReplayWord, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        p.located(fs, compiler@, sites.fields, files)
            && q.located(fs, compiler@, crate::front_guard::ordinary_field_space_id(fs, sites.fields), files),
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == sites.fields && crate::front_guard::ordinary_field_space_start(a.vm.frame.pc)
            &&& a.vm.frame.base == 0 && a.vm.frame.depth == 4 && p.at[a.vm.frame.pc as int].live
            &&& a.vm.stack.len() == 0 && a.slots.len() == 7 && a.slots[5] == byte
            &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.segment == *old(segment) && expansion::sourced(old(segment), byte)
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel >= 38,
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(segment).shaped(),
        forall |w: ReplayWord| #[trigger] expansion::sourced(old(segment), w) ==> expansion::sourced(final(segment), w),
        out.is_ok() ==> ({
            let (word, view) = out.unwrap();
            let (w, o, path) = trace;
            let (turns, answers, ext) = view@;
            let j = w.len()-1;
            let v = ext.v;
            let a = w.last();
            let b = turns.last();
            &&& ordinary_line_extends(trace, view@)
            &&& turns.len() == w.len()+18 && answers.len() == o.len()+18 && v.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, ext)
            &&& turns[j+1].vm.frame.pc == a.vm.frame.pc+1 && turns[j+1].vm.stack == seq![byte]
            &&& turns[j+2].slots == seq![byte]
            &&& turns[j+1].id == a.id && turns[j+1].slots == a.slots
            &&& turns[j+2].id == crate::front_guard::ordinary_field_space_id(fs, sites.fields)
            &&& forall |i: int| j+2 <= i <= j+17 ==> ({
                let p = #[trigger] turns[i];
                p.id == turns[j+2].id && p.vm.frame.pc == i-j-2 && p.slots == turns[j+2].slots
            })
            &&& v[j+1].call(fs, v[j+2]) && v[j+17].resume(fs, v[j+18])
            &&& v[j+17].callers == v[j+1].callers.push(v[j+1].active)
            &&& RowTrace::ordinary_shallower(v, j+2).index_of_first(true) == Some(16)
            &&& v.last().callers == path.v.last().callers && v.last().heaps == path.v.last().heaps
            &&& b == (ModeMachine { vm: b.vm, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc+2) as usize, ..a.vm.frame })
            &&& b.vm.stack == seq![word] && final(h).stack@ == seq![word.value] && b.vm.fuel == final(h).fuel
            &&& word.value == ((byte.value == 32 || byte.value == 9 || byte.value == 10 || byte.value == 13) as u64)
            &&& ext.seg.last() == *final(segment) && expansion::sourced(final(segment), word)
            &&& p.at[a.vm.frame.pc as int+2].live && final(h).fuel+38 == old(h).fuel
        }),
{
    let ghost (w, o, path) = trace;
    let ghost a = w.last();
    let ghost space = crate::front_guard::ordinary_field_space_id(fs, sites.fields);
    let ghost heaps = path.v.last().heaps;
    proof {
        crate::front_guard::ordinary_field_space_site_code(fs, sites.parse, sites.line, sites.fields, sites.row, a.vm.frame.pc);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        crate::front_guard::ordinary_space_prefix_state(fs, compiler@, w, path);
    }
    let (actual, Ghost(loaded)) = binary::ordinary_field_space_enter(h, byte.value,
        Ghost((fs, compiler@, files, sites.fields, space, p, q, a.vm.frame.pc as int)));
    proof { binary::ordinary_field_space_body(fs, compiler@, files, space, q); }
    let ghost (call, child) = crate::front_guard::ordinary_space_enter_path(fs, compiler@,
        sites.parse, sites.line, sites.fields, sites.row, a, heaps, byte, actual, loaded, h.fuel);
    let (word, Ghost(digits)) = ordinary_field_space_digits_model(
        h, segment, byte, compiler, Ghost(fs), Ghost(sites), Ghost(child), Ghost(heaps))?;
    let ghost result = crate::front_guard::ordinary_field_space_path(fs, compiler@,
        sites.parse, sites.line, sites.fields, sites.row, w, o, path, call, child, digits);
    Ok((word, Ghost(result)))
}

// Both sites record the same two numeric instructions, in their original order.
#[verifier::spinoff_prover]
fn ordinary_field_blank_prefix_receipts(
    segment: &mut crate::scalar_closure::ReplaySegment, byte: ReplayWord, space: ReplayWord,
) -> (out: Result<(crate::front_guard::OrdinaryRecordedWrite, crate::front_guard::OrdinaryRecordedWrite,
    Ghost<crate::scalar_closure::ReplaySegment>), crate::scalar_closure::SealFault>)
    requires old(segment).shaped(),
    ensures final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (eq, or, compared) = out.unwrap();
            &&& crate::front_guard::ordinary_field_blank_prefix_record(*old(segment), byte, space,
                (eq.0, eq.1, compared@), (or.0, or.1, *final(segment)))
            &&& (eq.1).0.value == (byte.value == 12) as u64
            &&& (or.1).0.value == (space.value | (byte.value == 12) as u64)
            &&& expansion::sourced(final(segment), (or.1).0)
        }),
{
    let eq = ordinary_field_space_record(segment, 10, byte, crate::control::literal(12))?;
    let ghost compared = *segment;
    let joined = ordinary_field_space_record(segment, 8, space, eq.1.0);
    proof { ordinary_field_space_source_chain(*old(segment), compared, *segment); }
    let or = joined?;
    Ok((eq, or, Ghost(compared)))
}

// Consume the whitespace word returned by f4 and preserve its origin through If.
#[verifier::spinoff_prover]
fn ordinary_field_blank_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, byte: ReplayWord, space: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(bool, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        p.located(fs, compiler@, sites.fields, files) && p.at[23].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == sites.fields && a.vm.frame == (crate::control::ReplayFrame { pc: 23, base: 0, depth: 4 })
            &&& a.slots.len() == 7 && a.slots[5] == byte && a.vm.stack == seq![space]
            &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.segment == *old(segment) && expansion::sourced(old(segment), byte) && expansion::sourced(old(segment), space)
        }),
        space.value == ((byte.value == 32 || byte.value == 9 || byte.value == 10 || byte.value == 13) as u64),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0
            && old(h).stack@ == seq![space.value] && old(h).fuel >= 11,
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(h).stack@.len() == 0 && final(h).fuel + 11 == old(h).fuel && final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (blank, view) = out.unwrap();
            let (w, o, path) = trace;
            let (turns, answers, ext) = view@;
            let j = w.len()-1;
            let a = w.last();
            let b = turns.last();
            let v = ext.v;
            let s = ext.seg;
            &&& ordinary_line_extends(trace, view@)
            &&& turns.len() == w.len()+5 && answers.len() == o.len()+5 && v.len() == turns.len() && s.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, ext)
            &&& blank == (space.value == 1 || byte.value == 12)
            &&& p.at[if blank { 28int } else { 33int }].live
            &&& b == (ModeMachine { vm: b.vm, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: if blank { 28 } else { 33 }, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel
            &&& forall |i: int| 0 <= i < 5 ==> ({
                let x = #[trigger] turns[j+i];
                &&& x.id == a.id && x.slots == a.slots && x.vm.frame.pc == 23+i
            })
            &&& turns[j+3].vm.stack[0] == space && turns[j+4].vm.stack.len() == 1
            &&& (turns[j+4].vm.stack.last().value != 0) == blank
            &&& turns[j+4].vm.fuel + 10 == a.vm.fuel
            &&& s[j+2] == *old(segment) && s.last() == *final(segment)
            &&& v.last().heaps == path.v.last().heaps && v.last().callers == path.v.last().callers
            &&& crate::front_guard::ordinary_field_blank_edges(fs, sites.fields, v, j)
            &&& RowTrace::ordinary_operation(fs, compiler@, v[j+2], v[j+3], s[j+2], s[j+3])
            &&& RowTrace::ordinary_operation(fs, compiler@, v[j+3], v[j+4], s[j+3], s[j+4])
            &&& RowTrace::ordinary_operation(fs, compiler@, v[j+4], v[j+5], s[j+4], s[j+5])
        }),
{
    let ghost (w, o, path) = trace;
    let ghost a = w.last();
    proof {
        crate::front_guard::ordinary_field_blank_code(fs, sites.parse, sites.line, sites.fields, sites.row);
        crate::front_guard::ordinary_space_prefix_state(fs, compiler@, w, path);
        assert(values(a.vm.stack) =~= h.stack@);
    }
    let (blank, Ghost(measured)) = binary::ordinary_field_blank_read(h, byte.value,
        Ghost((fs, compiler@, files, sites.fields, p)));
    let ((eq_seal, eq), (or_seal, or), Ghost(compared)) = ordinary_field_blank_prefix_receipts(segment, byte, space)?;
    let ghost combined = *segment;
    let branch = segment.expand(expansion::Expansion::Condition(or.0));
    proof { ordinary_field_space_source_chain(*old(segment), combined, *segment); }
    let (branch_seal, condition) = branch?;
    let condition = condition.unwrap();
    proof {
        crate::front_guard::ordinary_field_blank_mask(byte.value);
        assert(blank == (or.0.value != 0));
        assert(blank == (space.value == 1 || byte.value == 12));
        assert(crate::front_guard::ordinary_field_blank_record(a, byte, space,
            (eq_seal, eq, compared), (or_seal, or, combined), (branch_seal, condition, *segment)));
    }
    let ghost result = crate::front_guard::ordinary_field_blank_path(fs, compiler@,
        sites.parse, sites.line, sites.fields, sites.row, w, o, path, byte, space, measured, h.fuel,
        (eq_seal, eq, compared), (or_seal, or, combined), (branch_seal, condition, *segment));
    Ok((blank, Ghost(result)))
}

// Stop with the actual Or word still on the stack at PC52.
#[verifier::spinoff_prover]
fn ordinary_field_inner_mask_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, byte: ReplayWord, space: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(ReplayWord, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        p.located(fs, compiler@, sites.fields, files) && p.at[48].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == sites.fields && a.vm.frame == (crate::control::ReplayFrame { pc: 48, base: 0, depth: 4 })
            &&& a.slots.len() == 7 && a.slots[5] == byte && a.vm.stack == seq![space]
            &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.segment == *old(segment) && expansion::sourced(old(segment), byte) && expansion::sourced(old(segment), space)
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0
            && old(h).stack@ == seq![space.value] && old(h).fuel >= 10,
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(h).stack@ == seq![space.value | (byte.value == 12) as u64] && final(h).fuel + 10 == old(h).fuel,
        final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (mask, view) = out.unwrap();
            let (w, o, path) = trace;
            let (turns, answers, extended) = view@;
            let a = w.last();
            let b = turns.last();
            let j = w.len()-1;
            let v = extended.v;
            let s = extended.seg;
            &&& ordinary_line_extends(trace, view@)
            &&& turns.len() == w.len()+4 && answers.len() == o.len()+4
            &&& v.len() == turns.len() && s.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& crate::front_guard::ordinary_field_blank_prefix_edges(fs, sites.fields, v, j)
            &&& forall |i: int| j <= i <= j+4 ==> ({
                let p = #[trigger] turns[i];
                p.id == sites.fields && p.vm.frame.pc == 48+i-j && p.slots == a.slots
            })
            &&& mask.value == (space.value | (byte.value == 12) as u64)
            &&& turns[j+1].vm.stack == seq![space, byte]
            &&& turns[j+2].vm.stack == seq![space, byte, expansion::lit(12)]
            &&& turns[j+3].vm.stack.len() == 2 && turns[j+3].vm.stack[0] == space
            &&& b == (ModeMachine { vm: b.vm, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 52, ..a.vm.frame })
            &&& b.vm.stack == seq![mask] && final(h).stack@ == seq![mask.value] && b.vm.fuel == final(h).fuel
            &&& expansion::sourced(final(segment), mask) && b.slots[5] == byte
            &&& v.last().heaps == path.v.last().heaps && v.last().callers == path.v.last().callers
            &&& s[j+2] == *old(segment) && s[j+4] == *final(segment) && s.last() == *final(segment)
            &&& RowTrace::ordinary_operation(fs, compiler@, v[j+2], v[j+3], s[j+2], s[j+3])
            &&& RowTrace::ordinary_operation(fs, compiler@, v[j+3], v[j+4], s[j+3], s[j+4])
            &&& p.at[52].live
        }),
{
    let ghost (w, o, path) = trace;
    let ghost a = w.last();
    proof {
        crate::front_guard::ordinary_field_inner_mask_code(fs, sites.parse, sites.line, sites.fields, sites.row);
        crate::front_guard::ordinary_space_prefix_state(fs, compiler@, w, path);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        assert(values(a.vm.stack) =~= h.stack@);
    }
    let Ghost(measured) = binary::ordinary_field_blank_prefix_read(h, byte.value,
        Ghost((fs, compiler@, files, sites.fields, p, 48int)));
    let ((eq_seal, eq), (or_seal, or), Ghost(compared)) = ordinary_field_blank_prefix_receipts(segment, byte, space)?;
    let ghost result = crate::front_guard::ordinary_field_inner_mask_path(fs, compiler@,
        sites.parse, sites.line, sites.fields, sites.row, w, o, path, byte, space, measured,
        (eq_seal, eq, compared), (or_seal, or, *segment));
    Ok((or.0, Ghost(result)))
}

// Keep the four original receipts and the segment reached after each numeric instruction.
#[verifier::spinoff_prover]
fn ordinary_field_inner_comment_receipts(
    segment: &mut crate::scalar_closure::ReplaySegment, byte: ReplayWord, comments: ReplayWord, mask: ReplayWord,
) -> (out: Result<(
    crate::front_guard::OrdinaryRecordedWrite, crate::front_guard::OrdinaryRecordedWrite,
    crate::front_guard::OrdinaryRecordedWrite, crate::front_guard::OrdinaryRecordedWrite,
    Ghost<(crate::scalar_closure::ReplaySegment, crate::scalar_closure::ReplaySegment,
        crate::scalar_closure::ReplaySegment)>,
), crate::scalar_closure::SealFault>)
    requires old(segment).shaped(),
    ensures final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (eq, meet, or, branch, saved) = out.unwrap();
            let (compared, flagged, joined) = saved@;
            &&& crate::front_guard::ordinary_field_inner_comment_records(*old(segment), byte, comments, mask,
                (eq.0, eq.1, compared), (meet.0, meet.1, flagged), (or.0, or.1, joined),
                (branch.0, branch.1, *final(segment)))
            &&& (or.1).0.value == (mask.value | ((byte.value == 35) as u64 & comments.value))
        }),
{
    let eq = ordinary_field_space_record(segment, 10, byte, crate::control::literal(35))?;
    let ghost compared = *segment;
    let matched = segment.expand(expansion::Expansion::Numeric(7, eq.1.0, comments));
    proof { ordinary_field_space_source_chain(*old(segment), compared, *segment); }
    let (meet_seal, meet) = matched?;
    let meet = meet.unwrap();
    let ghost flagged = *segment;
    let combined = ordinary_field_space_record(segment, 8, mask, meet.0);
    proof { ordinary_field_space_source_chain(*old(segment), flagged, *segment); }
    let or = combined?;
    let ghost joined = *segment;
    let conditional = segment.expand(expansion::Expansion::Condition(or.1.0));
    proof { ordinary_field_space_source_chain(*old(segment), joined, *segment); }
    let (branch_seal, branch) = conditional?;
    let branch = branch.unwrap();
    Ok((eq, (meet_seal, meet), or, (branch_seal, branch), Ghost((compared, flagged, joined))))
}

// Stay on the H returned by the PC48 mask and finish only the inner decision.
#[verifier::spinoff_prover]
fn ordinary_field_inner_comment_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    byte: ReplayWord, comments: ReplayWord, mask: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(bool, Ghost<OrdinaryLineTrace>, Ghost<(Seq<procedure::ReplayState>, Option<procedure::ReplayState>)>),
    crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        p.located(fs, compiler@, sites.fields, files) && p.at[52].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == sites.fields && a.vm.frame == (crate::control::ReplayFrame { pc: 52, base: 0, depth: 4 })
            &&& a.slots.len() == 7 && a.slots[3] == comments && a.slots[5] == byte && a.vm.stack == seq![mask]
            &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.segment == *old(segment) && expansion::sourced(old(segment), byte)
            &&& expansion::sourced(old(segment), comments) && expansion::sourced(old(segment), mask)
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0
            && old(h).stack@ == seq![mask.value] && old(h).fuel >= 16,
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(h).stack@.len() == 0 && final(h).fuel + 16 == old(h).fuel && final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (taken, view, witness) = out.unwrap();
            let (w, o, path) = trace;
            let (turns, answers, extended) = view@;
            let (at, jump) = witness@;
            let a = w.last();
            let b = turns.last();
            let j = w.len()-1;
            let n = if taken { 8int } else { 7int };
            let v = extended.v;
            let s = extended.seg;
            &&& taken == ((mask.value | ((byte.value == 35) as u64 & comments.value)) != 0)
            &&& ordinary_line_extends(trace, view@)
            &&& turns.len() == w.len()+n && answers.len() == o.len()+n
            &&& v.len() == turns.len() && s.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& crate::front_guard::FieldInnerBlank::suffix_steps(fs, sites.fields, a.vm, path.v.last(), at, jump, v.last())
            &&& at == Seq::new(7, |i: int| v[j+i].active.vm)
            &&& at[0] == a.vm && at[3].stack[0] == mask && at[4].stack.last() == comments && at[5].stack[0] == mask
            &&& jump == if taken { Some(v[j+7].active.vm) } else { None }
            &&& taken ==> jump.unwrap().frame.pc == 59 && jump.unwrap().fuel == final(h).fuel
            &&& b == (ModeMachine { vm: b.vm, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: if taken { 66 } else { 61 }, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel
            &&& v.last().heaps == path.v.last().heaps && v.last().callers == path.v.last().callers
            &&& s[j+2] == *old(segment) && s[j+7] == *final(segment) && s.last() == *final(segment)
            &&& RowTrace::ordinary_operation(fs, compiler@, v[j+2], v[j+3], s[j+2], s[j+3])
            &&& RowTrace::ordinary_operation(fs, compiler@, v[j+4], v[j+5], s[j+4], s[j+5])
            &&& RowTrace::ordinary_operation(fs, compiler@, v[j+5], v[j+6], s[j+5], s[j+6])
            &&& RowTrace::ordinary_operation(fs, compiler@, v[j+6], v[j+7], s[j+6], s[j+7])
            &&& p.at[if taken { 66int } else { 61int }].live
        }),
{
    let ghost (w, o, path) = trace;
    let ghost a = w.last();
    proof {
        crate::front_guard::ordinary_field_inner_comment_code(fs, sites.parse, sites.line, sites.fields, sites.row);
        crate::front_guard::ordinary_space_prefix_state(fs, compiler@, w, path);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
    }
    let (taken, Ghost(steps)) = binary::ordinary_field_inner_comment_read(h, byte.value, comments.value,
        Ghost((fs, compiler@, files, sites.fields, p)));
    let (eq, meet, or, branch, Ghost(saved)) = ordinary_field_inner_comment_receipts(segment, byte, comments, mask)?;
    let ghost (compared, flagged, joined) = saved;
    let ghost (turns, answers, extended, at, jump) =
        crate::front_guard::ordinary_field_inner_comment_path(fs, compiler@,
            sites.parse, sites.line, sites.fields, sites.row, w, o, path, steps, h.fuel,
            (eq.0, eq.1, compared), (meet.0, meet.1, flagged), (or.0, or.1, joined), (branch.0, branch.1, *segment));
    Ok((taken, Ghost((turns, answers, extended)), Ghost((at, jump))))
}

// The real Add provides the value; its original record provides the stored word's origin.
#[verifier::spinoff_prover]
fn ordinary_field_inner_skip_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, cursor: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(ReplayWord, Ghost<OrdinaryLineTrace>, Ghost<crate::front_guard::FieldSkip>),
    crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        p.located(fs, compiler@, sites.fields, files) && p.at[61].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == sites.fields && a.vm.frame == (crate::control::ReplayFrame { pc: 61, base: 0, depth: 4 })
            &&& a.slots.len() == 7 && a.slots[1] == cursor && a.vm.stack.len() == 0
            &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.segment == *old(segment) && expansion::sourced(old(segment), cursor)
        }),
        cursor.value < u64::MAX,
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel >= 8,
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(h).stack@.len() == 0 && final(h).fuel + 8 == old(h).fuel && final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (next, view, witness) = out.unwrap();
            let (w, o, path) = trace;
            let (turns, answers, extended) = view@;
            let skip = witness@;
            let j = w.len()-1;
            let a = w.last();
            let b = turns.last();
            let v = extended.v;
            let s = extended.seg;
            &&& ordinary_line_extends(trace, view@)
            &&& turns.len() == w.len()+6 && answers.len() == o.len()+6
            &&& v.len() == turns.len() && s.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& skip.steps(fs, sites.fields) && skip.start == path.v.last() && skip.next == v.last()
            &&& skip.start.active.vm == a.vm && skip.next.active.vm == b.vm
            &&& skip.one.stack == seq![cursor] && skip.add.stack == seq![cursor, expansion::lit(1)]
            &&& skip.store.stack == seq![next] && skip.jump is None
            &&& skip.back.frame.pc == 65 && skip.head.frame.pc == 35
            &&& skip.back.fuel == skip.head.fuel && skip.head.fuel == final(h).fuel+1
            &&& b == (ModeMachine { vm: b.vm, segment: *final(segment), slots: a.slots.update(1, next), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 36, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel && b.heap.words() == final(h).heap@
            &&& next.value as int == cursor.value as int+1 && next.origin.is_some()
            &&& expansion::sourced(final(segment), next) && p.at[36].live
            &&& v.last().heaps == path.v.last().heaps && v.last().callers == path.v.last().callers
            &&& s[j+2] == *old(segment) && s[j+3] == *final(segment) && s.last() == *final(segment)
            &&& RowTrace::ordinary_operation(fs, compiler@, v[j+2], v[j+3], s[j+2], s[j+3])
        }),
{
    let ghost (w, o, path) = trace;
    proof {
        crate::front_guard::ordinary_field_inner_skip_code(fs, sites.parse, sites.line, sites.fields, sites.row);
        crate::front_guard::ordinary_space_prefix_state(fs, compiler@, w, path);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
    }
    let mut actual = cursor.value;
    let Ghost(states) = binary::ordinary_field_inner_skip_read(h, &mut actual,
        Ghost((fs, compiler@, files, sites.fields, p)));
    let request = expansion::Expansion::Numeric(0, cursor, crate::control::literal(1));
    let (seal, written) = segment.expand(request)?;
    let written = written.unwrap();
    let ghost measured = Seq::new(states.len(), |i: int| (states[i].stack@, states[i].fuel));
    let ghost (turns, answers, extended, skip) = crate::front_guard::ordinary_field_inner_skip_path(
        fs, compiler@, sites.parse, sites.line, sites.fields, sites.row, w, o, path, measured, h.fuel,
        *segment, (seal, written));
    proof { assert(written.0.value == actual); }
    Ok((written.0, Ghost((turns, answers, extended)), Ghost(skip)))
}

// Give FieldInnerVisit the skip attached to this exact PC52 decision.
#[verifier::spinoff_prover]
fn ordinary_field_inner_skip_after_comment(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, cursor: ReplayWord,
    byte: ReplayWord, comments: ReplayWord, mask: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(bool, ReplayWord, Ghost<OrdinaryLineTrace>,
    Ghost<(Seq<procedure::ReplayState>, Option<procedure::ReplayState>, Option<crate::front_guard::FieldSkip>)>),
    crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        p.located(fs, compiler@, sites.fields, files) && p.at[52].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == sites.fields && a.vm.frame == (crate::control::ReplayFrame { pc: 52, base: 0, depth: 4 })
            &&& a.slots.len() == 7 && a.slots[1] == cursor && a.slots[3] == comments && a.slots[5] == byte
            &&& a.vm.stack == seq![mask]
            &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.segment == *old(segment) && expansion::sourced(old(segment), cursor)
            &&& expansion::sourced(old(segment), byte) && expansion::sourced(old(segment), comments)
            &&& expansion::sourced(old(segment), mask)
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0
            && old(h).stack@ == seq![mask.value] && old(h).fuel >= 16,
        (mask.value | ((byte.value == 35) as u64 & comments.value)) == 0
            ==> cursor.value < u64::MAX && old(h).fuel >= 24,
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(h).stack@.len() == 0 && final(segment).shaped(),
        forall |w: ReplayWord| #[trigger] expansion::sourced(old(segment), w) ==> expansion::sourced(final(segment), w),
        out.is_ok() ==> ({
            let (taken, next, view, witness) = out.unwrap();
            let (w, o, path) = trace;
            let (turns, answers, extended) = view@;
            let (at, jump, skip) = witness@;
            let a = w.last();
            let b = turns.last();
            let j = w.len()-1;
            let v = extended.v;
            &&& taken == ((mask.value | ((byte.value == 35) as u64 & comments.value)) != 0)
            &&& ordinary_line_extends(trace, view@)
            &&& v.len() == turns.len() && extended.seg.len() == turns.len() && answers.len()+1 == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& at == Seq::new(7, |i: int| v[j+i].active.vm)
            &&& b.slots == a.slots.update(1, next) && b.vm.fuel == final(h).fuel && b.vm.stack.len() == 0
            &&& b == (ModeMachine { vm: b.vm, slots: b.slots, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: if taken { 66 } else { 36 }, ..a.vm.frame })
            &&& p.at[b.vm.frame.pc as int].live
            &&& b.segment == *final(segment) && v.last().heaps == path.v.last().heaps
            &&& v.last().callers == path.v.last().callers && expansion::sourced(final(segment), next)
            &&& if taken {
                &&& turns.len() == w.len()+8 && skip is None && next == cursor
                &&& b.vm.frame.pc == 66 && final(h).fuel + 16 == old(h).fuel
                &&& crate::front_guard::FieldInnerBlank::suffix_steps(fs, sites.fields, a.vm, path.v.last(), at, jump, v.last())
            } else {
                &&& turns.len() == w.len()+13 && skip is Some && jump is None
                &&& b.vm.frame.pc == 36 && final(h).fuel + 24 == old(h).fuel
                &&& next.value as int == cursor.value as int+1 && next.origin.is_some()
                &&& skip.unwrap().steps(fs, sites.fields) && skip.unwrap().start == v[j+7] && skip.unwrap().next == v.last()
                &&& skip.unwrap().store.stack == seq![next]
                &&& v[j+7].active.vm.frame.pc == 61
                &&& crate::front_guard::FieldInnerBlank::suffix_steps(fs, sites.fields, a.vm, path.v.last(), at, jump, v[j+7])
            }
        }),
{
    let (taken, Ghost(mid), Ghost(witness)) = ordinary_field_inner_comment_model(
        h, segment, byte, comments, mask, compiler, Ghost(fs), Ghost(files), Ghost(p), Ghost(sites), Ghost(trace))?;
    let ghost (at, jump) = witness;
    if taken {
        proof {
            let (w, _, _) = trace;
            assert(w.last().slots.update(1, cursor) =~= w.last().slots);
        }
        return Ok((taken, cursor, Ghost(mid), Ghost((at, jump, None))));
    }
    let ghost compared = *segment;
    let ghost comment_fuel = h.fuel;
    let continued = ordinary_field_inner_skip_model(h, segment, cursor, compiler,
        Ghost(fs), Ghost(files), Ghost(p), Ghost(sites), Ghost(mid));
    proof { ordinary_field_space_source_chain(*old(segment), compared, *segment); }
    let (next, Ghost(end), Ghost(skip)) = continued?;
    proof {
        ordinary_line_chain(trace, mid, end);
        let (w, _, path) = trace;
        let j = w.len()-1;
        let a = w.last();
        let b = end.0.last();
        let v = end.2.v;
        assert(mid.2.v.last() == mid.2.v[j+7] && mid.2.v[j+7] == end.2.v[j+7]);
        assert(at == Seq::new(7, |i: int| end.2.v[j+i].active.vm)) by {
            assert forall |i: int| 0 <= i < 7 implies #[trigger] end.2.v[j+i] == mid.2.v[j+i] by {}
        }
        assert(h.fuel + 8 == comment_fuel && comment_fuel + 16 == old(h).fuel);
        assert(end.0.len() == w.len()+13 && end.1.len()+1 == end.0.len());
        assert(b.slots == a.slots.update(1, next) && b.vm.fuel == h.fuel && b.vm.stack.len() == 0);
        assert(b.segment == *segment);
        assert(v.last().heaps == path.v.last().heaps && v.last().callers == path.v.last().callers);
        assert(skip.steps(fs, sites.fields) && skip.start == v[j+7] && skip.next == v.last());
        assert(v[j+7].active.vm.frame.pc == 61);
        assert(crate::front_guard::FieldInnerBlank::suffix_steps(
            fs, sites.fields, a.vm, path.v.last(), at, jump, v[j+7]));
    }
    Ok((taken, next, Ghost(end), Ghost((at, jump, Some(skip)))))
}

// Put the returned f4 frame and its mask instructions on the same projected path.
#[verifier::spinoff_prover]
proof fn ordinary_field_inner_mask_visit_sites(
    fs: Seq<procedure::Function>, bytes: Seq<u8>, w: Seq<ModeMachine>,
    path: crate::front_guard::DrivePath, sites: OrdinaryParseSites, j: int,
)
    requires crate::front_guard::mode_zero_parse_prefix(fs, bytes, w, path),
        crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@), 0 <= j && j+22 < path.v.len() == w.len(),
        ({
            let fields = sites.fields;
            let child = crate::front_guard::ordinary_field_space_id(fs, fields);
            &&& w[j].id == fields && w[j].vm.frame.pc == 46
            &&& w[j+1].id == fields && w[j+1].vm.frame.pc == 47 && w[j+1].slots == w[j].slots
            &&& forall |i: int| j+2 <= i <= j+17 ==> ({
                let p = #[trigger] w[i];
                p.id == child && p.vm.frame.pc == i-j-2 && p.slots == w[j+2].slots
            })
            &&& forall |i: int| j+18 <= i <= j+22 ==> ({
                let p = #[trigger] w[i];
                p.id == fields && p.vm.frame.pc == 46+i-j-16 && p.slots == w[j].slots
            })
        }),
    ensures crate::front_guard::ordinary_field_space_witness_sites(fs, path.v, sites.fields,
        crate::front_guard::ordinary_field_space_id(fs, sites.fields), j, 46),
{
    let fields = sites.fields;
    let child = crate::front_guard::ordinary_field_space_id(fs, fields);
    let v = path.v;
    crate::front_guard::ordinary_field_space_site_code(fs, sites.parse, sites.line, fields, sites.row, 46);
    crate::front_guard::ordinary_field_inner_mask_code(fs, sites.parse, sites.line, fields, sites.row);
    crate::front_guard::ordinary_parse_row_frame(fs, bytes, w, path, j);
    crate::front_guard::ordinary_parse_row_frame(fs, bytes, w, path, j+2);
    assert forall |i: int| j+2 <= i <= j+17 implies ({
        let r = #[trigger] v[i];
        r.active.id == child && r.active.vm.frame.pc == i-j-2 && r.active.slots == v[j+2].active.slots
    }) by {
        crate::front_guard::ordinary_parse_row_frame(fs, bytes, w, path, i);
        assert(w[i].id == child && w[i].vm.frame.pc == i-j-2 && w[i].slots == w[j+2].slots);
    }
    assert forall |i: int| (j <= i <= j+1 || j+18 <= i <= j+22) implies ({
        let r = #[trigger] v[i];
        r.active.id == fields && r.active.vm.frame.pc == 46+(if i < j+2 {i-j} else {i-j-16})
            && r.active.slots == v[j].active.slots
    }) by {
        crate::front_guard::ordinary_parse_row_frame(fs, bytes, w, path, i);
        if i < j+2 { assert(i == j || i == j+1); }
        else {
            assert(w[i].id == fields && w[i].vm.frame.pc == 46+i-j-16 && w[i].slots == w[j].slots);
        }
    }
}

// Take the original byte, run f4, and retain the two original mask writes.
#[verifier::spinoff_prover]
fn ordinary_field_inner_mask_visit(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, source: ReplayWord, cursor: ReplayWord,
    compiler: &[u8], Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(ReplayWord, ReplayWord, Ghost<(OrdinaryLineTrace, Seq<procedure::ReplayState>)>),
    crate::scalar_closure::SealFault>)
    requires
        crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        p.located(fs, compiler@, sites.fields, files) && p.at[42].live
            && q.located(fs, compiler@, crate::front_guard::ordinary_field_space_id(fs, sites.fields), files),
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& crate::front_guard::ordinary_field_inner_byte_start(a, sites.fields)
            &&& a.slots[0] == source && a.slots[1] == cursor
            &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.segment == *old(segment)
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0
            && old(h).stack@.len() == 0 && old(h).fuel >= 55,
    ensures
        old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (byte, mask, evidence) = out.unwrap();
            let (next, read) = evidence@;
            let a = trace.0.last();
            let b = next.0.last();
            let v = next.2.v;
            let i = trace.0.len()-1;
            let j = i+4;
            &&& byte == expansion::lit(old(h).view_cells(source.value)[cursor.value as int])
            &&& mask.value == (byte.value == 32 || byte.value == 9 || byte.value == 10 || byte.value == 13 || byte.value == 12) as u64
            &&& ordinary_line_extends(trace, next)
            &&& next.0.len() == trace.0.len()+26 && next.1.len()+1 == next.0.len()
            &&& v.len() == next.0.len() && next.2.seg.len() == v.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, next.0, next.1, 5, next.1.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, next.0, next.2)
            &&& read == Seq::new(5, |k: int| v[i+k].active.vm)
            &&& crate::front_guard::byte_steps(fs, sites.fields, v[i], read, v[j].active.slots)
            &&& v[j] == (RowPoint {
                active: crate::front_guard::RowFrame { id: sites.fields, vm: read[4], slots: v[j].active.slots },
                heaps: v[i].heaps.push(v[i].heaps.last()), ..v[i]
            })
            &&& crate::front_guard::ordinary_field_space_witness_sites(fs, v, sites.fields,
                crate::front_guard::ordinary_field_space_id(fs, sites.fields), j, 46)
            &&& b == (ModeMachine { vm: b.vm, slots: a.slots.update(5, byte), segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 52, ..a.vm.frame })
            &&& b.vm.stack == seq![mask] && final(h).stack@ == seq![mask.value]
            &&& b.vm.fuel == final(h).fuel && final(h).fuel + 55 == old(h).fuel
            &&& next.2.seg.last() == *final(segment) && p.at[52].live
            &&& expansion::sourced(final(segment), mask)
        }),
{
    let (value, Ghost(loaded), Ghost(read)) = ordinary_field_inner_byte_model(
        h, segment, source, cursor, compiler, Ghost(fs), Ghost(files), Ghost(p), Ghost(sites), Ghost(trace));
    let byte = crate::control::literal(value);
    let (space, Ghost(spaced)) = ordinary_field_space_model(
        h, segment, byte, compiler, Ghost(fs), Ghost(files), Ghost(p), Ghost(q), Ghost(sites), Ghost(loaded))?;
    let ghost middle = *segment;
    let (mask, Ghost(next)) = ordinary_field_inner_mask_model(
        h, segment, byte, space, compiler, Ghost(fs), Ghost(files), Ghost(p), Ghost(sites), Ghost(spaced))?;
    proof {
        ordinary_field_space_source_chain(*old(segment), middle, *segment);
        ordinary_line_chain(loaded, spaced, next);
        ordinary_line_chain(trace, loaded, next);
        let i = trace.0.len()-1;
        let j = i+4;
        let v = next.2.v;
        let rows = loaded.2.v;
        let child = crate::front_guard::ordinary_field_space_id(fs, sites.fields);
        assert(rows[i] == trace.2.v.last() && rows[j] == rows.last());
        assert(loaded.0.last().slots == trace.0.last().slots.update(5, byte));
        crate::front_guard::ordinary_parse_row_frame(fs, compiler@, trace.0, trace.2, i);
        crate::front_guard::ordinary_parse_row_frame(fs, compiler@, loaded.0, loaded.2, j);
        assert forall |k: int| i <= k <= j implies #[trigger] v[k] == rows[k] by {}
        assert(read == Seq::new(5, |k: int| v[i+k].active.vm));
        assert forall |k: int| j <= k <= j+18 implies #[trigger] next.0[k] == spaced.0[k] by {}
        assert(spaced.0[j+2].id == child);
        ordinary_field_inner_mask_visit_sites(fs, compiler@, next.0, next.2, sites, j);
        crate::front_guard::ordinary_field_blank_mask(byte.value);
        assert(mask.value == (space.value | (byte.value == 12) as u64));
    }
    Ok((byte, mask, Ghost((next, read))))
}

// The physical token start is the current cursor; its checked origin comes
// from slot 1 of this invocation's ordinary path.
#[verifier::spinoff_prover]
fn ordinary_field_body_enter_model(
    h: &mut H, segment: &crate::scalar_closure::ReplaySegment, cursor: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: (u64, Ghost<OrdinaryLineTrace>))
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        p.located(fs, compiler@, sites.fields, files) && p.at[33].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == sites.fields && a.vm.frame == (crate::control::ReplayFrame { pc: 33, base: 0, depth: 4 })
            &&& a.vm.stack.len() == 0 && a.slots.len() == 7 && a.slots[1] == cursor
            &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@
            &&& a.heap.free() == old(h).memory && a.segment == *segment
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel >= 3,
    ensures ({
        let (saved, view) = out;
        let (w, o, path) = trace;
        let (turns, answers, extended) = view@;
        let j = w.len()-1;
        let a = w.last();
        let b = turns.last();
        let v = extended.v;
        &&& ordinary_line_extends(trace, view@)
        &&& turns.len() == w.len()+3 && answers.len() == o.len()+3 && v.len() == turns.len()
        &&& extended.seg.len() == turns.len()
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
        &&& crate::front_guard::ordinary_field_body_entry_edges(fs, sites.fields, v, j)
        &&& turns[j+1].vm.frame.pc == 34 && turns[j+1].vm.stack == seq![cursor]
        &&& turns[j+2].vm.frame.pc == 35 && turns[j+2].vm.stack.len() == 0
        &&& b == (ModeMachine { vm: b.vm, slots: a.slots.update(6, cursor), ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 36, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel && b.heap.words() == final(h).heap@
        &&& saved == cursor.value && b.slots[6] == cursor && extended.seg.last() == *segment
        &&& v.last().heaps == path.v.last().heaps && v.last().callers == path.v.last().callers
        &&& p.at[36].live && final(h).stack@.len() == 0 && final(h).fuel + 3 == old(h).fuel
        &&& final(h).fault == 0 && old(h).env(final(h)) && final(h).heap@ == old(h).heap@
    }),
{
    proof { crate::front_guard::ordinary_field_body_entry_code(fs, sites.parse, sites.line, sites.fields, sites.row); }
    let (saved, Ghost(measured)) = binary::ordinary_field_body_enter_read(h, cursor.value,
        Ghost((fs, compiler@, files, sites.fields, p)));
    let ghost (loaded, stored) = measured;
    let ghost (w, o, path) = trace;
    let ghost result = crate::front_guard::ordinary_field_body_entry_path(fs, compiler@,
        sites.parse, sites.line, sites.fields, sites.row, w, o, path, saved, (loaded, stored, h.fuel));
    (saved, Ghost(result))
}

// Run the inner cursor/stop test on the same H, then record its original words.
#[verifier::spinoff_prover]
fn ordinary_field_inner_guard_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, cursor: ReplayWord, stop: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(bool, Ghost<OrdinaryLineTrace>, Ghost<crate::front_guard::FieldGuard>), crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        p.located(fs, compiler@, sites.fields, files) && p.at[36].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == sites.fields && a.vm.frame == (crate::control::ReplayFrame { pc: 36, base: 0, depth: 4 })
            &&& a.slots.len() == 7 && a.slots[1] == cursor && a.slots[2] == stop && a.vm.stack.len() == 0
            &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.segment == *old(segment)
            &&& expansion::sourced(old(segment), cursor) && expansion::sourced(old(segment), stop)
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel >= 7,
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(h).stack@.len() == 0 && final(h).fuel + 7 == old(h).fuel && final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (equal, view, recorded) = out.unwrap();
            let (w, o, path) = trace;
            let (turns, answers, extended) = view@;
            let a = w.last();
            let b = turns.last();
            let j = w.len()-1;
            let n = if equal { 5int } else { 4int };
            let guard = recorded@;
            &&& equal == (cursor.value == stop.value)
            &&& p.at[if equal { 66int } else { 42int }].live
            &&& ordinary_line_extends(trace, view@)
            &&& turns.len() == w.len()+n && answers.len() == o.len()+n
            &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& guard.steps(fs, sites.fields, path.v.last()) && guard.next == extended.v.last()
            &&& guard.limit.stack == seq![cursor] && guard.compare.stack == seq![cursor, stop]
            &&& (guard.test.stack.last().value != 0) == equal
            &&& guard.jump == if equal { Some(extended.v[j+4].active.vm) } else { None }
            &&& b == (ModeMachine { vm: b.vm, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: if equal { 66 } else { 42 }, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel && b.heap.words() == final(h).heap@
            &&& extended.v.last().heaps == path.v.last().heaps && extended.v.last().callers == path.v.last().callers
            &&& extended.seg[j+2] == *old(segment) && extended.seg[j+4] == *final(segment)
            &&& extended.seg.last() == *final(segment)
        }),
{
    let ghost (w, o, path) = trace;
    let ghost a = w.last();
    proof {
        crate::front_guard::ordinary_field_inner_guard_code(fs, sites.parse, sites.line, sites.fields, sites.row);
        crate::front_guard::ordinary_space_prefix_state(fs, compiler@, w, path);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
    }
    let (equal, Ghost(measured)) = binary::ordinary_field_guard_read(h, cursor.value, stop.value,
        Ghost((fs, compiler@, files, sites.fields, p, 36int)));
    let (Ghost(compared), equality, conditional) = ordinary_record_line_compare(segment, cursor, stop);
    let (eq_seal, eq) = equality?;
    let eq = eq.unwrap();
    let (condition_seal, branch) = conditional.unwrap()?;
    let branch = branch.unwrap();
    let ghost (turns, answers, extended, guard) = crate::front_guard::ordinary_field_inner_guard_path(
        fs, compiler@, sites.parse, sites.line, sites.fields, sites.row, w, o, path, measured, h.fuel,
        (eq_seal, eq, compared), (condition_seal, branch, *segment));
    proof {
        assert(ordinary_line_extends(trace, (turns, answers, extended)));
        assert(guard.limit.stack == seq![cursor] && guard.compare.stack == seq![cursor, stop]);
        assert((guard.test.stack.last().value != 0) == equal);
    }
    Ok((equal, Ghost((turns, answers, extended)), Ghost(guard)))
}

// Read the next outer guard on the live receiver after a field was committed.
#[verifier::spinoff_prover]
fn ordinary_field_outer_guard_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, cursor: ReplayWord, stop: ReplayWord, compiler: &[u8],
    Ghost(site): Ghost<(Seq<procedure::Function>, render::Output, render::Positions)>,
    Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(bool, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires ({
        let (fs, files, p) = site;
        let (w, o, path) = trace;
        let a = w.last();
        &&& crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row)
        &&& procedure::valid_program(fs, procedure::PRIMITIVES@)
        &&& fs[sites.parse as int].code@.len() <= usize::MAX
        &&& p.located(fs, compiler@, sites.fields, files) && p.at[3].live
        &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
        &&& crate::front_guard::ordinary_field_outer_start(a, sites.fields)
        &&& a.slots[1] == cursor && a.slots[2] == stop && a.segment == *old(segment)
        &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
        &&& old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).stack@.len() == 0
        &&& old(h).fuel >= 7
    }),
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(h).stack@.len() == 0 && final(h).fuel + 7 == old(h).fuel && final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (done, evidence) = out.unwrap();
            let (turns, answers, path) = evidence@;
            let a = trace.0.last();
            let b = turns.last();
            let n = if done { 5int } else { 4int };
            &&& done == (cursor.value == stop.value)
            &&& ordinary_line_extends(trace, evidence@)
            &&& turns.len() == trace.0.len()+n && answers.len() == trace.1.len()+n
            &&& path.v.len() == turns.len() && path.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(site.0, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(site.0, compiler@, turns, path)
            &&& path.v.last().heaps == trace.2.v.last().heaps && path.seg.last() == *final(segment)
            &&& b == (ModeMachine { vm: b.vm, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: if done { 83 } else { 9 }, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel
            &&& site.2.at[if done { 83int } else { 9int }].live
            &&& !done ==> crate::front_guard::ordinary_field_read_start(b, sites.fields)
        }),
{
    let ghost (fs, files, p) = site;
    let ghost (w, o, path) = trace;
    proof {
        crate::front_guard::ordinary_field_blank_advance_code(fs, sites.parse, sites.line, sites.fields, sites.row);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        crate::front_guard::ordinary_space_prefix_state(fs, compiler@, w, path);
    }
    let (done, Ghost(measured)) = binary::ordinary_field_guard_read(h, cursor.value, stop.value,
        Ghost((fs, compiler@, files, sites.fields, p, 3int)));
    let (Ghost(compared), equality, conditional) = ordinary_record_line_compare(segment, cursor, stop);
    let (eq_seal, equal) = equality?;
    let (branch_seal, branch) = conditional.unwrap()?;
    let ghost result = crate::front_guard::ordinary_field_outer_guard_path(
        fs, compiler@, sites.parse, sites.line, sites.fields, sites.row, w, o, path, measured, h.fuel,
        (eq_seal, equal.unwrap(), compared), (branch_seal, branch.unwrap(), *segment));
    proof { assert(ordinary_line_extends(trace, result)); }
    Ok((done, Ghost(result)))
}

spec fn ordinary_field_inner_stops(byte: u64, comments: u64) -> bool {
    byte == 32 || byte == 9 || byte == 10 || byte == 13 || byte == 12
        || ((byte == 35) as u64 & comments) != 0
}

// Run one inner iteration on the same H and return the visit used by FieldBody.
#[verifier::spinoff_prover]
fn ordinary_field_inner_visit_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, source: ReplayWord, cursor: ReplayWord,
    stop: ReplayWord, comments: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(trace): Ghost<OrdinaryLineTrace>, Ghost(canonical): Ghost<RowPoint>,
) -> (out: Result<(bool, ReplayWord, Ghost<(OrdinaryLineTrace, crate::front_guard::FieldInnerVisit)>),
    crate::scalar_closure::SealFault>)
    requires
        crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        p.located(fs, compiler@, sites.fields, files) && p.at[36].live
            && q.located(fs, compiler@, crate::front_guard::ordinary_field_space_id(fs, sites.fields), files),
        ({
            let (w, o, path) = trace;
            let a = w.last();
            let raw = path.v.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == sites.fields && a.vm.frame == (crate::control::ReplayFrame { pc: 36, base: 0, depth: 4 })
            &&& a.slots.len() == 7 && a.slots[0] == source && a.slots[1] == cursor && a.slots[2] == stop
            &&& a.slots[3] == comments && a.vm.stack.len() == 0 && a.heap.handle(source.value as int)
            &&& !crate::buffer_rules::is_stream_spec(0, source.value)
            &&& cursor.value <= stop.value <= old(h).view_cells(source.value).len() <= 524288
            &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.segment == *old(segment)
            &&& expansion::sourced(old(segment), cursor) && expansion::sourced(old(segment), stop)
            &&& expansion::sourced(old(segment), comments)
            &&& canonical == (RowPoint { heaps: canonical.heaps, ..raw })
            &&& canonical.heaps.len() > 0 && raw.heaps.len() > 0 && canonical.heaps.last() == raw.heaps.last()
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).stack@.len() == 0,
        old(h).fuel >= if cursor.value == stop.value { 7int } else {
            let byte = old(h).view_cells(source.value)[cursor.value as int];
            if ordinary_field_inner_stops(byte, comments.value) { 78int } else { 86int }
        },
    ensures
        old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (done, next_cursor, evidence) = out.unwrap();
            let (next, visit) = evidence@;
            let a = trace.0.last();
            let b = next.0.last();
            let passed = cursor.value == stop.value;
            let byte = old(h).view_cells(source.value)[cursor.value as int];
            let raw = trace.2.v.last();
            let endpoint = next.2.v.last();
            let n = if passed { 5int } else if done { 38int } else { 43int };
            &&& done == (passed || ordinary_field_inner_stops(byte, comments.value))
            &&& ordinary_line_extends(trace, next)
            &&& next.0.len() == trace.0.len()+n && next.1.len()+1 == next.0.len()
            &&& next.2.v.len() == next.0.len() && next.2.seg.len() == next.2.v.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, next.0, next.1, 5, next.1.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, next.0, next.2)
            &&& visit.steps(fs, sites.fields, canonical, RowPoint { heaps: canonical.heaps, ..endpoint })
            &&& visit.read.len() == if passed { 0int } else { 5int }
            &&& endpoint.heaps == if passed { raw.heaps } else { raw.heaps.push(raw.heaps.last()) }
            &&& b == (ModeMachine { vm: b.vm, slots: b.slots, segment: *final(segment), ..a })
            &&& b.slots == if passed { a.slots } else { a.slots.update(5, expansion::lit(byte)).update(1, next_cursor) }
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: if done { 66 } else { 36 }, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && final(h).stack@.len() == 0 && b.vm.fuel == final(h).fuel
            &&& p.at[b.vm.frame.pc as int].live
            &&& expansion::sourced(final(segment), next_cursor)
            &&& if done { next_cursor == cursor } else { next_cursor.value as int == cursor.value as int+1 && next_cursor.origin.is_some() }
            &&& final(h).fuel + (if passed { 7int } else if done { 78int } else { 86int }) == old(h).fuel
            &&& next.2.seg.last() == *final(segment)
        }),
{
    let (equal, Ghost(checked), Ghost(guard)) = ordinary_field_inner_guard_model(
        h, segment, cursor, stop, compiler, Ghost(fs), Ghost(files), Ghost(p), Ghost(sites), Ghost(trace))?;
    let ghost raw = trace.2.v.last();
    if equal {
        proof {
            crate::front_guard::ordinary_parse_row_frame(
                fs, compiler@, checked.0, checked.2, checked.2.v.len()-1);
            assert(guard.next.active.vm.frame.pc == 66);
        }
        let ghost visit = crate::front_guard::FieldInnerVisit::ordinary_inner_visit_at_limit(
            fs, sites.fields, raw, canonical, guard);
        return Ok((true, cursor, Ghost((checked, visit))));
    }
    let ghost checked_segment = *segment;
    proof {
        let a = checked.0.last();
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, checked.0, checked.2);
        crate::front_guard::ordinary_parse_row_frame(fs, compiler@, checked.0, checked.2, checked.2.v.len()-1);
        assert(guard.next.active.vm.frame.pc == 42);
        assert(h.view_cells(source.value) == old(h).view_cells(source.value));
        crate::front_guard::ordinary_space_prefix_state(fs, compiler@, checked.0, checked.2);
        assert(crate::front_guard::ordinary_field_inner_byte_start(a, sites.fields));
    }
    let (byte, mask, Ghost(observed)) = ordinary_field_inner_mask_visit(h, segment, source, cursor, compiler,
        Ghost(fs), Ghost(files), Ghost(p), Ghost(q), Ghost(sites), Ghost(checked))?;
    let ghost (masked, read) = observed;
    let ghost masked_segment = *segment;
    proof {
        ordinary_field_space_source_chain(*old(segment), checked_segment, masked_segment);
        let m = mask.value;
        let flag = (byte.value == 35) as u64 & comments.value;
        assert((m | flag) == 0 <==> m == 0 && flag == 0) by (bit_vector);
        assert((m | flag) == 0 <==> !ordinary_field_inner_stops(byte.value, comments.value));
        assert(h.fuel + 62 == old(h).fuel);
    }
    let (done, next_cursor, Ghost(next), Ghost(decision)) = ordinary_field_inner_skip_after_comment(
        h, segment, cursor, byte, comments, mask, compiler,
        Ghost(fs), Ghost(files), Ghost(p), Ghost(sites), Ghost(masked))?;
    let ghost (at, jump, skip) = decision;
    let ghost i = trace.0.len()-1;
    let ghost j = i+8;
    proof {
        ordinary_field_space_source_chain(*old(segment), masked_segment, *segment);
        ordinary_line_chain(checked, masked, next);
        ordinary_line_chain(trace, checked, next);
        let v = next.2.v;
        let entry = masked.2.v;
        assert(entry.len() == i+31 && checked.2.v.len() == i+5);
        assert(v[i] == raw && v[i+4] == guard.next && v[j] == entry[j] && v[j+22] == entry.last());
        let child = crate::front_guard::ordinary_field_space_id(fs, sites.fields);
        assert forall |k: int| i <= k < entry.len() implies #[trigger] v[k] == entry[k] by {}
        assert(read == Seq::new(5, |k: int| v[i+4+k].active.vm));
        assert(crate::front_guard::byte_steps(fs, sites.fields, guard.next, read, v[j].active.slots));
        assert(v[j] == (RowPoint {
            active: crate::front_guard::RowFrame { id: sites.fields, vm: read[4], slots: v[j].active.slots },
            heaps: guard.next.heaps.push(guard.next.heaps.last()), ..guard.next
        }));
        assert forall |k: int| j+2 <= k <= j+17 implies ({
            let r = #[trigger] v[k];
            r.active.id == child && r.active.vm.frame.pc == k-j-2 && r.active.slots == v[j+2].active.slots
        }) by { assert(v[k] == entry[k]); }
        assert forall |k: int| (j <= k <= j+1 || j+18 <= k <= j+22) implies ({
            let r = #[trigger] v[k];
            r.active.id == sites.fields && r.active.vm.frame.pc == 46+(if k < j+2 {k-j} else {k-j-16})
                && r.active.slots == v[j].active.slots
        }) by { assert(v[k] == entry[k]); }
        assert(crate::front_guard::ordinary_field_space_witness_sites(fs, v, sites.fields, child, j, 46));
        let t = j+22;
        let end = if done { t+8 } else { t+13 };
        let branch = if done { end } else { t+7 };
        assert(end == v.len()-1 && v[end] == v.last());
        assert(guard.steps(fs, sites.fields, v[i]) && guard.next == v[i+4] && guard.next.active.vm.frame.pc == 42);
        assert(canonical == (RowPoint { heaps: canonical.heaps, ..v[i] }));
        assert(v[i].heaps.len() > 0 && canonical.heaps.len() > 0
            && canonical.heaps.last() == v[i].heaps.last());
        crate::front_guard::ordinary_parse_row_frame(fs, compiler@, next.0, next.2, end);
        crate::front_guard::ordinary_parse_row_frame(fs, compiler@, masked.0, masked.2, t);
        assert(crate::front_guard::FieldInnerBlank::suffix_steps(
            fs, sites.fields, v[t].active.vm, v[t], at, jump, v[branch]));
        if done {
            assert(skip is None && v[branch].active.vm.frame.pc == 66);
        } else {
            assert(skip is Some && v[branch].active.vm.frame.pc == 61);
            assert(skip.unwrap().steps(fs, sites.fields) && skip.unwrap().start == v[branch] && skip.unwrap().next == v[end]);
        }
    }
    let ghost visit = crate::front_guard::ordinary_field_inner_visit_witness(
        fs, compiler@, next.0, next.2, sites.fields, crate::front_guard::ordinary_field_space_id(fs, sites.fields),
        i, canonical, guard, read, at, jump, skip);
    proof {
        let old_byte = old(h).view_cells(source.value)[cursor.value as int];
        assert(byte.value == old_byte && cursor.value < stop.value);
        assert(done == ordinary_field_inner_stops(old_byte, comments.value));
        assert(next.2.seg.last() == *segment);
        assert(h.fuel + (if done { 78int } else { 86int }) == old(h).fuel);
        assert(next.0.last().slots == trace.0.last().slots.update(5, byte).update(1, next_cursor));
        let b = next.0.last();
        let a = trace.0.last();
        let end = next.2.v.last();
        assert(b == (ModeMachine { vm: b.vm, slots: b.slots, segment: *segment, ..a }));
        assert(b.vm.frame == (crate::control::ReplayFrame { pc: if done { 66 } else { 36 }, ..a.vm.frame }));
        assert(next.0.len() == trace.0.len() + (if done {38int} else {43int}));
        assert(visit.read.len() == 5 && end.heaps == raw.heaps.push(raw.heaps.last()));
        assert(visit.steps(fs, sites.fields, canonical, RowPoint { heaps: canonical.heaps, ..end }));
        assert(done ==> next_cursor == cursor);
        assert(!done ==> next_cursor.origin.is_some() && next_cursor.value as int == cursor.value as int+1);
    }
    Ok((done, next_cursor, Ghost((next, visit))))
}

// The physical points keep their At snapshots. Body certificates use the
// same logical history at each visit boundary.
spec fn ordinary_field_body_visits(
    fs: Seq<procedure::Function>, fields: usize, path: crate::front_guard::DrivePath, initial: RowPoint,
    points: Seq<int>, visits: Seq<crate::front_guard::FieldInnerVisit>,
) -> bool {
    &&& crate::front_guard::ordinary_field_body_visit_heaps(path.v, points, visits)
    &&& forall |k: int| 0 <= k < visits.len() ==> ({
        let visit = #[trigger] visits[k];
        let start = path.v[points[k]];
        let end = path.v[points[k+1]];
        &&& start.active.id == fields && start.active.vm.frame.pc == 36
        &&& visit.steps(fs, fields, RowPoint { heaps: initial.heaps, ..start },
            RowPoint { heaps: initial.heaps, ..end })
    })
}

#[verifier::spinoff_prover]
proof fn ordinary_field_body_add_visit(
    fs: Seq<procedure::Function>, fields: usize, current: OrdinaryLineTrace, next: OrdinaryLineTrace,
    initial: RowPoint, points: Seq<int>, visits: Seq<crate::front_guard::FieldInnerVisit>,
    visit: crate::front_guard::FieldInnerVisit,
)
    requires ordinary_line_extends(current, next),
        ordinary_field_body_visits(fs, fields, current.2, initial, points, visits),
        points.len() == visits.len()+1 && 0 < current.2.v.len() < next.2.v.len(),
        points.last() == current.2.v.len()-1,
        ({
            let start = current.2.v.last();
            let end = next.2.v.last();
            &&& start.active.id == fields && start.active.vm.frame.pc == 36
            &&& visit.steps(fs, fields, RowPoint { heaps: initial.heaps, ..start },
                RowPoint { heaps: initial.heaps, ..end })
            &&& end.heaps == if visit.read.len() == 0 { start.heaps } else { start.heaps.push(start.heaps.last()) }
        }),
    ensures ordinary_field_body_visits(fs, fields, next.2, initial, points.push(next.2.v.len()-1), visits.push(visit)),
{
    let v = next.2.v;
    let prev = current.2.v;
    let pp = points.push(v.len()-1);
    let vv = visits.push(visit);
    assert forall |k: int| 0 <= k < prev.len() implies #[trigger] v[k] == prev[k] by {}
    assert forall |k: int| 0 <= k < vv.len() implies ({
        let one = #[trigger] vv[k];
        let start = v[pp[k]];
        let end = v[pp[k+1]];
        &&& 0 <= pp[k] < pp[k+1] < v.len()
        &&& end.heaps == if one.read.len() == 0 { start.heaps } else { start.heaps.push(start.heaps.last()) }
        &&& start.active.id == fields && start.active.vm.frame.pc == 36
        &&& one.steps(fs, fields, RowPoint { heaps: initial.heaps, ..start },
            RowPoint { heaps: initial.heaps, ..end })
    }) by {
        if k < visits.len() {
            assert(vv[k] == visits[k] && pp[k] == points[k] && pp[k+1] == points[k+1]);
        } else {
            assert(k == visits.len() && points[k] == prev.len()-1 && vv[k] == visit);
        }
    }
}

// The real field-body entry is shared by the scan and its write consumer.
spec fn ordinary_field_body_ready(
    h: &H, segment: &crate::scalar_closure::ReplaySegment, source: ReplayWord, start: ReplayWord,
    stop: ReplayWord, comments: ReplayWord, bytes: Seq<u8>, bound: int,
    fs: Seq<procedure::Function>, files: render::Output, p: render::Positions, q: render::Positions,
    sites: OrdinaryParseSites, trace: OrdinaryLineTrace, initial: RowPoint,
) -> bool {
    &&& crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row)
    &&& procedure::valid_program(fs, procedure::PRIMITIVES@)
    &&& p.located(fs, bytes, sites.fields, files) && p.at[33].live
        && q.located(fs, bytes, crate::front_guard::ordinary_field_space_id(fs, sites.fields), files)
    &&& ({
        let (w, o, path) = trace;
        let a = w.last();
        let raw = path.v.last();
        let cells = h.view_cells(source.value);
        &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
        &&& crate::front_guard::ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, bytes, w, path)
        &&& a.id == sites.fields && a.vm.frame == (crate::control::ReplayFrame { pc: 33, base: 0, depth: 4 })
        &&& a.slots.len() == 7 && a.slots[0] == source && a.slots[1] == start && a.slots[2] == stop
        &&& a.slots[3] == comments && a.vm.stack.len() == 0 && a.heap.handle(source.value as int)
        &&& !crate::buffer_rules::is_stream_spec(0, source.value)
        &&& start.value < bound <= stop.value <= cells.len() <= 524288
        &&& forall |i: int| start.value <= i < bound ==> !ordinary_field_inner_stops(#[trigger] cells[i], comments.value)
        &&& bound < stop.value ==> ordinary_field_inner_stops(cells[bound], comments.value)
        &&& a.vm.fuel == h.fuel && a.heap.words() == h.heap@ && a.heap.free() == h.memory
        &&& a.segment == *segment
        &&& expansion::sourced(segment, start) && expansion::sourced(segment, stop)
        &&& expansion::sourced(segment, comments)
        &&& initial == (RowPoint { heaps: initial.heaps, ..raw })
        &&& initial.heaps.len() > 0 && raw.heaps.len() > 0 && initial.heaps.last() == raw.heaps.last()
    })
    &&& h.mode == 0 && h.table == 0 && h.fault == 0 && h.stack@.len() == 0
    &&& h.fuel >= 3 + 86*(bound-start.value) + (if bound == stop.value { 7int } else { 78int })
}

// Run the inner loop until its actual terminating visit, then fold exactly
// the visits observed on this receiver.
#[verifier::spinoff_prover]
fn ordinary_field_body_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, source: ReplayWord, start: ReplayWord,
    stop: ReplayWord, comments: ReplayWord, compiler: &[u8], Ghost(bound): Ghost<int>,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(trace): Ghost<OrdinaryLineTrace>, Ghost(initial): Ghost<RowPoint>,
) -> (out: Result<(ReplayWord, Ghost<(OrdinaryLineTrace, crate::front_guard::FieldBody)>),
    crate::scalar_closure::SealFault>)
    requires ordinary_field_body_ready(old(h), old(segment), source, start, stop, comments, compiler@,
        bound, fs, files, p, q, sites, trace, initial),
    ensures
        old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0 && final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (cursor, evidence) = out.unwrap();
            let (next, body) = evidence@;
            let a = trace.0.last();
            let b = next.0.last();
            let end = next.2.v.last();
            &&& cursor.value == bound && expansion::sourced(final(segment), cursor)
            &&& ordinary_line_extends(trace, next)
            &&& next.0.len() == next.1.len()+1 && next.2.v.len() == next.0.len() && next.2.seg.len() == next.0.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, next.0, next.1, 5, next.1.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, next.0, next.2)
            &&& body.steps(fs, sites.fields, initial)
            &&& body.heads.len() > 0 && body.heads.last() == (RowPoint { heaps: initial.heaps, ..end })
            &&& end.heaps.len() > 0 && end.heaps.last() == initial.heaps.last()
            &&& b.id == a.id && b.callers == a.callers
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 66, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && final(h).stack@.len() == 0 && b.vm.fuel == final(h).fuel
            &&& b.slots.len() == 7 && b.slots[0] == source && b.slots[1] == cursor && b.slots[2] == stop
            &&& b.slots[3] == comments && b.slots[4] == a.slots[4] && b.slots[6] == start
            &&& b.heap == a.heap && b.segment == *final(segment) && p.at[66].live
            &&& final(h).fuel + 3 + 86*(bound-start.value) + (if bound == stop.value {7int} else {78int}) == old(h).fuel
        }),
{
    let ghost beginning = *segment;
    let ghost previous = *h;
    let ghost first = trace.0.len()-1;
    let (_, Ghost(entered)) = ordinary_field_body_enter_model(
        h, segment, start, compiler, Ghost(fs), Ghost(files), Ghost(p), Ghost(sites), Ghost(trace));
    proof {
        crate::front_guard::ordinary_space_prefix_state(fs, compiler@, entered.0, entered.2);
        crate::front_guard::ordinary_field_body_entry_code(fs, sites.parse, sites.line, sites.fields, sites.row);
        crate::front_guard::ordinary_parse_row_frame(fs, compiler@, trace.0, trace.2, first);
    }
    let ghost mut current = entered;
    let ghost mut points = seq![first+3];
    let ghost mut visits = Seq::<crate::front_guard::FieldInnerVisit>::empty();
    let mut cursor = start;
    loop
        invariant
            crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
            procedure::valid_program(fs, procedure::PRIMITIVES@),
            p.located(fs, compiler@, sites.fields, files) && p.at[36].live
                && q.located(fs, compiler@, crate::front_guard::ordinary_field_space_id(fs, sites.fields), files),
            beginning == *old(segment) && previous == *old(h),
            previous.env(h) && h.heap@ == previous.heap@ && h.fault == 0 && h.stack@.len() == 0 && segment.shaped(),
            expansion::sourced(segment, cursor) && expansion::sourced(segment, stop) && expansion::sourced(segment, comments),
            forall |word: ReplayWord| #[trigger] expansion::sourced(&beginning, word) ==> expansion::sourced(segment, word),
            old(h).view_cells(source.value) == h.view_cells(source.value),
            start.value <= cursor.value <= bound <= stop.value <= h.view_cells(source.value).len() <= 524288,
            forall |i: int| start.value <= i < bound ==> !ordinary_field_inner_stops(#[trigger] h.view_cells(source.value)[i], comments.value),
            bound < stop.value ==> ordinary_field_inner_stops(h.view_cells(source.value)[bound], comments.value),
            h.fuel + 3 + 86*(cursor.value-start.value) == previous.fuel,
            previous.fuel >= 3 + 86*(bound-start.value) + (if bound == stop.value { 7int } else { 78int }),
            h.mode == 0 && h.table == 0 && !crate::buffer_rules::is_stream_spec(0, source.value),
            ordinary_line_extends(trace, current), current.0.len() == current.1.len()+1,
            current.0.len() >= 121 && current.2.v.len() == current.0.len() && current.2.seg.len() == current.0.len(),
            crate::front_guard::ordinary_after_second_mode(fs, compiler@, current.0, current.1, 5, current.1.len() as int),
            crate::front_guard::mode_zero_parse_prefix(fs, compiler@, current.0, current.2),
            crate::front_guard::ordinary_field_body_entry_edges(fs, sites.fields, current.2.v, first),
            sites.fields < fs.len(),
            trace.0.last().id == sites.fields && trace.0.last().slots.len() == 7,
            trace.0.last().vm.frame == (crate::control::ReplayFrame { pc: 33, base: 0, depth: 4 }),
            trace.2.v[first].active.id == sites.fields && trace.2.v[first].active.vm.frame.pc == 33,
            first == trace.0.len()-1 && trace.2.v.len() == trace.0.len(),
            120 <= first && first+3 < current.2.v.len(), points.len() == visits.len()+1,
            points[0] == first+3 && points.last() == current.2.v.len()-1,
            initial == (RowPoint { heaps: initial.heaps, ..current.2.v[first] }),
            initial.heaps.len() > 0 && current.2.v[first].heaps.len() > 0
                && initial.heaps.last() == current.2.v[first].heaps.last(),
            current.2.v.last().heaps.len() > 0 && current.2.v.last().heaps.last() == initial.heaps.last(),
            ordinary_field_body_visits(fs, sites.fields, current.2, initial, points, visits),
            ({
                let a = current.0.last();
                &&& a.id == sites.fields && a.vm.frame == (crate::control::ReplayFrame { pc: 36, base: 0, depth: 4 })
                &&& a.vm.stack.len() == 0 && a.slots.len() == 7 && a.slots[0] == source && a.slots[1] == cursor
                &&& a.slots[2] == stop && a.slots[3] == comments && a.slots[4] == trace.0.last().slots[4] && a.slots[6] == start
                &&& a.callers == trace.0.last().callers
                &&& a.heap == trace.0.last().heap && a.heap.handle(source.value as int)
                &&& a.vm.fuel == h.fuel && a.heap.words() == h.heap@ && a.heap.free() == h.memory && a.segment == *segment
            }),
        decreases bound-cursor.value,
    {
        let ghost fuel = h.fuel;
        let ghost current_segment = *segment;
        let ghost canonical = RowPoint { heaps: initial.heaps, ..current.2.v.last() };
        proof {
            let byte = h.view_cells(source.value)[cursor.value as int];
            if cursor.value < bound {
                assert(!ordinary_field_inner_stops(byte, comments.value));
                assert(h.fuel >= 86);
            } else if cursor.value == stop.value {
                assert(h.fuel >= 7);
            } else {
                assert(ordinary_field_inner_stops(byte, comments.value));
                assert(h.fuel >= 78);
            }
        }
        let observed = ordinary_field_inner_visit_model(h, segment, source, cursor, stop, comments, compiler,
            Ghost(fs), Ghost(files), Ghost(p), Ghost(q), Ghost(sites), Ghost(current), Ghost(canonical));
        proof { ordinary_field_space_source_chain(beginning, current_segment, *segment); }
        let (done, next_cursor, Ghost(receipts)) = observed?;
        let ghost (next, visit) = receipts;
        proof {
            ordinary_line_chain(trace, current, next);
            crate::front_guard::ordinary_parse_row_frame(
                fs, compiler@, current.0, current.2, current.2.v.len()-1);
            ordinary_field_body_add_visit(fs, sites.fields, current, next, initial, points, visits, visit);
        }
        proof {
            points = points.push(next.2.v.len()-1);
            visits = visits.push(visit);
            assert(next.2.v.last().heaps.last() == canonical.heaps.last());
        }
        if done {
            proof {
                let v = next.2.v;
                let before = current.2.v;
                assert(v[first] == before[first] && v[first+1] == before[first+1]
                    && v[first+2] == before[first+2] && v[first+3] == before[first+3]);
                assert(crate::front_guard::ordinary_field_body_entry_edges(fs, sites.fields, v, first));
                crate::front_guard::ordinary_parse_row_frame(fs, compiler@, next.0, next.2, v.len()-1);
                assert(v[points.last()] == v.last() && v.last().active.vm.frame.pc == 66);
                assert(cursor.value == bound) by {
                    if cursor.value < bound {
                        let b = previous.view_cells(source.value)[cursor.value as int];
                        assert(!ordinary_field_inner_stops(b, comments.value));
                        assert(cursor.value < stop.value);
                    }
                }
                assert(next_cursor == cursor);
                assert(h.fuel + (if bound == stop.value {7int} else {78int}) == fuel);
                assert(h.fuel + 3 + 86*(bound-start.value) + (if bound == stop.value {7int} else {78int}) == previous.fuel);
                assert(next.0.last().heap == trace.0.last().heap && next.0.last().vm.fuel == h.fuel);
            }
            let ghost body = crate::front_guard::ordinary_field_body_fold(
                fs, sites.fields, next.2, first, initial, points, visits);
            return Ok((next_cursor, Ghost((next, body))));
        }
        proof { current = next; }
        cursor = next_cursor;
    }
}

// Take the byte returned by this H and carry the five adjacent states to FieldInnerVisit.
#[verifier::spinoff_prover]
fn ordinary_field_inner_byte_model(
    h: &mut H, segment: &crate::scalar_closure::ReplaySegment, source: ReplayWord, cursor: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: (u64, Ghost<OrdinaryLineTrace>, Ghost<Seq<procedure::ReplayState>>))
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        p.located(fs, compiler@, sites.fields, files) && p.at[42].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& crate::front_guard::ordinary_field_inner_byte_start(a, sites.fields)
            &&& a.slots[0] == source && a.slots[1] == cursor
            &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.segment == *segment
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel >= 7,
    ensures ({
        let (byte, view, sampled) = out;
        let (w, o, path) = trace;
        let (turns, answers, extended) = view@;
        let j = w.len()-1;
        let a = w.last();
        let b = turns.last();
        let read = sampled@;
        let v = extended.v;
        &&& byte == old(h).view_cells(source.value)[cursor.value as int]
        &&& ordinary_line_extends(trace, view@)
        &&& turns.len() == w.len()+4 && answers.len() == o.len()+4
        &&& v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
        &&& read == Seq::new(5, |i: int| v[j+i].active.vm)
        &&& crate::front_guard::byte_steps(fs, sites.fields, path.v.last(), read, v.last().active.slots)
        &&& read[2].stack == seq![source, cursor] && read[3].stack == seq![expansion::lit(byte)] && read[4] == b.vm
        &&& b == (ModeMachine { vm: b.vm, slots: a.slots.update(5, expansion::lit(byte)), ..a })
        &&& b.slots[0] == source && b.slots[1] == cursor && b.slots[5] == expansion::lit(byte)
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 46, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel && b.heap.words() == final(h).heap@
        &&& v[j+2].heaps == path.v.last().heaps
        &&& v[j+3].heaps == v[j+2].heaps.push(v[j+2].heaps.last())
        &&& v.last().heaps == v[j+3].heaps && v.last().callers == path.v.last().callers
        &&& forall |i: int| j <= i < j+5 ==> (#[trigger] extended.seg[i]) == *segment
        &&& p.at[46].live && final(h).stack@.len() == 0 && final(h).fuel + 7 == old(h).fuel
        &&& final(h).fault == 0 && old(h).env(final(h)) && final(h).heap@ == old(h).heap@
    }),
{
    let ghost (w, o, path) = trace;
    let ghost a = w.last();
    proof {
        crate::front_guard::ordinary_field_inner_byte_code(fs, sites.parse, sites.line, sites.fields, sites.row);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        crate::buffer_rules::byte_units();
        assert(h.view_cells(source.value) == a.heap.words()[source.value as int]@);
        assert(h.valid(source.value));
    }
    let (byte, Ghost(states)) = binary::ordinary_field_byte_read(h, source.value, cursor.value,
        Ghost((fs, compiler@, files, sites.fields, p, 42int)));
    let ghost s = Seq::new(states.len(), |i: int| (states[i].stack@, states[i].fuel));
    proof { assert(crate::front_guard::ordinary_field_byte_measured(a, byte, s)); }
    let ghost (turns, answers, extended, read) = crate::front_guard::ordinary_field_inner_byte_path(
        fs, compiler@, sites.parse, sites.line, sites.fields, sites.row, w, o, path, byte, s);
    (byte, Ghost((turns, answers, extended)), Ghost(read))
}

#[verifier::spinoff_prover]
fn ordinary_field_slice_arguments_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    table: ReplayWord, source: ReplayWord, start: ReplayWord, cursor: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(ReplayWord, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        p.located(fs, compiler@, sites.fields, files) && p.at[66].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& crate::front_guard::ordinary_field_slice_arguments_start(a, sites.fields)
            &&& a.slots[4] == table && a.slots[0] == source && a.slots[6] == start && a.slots[1] == cursor
            &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.segment == *old(segment) && a.segment.shaped()
        }),
        old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel >= 9,
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(h).fuel + 9 == old(h).fuel && final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (word, view) = out.unwrap();
            let (turns, answers, extended) = view@;
            let a = trace.0.last();
            let b = turns.last();
            &&& ordinary_line_extends(trace, view@)
            &&& turns.len() == trace.0.len()+6 && answers.len() == trace.1.len()+6
            &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& b == (ModeMachine { vm: b.vm, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 72, ..a.vm.frame })
            &&& b.vm.stack == seq![table, source, start, word] && values(b.vm.stack) == final(h).stack@
            &&& b.vm.fuel == final(h).fuel && extended.seg.last() == *final(segment)
            &&& word.value as int == cursor.value as int-start.value && expansion::sourced(final(segment), word)
            &&& crate::front_guard::ordinary_field_write_span(extended.v, sites.fields, trace.2.v.len()-1, extended.v.len()-1)
            &&& extended.v.last().heaps == trace.2.v.last().heaps
            &&& p.at[72].live
        }),
{
    let ghost (w, o, path) = trace;
    let ghost a = w.last();
    proof {
        crate::front_guard::ordinary_field_slice_arguments_code(fs, sites.parse, sites.line, sites.fields, sites.row);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
    }
    let Ghost(measured) = binary::ordinary_field_slice_arguments(h, table.value, source.value,
        start.value, cursor.value, Ghost((fs, compiler@, files, sites.fields, p)));
    let (seal, written) = segment.expand(expansion::Expansion::Numeric(1, cursor, start))?;
    let written = written.unwrap();
    let ghost result = crate::front_guard::ordinary_field_slice_arguments_path(
        fs, compiler@, sites.parse, sites.line, sites.fields, sites.row, w, o, path,
        measured, (seal, written, *segment));
    proof {
        assert(crate::front_guard::ordinary_field_slice_arguments_measured(a, measured));
        assert(ordinary_line_extends(trace, result));
        assert(result.0.last().vm.stack.last() == written.0);
        assert(values(result.0.last().vm.stack).last() == written.0.value);
    }
    Ok((written.0, Ghost(result)))
}

// Project the same physical Slice after the original argument trace.
#[verifier::spinoff_prover]
fn ordinary_field_slice_model(
    h: &mut H, compiler: &[u8],
    Ghost(site): Ghost<(Seq<procedure::Function>, render::Output, render::Positions)>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Ghost<OrdinaryLineTrace>)
    requires ({
        let (fs, files, p) = site;
        let (w, o, path) = trace;
        let a = w.last();
        let stack = a.vm.stack;
        let source = stack[stack.len()-3].value;
        let start = stack[stack.len()-2].value;
        let count = stack.last().value;
        &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
        &&& a.id < fs.len() && a.vm.frame.pc == 72 && 73 < fs[a.id as int].code@.len() <= usize::MAX
        &&& procedure::valid_function(fs, procedure::PRIMITIVES@, a.id as int)
        &&& p.located(fs, compiler@, a.id, files) && p.at[72].live
        &&& fs[a.id as int].code@[72].kind == Kind::Op(19)
        &&& 3 <= fs[a.id as int].code@[72].depth
        &&& stack.len() == a.vm.frame.base + fs[a.id as int].code@[72].depth
        &&& values(stack) == old(h).stack@ && a.vm.fuel == old(h).fuel
        &&& old(h).ordinary_slice_input() && old(h).fuel >= 5 && old(h).heap@.len() <= 2_000_000
        &&& a.heap.balanced() && a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
        &&& start + count <= a.heap.words()[source as int]@.len() && 8 * count <= a.heap.free()
        &&& a.heap.active() + count <= 32_000_000
        &&& path.v.last().heaps.last().used() + count <= crate::mode_transfer::quota()
    }),
    ensures ({
        let (fs, _, _) = site;
        let (turns, answers, extended) = out@;
        let a = trace.0.last();
        let stack = a.vm.stack;
        let b = turns.last();
        &&& ordinary_line_extends(trace, out@)
        &&& turns.len() == trace.0.len()+1 && answers.len() == trace.1.len()+1
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
        &&& b.id == a.id && b.callers == a.callers && b.slots == a.slots && b.segment == a.segment
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 73, ..a.vm.frame })
        &&& b.files == a.files
        &&& b.vm.stack == stack.take(stack.len()-3).push(expansion::lit(a.heap.size() as u64))
        &&& a.heap.slice_effect(&b.heap, stack[stack.len()-3].value as int,
            stack[stack.len()-2].value, stack.last().value, Ok(a.heap.size() as usize))
        &&& values(b.vm.stack) == final(h).stack@ && b.vm.fuel == final(h).fuel
        &&& final(h).fuel + 5 == old(h).fuel && final(h).fault == 0
        &&& final(h).mode == old(h).mode && final(h).table == old(h).table
        &&& final(h).memory + 8 * stack.last().value == old(h).memory
        &&& b.heap.valid() && b.heap.balanced() && b.heap.kind() == 0
        &&& b.heap.active() == a.heap.active() + stack.last().value
        &&& b.heap.size() == a.heap.size()+1
        &&& forall |i: int| 0 <= i < a.heap.size() ==> #[trigger] b.heap.words()[i] == a.heap.words()[i]
        &&& extended.v.last().heaps.last().used() <= trace.2.v.last().heaps.last().used() + stack.last().value
        &&& b.heap.words() == final(h).heap@ && b.heap.free() == final(h).memory
        &&& site.2.at[73].live
    }),
{
    let ghost (fs, _, _) = site;
    let ghost (w, o, path) = trace;
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        crate::front_guard::ordinary_space_prefix_state(fs, compiler@, w, path);
    }
    let ghost a = w.last();
    let ghost (_, files, p) = site;
    proof {
        crate::audit_rules::buffer_rows();
        assert(crate::procedure::valid_row(fs, procedure::PRIMITIVES@, a.id as int, 72));
        render::flow::follow(p, fs, compiler@, files, a.id, 72, 73);
        crate::procedure::value_limit();
        assert(fs[a.id as int].code@[72].depth <= procedure::VALUE_LIMIT);
        assert(a.vm.stack.len() == h.stack@.len() && a.vm.stack.len() <= 16384);
    }
    let Ghost(copied) = binary::ordinary_field_slice(h, Ghost((fs, compiler@, files, a.id, p)), Ghost(a.heap));
    proof {
        let stack = a.vm.stack;
        let from = stack[stack.len()-3].value;
        let start = stack[stack.len()-2].value;
        let count = stack.last().value;
        let heaps = path.v.last().heaps;
        assert(a.heap.valid() && a.heap.kind() == 0 && a.segment.shaped());
        assert(copied.valid() && copied.kind() == 0 && copied.balanced());
        assert(a.vm.fuel >= 5 && h.fuel + 5 == a.vm.fuel);
        assert(old(h).stack@[stack.len()-3] == from);
        assert(old(h).stack@[stack.len()-2] == start);
        assert(old(h).stack@.last() == count);
        assert(a.heap.slice_effect(&copied, from as int, start, count, Ok(a.heap.size() as usize)));
        assert(heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words());
        assert(crate::mode_heap::covered(&heaps.last(), &a.heap));
        assert(heaps.last().used() + count <= crate::mode_transfer::quota());
        assert(a.heap.handle(stack[stack.len()-3].value as int));
        assert(h.stack@ =~= values(stack).take(stack.len()-3).push(a.heap.size() as u64));
    }
    let ghost (next, _, answer) = crate::front_guard::ordinary_field_slice_edge(
        fs, compiler@, a, path.v.last().heaps, (h.stack@, h.fuel), copied);
    let ghost extended = crate::front_guard::ordinary_field_buffer_project(fs, compiler@, w, o, path, next, answer);
    proof {
        assert(extended.0.take(w.len() as int) =~= w);
        assert(extended.1.take(o.len() as int) =~= o);
        assert(path.seg.len() == path.v.len());
        assert(ordinary_line_extends(trace, extended));
        assert(extended.0.last() == next);
    }
    Ghost(extended)
}


spec fn ordinary_field_append_ready(
    h: &H, bytes: Seq<u8>, site: (Seq<procedure::Function>, render::Output, render::Positions),
    trace: OrdinaryLineTrace,
) -> bool {
    let (fs, files, p) = site;
    let (w, o, path) = trace;
    let a = w.last();
    let table = a.vm.stack[0].value;
    &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
    &&& crate::front_guard::ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int)
    &&& crate::front_guard::mode_zero_parse_prefix(fs, bytes, w, path)
    &&& a.id < fs.len() && 74 < fs[a.id as int].code@.len() <= usize::MAX
    &&& procedure::valid_function(fs, procedure::PRIMITIVES@, a.id as int)
    &&& p.located(fs, bytes, a.id, files) && p.at[73].live
    &&& a.vm.frame.pc == 73 && a.vm.frame.base == 0 && a.vm.stack.len() == 2
    &&& fs[a.id as int].code@[73].kind == Kind::Op(16) && fs[a.id as int].code@[73].depth == 2
    &&& a.slots.len() == 7 && a.vm.stack[0] == a.slots[4] && a.heap.handle(table as int)
    &&& values(a.vm.stack) == h.stack@ && a.vm.fuel == h.fuel
    &&& h.ordinary_word_append_input() && h.fault == 0 && h.fuel >= 3 && h.memory >= 8
    &&& a.heap.balanced() && a.heap.words() == h.heap@ && a.heap.free() == h.memory
    &&& a.heap.active() + 1 <= 32_000_000 && path.v.last().heaps.last().used() + 1 <= crate::mode_transfer::quota()
}

// Write the actual Slice handle to the original field table.
#[verifier::spinoff_prover]
fn ordinary_field_append_model(
    h: &mut H, compiler: &[u8],
    Ghost(site): Ghost<(Seq<procedure::Function>, render::Output, render::Positions)>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Ghost<OrdinaryLineTrace>)
    requires ordinary_field_append_ready(old(h), compiler@, site, trace),
    ensures ({
        let (fs, _, p) = site;
        let (turns, answers, extended) = out@;
        let a = trace.0.last();
        let b = turns.last();
        &&& ordinary_line_extends(trace, out@)
        &&& turns.len() == trace.0.len()+1 && answers.len() == trace.1.len()+1
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
        &&& b.id == a.id && b.callers == a.callers && b.slots == a.slots && b.segment == a.segment
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 74, ..a.vm.frame })
        &&& b.files == a.files
        &&& b.vm.stack.len() == 0 && final(h).stack@.len() == 0 && b.vm.fuel == final(h).fuel
        &&& final(h).fuel + 3 == old(h).fuel && final(h).fault == 0
        &&& final(h).mode == old(h).mode && final(h).table == old(h).table
        &&& b.heap.valid() && b.heap.balanced() && b.heap.kind() == 0
        &&& b.heap.words() == final(h).heap@ && b.heap.free() == final(h).memory && final(h).memory + 8 == old(h).memory
        &&& b.heap.active() == a.heap.active() + 1
        &&& extended.v.last().heaps.last().used() <= trace.2.v.last().heaps.last().used() + 1
        &&& a.heap.appended(&b.heap, a.slots[4].value as int, seq![a.vm.stack[1].value], Ok(()))
        &&& p.at[74].live
    }),
{
    let ghost (fs, files, p) = site;
    let ghost (w, o, path) = trace;
    let ghost a = w.last();
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        assert(old(h).stack@ =~= seq![a.vm.stack[0].value, a.vm.stack[1].value]);
    }
    let Ghost(next) = binary::ordinary_field_append(h,
        Ghost((fs, compiler@, files, a.id, p)), Ghost(a.heap));
    let ghost extended = crate::front_guard::ordinary_field_append_path(fs, compiler@, w, o, path, next, h.fuel);
    proof {
        assert(path.seg.len() == path.v.len());
        assert(ordinary_line_extends(trace, extended));
    }
    Ghost(extended)
}

// Use the original recorder for both rows, including any seal it returns.
#[verifier::spinoff_prover]
fn ordinary_record_line_compare(
    segment: &mut crate::scalar_closure::ReplaySegment, left: ReplayWord, right: ReplayWord,
) -> (out: (Ghost<crate::scalar_closure::ReplaySegment>, expansion::Receipt, Option<expansion::Receipt>))
    requires old(segment).shaped(),
    ensures ({
        let (middle, equal, conditional) = out;
        let request = expansion::Expansion::Numeric(10, left, right);
        &&& expansion::transition(old(segment), &middle@, request, equal)
        &&& middle@.shaped() && final(segment).shaped()
        &&& forall |w: ReplayWord| #[trigger] expansion::sourced(old(segment), w)
            ==> expansion::sourced(final(segment), w)
        &&& match equal {
            Err(_) => conditional.is_none() && *final(segment) == middle@,
            Ok((_, Some(written))) => {
                let branch = expansion::Expansion::Condition(written.0);
                &&& written.0.value == if left.value == right.value { 1u64 } else { 0u64 }
                &&& expansion::sourced(&middle@, written.0)
                &&& conditional.is_some()
                &&& expansion::transition(&middle@, final(segment), branch, conditional.unwrap())
                &&& conditional.unwrap().is_ok() ==> {
                    let branch_word = conditional.unwrap().unwrap().1;
                    &&& branch_word.is_some() && branch_word.unwrap().0.value == written.0.value
                }
            }
            Ok((_, None)) => false,
        }
    }),
{
    let equal = segment.expand(expansion::Expansion::Numeric(10, left, right));
    let ghost middle = *segment;
    let conditional = if let Ok((_, Some(written))) = equal {
        Some(segment.expand(expansion::Expansion::Condition(written.0)))
    } else {
        None
    };
    proof {
        assert forall |w: ReplayWord| #[trigger] expansion::sourced(old(segment), w)
            implies expansion::sourced(segment, w) by {
            assert(expansion::sourced(&middle, w));
        }
    }
    (Ghost(middle), equal, conditional)
}

#[verifier::spinoff_prover]
fn ordinary_field_count_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, table: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(bool, Ghost<(OrdinaryLineTrace, crate::front_guard::FieldCount)>),
    crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.fields, files) && p.at[74].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            let length = a.heap.words()[table.value as int]@.len();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == sites.fields && a.vm.frame == (crate::control::ReplayFrame { pc: 74, base: 0, depth: 4 })
            &&& a.slots.len() == 7 && a.slots[4] == table && a.vm.stack.len() == 0
            &&& a.heap.handle(table.value as int) && length <= 524288
            &&& !crate::buffer_rules::is_stream_spec(0, table.value)
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory && a.vm.fuel == old(h).fuel
            &&& a.segment == *old(segment) && a.segment.shaped()
            &&& old(h).fuel >= if length == 5 { 10u64 } else { 11u64 }
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).stack@.len() == 0,
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0
        && final(h).stack@.len() == 0 && final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (full, receipt) = out.unwrap();
            let ((turns, answers, extended), count) = receipt@;
            let a = trace.0.last();
            let b = turns.last();
            let length = a.heap.words()[table.value as int]@.len();
            let n = if full { 6int } else { 8int };
            &&& full == (length == 5)
            &&& ordinary_line_extends(trace, (turns, answers, extended))
            &&& turns.len() == trace.0.len()+n && answers.len() == trace.1.len()+n
            &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& b == (ModeMachine { vm: b.vm, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: if full { 83 } else { 3 }, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel
            &&& final(h).fuel + (if full { 10int } else { 11int }) == old(h).fuel
            &&& extended.seg.last() == *final(segment)
            &&& count.start == trace.2.v.last() && count.steps(fs, sites.fields)
            &&& count.next == (RowPoint { heaps: trace.2.v.last().heaps, ..extended.v.last() })
            &&& extended.v.last().heaps == trace.2.v.last().heaps.push(trace.2.v.last().heaps.last())
            &&& p.at[if full { 83int } else { 3int }].live
        }),
{
    let ghost (w, o, path) = trace;
    let ghost a = w.last();
    proof {
        crate::front_guard::ordinary_field_count_code(fs, sites.parse, sites.line, sites.fields, sites.row);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        assert(h.view_cells(table.value) == a.heap.words()[table.value as int]@);
        crate::buffer_rules::replay_limits();
        assert(a.heap.size() <= crate::buffer_rules::HANDLE_LIMIT + 1 <= usize::MAX);
        assert(0 < table.value < h.heap@.len() && h.view_cells(table.value).len() <= usize::MAX);
        assert(h.valid(table.value));
    }
    let ((length, full), Ghost(measured)) = binary::ordinary_field_count_read(h, table.value,
        Ghost((fs, compiler@, files, sites.fields, p)));
    let (Ghost(compared), equality, conditional) = ordinary_record_line_compare(segment,
        crate::control::literal(length), crate::control::literal(5));
    let (eq_seal, eq) = equality?;
    let eq = eq.unwrap();
    let (if_seal, branch) = conditional.unwrap()?;
    let branch = branch.unwrap();
    proof {
        assert(crate::front_guard::ordinary_field_count_measured(a, length, measured));
        assert(crate::front_guard::ordinary_field_count_records(a, length,
            (eq_seal, eq, compared), (if_seal, branch, *segment)));
    }
    let ghost (turns, answers, extended, count) = crate::front_guard::ordinary_field_count_path(
        fs, compiler@, sites.fields, w, o, path, length, measured,
        (eq_seal, eq, compared), (if_seal, branch, *segment));
    proof {
        assert(path.seg.len() == path.v.len());
        assert(ordinary_line_extends(trace, (turns, answers, extended)));
    }
    Ok((full, Ghost(((turns, answers, extended), count))))
}


// Close the original field-table write and the count that reads that same table.
#[verifier::spinoff_prover]
fn ordinary_field_commit_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, table: ReplayWord, compiler: &[u8],
    Ghost(site): Ghost<(Seq<procedure::Function>, render::Output, render::Positions)>,
    Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(bool, Ghost<(OrdinaryLineTrace, crate::front_guard::FieldAppend,
    crate::front_guard::FieldCount)>), crate::scalar_closure::SealFault>)
    requires ordinary_field_append_ready(old(h), compiler@, site, trace),
        crate::front_guard::field_sites(site.0, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(site.0, procedure::PRIMITIVES@),
        site.0[sites.parse as int].code@.len() <= usize::MAX,
        ({
            let a = trace.0.last();
            let v = trace.2.v;
            let length = a.heap.words()[a.slots[4].value as int]@.len()+1;
            &&& crate::front_guard::ordinary_field_write_span(v, sites.fields, v.len()-8, v.len()-1)
            &&& a.id == sites.fields && a.vm.frame.depth == 4 && a.slots[4] == table
            &&& a.segment == *old(segment) && a.segment.shaped()
            &&& length <= 524288 && old(h).fuel >= if length == 5 { 13u64 } else { 14u64 }
        }),
    ensures final(h).fault == 0 && final(h).stack@.len() == 0 && final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (full, model) = out.unwrap();
            let (next, append, count) = model@;
            let a = trace.0.last();
            let v = trace.2.v;
            let length = a.heap.words()[a.slots[4].value as int]@.len()+1;
            &&& full == (length == 5)
            &&& ordinary_line_extends(trace, next)
            &&& crate::front_guard::ordinary_after_second_mode(site.0, compiler@, next.0, next.1, 5, next.1.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(site.0, compiler@, next.0, next.2)
            &&& next.0.len() == next.1.len()+1 && next.2.v.len() == next.0.len()
            &&& next.2.seg.len() == next.0.len() && next.2.seg.last() == *final(segment)
            &&& append.steps(site.0, sites.fields) && count.steps(site.0, sites.fields)
            &&& append.states.len() == 9 && append.states[7].stack.len() > 0 && append.next.heaps.len() > 0
            &&& append.next.heaps.last() == next.2.v.last().heaps.last()
            &&& append.start == v[v.len()-8] && append.next == next.2.v[v.len() as int]
            &&& count.start == append.next
            &&& count.next == (RowPoint { heaps: append.next.heaps, ..next.2.v.last() })
            &&& site.2.at[if full { 83int } else { 3int }].live
            &&& ({
                let b = next.0.last();
                let table = a.slots[4].value as int;
                &&& b == (ModeMachine { vm: b.vm, heap: b.heap, segment: *final(segment), ..a })
                &&& b.heap.balanced() && b.heap.free() == final(h).memory
                &&& b.heap.active() == a.heap.active()+1
                &&& a.heap.edited(&b.heap, table, a.heap.words()[table]@ + seq![a.vm.stack[1].value])
                &&& next.2.v.last().heaps.last().used() <= trace.2.v.last().heaps.last().used()+1
            })
            &&& next.0.last().vm.frame == (crate::control::ReplayFrame { pc: if full { 83 } else { 3 }, ..a.vm.frame })
            &&& next.0.last().vm.stack.len() == 0
            &&& next.0.last().vm.fuel == final(h).fuel && next.0.last().heap.words() == final(h).heap@
            &&& final(h).mode == old(h).mode && final(h).table == old(h).table
            &&& final(h).fuel + (if full { 13int } else { 14int }) == old(h).fuel
            &&& final(h).memory + 8 == old(h).memory
        }),
{
    let ghost (fs, files, p) = site;
    let ghost a = trace.0.last();
    let ghost v = trace.2.v;
    let ghost j = v.len()-8;
    let Ghost(written) = ordinary_field_append_model(h, compiler, Ghost(site), Ghost(trace));
    let ghost b = written.0.last();
    let ghost end = written.2.v;
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, trace.0, trace.2);
        assert(a.vm.stack[0] == table);
        assert(a.heap.appended(&b.heap, table.value as int, seq![a.vm.stack[1].value], Ok(())));
        let i = table.value as int;
        let cells = seq![a.vm.stack[1].value];
        let n = choose |n: int| #[trigger] a.heap.stopped(i, cells, n, Ok(()))
            && a.heap.paid(&b.heap, i, n)
            && a.heap.edited(&b.heap, i, a.heap.words()[i]@ + cells.take(n));
        assert(n == 1);
        assert(cells.take(n) =~= cells);
        assert(a.heap.edited(&b.heap, i, a.heap.words()[i]@ + cells));
        assert(b.heap.words()[i]@.len() == a.heap.words()[i]@.len()+1);
        assert(!crate::buffer_rules::is_stream_spec(0, table.value));
        crate::front_guard::ordinary_field_slice_arguments_code(fs, sites.parse, sites.line, sites.fields, sites.row);
        crate::front_guard::ordinary_field_write_extend(fs, compiler@, trace.0, trace.2,
            written.0, written.2, sites.fields, j);
    }
    let ghost append = crate::front_guard::ordinary_field_append_witness(
        fs, compiler@, written.0, written.2, sites.fields, j);
    let (full, receipt) = ordinary_field_count_model(h, segment, table, compiler,
        Ghost(fs), Ghost(files), Ghost(p), Ghost(sites), Ghost(written))?;
    let ghost (next, count) = receipt@;
    proof {
        ordinary_line_chain(trace, written, next);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, written.0, written.2);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, next.0, next.2);
        assert(end.last() == next.2.v[v.len() as int]);
        assert(append.states[7] == v.last().active.vm);
        crate::front_guard::ordinary_parse_row_frame(fs, compiler@, trace.0, trace.2, v.len()-1);
        assert(append.states[7].stack == a.vm.stack);
        assert(append.next == end.last() && append.next.heaps.len() > 0);
        assert(next.2.v.last().heaps.last() == end.last().heaps.last());
        let after = next.0.last();
        assert(after.heap == b.heap && after.slots == a.slots && after.callers == a.callers);
        assert(after.heap.active() == a.heap.active()+1);
        assert(a.heap.edited(&after.heap, table.value as int,
            a.heap.words()[table.value as int]@ + seq![a.vm.stack[1].value]));
        assert(next.2.v.last().heaps.last().used() <= trace.2.v.last().heaps.last().used()+1);
    }
    Ok((full, Ghost((next, append, count))))
}

// A successful token and its table entry charge only the cells they add.
spec fn ordinary_field_commit_growth(
    a: crate::mode_heap::ModeHeap, b: crate::mode_heap::ModeHeap, table: int, amount: int,
) -> bool {
    &&& b.balanced() && b.size() == a.size()+1 && b.active() == a.active()+amount+1
    &&& b.words()[table]@ == a.words()[table]@ + seq![a.size() as u64]
    &&& forall |i: int| 0 <= i < a.size() && i != table ==> #[trigger] b.words()[i] == a.words()[i]
}

// Copy the token into a new handle, append it to this field table, and
// count that table on the same receiver and replay path.
#[verifier::spinoff_prover]
fn ordinary_field_token_commit_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    table: ReplayWord, source: ReplayWord, start: ReplayWord, cursor: ReplayWord, compiler: &[u8],
    Ghost(site): Ghost<(Seq<procedure::Function>, render::Output, render::Positions)>,
    Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(bool, Ghost<(OrdinaryLineTrace, crate::front_guard::FieldAppend,
    crate::front_guard::FieldCount)>), crate::scalar_closure::SealFault>)
    requires ({
        let (fs, files, p) = site;
        let (w, o, path) = trace;
        let a = w.last();
        let cells = old(h).heap@[table.value as int]@.len();
        let amount = cursor.value as int-start.value;
        &&& crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row)
        &&& procedure::valid_program(fs, procedure::PRIMITIVES@)
        &&& fs[sites.parse as int].code@.len() <= usize::MAX
        &&& p.located(fs, compiler@, sites.fields, files) && p.at[66].live
        &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
        &&& crate::front_guard::ordinary_field_slice_arguments_start(a, sites.fields)
        &&& a.slots[4] == table && a.slots[0] == source && a.slots[6] == start && a.slots[1] == cursor
        &&& a.vm.fuel == old(h).fuel && a.heap.balanced()
        &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
        &&& a.segment == *old(segment) && a.segment.shaped()
        &&& old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).stack@.len() == 0
        &&& 6 <= a.heap.size() <= 2_000_000
        &&& a.heap.handle(source.value as int) && a.heap.handle(table.value as int)
        &&& !crate::buffer_rules::is_stream_spec(0, source.value)
        &&& !crate::buffer_rules::is_stream_spec(0, table.value)
        &&& start.value <= cursor.value <= old(h).heap@[source.value as int]@.len() <= 524288
        &&& cells < 524288
        &&& a.heap.active() + amount + 1 <= 32_000_000
        &&& path.v.last().heaps.last().used() + amount + 1 <= crate::mode_transfer::quota()
        &&& 8 * (amount+1) <= old(h).memory
        &&& old(h).fuel >= if cells == 4 { 27u64 } else { 28u64 }
    }),
    ensures final(h).fault == 0 && final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (full, evidence) = out.unwrap();
            let (next, append, count) = evidence@;
            let a = trace.0.last();
            &&& full == (old(h).heap@[table.value as int]@.len() == 4)
            &&& ordinary_line_extends(trace, next)
            &&& crate::front_guard::ordinary_after_second_mode(site.0, compiler@, next.0, next.1, 5, next.1.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(site.0, compiler@, next.0, next.2)
            &&& next.0.len() == next.1.len()+1 && next.2.v.len() == next.0.len()
            &&& next.2.seg.len() == next.0.len()
            &&& next.2.seg.last() == *final(segment)
            &&& append.steps(site.0, sites.fields) && count.steps(site.0, sites.fields)
            &&& append.states.len() == 9 && append.states[7].stack.len() > 0 && append.next.heaps.len() > 0
            &&& append.next.heaps.last() == next.2.v.last().heaps.last()
            &&& append.start == trace.2.v.last() && count.start == append.next
            &&& append.next == next.2.v[trace.2.v.len() as int+7]
            &&& count.next == (RowPoint { heaps: append.next.heaps, ..next.2.v.last() })
            &&& site.2.at[if full { 83int } else { 3int }].live
            &&& ({
                let b = next.0.last();
                let amount = cursor.value as int-start.value;
                &&& b == (ModeMachine { vm: b.vm, heap: b.heap, segment: *final(segment), ..a })
                &&& b.heap.free() == final(h).memory
                &&& ordinary_field_commit_growth(a.heap, b.heap, table.value as int, amount)
                &&& next.2.v.last().heaps.last().used() <= trace.2.v.last().heaps.last().used()+amount+1
            })
            &&& next.0.last().vm.frame == (crate::control::ReplayFrame { pc: if full { 83 } else { 3 }, ..a.vm.frame })
            &&& next.0.last().vm.stack.len() == 0
            &&& next.0.last().vm.fuel == final(h).fuel && next.0.last().heap.words() == final(h).heap@
            &&& final(h).mode == old(h).mode && final(h).table == old(h).table
            &&& final(h).stack@.len() == 0
            &&& final(h).fuel + (if full { 27int } else { 28int }) == old(h).fuel
            &&& final(h).memory + 8 * (cursor.value as int-start.value+1) == old(h).memory
        }),
{
    let ghost (fs, files, p) = site;
    let ghost a = trace.0.last();
    let ghost j = trace.2.v.len()-1;
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, trace.0, trace.2);
        crate::front_guard::ordinary_field_slice_arguments_code(fs, sites.parse, sites.line, sites.fields, sites.row);
    }
    let (distance, Ghost(args)) = ordinary_field_slice_arguments_model(h, segment, table, source,
        start, cursor, compiler, Ghost(fs), Ghost(files), Ghost(p), Ghost(sites), Ghost(trace))?;
    let ghost middle = *segment;
    proof {
        assert(args.0.last().vm.stack == seq![table, source, start, distance]);
        assert(h.stack@ =~= seq![table.value, source.value, start.value, distance.value]);
        assert(h.ordinary_slice_input());
    }
    let Ghost(copied) = ordinary_field_slice_model(h, compiler, Ghost(site), Ghost(args));
    proof {
        ordinary_line_chain(trace, args, copied);
        crate::front_guard::ordinary_field_write_extend(fs, compiler@, args.0, args.2,
            copied.0, copied.2, sites.fields, j);
        assert(copied.0.last().heap.words()[table.value as int] == a.heap.words()[table.value as int]);
        assert(h.stack@ =~= seq![table.value, a.heap.size() as u64]);
        assert(h.ordinary_word_append_input());
        assert(fs[sites.fields as int].code@[73].kind == procedure::Kind::Op(16));
        assert(fs[sites.fields as int].code@[73].depth == 2);
        assert(ordinary_field_append_ready(h, compiler@, site, copied));
    }
    let result = ordinary_field_commit_model(h, segment, table, compiler, Ghost(site), Ghost(sites), Ghost(copied));
    proof { ordinary_field_space_source_chain(*old(segment), middle, *segment); }
    let (full, evidence) = result?;
    proof {
        let (next, append, count) = evidence@;
        ordinary_line_chain(trace, copied, next);
        assert(copied.2.v[j] == trace.2.v.last());
        assert(append.start == copied.2.v[j]);
        assert(next.0.len() == next.1.len()+1);
        assert(append.next == next.2.v[copied.2.v.len() as int]);
        assert(copied.2.v.len() == trace.2.v.len()+7);
        let b = next.0.last().heap;
        let sliced = copied.0.last().heap;
        assert forall |i: int| 0 <= i < a.heap.size() && i != table.value as int implies
            #[trigger] b.words()[i] == a.heap.words()[i] by {
            assert(b.words()[i] == sliced.words()[i]);
        }
        assert(ordinary_field_commit_growth(a.heap, b, table.value as int, cursor.value as int-start.value));
        assert(args.2.v.last().heaps == trace.2.v.last().heaps);
        assert(next.2.v.last().heaps.last().used() <= trace.2.v.last().heaps.last().used()+distance.value+1);
        assert(next.0.last() == (ModeMachine { vm: next.0.last().vm, heap: b, segment: *segment, ..a }));
        assert(count.next == (RowPoint { heaps: append.next.heaps, ..next.2.v.last() }));
    }
    Ok((full, evidence))
}

// Finish a nonempty field using the same receiver that read its bytes.
#[verifier::spinoff_prover]
fn ordinary_nonempty_field_commit_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, table: ReplayWord,
    source: ReplayWord, start: ReplayWord, stop: ReplayWord, comments: ReplayWord, compiler: &[u8],
    Ghost(bound): Ghost<int>, Ghost(site): Ghost<(Seq<procedure::Function>, render::Output, render::Positions)>,
    Ghost(q): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(trace): Ghost<OrdinaryLineTrace>, Ghost(initial): Ghost<RowPoint>,
) -> (out: Result<(bool, ReplayWord, Ghost<(OrdinaryLineTrace, crate::front_guard::FieldBody,
    crate::front_guard::FieldAppend, crate::front_guard::FieldCount)>), crate::scalar_closure::SealFault>)
    requires ({
        let (fs, files, p) = site;
        let a = trace.0.last();
        let cells = a.heap.words()[table.value as int]@.len();
        let amount = bound-start.value;
        &&& ordinary_field_body_ready(old(h), old(segment), source, start, stop, comments, compiler@,
            bound, fs, files, p, q, sites, trace, initial)
        &&& fs[sites.parse as int].code@.len() <= usize::MAX
        &&& a.slots[4] == table && a.heap.handle(table.value as int)
        &&& !crate::buffer_rules::is_stream_spec(0, table.value)
        &&& a.heap.balanced() && 6 <= a.heap.size() <= 2_000_000
        &&& cells < 524288 && a.heap.active() + amount + 1 <= 32_000_000
        &&& initial.heaps.last().used() + amount + 1 <= crate::mode_transfer::quota()
        &&& 8 * (amount+1) <= old(h).memory
        &&& old(h).fuel >= 3 + 86*amount + (if bound == stop.value { 7int } else { 78int })
            + (if cells == 4 { 27int } else { 28int })
    }),
    ensures final(h).fault == 0 && final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (full, cursor, evidence) = out.unwrap();
            let (next, body, append, count) = evidence@;
            let a = trace.0.last();
            let b = next.0.last();
            let amount = bound-start.value;
            &&& ordinary_line_extends(trace, next)
            &&& next.0.len() == next.1.len()+1 && next.2.v.len() == next.0.len() && next.2.seg.len() == next.0.len()
            &&& crate::front_guard::ordinary_after_second_mode(site.0, compiler@, next.0, next.1, 5, next.1.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(site.0, compiler@, next.0, next.2)
            &&& next.2.seg.last() == *final(segment)
            &&& body.steps(site.0, sites.fields, initial) && body.heads.last() == append.start
            &&& append.steps(site.0, sites.fields) && count.steps(site.0, sites.fields) && count.start == append.next
            &&& append.states.len() == 9 && append.states[7].stack.len() > 0 && append.next.heaps.len() > 0
            &&& count.next.heaps.len() > 0 && count.next.heaps.last() == next.2.v.last().heaps.last()
            &&& count.next == (RowPoint { heaps: count.next.heaps, ..next.2.v.last() })
            &&& site.2.at[if full { 83int } else { 3int }].live
            &&& full == (a.heap.words()[table.value as int]@.len() == 4)
            &&& cursor.value == bound && expansion::sourced(final(segment), cursor)
            &&& b.id == a.id && b.callers == a.callers && b.slots.len() == 7
            &&& b.slots[0] == source && b.slots[1] == cursor && b.slots[2] == stop
            &&& b.slots[3] == comments && b.slots[4] == table
            &&& b.heap.free() == final(h).memory && b.segment == *final(segment) && b.vm.stack.len() == 0
            &&& ordinary_field_commit_growth(a.heap, b.heap, table.value as int, amount)
            &&& next.2.v.last().heaps.last().used() <= trace.2.v.last().heaps.last().used()+amount+1
            &&& next.0.last().vm.frame == (crate::control::ReplayFrame { pc: if full { 83 } else { 3 }, ..a.vm.frame })
            &&& next.0.last().vm.fuel == final(h).fuel && next.0.last().heap.words() == final(h).heap@
            &&& final(h).mode == old(h).mode && final(h).table == old(h).table
            &&& final(h).stack@.len() == 0
            &&& final(h).fuel + 3 + 86*amount + (if bound == stop.value { 7int } else { 78int })
                + (if full { 27int } else { 28int }) == old(h).fuel
            &&& final(h).memory + 8 * (amount+1) == old(h).memory
        }),
{
    let ghost (fs, files, p) = site;
    let (cursor, Ghost(receipt)) = ordinary_field_body_model(h, segment, source, start, stop, comments,
        compiler, Ghost(bound), Ghost(fs), Ghost(files), Ghost(p), Ghost(q), Ghost(sites), Ghost(trace), Ghost(initial))?;
    let ghost (scanned, body) = receipt;
    let ghost middle = *segment;
    proof {
        assert(scanned.0.last().heap == trace.0.last().heap);
        assert(scanned.2.v.last().heaps.last() == initial.heaps.last());
        assert(h.heap@[source.value as int]@ == old(h).view_cells(source.value));
        crate::front_guard::ordinary_field_slice_arguments_code(fs, sites.parse, sites.line, sites.fields, sites.row);
    }
    let result = ordinary_field_token_commit_model(h, segment, table, source, start, cursor, compiler,
        Ghost(site), Ghost(sites), Ghost(scanned));
    proof { ordinary_field_space_source_chain(*old(segment), middle, *segment); }
    let (full, Ghost(receipt)) = result?;
    let ghost (next, raw_append, raw_count) = receipt;
    let ghost (append, count) = crate::front_guard::ordinary_field_commit_history(
        fs, sites.fields, body.heads.last(), raw_append, raw_count);
    proof {
        ordinary_line_chain(trace, scanned, next);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, trace.0, trace.2);
        assert(trace.2.v.last().heaps.last() == initial.heaps.last());
        assert(next.2.v.last().heaps.last().used() <= trace.2.v.last().heaps.last().used()+bound-start.value+1);
        assert(count.next == (RowPoint { heaps: count.next.heaps, ..next.2.v.last() }));
        assert(append.next.heaps.len() > 0 && append.next.heaps.last() == next.2.v.last().heaps.last());
        assert(count.next.heaps == append.next.heaps);
        assert(next.0.last().slots == scanned.0.last().slots);
        assert(next.0.last().vm.frame.base == trace.0.last().vm.frame.base);
        assert(next.0.last().vm.frame.depth == trace.0.last().vm.frame.depth);
        assert(next.0.last().id == trace.0.last().id);
        assert(next.0.last().heap.free() == h.memory && next.0.last().heap.words() == h.heap@);
        assert(expansion::sourced(&middle, cursor) && expansion::sourced(segment, cursor));
        assert(body.steps(fs, sites.fields, initial) && body.heads.last() == append.start);
        assert(append.steps(fs, sites.fields) && count.steps(fs, sites.fields) && count.start == append.next);
        assert(full == (trace.0.last().heap.words()[table.value as int]@.len() == 4));
        assert(ordinary_field_commit_growth(trace.0.last().heap, next.0.last().heap, table.value as int,
            bound-start.value));
        assert(h.memory + 8*(bound-start.value+1) == old(h).memory);
        assert(h.fuel + 3 + 86*(bound-start.value) + (if bound == stop.value { 7int } else { 78 })
            + (if full { 27int } else { 28 }) == old(h).fuel);
    }
    Ok((full, cursor, Ghost((next, body, append, count))))
}

// Record the equality and the conditional that consumes its exact word.
#[verifier::spinoff_prover]
fn ordinary_line_compare(
    segment: &mut crate::scalar_closure::ReplaySegment, left: u64, right: u64,
) -> (out: (Ghost<crate::scalar_closure::ReplaySegment>, expansion::Written, expansion::Written))
    requires old(segment).shaped() && old(segment).nodes().len() + 8 <= crate::audit_rules::K5_ROWS,
    ensures ({
        let (middle, equal, condition) = out;
        let request = expansion::Expansion::Numeric(10, expansion::lit(left), expansion::lit(right));
        &&& expansion::emitted(old(segment), &middle@, request, equal)
        &&& expansion::emitted(&middle@, final(segment), expansion::Expansion::Condition(equal.0), condition)
        &&& middle@.shaped() && final(segment).shaped()
        &&& middle@.nodes().len() == old(segment).nodes().len() + 5
        &&& final(segment).nodes().len() == old(segment).nodes().len() + 8
        &&& equal.0.value == if left == right { 1u64 } else { 0u64 }
        &&& condition.0.value == equal.0.value
    }),
{
    let ghost start = *segment;
    let compare = expansion::Expansion::Numeric(10, ReplayWord { value: left, origin: None },
        ReplayWord { value: right, origin: None });
    let (Ghost(middle), receipt, conditional) = ordinary_record_line_compare(segment,
        ReplayWord { value: left, origin: None }, ReplayWord { value: right, origin: None });
    proof { ordinary_guard_unsealed_rows(&start, &middle, compare, receipt); }
    let equal = receipt.unwrap().1.unwrap();
    let branch = expansion::Expansion::Condition(equal.0);
    let receipt = conditional.unwrap();
    proof { ordinary_guard_unsealed_rows(&middle, segment, branch, receipt); }
    (Ghost(middle), equal, receipt.unwrap().1.unwrap())
}

// Carry the original length comparison into the same line frame and segment.
#[verifier::spinoff_prover]
fn ordinary_line_length_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    source: u64, cursor: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(w): Ghost<Seq<ModeMachine>>, Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>,
    Ghost(path): Ghost<crate::front_guard::DrivePath>,
) -> (out: Result<(bool, Ghost<(Seq<ModeMachine>, Seq<crate::front_guard::ModeAnswer>,
    crate::front_guard::DrivePath)>), crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.line, files) && p.at[0].live,
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int),
        crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path),
        ({
            let a = w.last();
            &&& a.id == sites.line && a.vm.frame.pc == 0 && a.vm.frame.base == 0 && a.vm.stack.len() == 0
            &&& a.slots.len() == 2 && a.slots[0].value == source && a.slots[1] == cursor
            &&& a.heap.valid() && a.heap.kind() == 0 && a.heap.words() == old(h).heap@
            &&& a.heap.free() == old(h).memory && a.vm.fuel == old(h).fuel
            &&& a.segment == *old(segment) && a.segment.shaped()
            &&& a.heap.handle(source as int) && !crate::buffer_rules::is_stream_spec(0, source)
            &&& a.heap.words()[source as int]@.len() <= 524288
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).fuel >= 11,
    ensures final(h).fault == 0 && final(h).stack@.len() == 0 && final(h).fuel + 11 == old(h).fuel,
        old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (at_end, view) = out.unwrap();
            let (turns, answers, extended) = view@;
            let a = w.last();
            let b = turns.last();
            let j = w.len()-1;
            &&& at_end == (cursor.value == old(h).view_cells(source).len())
            &&& turns.len() == w.len()+6 && answers.len()+1 == turns.len()
            &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& extended.start == path.start && extended.budget == path.budget
            &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
            &&& extended.v.take(w.len() as int) == path.v && extended.seg.take(w.len() as int) == path.seg
            &&& forall |i: int| w.len()-1 <= i < turns.len() ==> (#[trigger] turns[i]).callers == a.callers
            &&& b == (ModeMachine { vm: b.vm, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: if at_end { 6 } else { 8 }, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel
            &&& turns[j+4].vm.stack[0] == cursor && extended.seg.last() == *final(segment)
            &&& p.at[6].live && p.at[8].live
        }),
{
    proof {
        let line = sites.line;
        crate::front_guard::ordinary_line_lf_code(fs, sites.parse, line, sites.fields, sites.row);
        render::flow::follow(p, fs, compiler@, files, line, 0, 1);
        render::flow::follow(p, fs, compiler@, files, line, 1, 2);
        render::flow::follow(p, fs, compiler@, files, line, 2, 3);
        render::flow::follow(p, fs, compiler@, files, line, 3, 4);
        render::flow::follow(p, fs, compiler@, files, line, 4, 5);
        render::flow::follow(p, fs, compiler@, files, line, 5, 6);
        render::flow::follow(p, fs, compiler@, files, line, 5, 8);
        let a = w.last();
        crate::buffer_rules::byte_units();
        assert(0 < (source as int) < a.heap.size() && a.heap.size() <= 2_000_001);
        assert(h.heap@ == a.heap.words());
        assert(h.view_cells(source) == a.heap.words()[source as int]@);
        assert(h.valid(source));
    }
    let ((length, at_end), Ghost(states)) = binary::ordinary_line_length_read(h, source, cursor.value);
    let (Ghost(middle), compare, condition) =
        ordinary_record_line_compare(segment, cursor, ReplayWord { value: length, origin: None });
    let (seal, written) = compare?;
    let (if_seal, if_word) = condition.unwrap()?;
    let ghost measured = Seq::new(states.len(), |i: int| (states[i].stack@, states[i].fuel));
    let ghost result = crate::front_guard::ordinary_line_head_path(
        fs, compiler@, sites.parse, sites.line, sites.fields, sites.row, w, o, path,
        measured, middle, *segment, (seal, written.unwrap()), (if_seal, if_word.unwrap()));
    Ok((at_end, Ghost(result)))
}

// Read the same source at the same cursor on the conditional non-EOF arm.
#[verifier::spinoff_prover]
fn ordinary_line_byte_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, source: u64, cursor: ReplayWord,
    compiler: &[u8], Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(w): Ghost<Seq<ModeMachine>>, Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>,
    Ghost(path): Ghost<crate::front_guard::DrivePath>,
) -> (out: Result<(bool, Ghost<(Seq<ModeMachine>, Seq<crate::front_guard::ModeAnswer>,
    crate::front_guard::DrivePath)>), crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.line, files) && p.at[8].live,
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int),
        crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path),
        ({
            let a = w.last();
            &&& a.id == sites.line && a.vm.frame.pc == 8 && a.vm.frame.base == 0 && a.vm.stack.len() == 0
            &&& a.slots.len() == 2 && a.slots[0].value == source && a.slots[1] == cursor
            &&& a.heap.valid() && a.heap.kind() == 0 && a.heap.words() == old(h).heap@
            &&& a.heap.free() == old(h).memory && a.vm.fuel == old(h).fuel
            &&& a.segment == *old(segment) && a.segment.shaped()
            &&& a.heap.handle(source as int) && !crate::buffer_rules::is_stream_spec(0, source)
            &&& cursor.value < a.heap.words()[source as int]@.len() <= 524288
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).fuel >= 12,
    ensures final(h).fault == 0 && final(h).stack@.len() == 0 && final(h).fuel + 12 == old(h).fuel,
        old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (is_lf, view) = out.unwrap();
            let (turns, answers, extended) = view@;
            let a = w.last();
            let b = turns.last();
            &&& is_lf == (old(h).view_cells(source)[cursor.value as int] == 10)
            &&& turns.len() == w.len()+6 && answers.len()+1 == turns.len()
            &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& extended.start == path.start && extended.budget == path.budget
            &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
            &&& extended.v.take(w.len() as int) == path.v && extended.seg.take(w.len() as int) == path.seg
            &&& forall |i: int| w.len()-1 <= i < turns.len() ==> (#[trigger] turns[i]).callers == a.callers
            &&& b == (ModeMachine { vm: b.vm, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: if is_lf { 14 } else { 16 }, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel && extended.seg.last() == *final(segment)
            &&& p.at[14].live && p.at[16].live
        }),
{
    proof {
        crate::front_guard::ordinary_line_lf_code(fs, sites.parse, sites.line, sites.fields, sites.row);
        let a = w.last();
        crate::buffer_rules::byte_units();
        assert(0 < (source as int) < a.heap.size() && a.heap.size() <= 2_000_001);
        assert(h.heap@ == a.heap.words());
        assert(h.view_cells(source) == a.heap.words()[source as int]@);
        assert(h.valid(source));
    }
    let ((byte, is_lf), Ghost(states)) = binary::ordinary_line_byte_read(h, source, cursor.value,
        Ghost((fs, compiler@, files, sites.line, p)));
    let (Ghost(middle), compare, condition) = ordinary_record_line_compare(segment,
        ReplayWord { value: byte, origin: None }, ReplayWord { value: 10, origin: None });
    let (seal, written) = compare?;
    let (if_seal, if_word) = condition.unwrap()?;
    let ghost measured = Seq::new(states.len(), |i: int| (states[i].stack@, states[i].fuel));
    let ghost result = crate::front_guard::ordinary_line_byte_path(
        fs, compiler@, sites.parse, sites.line, sites.fields, sites.row, w, o, path,
        measured, middle, *segment, (seal, written.unwrap()), (if_seal, if_word.unwrap()));
    Ok((is_lf, Ghost(result)))
}

#[verifier::spinoff_prover]
fn ordinary_line_enter_model(
    h: &mut H, cursor: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(w): Ghost<Seq<ModeMachine>>, Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>,
    Ghost(path): Ghost<crate::front_guard::DrivePath>,
) -> (out: (u64, Ghost<(Seq<ModeMachine>, Seq<crate::front_guard::ModeAnswer>, crate::front_guard::DrivePath)>))
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.parse, files) && p.at[19].live
            && q.located(fs, compiler@, sites.line, files),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int),
        crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path),
        ({
            let a = w.last();
            &&& a.id == sites.parse && a.vm.frame == (crate::control::ReplayFrame { pc: 19, base: 0, depth: 3 })
            &&& a.vm.stack.len() == 2 && a.vm.stack[1] == cursor && values(a.vm.stack) == old(h).stack@
            &&& a.segment.shaped() && a.heap.valid() && a.heap.kind() == 0
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory && a.vm.fuel == old(h).fuel
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).fuel >= 2,
    ensures ({
        let (source, view) = out;
        let (turns, answers, extended) = view@;
        let a = w.last();
        let b = turns.last();
        &&& source == a.vm.stack[0].value && q.at[0].live
        &&& turns.len() == w.len()+1 && answers.len() == o.len()+1
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& extended.v.take(w.len() as int) == path.v && extended.seg.take(w.len() as int) == path.seg
        &&& b.id == sites.line && b.vm.frame == (crate::control::ReplayFrame { pc: 0, base: 0, depth: 4 })
        &&& b.slots == a.vm.stack && b.slots[1] == cursor && b.vm.stack.len() == 0
        &&& crate::front_guard::ordinary_line_waiting_caller(b, a)
        &&& b.heap == a.heap && b.segment == a.segment && b.files == a.files
        &&& b.vm.fuel == final(h).fuel && final(h).fuel + 2 == old(h).fuel
        &&& final(h).fault == 0 && final(h).stack@.len() == 0
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@
    }),
{
    proof { crate::front_guard::ordinary_line_lf_code(fs, sites.parse, sites.line, sites.fields, sites.row); }
    let ((source, actual), Ghost(entered)) = binary::ordinary_line_enter_read(h,
        Ghost((fs, compiler@, files, sites.parse, sites.line, p, q)));
    proof {
        let input = values(w.last().vm.stack);
        assert(input.len() == 2);
        assert(seq![source, actual] =~= input);
    }
    let ghost result = crate::front_guard::ordinary_parse_line_enter_at(
        fs, compiler@, sites.parse, sites.line, sites.fields, sites.row, w, o, path,
        (entered.stack@, entered.fuel), seq![source, actual]);
    (source, Ghost(result))
}

#[verifier::spinoff_prover]
fn ordinary_line_advance_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, cursor: &mut ReplayWord,
    compiler: &[u8], Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(w): Ghost<Seq<ModeMachine>>, Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>,
    Ghost(path): Ghost<crate::front_guard::DrivePath>,
) -> (out: Result<Ghost<(Seq<ModeMachine>, Seq<crate::front_guard::ModeAnswer>,
    crate::front_guard::DrivePath)>, crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.line, files) && p.at[16].live,
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int),
        crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path),
        ({
            let a = w.last();
            &&& a.id == sites.line && a.vm.frame.pc == 16 && a.vm.frame.base == 0 && a.vm.stack.len() == 0
            &&& a.slots.len() == 2 && a.slots[1] == *old(cursor) && old(cursor).value < u64::MAX
            &&& a.heap.valid() && a.heap.kind() == 0 && a.heap.words() == old(h).heap@
            &&& a.heap.free() == old(h).memory && a.vm.fuel == old(h).fuel
            &&& a.segment == *old(segment) && a.segment.shaped()
        }),
        old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel >= 7,
    ensures final(h).fault == 0 && final(h).stack@.len() == 0 && final(h).fuel + 7 == old(h).fuel,
        old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (turns, answers, extended) = out.unwrap()@;
            let a = w.last();
            let b = turns.last();
            &&& turns.len() == w.len()+5 && answers.len()+1 == turns.len()
            &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& extended.start == path.start && extended.budget == path.budget
            &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
            &&& extended.v.take(w.len() as int) == path.v && extended.seg.take(w.len() as int) == path.seg
            &&& forall |i: int| w.len()-1 <= i < turns.len() ==> (#[trigger] turns[i]).callers == a.callers
            &&& b == (ModeMachine { vm: b.vm, segment: *final(segment),
                slots: a.slots.update(1, *final(cursor)), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 0, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel && extended.seg.last() == *final(segment)
            &&& final(cursor).value as int == old(cursor).value as int + 1
            &&& expansion::sourced(final(segment), *final(cursor)) && p.at[0].live
        }),
{
    proof { crate::front_guard::ordinary_line_lf_code(fs, sites.parse, sites.line, sites.fields, sites.row); }
    let mut actual = cursor.value;
    let Ghost(states) = binary::ordinary_line_cursor_advance(h, &mut actual,
        Ghost((fs, compiler@, files, sites.line, p)));
    let (seal, written) = segment.expand(expansion::Expansion::Numeric(0, *cursor, crate::control::literal(1)))?;
    let written = written.unwrap();
    let ghost measured = Seq::new(states.len(), |i: int| (states[i].stack@, states[i].fuel));
    let ghost result = crate::front_guard::ordinary_line_advance_path(
        fs, compiler@, sites.parse, sites.line, sites.fields, sites.row, w, o, path,
        measured, *segment, (seal, written));
    proof { assert(written.0.value == actual); }
    *cursor = written.0;
    Ok(Ghost(result))
}

#[verifier::spinoff_prover]
fn ordinary_line_return_model(
    h: &mut H, cursor: ReplayWord, compiler: &[u8], Ghost(call): Ghost<int>,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(w): Ghost<Seq<ModeMachine>>, Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>,
    Ghost(path): Ghost<crate::front_guard::DrivePath>,
) -> (out: Ghost<(Seq<ModeMachine>, Seq<crate::front_guard::ModeAnswer>, crate::front_guard::DrivePath)>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX, p.located(fs, compiler@, sites.line, files),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len() && 120 <= call < w.len()-1,
        crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int),
        crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path),
        ({
            let a = w.last();
            let caller = w[call];
            &&& caller.id == sites.parse
            &&& caller.vm.frame == (crate::control::ReplayFrame { pc: 19, base: 0, depth: 3 })
            &&& a.id == sites.line && matches!(a.vm.frame.pc, 6 | 14) && p.at[a.vm.frame.pc as int].live
            &&& a.vm.frame.base == 0 && a.vm.stack.len() == 0 && a.slots.len() == 2 && a.slots[1] == cursor
            &&& crate::front_guard::ordinary_line_waiting_caller(a, caller)
            &&& a.segment.shaped() && a.heap.kind() == 0 && a.heap.words() == old(h).heap@
            &&& a.heap.free() == old(h).memory && a.vm.fuel == old(h).fuel
        }),
        old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel > 0,
    ensures ({
        let (turns, answers, extended) = out@;
        let a = w.last();
        let caller = w[call];
        let b = turns.last();
        let j = w.len()-1;
        &&& turns.len() == w.len()+3 && answers.len() == o.len()+3
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& extended.v.take(w.len() as int) == path.v && extended.seg.take(w.len() as int) == path.seg
        &&& forall |i: int| w.len()-1 <= i < turns.len()-1 ==> (#[trigger] turns[i]).callers == a.callers
        &&& b == (ModeMachine { id: sites.parse, vm: b.vm, callers: caller.callers, slots: caller.slots, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 20, ..caller.vm.frame })
        &&& b.vm.stack == seq![cursor] && b.vm.fuel == final(h).fuel && extended.seg.last() == a.segment
        &&& extended.v[j+2].resume(fs, extended.v[j+3])
        &&& final(h).stack@ == seq![cursor.value] && final(h).fuel + 1 == old(h).fuel && final(h).fault == 0
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@
    }),
{
    proof {
        crate::front_guard::ordinary_line_lf_code(fs, sites.parse, sites.line, sites.fields, sites.row);
        render::flow::follow(p, fs, compiler@, files, sites.line, w.last().vm.frame.pc as int, 21);
    }
    binary::ordinary_line_final_get(h, cursor.value, Ghost((fs, compiler@, files, sites.line, p)));
    let ghost result = crate::front_guard::ordinary_line_return_path(
        fs, compiler@, sites.parse, sites.line, sites.fields, sites.row, w, o, path, call, h.fuel as usize);
    Ghost(result)
}

type OrdinaryLineTrace = (Seq<ModeMachine>, Seq<crate::front_guard::ModeAnswer>, crate::front_guard::DrivePath);

// The real parse call carries the names object in slot 1. Keep its original
// table and 33 names as the prefix of the same receiver's words.
#[verifier::opaque]
spec fn ordinary_launch_names(path: crate::front_guard::DrivePath, words: Seq<Vec<u64>>) -> bool {
    &&& 120 < path.v.len() && path.v[120].heaps.len() > 0
    &&& path.v[120].active.slots.len() == 8 && path.v[120].active.slots[1] == expansion::lit(7)
    &&& crate::front_guard::op_names_table(path.v[120].heaps.last(), 7)
    &&& path.v[120].heaps.last().words().len() <= words.len()
    &&& words.take(41) == path.v[120].heaps.last().words().take(41)
}

#[verifier::spinoff_prover]
proof fn ordinary_launch_names_entered(
    path: crate::front_guard::DrivePath, actual: RowPoint, words: Seq<Vec<u64>>,
)
    requires path.v.len() == 121, path.v[120].heaps.len() > 0,
        path.v[120].active.slots.len() == 8 && path.v[120].active.slots[1] == expansion::lit(7),
        actual.heaps.len() > 0 && crate::front_guard::op_names_table(actual.heaps.last(), 7),
        path.v[120].heaps.last().valid(),
        actual.heaps.last().words() == words && path.v[120].heaps.last().words() == words,
    ensures ordinary_launch_names(path, words),
{
    reveal(ordinary_launch_names);
    crate::front_guard::op_names_table_preserved(actual.heaps.last(), path.v[120].heaps.last(), 7);
}

#[verifier::spinoff_prover]
proof fn ordinary_launch_names_keep(
    path: crate::front_guard::DrivePath, extended: crate::front_guard::DrivePath,
    before: Seq<Vec<u64>>, after: Seq<Vec<u64>>,
)
    requires ordinary_launch_names(path, before),
        extended.v.take(path.v.len() as int) == path.v && path.v.len() <= extended.v.len(),
        before.len() <= after.len() && after.take(41) == before.take(41),
    ensures ordinary_launch_names(extended, after),
{
    reveal(ordinary_launch_names);
    assert(extended.v[120] == path.v[120]);
}

proof fn ordinary_launch_names_table(path: crate::front_guard::DrivePath, heap: crate::buffer_rules::ReplayHeap)
    requires ordinary_launch_names(path, heap.words()), heap.valid(),
    ensures crate::front_guard::op_names_table(heap, 7),
{
    reveal(ordinary_launch_names);
    crate::front_guard::op_names_table_preserved(path.v[120].heaps.last(), heap, 7);
}

#[verifier::spinoff_prover]
proof fn ordinary_scanned_names_at_operation(
    fs: Seq<procedure::Function>, bytes: Seq<u8>, trace: OrdinaryLineTrace, selected: OrdinaryLineTrace,
    before: Seq<Vec<u64>>, after: Seq<Vec<u64>>, table: u64,
)
    requires ordinary_launch_names(trace.2, before), ordinary_line_extends(trace, selected),
        crate::front_guard::mode_zero_parse_prefix(fs, bytes, selected.0, selected.2),
        selected.2.v.len() == selected.0.len() && selected.0.last().heap.words() == after,
        41 <= table <= after.len() && after.take(table as int) == before,
    ensures ordinary_launch_names(selected.2, after),
        crate::front_guard::op_names_table(selected.2.v.last().heaps.last(), 7),
{
    crate::front_guard::ordinary_parse_path_heap(fs, bytes, selected.0, selected.2);
    assert(after.take(41) =~= before.take(41));
    ordinary_launch_names_keep(trace.2, selected.2, before, after);
    ordinary_launch_names_table(selected.2, selected.2.v.last().heaps.last());
}

spec fn ordinary_line_extends(start: OrdinaryLineTrace, next: OrdinaryLineTrace) -> bool {
    let (w, o, path) = start;
    let (turns, answers, extended) = next;
    &&& turns.len() >= w.len() && answers.len() >= o.len()
    &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
    &&& extended.v.len() >= path.v.len() && extended.seg.len() >= path.seg.len()
    &&& extended.v.take(path.v.len() as int) == path.v && extended.seg.take(path.seg.len() as int) == path.seg
    &&& extended.start == path.start && extended.budget == path.budget
}

spec fn ordinary_line_keeps_frame(
    start: OrdinaryLineTrace, next: OrdinaryLineTrace, returned: bool,
) -> bool {
    forall |i: int| start.0.len()-1 <= i < next.0.len() - (if returned { 1int } else { 0int })
        ==> (#[trigger] next.0[i]).callers == start.0.last().callers
}

proof fn ordinary_line_chain(
    start: OrdinaryLineTrace, mid: OrdinaryLineTrace, end: OrdinaryLineTrace,
)
    requires ordinary_line_extends(start, mid), ordinary_line_extends(mid, end),
    ensures ordinary_line_extends(start, end),
{
    assert(end.0.take(start.0.len() as int) =~= end.0.take(mid.0.len() as int).take(start.0.len() as int));
    assert(end.1.take(start.1.len() as int) =~= end.1.take(mid.1.len() as int).take(start.1.len() as int));
    assert(end.2.v.take(start.2.v.len() as int) =~= end.2.v.take(mid.2.v.len() as int).take(start.2.v.len() as int));
    assert(end.2.seg.take(start.2.seg.len() as int) =~= end.2.seg.take(mid.2.seg.len() as int).take(start.2.seg.len() as int));
}

// Only the last state of a returning visit is in the caller.
#[verifier::spinoff_prover]
proof fn ordinary_line_join(
    start: OrdinaryLineTrace, mid: OrdinaryLineTrace, end: OrdinaryLineTrace, returned: bool,
)
    requires start.0.len() > 0, ordinary_line_extends(start, mid), ordinary_line_extends(mid, end),
        ordinary_line_keeps_frame(start, mid, false), ordinary_line_keeps_frame(mid, end, returned),
    ensures ordinary_line_extends(start, end), ordinary_line_keeps_frame(start, end, returned),
{
    ordinary_line_chain(start, mid, end);
    assert(mid.0[mid.0.len()-1] == mid.0.last());
    assert forall |i: int| start.0.len()-1 <= i < end.0.len() - (if returned { 1int } else { 0int })
        implies (#[trigger] end.0[i]).callers == start.0.last().callers by {
        if i < mid.0.len()-1 {
            assert(end.0[i] == mid.0[i]);
        }
    }
}

// One visit of the real line loop, including its taken branch or return.
#[verifier::spinoff_prover]
fn ordinary_line_visit_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, source: u64,
    cursor: &mut ReplayWord, compiler: &[u8], Ghost(call): Ghost<int>,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(bool, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.line, files) && p.at[0].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            let caller = w[call];
            let cells = old(h).view_cells(source);
            let pos = old(cursor).value as int;
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len() && 120 <= call < w.len()-1
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& caller.id == sites.parse
            &&& caller.vm.frame == (crate::control::ReplayFrame { pc: 19, base: 0, depth: 3 })
            &&& crate::front_guard::ordinary_line_waiting_caller(a, caller)
            &&& a.id == sites.line && a.vm.frame.pc == 0 && a.vm.frame.base == 0 && a.vm.stack.len() == 0
            &&& a.slots.len() == 2 && a.slots[0].value == source && a.slots[1] == *old(cursor)
            &&& a.heap.valid() && a.heap.kind() == 0 && a.heap.words() == old(h).heap@
            &&& a.heap.free() == old(h).memory && a.vm.fuel == old(h).fuel
            &&& a.segment == *old(segment) && a.segment.shaped()
            &&& a.heap.handle(source as int) && !crate::buffer_rules::is_stream_spec(0, source)
            &&& cells == a.heap.words()[source as int]@ && 0 <= pos <= cells.len() <= 524288
            &&& old(h).fuel >= if pos == cells.len() { 12int } else if cells[pos] == 10 { 24int } else { 30int }
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).stack@.len() == 0,
    ensures final(h).fault == 0 && old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (done, view) = out.unwrap();
            let (turns, answers, extended) = view@;
            let a = trace.0.last();
            let caller = trace.0[call];
            let b = turns.last();
            let cells = old(h).view_cells(source);
            let pos = old(cursor).value as int;
            &&& done == (pos == cells.len() || cells[pos] == 10)
            &&& ordinary_line_extends(trace, view@) && ordinary_line_keeps_frame(trace, view@, done)
            &&& turns.len() == trace.0.len() + (if pos == cells.len() { 9int } else if done { 15int } else { 17int })
            &&& turns.len() == answers.len()+1 && extended.v.len() == turns.len() && extended.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& final(h).fuel + (if pos == cells.len() { 12int } else if done { 24int } else { 30int }) == old(h).fuel
            &&& b.vm.fuel == final(h).fuel && b.heap == a.heap && b.segment == *final(segment) && b.files == a.files
            &&& extended.seg.last() == *final(segment)
            &&& if done {
                &&& b.id == sites.parse && b.callers == caller.callers && b.slots == caller.slots
                &&& b.vm.frame == (crate::control::ReplayFrame { pc: 20, ..caller.vm.frame })
                &&& *final(cursor) == *old(cursor)
                &&& b.vm.stack == seq![*final(cursor)] && final(h).stack@ == seq![final(cursor).value]
            } else {
                &&& b.id == sites.line && b.callers == a.callers && b.vm.frame == a.vm.frame
                &&& b.vm.stack.len() == 0 && final(h).stack@.len() == 0
                &&& b.slots == a.slots.update(1, *final(cursor)) && final(cursor).value as int == pos+1
                &&& expansion::sourced(final(segment), *final(cursor)) && p.at[0].live
            }
        }),
{
    let ghost (w, o, path) = trace;
    let before = *cursor;
    let (eof, Ghost(head)) = ordinary_line_length_model(h, segment, source, before, compiler,
        Ghost(fs), Ghost(files), Ghost(p), Ghost(sites), Ghost(w), Ghost(o), Ghost(path))?;
    let ghost after_length = *segment;
    let (done, Ghost(guarded)): (bool, Ghost<OrdinaryLineTrace>) = if eof {
        (true, Ghost(head))
    } else {
        let (is_lf, Ghost(tail)) = ordinary_line_byte_model(h, segment, source, before, compiler,
            Ghost(fs), Ghost(files), Ghost(p), Ghost(sites), Ghost(head.0), Ghost(head.1), Ghost(head.2))?;
        proof { ordinary_line_join(trace, head, tail, false); }
        (is_lf, Ghost(tail))
    };
    let ghost (turns, answers, extended) = guarded;
    let ghost after_test = *segment;
    proof {
        assert(ordinary_line_extends(trace, guarded));
        assert(ordinary_line_keeps_frame(trace, guarded, false));
        assert(turns[call] == w[call]);
        crate::front_guard::ordinary_line_keep_waiting(w.last(), turns.last(), turns[call]);
    }
    let Ghost(result): Ghost<OrdinaryLineTrace> = if done {
        ordinary_line_return_model(h, before, compiler, Ghost(call), Ghost(fs), Ghost(files), Ghost(p), Ghost(sites),
            Ghost(turns), Ghost(answers), Ghost(extended))
    } else {
        ordinary_line_advance_model(h, segment, cursor, compiler, Ghost(fs), Ghost(files), Ghost(p), Ghost(sites),
            Ghost(turns), Ghost(answers), Ghost(extended))?
    };
    proof {
        ordinary_line_join(trace, guarded, result, done);
        assert forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            implies expansion::sourced(segment, word) by {
            assert(expansion::sourced(&after_length, word));
            assert(expansion::sourced(&after_test, word));
        }
    }
    Ok((done, Ghost(result)))
}

// Scan with the original receiver. The ghost path grows only when the
// corresponding native visit returns its original recording receipts.
#[verifier::spinoff_prover]
fn ordinary_line_scan_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, start: ReplayWord,
    compiler: &[u8], Ghost(input): Ghost<Seq<u8>>,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(ReplayWord, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.parse, files) && p.at[19].live
            && q.located(fs, compiler@, sites.line, files),
        ({
            let (w, o, path) = trace;
            let a = w.last();
            let source = a.vm.stack[0].value;
            let end = crate::front_guard::line_limit(input, start.value as int);
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == sites.parse && a.vm.frame == (crate::control::ReplayFrame { pc: 19, base: 0, depth: 3 })
            &&& a.vm.stack.len() == 2 && a.vm.stack[1] == start && values(a.vm.stack) == old(h).stack@
            &&& a.segment == *old(segment) && a.segment.shaped() && a.heap.valid() && a.heap.kind() == 0
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory && a.vm.fuel == old(h).fuel
            &&& path.v.last().heaps.len() > 0
            &&& crate::front_guard::token_bytes(&path.v.last().heaps.last(), source, input)
            &&& !crate::buffer_rules::is_stream_spec(0, source) && start.value <= input.len() <= 524288
            &&& old(h).fuel >= 30*(end-start.value) + (if end == input.len() { 14int } else { 26int })
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        expansion::sourced(old(segment), start),
    ensures final(segment).shaped() && old(h).env(final(h)) && old(h).heap@ == final(h).heap@ && final(h).fault == 0,
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (stop, view) = out.unwrap();
            let (turns, answers, extended) = view@;
            let a = trace.0.last();
            let b = turns.last();
            let call = trace.0.len()-1;
            let end = crate::front_guard::line_limit(input, start.value as int);
            &&& ordinary_line_extends(trace, view@)
            &&& turns.len() == answers.len()+1 && extended.v.len() == turns.len() && extended.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& crate::front_guard::ordinary_fields_return_site(fs, extended.v, call, sites.parse, sites.line, input)
            &&& extended.v[call].active.vm == a.vm
            &&& p.at[20].live && stop.value == end && expansion::sourced(final(segment), stop)
            &&& b.id == sites.parse && b.vm.frame == (crate::control::ReplayFrame { pc: 20, ..a.vm.frame })
            &&& b.vm.stack == seq![stop] && final(h).stack@ == seq![stop.value] && b.vm.fuel == final(h).fuel
            &&& b.callers == a.callers && b.slots == a.slots && b.files == a.files && b.heap == a.heap
            &&& b.segment == *final(segment) && extended.seg.last() == *final(segment)
            &&& final(h).fuel + 30*(end-start.value) + (if end == input.len() { 14int } else { 26int }) == old(h).fuel
        }),
{
    let ghost (w, o, path) = trace;
    let ghost before = *h;
    let ghost first_record = *segment;
    let ghost begin = start.value as int;
    let ghost end = crate::front_guard::line_limit(input, begin);
    let ghost call = w.len()-1;
    proof {
        crate::front_guard::ordinary_line_lf_code(fs, sites.parse, sites.line, sites.fields, sites.row);
        crate::front_guard::ordinary_zero_fields_code(fs, sites.parse, sites.line, sites.fields, sites.row);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        crate::front_guard::ordinary_line_limit_step(input, begin);
        render::flow::follow(p, fs, compiler@, files, sites.parse, 19, 20);
    }
    let (source, Ghost(entered)) = ordinary_line_enter_model(h, start, compiler, Ghost(fs), Ghost(files),
        Ghost(p), Ghost(q), Ghost(sites), Ghost(w), Ghost(o), Ghost(path));
    let ghost initial = entered.0.last();
    let ghost cells = Seq::new(input.len(), |i: int| input[i] as u64);
    proof {
        assert(initial.heap.words()[source as int]@ =~= cells);
        assert(initial.heap.handle(source as int));
        assert(ordinary_line_extends(trace, entered));
        assert(entered.0.take(entered.0.len() as int) =~= entered.0);
        assert(entered.1.take(entered.1.len() as int) =~= entered.1);
        assert(entered.2.v.take(entered.2.v.len() as int) =~= entered.2.v);
        assert(entered.2.seg.take(entered.2.seg.len() as int) =~= entered.2.seg);
        assert(ordinary_line_extends(entered, entered));
        assert(ordinary_line_keeps_frame(entered, entered, false));
    }
    let ghost mut current = entered;
    let mut cursor = start;
    loop
        invariant
            crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
            sites.parse < fs.len() && 26 < fs[sites.parse as int].code@.len() <= usize::MAX,
            fs[sites.parse as int].code@[19].kind == Kind::Call(sites.line),
            procedure::valid_program(fs, procedure::PRIMITIVES@),
            q.located(fs, compiler@, sites.line, files) && q.at[0].live && p.at[20].live,
            120 <= call && call+1 < current.0.len(), call == trace.0.len()-1,
            entered.0.len() == call+2,
            trace.2.v.len() == trace.0.len(),
            current.0.last().heap == trace.0.last().heap && current.0.last().files == trace.0.last().files,
            ordinary_line_extends(trace, entered) && ordinary_line_extends(entered, current),
            ordinary_line_keeps_frame(entered, current, false),
            current.0.len() == current.1.len()+1 && current.2.v.len() == current.0.len()
                && current.2.seg.len() == current.0.len(),
            expansion::sourced(segment, cursor),
            crate::front_guard::ordinary_after_second_mode(fs, compiler@, current.0, current.1,
                5, current.1.len() as int),
            crate::front_guard::mode_zero_parse_prefix(fs, compiler@, current.0, current.2),
            0 <= begin <= cursor.value <= end <= input.len() <= 524288, begin == start.value as int,
            end == crate::front_guard::line_limit(input, cursor.value as int)
                && end == crate::front_guard::line_limit(input, begin),
            h.mode == 0 && h.table == 0 && h.fault == 0 && h.stack@.len() == 0,
            before == *old(h) && first_record == *old(segment),
            before.env(h) && h.heap@ == before.heap@ && segment.shaped(),
            h.fuel + 2 + 30*(cursor.value-begin) == before.fuel,
            before.fuel >= 30*(end-begin) + (if end == input.len() { 14int } else { 26int }),
            cells == Seq::new(input.len(), |i: int| input[i] as u64),
            !crate::buffer_rules::is_stream_spec(0, source) && h.view_cells(source) == cells,
            source == trace.0[call].vm.stack[0].value,
            trace.0[call].vm.stack.len() == 2 && trace.0[call].vm.stack[1] == start,
            trace.0[call].id == sites.parse && trace.0[call].vm.frame == (crate::control::ReplayFrame { pc: 19, base: 0, depth: 3 }),
            crate::front_guard::token_bytes(&trace.2.v[call].heaps.last(), source, input) && trace.2.v[call].heaps.len() > 0,
            forall |word: ReplayWord| #[trigger] expansion::sourced(&first_record, word)
                ==> expansion::sourced(segment, word),
            ({
                let a = current.0.last();
                &&& current.0[call] == trace.0[call]
                &&& a.id == sites.line && a.vm.frame == initial.vm.frame
                &&& initial.vm.frame == (crate::control::ReplayFrame { pc: 0, base: 0, depth: 4 })
                &&& a.vm.stack.len() == 0 && a.slots.len() == 2 && a.slots[0].value == source && a.slots[1] == cursor
                &&& crate::front_guard::ordinary_line_waiting_caller(a, current.0[call])
                &&& a.heap.valid() && a.heap.kind() == 0 && a.heap.handle(source as int)
                &&& a.heap.words() == h.heap@ && a.heap.words()[source as int]@ == cells
                &&& a.heap.free() == h.memory && a.vm.fuel == h.fuel && a.segment == *segment
            }),
        decreases end - cursor.value,
    {
        let prior = cursor;
        let ghost previous_record = *segment;
        let ghost previous_h = *h;
        proof {
            crate::front_guard::ordinary_line_limit_step(input, prior.value as int);
            assert(expansion::sourced(&previous_record, prior));
            assert(previous_h.fuel + 2 + 30*(prior.value-begin) == before.fuel);
            assert(h.fuel >= if prior.value == input.len() { 12int } else if input[prior.value as int] == 10 { 24int } else { 30int });
        }
        let receipt = ordinary_line_visit_model(h, segment, source, &mut cursor, compiler,
            Ghost(call), Ghost(fs), Ghost(files), Ghost(q), Ghost(sites), Ghost(current));
        proof {
            assert(before.env(h));
            assert(h.heap@ == before.heap@);
            assert(segment.shaped());
            assert forall |word: ReplayWord| #[trigger] expansion::sourced(&first_record, word)
                implies expansion::sourced(segment, word) by {
                assert(expansion::sourced(&previous_record, word));
            }
        }
        let (done, Ghost(next)) = receipt?;
        proof {
            ordinary_line_join(entered, current, next, done);
        }
        if done {
            proof {
                assert(prior.value == end && cursor == prior);
                ordinary_line_chain(trace, entered, next);
                assert(expansion::sourced(segment, prior));
                assert(next.0.take(trace.0.len() as int)[call] == next.0[call]);
                assert(next.2.v.take(trace.2.v.len() as int)[call] == next.2.v[call]);
                assert(next.0[call] == trace.0.last() && next.2.v[call] == trace.2.v[call]);
                assert(entered.0.len() == call+2 && next.0[call+1] == entered.0.last());
                assert(h.fuel + (if end == input.len() { 12int } else { 24int }) == previous_h.fuel);
                assert(h.fuel + 30*(end-start.value) + (if end == input.len() { 14int } else { 26int }) == old(h).fuel);
                crate::front_guard::ordinary_line_bind_return(
                    fs, compiler@, next.0, next.2, call, sites.parse, sites.line, input);
            }
            return Ok((cursor, Ghost(next)));
        }
        proof {
            assert(prior.value < end && cursor.value as int == prior.value as int + 1);
            crate::front_guard::ordinary_line_keep_waiting(current.0.last(), next.0.last(), next.0[call]);
        }
        proof { current = next; }
    }
}

// Supply the original fields_of call with the actual line_end return.
spec fn ordinary_line_fields_input(
    h: &H, segment: &crate::scalar_closure::ReplaySegment, fs: Seq<procedure::Function>,
    bytes: Seq<u8>, parse: usize, trace: OrdinaryLineTrace, source: u64, start: ReplayWord, input: Seq<u8>,
) -> bool {
    let (w, o, path) = trace;
    let a = w.last();
    &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
    &&& crate::front_guard::ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int)
    &&& crate::front_guard::mode_zero_parse_prefix(fs, bytes, w, path)
    &&& a.id == parse && a.vm.frame == (crate::control::ReplayFrame { pc: 19, base: 0, depth: 3 })
    &&& a.vm.stack.len() == 2 && a.vm.stack[1] == start && values(a.vm.stack) == h.stack@
    &&& a.slots.len() == 8 && a.slots[0] == a.vm.stack[0] && a.slots[0].value == source && a.slots[3] == start
    &&& a.segment == *segment && a.segment.shaped() && a.heap.valid() && a.heap.kind() == 0
    &&& a.heap.words() == h.heap@ && a.heap.free() == h.memory && a.vm.fuel == h.fuel
    &&& path.v.last().heaps.len() > 0
    &&& crate::front_guard::token_bytes(&path.v.last().heaps.last(), source, input)
    &&& !crate::buffer_rules::is_stream_spec(0, source) && start.value <= input.len() <= 524288
    &&& h.mode == 0 && h.table == 0 && h.fault == 0 && expansion::sourced(segment, start)
}

spec fn ordinary_line_fields_cost(input: Seq<u8>, start: ReplayWord) -> int {
    let end = crate::front_guard::line_limit(input, start.value as int);
    5 + 30*(end-start.value) + (if end == input.len() { 14int } else { 26int })
}
// The launch, Text and first guard bound the heap entering the first count.
// That count reaches PC19 in nine ticks and preserves the last replay heap.
#[verifier::spinoff_prover]
proof fn ordinary_first_line_field_allowance(
    h: &H, segment: &crate::scalar_closure::ReplaySegment, fs: Seq<procedure::Function>,
    bytes: Seq<u8>, parse: usize, trace: OrdinaryLineTrace, source: u64, cursor: ReplayWord, input: Seq<u8>,
)
    requires ordinary_line_fields_input(h, segment, fs, bytes, parse, trace, source, cursor, input),
        h.fuel == 499999768, trace.0.last().heap.size() == 44,
        trace.2.v.last().heaps.last().used() <= ordinary_initial_replay_charge()+64,
    ensures ({
        let a = trace.0.last();
        let before = trace.2.v.last().heaps.last();
        let lf = crate::front_guard::line_limit(input, cursor.value as int);
        let (ticks, cells, handles) = crate::front_guard::FieldTrace::ordinary_remaining(
            input, cursor.value as int, lf, 0);
        let need = ordinary_line_fields_cost(input, cursor)+ticks+15;
        &&& h.fuel >= ordinary_line_fields_cost(input, cursor)+15
        &&& h.fuel >= need
        &&& handles > 0 ==> h.fuel >= need+10
        &&& handles > 0 ==> h.fuel >= need+15
        &&& 8*cells <= h.memory && a.heap.active()+cells <= 32_000_000
        &&& before.used()+cells <= crate::mode_transfer::quota()
        &&& a.heap.size()+1+handles <= crate::buffer_rules::HANDLE_LIMIT+1
    }),
{
    let a = trace.0.last();
    let before = trace.2.v.last().heaps.last();
    let c = cursor.value as int;
    let lf = crate::front_guard::line_limit(input, c);
    crate::front_guard::ordinary_line_limit_step(input,c);
    crate::front_guard::FieldTrace::ordinary_remaining_nonnegative(input,c,lf,0);
    crate::front_guard::ordinary_parse_path_heap(fs, bytes, trace.0, trace.2);
    crate::buffer_rules::byte_units();
    assert(before.words() == a.heap.words());
    assert(a.heap.active() == before.active() <= before.used());
}


#[verifier::spinoff_prover]
fn ordinary_line_fields_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, source: u64, start: ReplayWord,
    compiler: &[u8], Ghost(input): Ghost<Seq<u8>>,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(ReplayWord, Ghost<(OrdinaryLineTrace, crate::front_guard::LineScan)>),
    crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.parse, files) && p.at[19].live
            && q.located(fs, compiler@, sites.line, files),
        ordinary_line_fields_input(old(h), old(segment), fs, compiler@, sites.parse, trace, source, start, input),
        old(h).fuel >= ordinary_line_fields_cost(input, start),
    ensures final(segment).shaped() && old(h).env(final(h)) && old(h).heap@ == final(h).heap@ && final(h).fault == 0,
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (stop, view) = out.unwrap();
            let ((turns, answers, extended), scan) = view@;
            let a = trace.0.last();
            let b = turns.last();
            let end = crate::front_guard::line_limit(input, start.value as int);
            let before = trace.2.v.last().heaps.last();
            &&& ordinary_line_extends(trace, (turns, answers, extended))
            &&& turns.len() == answers.len()+1 && extended.v.len() == turns.len() && extended.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& p.at[25].live && p.emit[25] && extended.v.last().active.kind(fs) == Kind::Call(sites.fields)
            &&& stop == scan.end.slots[1] && stop.value == end && expansion::sourced(final(segment), stop)
            &&& scan.passes.len() == end-start.value+1
            &&& scan.end.slots.len() == 2 && scan.end == extended.v[extended.v.len()-8].active
            &&& scan.steps(fs, sites.line, &before, source, start.value as int, scan.passes.len(), stop.value)
            &&& extended.v.last().heaps.len() > 0 && extended.v.last().heaps.last() == before
            &&& b.id == sites.parse && b.vm.frame == (crate::control::ReplayFrame { pc: 25, ..a.vm.frame })
            &&& b.vm.stack == seq![a.slots[0], start, stop, expansion::lit(1)]
            &&& b.slots == a.slots.update(5, stop) && b.callers == a.callers && b.heap == a.heap && b.files == a.files
            &&& b.segment == *final(segment) && extended.seg.last() == *final(segment)
            &&& final(h).stack@ == seq![source, start.value, stop.value, 1u64] && b.vm.fuel == final(h).fuel
            &&& final(h).fuel + 5 + 30*(end-start.value) + (if end == input.len() { 14int } else { 26int }) == old(h).fuel
        }),
{
    let ghost call = trace.0.len()-1;
    let (stop, Ghost(scanned)) = ordinary_line_scan_model(h, segment, start, compiler, Ghost(input),
        Ghost(fs), Ghost(files), Ghost(p), Ghost(q), Ghost(sites), Ghost(trace))?;
    proof {
        let a = trace.0.last();
        let b = scanned.0.last();
        assert(values(b.vm.stack) =~= seq![stop.value]);
        assert(b.slots == a.slots && b.slots[0].value == source && b.slots[3] == start);
        assert(b.heap == a.heap && b.heap.free() == h.memory);
    }
    let ghost returned = *h;
    let (actual, Ghost(view)) = ordinary_observed_fields_arguments(
        h, source, start.value, compiler, Ghost(input), Ghost(call), Ghost(fs), Ghost(files), Ghost(p),
        Ghost(sites), Ghost(scanned.0), Ghost(scanned.1), Ghost(scanned.2));
    let ghost (turns, answers, extended, scan) = view;
    let ghost result = (turns, answers, extended);
    proof {
        ordinary_line_chain(trace, scanned, result);
        assert(actual == stop.value);
        let a = trace.0.last();
        assert(turns.last().vm.stack == seq![a.slots[0], start, stop, expansion::lit(1)]);
        assert(turns.last().slots == a.slots.update(5, stop));
        let b = turns.last();
        let end = crate::front_guard::line_limit(input, start.value as int);
        assert(scanned.0.last().vm.stack.last() == stop);
        assert(scanned.2.v[call] == trace.2.v.last());
        assert(stop == scan.end.slots[1] && stop.value == end);
        assert(scanned.2.v[call].active.vm.stack == a.vm.stack);
        assert(scan.passes.len() == end-start.value+1);
        assert(b.callers == a.callers && b.heap == a.heap && b.files == a.files);
        assert(b.segment == *segment && extended.seg.last() == *segment);
        assert(h.fuel + 5 == returned.fuel);
        assert(h.fuel + 5 + 30*(end-start.value) + (if end == input.len() { 14int } else { 26int }) == old(h).fuel);
    }
    Ok((stop, Ghost((result, scan))))
}

#[verifier::spinoff_prover]
fn ordinary_line_zero_fields_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, source: u64, start: ReplayWord,
    compiler: &[u8], Ghost(input): Ghost<Seq<u8>>,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(fields_at): Ghost<render::Positions>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(u64, ReplayWord, Ghost<(OrdinaryLineTrace, crate::front_guard::LineScan)>),
    crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.parse, files) && p.at[19].live
            && q.located(fs, compiler@, sites.line, files) && fields_at.located(fs, compiler@, sites.fields, files),
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == sites.parse && a.vm.frame == (crate::control::ReplayFrame { pc: 19, base: 0, depth: 3 })
            &&& a.vm.stack.len() == 2 && a.vm.stack[1] == start && values(a.vm.stack) == old(h).stack@
            &&& a.slots.len() == 8 && a.slots[0] == a.vm.stack[0] && a.slots[0].value == source && a.slots[3] == start
            &&& a.segment == *old(segment) && a.segment.shaped() && a.heap.valid() && a.heap.kind() == 0
            &&& a.heap.balanced() && a.heap.size() <= crate::buffer_rules::HANDLE_LIMIT
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory && a.vm.fuel == old(h).fuel
            &&& path.v.last().heaps.len() > 0
            &&& crate::front_guard::token_bytes(&path.v.last().heaps.last(), source, input)
            &&& !crate::buffer_rules::is_stream_spec(0, source) && start.value <= input.len() <= 524288
            &&& start.value < input.len() && input[start.value as int] == 10 && old(h).fuel >= 47
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        expansion::sourced(old(segment), start),
    ensures final(segment).shaped() && old(h).env(final(h)) && final(h).fault == 0,
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (table, stop, view) = out.unwrap();
            let ((turns, answers, extended), scan) = view@;
            let a = trace.0.last();
            let b = turns.last();
            &&& ordinary_line_extends(trace, (turns, answers, extended))
            &&& turns.len() == answers.len()+1 && extended.v.len() == turns.len() && extended.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& scan.passes.len() == 1 && scan.end.slots[1] == stop && stop.value == start.value
            &&& table == old(h).heap@.len() && expansion::sourced(final(segment), stop)
            &&& b.id == sites.parse && b.vm.frame == (crate::control::ReplayFrame { pc: 26, ..a.vm.frame })
            &&& b.vm.stack == seq![expansion::lit(table)] && b.callers == a.callers && b.files == a.files
            &&& b.slots == a.slots.update(5, scan.end.slots[1]) && b.segment == *final(segment)
            &&& a.heap.text_effect(&b.heap, Seq::empty(), Ok(table as usize))
            &&& b.heap.balanced() && b.heap.valid() && b.heap.kind() == 0
            &&& b.heap.words() == final(h).heap@ && b.heap.free() == final(h).memory
            &&& p.at[26].live && b.vm.fuel == final(h).fuel && final(h).fuel + 47 == old(h).fuel
            &&& final(h).stack@ == seq![table] && old(h).empty_added(final(h))
        }),
{
    proof {
        crate::front_guard::ordinary_line_limit_step(input, start.value as int);
        assert(crate::front_guard::line_limit(input, start.value as int) == start.value);
    }
    let (stop, Ghost(view)) = ordinary_line_fields_model(h, segment, source, start, compiler,
        Ghost(input), Ghost(fs), Ghost(files), Ghost(p), Ghost(q), Ghost(sites), Ghost(trace))?;
    let ghost (prepared, scan) = view;
    let ghost ready_h = *h;
    let ghost ready_segment = *segment;
    proof {
        let a = prepared.0.last();
        assert(a.heap == trace.0.last().heap && a.heap.free() == h.memory);
        assert(expansion::sourced(&ready_segment, start));
        assert(crate::front_guard::ordinary_zero_fields_machine(a, sites.parse));
    }
    let result = ordinary_observed_zero_fields(h, segment, source, start, stop, compiler,
        Ghost(fs), Ghost(files), Ghost(p), Ghost(fields_at), Ghost(sites),
        Ghost(prepared.0), Ghost(prepared.1), Ghost(prepared.2));
    proof {
        assert forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            implies expansion::sourced(segment, word) by {
            assert(expansion::sourced(&ready_segment, word));
        }
    }
    let (table, Ghost(finished)) = result?;
    proof {
        ordinary_line_chain(trace, prepared, finished);
        assert(ready_h.empty_added(h) && old(h).empty_added(h));
        let a = trace.0.last();
        let b = finished.0.last();
        assert(b.vm.frame == (crate::control::ReplayFrame { pc: 26, ..a.vm.frame }));
        assert(b.slots == a.slots.update(5, scan.end.slots[1]));
        assert(scan.passes.len() == 1 && scan.end.slots[1] == stop && stop.value == start.value);
        assert(expansion::sourced(segment, stop));
        assert(h.fuel + 47 == old(h).fuel);
        assert(table == old(h).heap@.len() && h.stack@ == seq![table]);
    }
    Ok((table, stop, Ghost((finished, scan))))
}

// The same receiver supplies the measurements and the original recorder
// supplies the two contiguous equality/branch pairs.
#[verifier::spinoff_prover]
fn ordinary_first_lf_record(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>,
    Ghost(sites): Ghost<OrdinaryParseSites>,
) -> (out: Ghost<(Seq<H>, Seq<crate::scalar_closure::ReplaySegment>, Seq<expansion::Written>)>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.parse, files) && p.at[19].live
            && q.located(fs, compiler@, sites.line, files),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@ == seq![1u64, 0] && old(h).fuel == 499999768 && old(h).heap@.len() == 44,
        0 < old(h).heap@[1]@.len() <= 524288 && old(h).heap@[1]@[0] == 10,
        old(segment).shaped() && old(segment).nodes().len() + 16 <= crate::audit_rules::K5_ROWS,
    ensures ({
        let (states, segments, receipts) = out@;
        let length = old(h).heap@[1]@.len() as u64;
        &&& states.len() == 14 && segments.len() == 4 && receipts.len() == 4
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
        &&& states[13] == *final(h) && final(h).stack@ == seq![0u64] && final(h).fuel == 499999742
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0
        &&& expansion::emitted(old(segment), &segments[0],
            expansion::Expansion::Numeric(10, expansion::lit(0), expansion::lit(length)), receipts[0])
        &&& expansion::emitted(&segments[0], &segments[1], expansion::Expansion::Condition(receipts[0].0), receipts[1])
        &&& expansion::emitted(&segments[1], &segments[2],
            expansion::Expansion::Numeric(10, expansion::lit(10), expansion::lit(10)), receipts[2])
        &&& expansion::emitted(&segments[2], &segments[3], expansion::Expansion::Condition(receipts[2].0), receipts[3])
        &&& segments[3] == *final(segment) && final(segment).shaped()
        &&& final(segment).nodes().len() == old(segment).nodes().len() + 16
    }),
{
    let ghost parse = sites.parse;
    let ghost line = sites.line;
    proof {
        crate::front_guard::ordinary_line_lf_code(fs, parse, line, sites.fields, sites.row);
    }
    let ((length, byte), Ghost(states)) =
        binary::ordinary_first_lf_read(h, Ghost((fs, compiler@, files, parse, line, p, q)));
    let (Ghost(at_end), end_eq, end_branch) = ordinary_line_compare(segment, 0, length);
    let ghost after_end = *segment;
    let (Ghost(at_lf), lf_eq, lf_branch) = ordinary_line_compare(segment, byte, 10);
    let ghost segments = seq![at_end, after_end, at_lf, *segment];
    let ghost receipts = seq![end_eq, end_branch, lf_eq, lf_branch];
    Ghost((states, segments, receipts))
}

#[verifier::spinoff_prover]
fn ordinary_first_lf_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>,
    Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(w): Ghost<Seq<ModeMachine>>, Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>,
    Ghost(path): Ghost<crate::front_guard::DrivePath>,
) -> (out: Ghost<(Seq<ModeMachine>, Seq<crate::front_guard::ModeAnswer>, crate::front_guard::DrivePath)>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.parse, files) && p.at[19].live
            && q.located(fs, compiler@, sites.line, files),
        w.len() == 143 && o.len() == 142 && path.v.len() == 143,
        crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, 142),
        crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path),
        RowTrace::ordinary_shallower(path.v, 122).index_of_first(true) == Some(2),
        RowTrace::ordinary_shallower(path.v, 131).index_of_first(true) == Some(4),
        ({
            let a = w[142];
            &&& a.id == sites.parse && a.vm.frame == (crate::control::ReplayFrame { pc: 19, base: 0, depth: 3 })
            &&& values(a.vm.stack) == seq![1u64, 0] && a.vm.stack.len() == 2
            &&& a.vm.stack[1] == expansion::lit(0) && a.vm.fuel == 499999768
            &&& a.heap.kind() == 0 && a.heap.valid() && a.heap.size() == 44
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& *old(segment) == a.segment && a.segment.shaped()
            &&& a.segment.nodes().len() + 16 <= crate::audit_rules::K5_ROWS
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@ == seq![1u64, 0] && old(h).fuel == 499999768 && old(h).heap@.len() == 44,
        0 < old(h).heap@[1]@.len() <= 524288 && old(h).heap@[1]@[0] == 10,
    ensures ({
        let (turns, answers, extended) = out@;
        let v = extended.v;
        let b = turns[158];
        &&& turns.len() == 159 && answers.len() == 158 && turns.take(143) == w && answers.take(142) == o
        &&& v.len() == 159 && v.take(143) == path.v && extended.seg.take(143) == path.seg
        &&& extended.start == path.start && extended.budget == path.budget
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, 158)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
        &&& RowTrace::ordinary_prefix(fs, compiler@, v) && v[142].call(fs, v[143])
        &&& v[157].resume(fs, v[158]) && RowTrace::ordinary_shallower(v, 143).index_of_first(true) == Some(15)
        &&& RowTrace::ordinary_shallower(v, 122).index_of_first(true) == Some(2)
        &&& RowTrace::ordinary_shallower(v, 131).index_of_first(true) == Some(4)
        &&& b.id == sites.parse && b.vm.frame == (crate::control::ReplayFrame { pc: 20, base: 0, depth: 3 })
        &&& b.vm.stack == seq![expansion::lit(0)] && b.vm.fuel == final(h).fuel && final(h).fuel == 499999742
        &&& b.callers == w[142].callers && b.slots == w[142].slots && b.heap == w[142].heap
        &&& b.segment == *final(segment) && b.segment.shaped()
        &&& b.segment.nodes().len() == old(segment).nodes().len() + 16
        &&& final(h).stack@ == seq![0u64] && final(h).fault == 0
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@
    }),
{
    let Ghost(view) = ordinary_first_lf_record(h, segment, compiler, Ghost(fs), Ghost(files),
        Ghost(p), Ghost(q), Ghost(sites));
    let ghost (states, segments, receipts) = view;
    let ghost (entered, results, in_line) = crate::front_guard::ordinary_parse_line_enter(
        fs, compiler@, sites.parse, sites.line, sites.fields, sites.row, w, o, path,
        (states[0].stack@, states[0].fuel), values(w[142].vm.stack));
    let ghost steps = Seq::new(states.len(), |i: int| (states[i].stack@, states[i].fuel));
    proof {
        let a = entered[143];
        assert(entered[142] == w[142]);
        assert(a.heap == w[142].heap && a.segment == w[142].segment);
        assert(a.slots == w[142].vm.stack);
        assert(steps[5] == (seq![0u64], 499999756u64) && steps[11] == (seq![1u64], 499999744u64));
    }
    let ghost (turns, answers, returned) = crate::front_guard::ordinary_line_lf_finish(
        fs, compiler@, sites.parse, sites.line, sites.fields, sites.row,
        entered, results, in_line, steps, segments, receipts);
    proof {
        assert(turns.take(143) =~= w && answers.take(142) =~= o);
        assert(returned.v.take(143) =~= path.v && returned.seg.take(143) =~= path.seg);
        assert(returned.v[142] == in_line.v[142] && returned.v[143] == in_line.v[143]);
    }
    Ghost((turns, answers, returned))
}

#[verifier::spinoff_prover]
// Resume that same H at PC20 and leave it at the next source call.
#[verifier::spinoff_prover]
fn ordinary_observed_fields_arguments(
    h: &mut H, source: u64, cursor: u64, compiler: &[u8],
    Ghost(input): Ghost<Seq<u8>>, Ghost(call): Ghost<int>,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(w): Ghost<Seq<ModeMachine>>, Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>,
    Ghost(path): Ghost<crate::front_guard::DrivePath>,
) -> (out: (u64, Ghost<(Seq<ModeMachine>, Seq<crate::front_guard::ModeAnswer>,
    crate::front_guard::DrivePath, crate::front_guard::LineScan)>))
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.parse, files) && p.at[20].live,
        w.len() == o.len()+1 && path.v.len() == w.len(),
        crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int),
        crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path),
        crate::front_guard::ordinary_fields_return_site(fs, path.v, call, sites.parse, sites.line, input),
        ({
            let a = w.last();
            &&& a.id == sites.parse && a.vm.frame.pc == 20 && a.vm.frame.base == 0
            &&& a.vm.stack.len() == 1 && a.slots.len() == 8 && values(a.vm.stack) == old(h).stack@
            &&& a.slots[0].value == source && a.slots[3].value == cursor
            &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@
            &&& a.heap.free() == old(h).memory
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).fuel >= 5,
    ensures ({
        let (end, observation) = out;
        let (turns, answers, extended, scan) = observation@;
        let a = w.last();
        let b = turns.last();
        let j = path.v.len()-1;
        let stop = scan.end.slots[1];
        let from = path.v[call];
        let start = from.active.vm.stack[1].value as int;
        &&& turns.len() == w.len()+5 && answers.len() == o.len()+5
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& extended.v.take(w.len() as int) == path.v && extended.seg.take(w.len() as int) == path.seg
        &&& b.id == sites.parse && b.vm.frame == (crate::control::ReplayFrame { pc: 25, ..a.vm.frame })
        &&& p.at[25].live && p.emit[25] && extended.v.last().active.kind(fs) == Kind::Call(sites.fields)
        &&& path.v[j-1].resume(fs, path.v[j]) && scan.end == path.v[j-2].active
        &&& scan.end.slots.len() == 2
        &&& scan.steps(fs, sites.line, &from.heaps.last(), from.active.vm.stack[0].value,
            start, scan.passes.len(), stop.value)
        &&& stop == a.vm.stack.last() && end == stop.value
        &&& end == crate::front_guard::line_limit(input, start) && scan.passes.len() == end - start + 1
        &&& path.v[j].active.vm.fuel + 30*(end-start) + (if end == input.len() {14int} else {26int})
            == path.v[call].active.vm.fuel
        &&& b.slots == a.slots.update(5, stop)
        &&& b.vm.stack == seq![a.slots[0], a.slots[3], stop, expansion::lit(1)]
        &&& final(h).stack@ == seq![source, cursor, end, 1u64] && b.vm.fuel == final(h).fuel
        &&& final(h).fuel + 5 == old(h).fuel && final(h).fault == 0 && old(h).env(final(h))
        &&& b.heap == a.heap && final(h).heap@ == old(h).heap@ && b.callers == a.callers && b.files == a.files
        &&& extended.v.last().heaps == path.v.last().heaps
        &&& extended.v.last().heaps.len() > 0 && extended.v.last().heaps.last() == from.heaps.last()
        &&& b.segment == a.segment && extended.seg.last() == path.seg.last()
    }),
{
    proof {
        crate::front_guard::ordinary_zero_fields_code(fs, sites.parse, sites.line, sites.fields, sites.row);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        assert(h.stack@.len() == 1);
    }
    let (end, Ghost(states)) = binary::ordinary_fields_arguments(h, source, cursor,
        Ghost((fs, compiler@, files, sites.parse, sites.fields, p)));
    let ghost fuel = Seq::new(states.len(), |i: int| states[i].fuel);
    proof {
        assert forall |i: int| 0 <= i < 5 implies (#[trigger] fuel[i]) as int + i + 1 == w.last().vm.fuel by {
            assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
        }
        assert(values(w.last().vm.stack)[0] == w.last().vm.stack.last().value);
    }
    let ghost result = crate::front_guard::ordinary_observed_fields_path(fs, compiler@, input, call,
        sites.parse, sites.line, sites.fields, sites.row, w, o, path, fuel);
    (end, Ghost(result))
}

// Enter the original nonempty fields arm from the actual PC25 operands.
#[verifier::spinoff_prover]
fn ordinary_nonempty_fields_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    source: u64, cursor: ReplayWord, stop: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(w): Ghost<Seq<ModeMachine>>, Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>,
    Ghost(path): Ghost<crate::front_guard::DrivePath>,
) -> (out: Result<(u64, (Option<crate::scalar_closure::Seal>, expansion::Written),
    (Option<crate::scalar_closure::Seal>, expansion::Written), Ghost<OrdinaryLineTrace>),
    crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.parse, files) && p.at[25].live
            && q.located(fs, compiler@, sites.fields, files),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int),
        crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path),
        crate::front_guard::ordinary_nonempty_fields_machine(w.last(), sites.parse),
        ({
            let a = w.last();
            &&& a.vm.stack[0].value == source && a.vm.stack[1] == cursor && a.vm.stack[2] == stop
            &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@
            &&& a.heap.free() == old(h).memory && a.heap.balanced()
            &&& a.segment == *old(segment)
            &&& expansion::sourced(old(segment), cursor) && expansion::sourced(old(segment), stop)
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).fuel >= 15,
        old(h).stack@ == seq![source, cursor.value, stop.value, 1u64],
    ensures old(h).env(final(h)) && old(h).empty_added(final(h)) && final(segment).shaped(),
        final(h).stack@.len() == 0 && final(h).fault == 0 && final(h).fuel + 15 == old(h).fuel,
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (table, eq, branch, view) = out.unwrap();
            let (turns, answers, extended) = view@;
            let a = w.last();
            let b = turns.last();
            let j = w.len()-1;
            let v = extended.v;
            let s = extended.seg;
            &&& table == old(h).heap@.len()
            &&& turns.len() == w.len()+8 && answers.len() == o.len()+8
            &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& extended.start == path.start && extended.budget == path.budget
            &&& v.len() == turns.len() && s.len() == turns.len()
            &&& v.take(w.len() as int) == path.v && s.take(w.len() as int) == path.seg
            &&& v[j].call(fs, v[j+1]) && v[j+1].active.slots.take(4) == a.vm.stack
            &&& v[j+2].heaps == path.v.last().heaps.push(v[j+2].heaps.last())
            &&& path.v.last().heaps.last().added(&v[j+2].heaps.last(), Seq::empty())
            &&& v.last().heaps == v[j+2].heaps && v.last().callers == v[j].callers.push(v[j].active)
            &&& v[j+4].active.vm.frame.pc == 3 && v[j+4].active.slots[4] == expansion::lit(table)
            &&& b.vm.fuel + 7 == v[j+4].active.vm.fuel && v[j+6].active.vm.stack == seq![cursor, stop]
            &&& s[j+6] == *old(segment) && s.last() == *final(segment) && eq.1.0.value == 0
            &&& crate::front_guard::ordinary_fields_head_record(a, s[j+7], *final(segment), eq, branch)
            &&& RowTrace::ordinary_operation(fs, compiler@, v[j+6], v[j+7], s[j+6], s[j+7])
            &&& RowTrace::ordinary_operation(fs, compiler@, v[j+7], v[j+8], s[j+7], s[j+8])
            &&& b.callers == a.callers.push(crate::front_guard::Waiting { id: a.id, vm: a.vm, slots: a.slots })
            &&& forall |i: int| j < i < turns.len() ==> (#[trigger] turns[i]).callers == b.callers
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 9, base: 0, depth: 4 })
            &&& b.slots.take(4) == a.vm.stack && b.slots[4] == expansion::lit(table)
            &&& b.vm.fuel == final(h).fuel && b.files == a.files
            &&& b.heap.balanced() && a.heap.text_effect(&b.heap, Seq::empty(), Ok(table as usize))
            &&& crate::front_guard::ordinary_field_read_start(b, sites.fields)
            &&& ordinary_field_read_receiver(final(h), final(segment), b, source, cursor, expansion::lit(1))
            &&& p.at[26].live && q.at[9].live
        }),
{
    let ghost a = w.last();
    proof {
        crate::front_guard::ordinary_zero_fields_code(fs, sites.parse, sites.line, sites.fields, sites.row);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        let before = path.v.last().heaps.last();
        assert(before.active() == a.heap.active() && before.active() <= before.used() <= 32_000_000);
    }
    let (args, table, done, Ghost(states)) = binary::ordinary_fields_head_read(h,
        Ghost((fs, compiler@, files, sites.parse, sites.fields, p, q)));
    let ghost heap = {
        let opened = states[1];
        let bytes = Seq::<u8>::empty();
        crate::buffer_rules::byte_units();
        assert(opened.heap@[table as int]@ =~= Seq::new(bytes.len(), |i: int| bytes[i] as u64));
        a.heap.ordinary_text_heap(opened.heap, opened.memory as usize, bytes)
    };
    let (Ghost(compared), equal, condition) = ordinary_record_line_compare(segment, cursor, stop);
    let (seal, equal) = equal?;
    let (branch_seal, branch_word) = condition.unwrap()?;
    let eq = (seal, equal.unwrap());
    let branch = (branch_seal, branch_word.unwrap());
    let ghost steps = Seq::new(states.len(), |i: int| (states[i].stack@, states[i].fuel));
    proof {
        assert(args@ =~= values(a.vm.stack));
        assert(!done && eq.1.0.value == 0 && steps[6].0 == seq![0u64]);
        assert(crate::front_guard::ordinary_nonempty_fields_steps(a, steps));
    }
    let ghost result = crate::front_guard::ordinary_nonempty_fields_path(fs, compiler@,
        sites.parse, sites.line, sites.fields, sites.row, w, o, path, args@, steps,
        heap, compared, *segment, eq, branch);
    Ok((table, eq, branch, Ghost(result)))
}

#[verifier::spinoff_prover]
proof fn ordinary_first_comment_resume(
    parse: usize, fields: usize, table: ReplayWord,
    initial: OrdinaryLineTrace, entry: OrdinaryLineTrace, visited: OrdinaryLineTrace,
)
    requires ({
        let (w, _, _) = initial;
        let (head, _, prefix) = entry;
        let (turns, _, extended) = visited;
        let caller = w.last();
        let a = head.last();
        let b = turns.last();
        let call = w.len()-1;
        &&& 121 <= w.len() && head.len() == w.len()+8 && head.len() == prefix.v.len()
        &&& turns.len() == extended.v.len()
        &&& ordinary_line_extends(initial, visited) && ordinary_line_extends(entry, visited)
        &&& ordinary_line_keeps_frame(entry, visited, false)
        &&& caller.id == parse && caller.vm.frame == (crate::control::ReplayFrame { pc: 25, base: 0, depth: 3 })
        &&& prefix.v[call+4].active.vm.frame.pc == 3 && prefix.v[call+4].active.slots[4] == table
        &&& a.callers == caller.callers.push(crate::front_guard::Waiting { id: parse, vm: caller.vm, slots: caller.slots })
        &&& forall |i: int| call < i < head.len() ==> (#[trigger] head[i]).callers == a.callers
        &&& b.id == fields && b.vm.frame.pc == 83 && b.vm.frame.base == 0 && b.vm.stack.len() == 0
        &&& b.slots.len() == 7 && b.slots[4] == table && b.heap.handle(table.value as int)
    }),
    ensures crate::front_guard::ordinary_fields_resume_start(visited.0, visited.2,
        initial.0.len()-1, parse, fields, table),
{
    let (w, _, _) = initial;
    let (head, _, prefix) = entry;
    let (turns, _, extended) = visited;
    let call = w.len()-1;
    let caller = w.last();
    let saved = head.last().callers;
    assert(turns[call] == caller);
    assert(extended.v[call+4] == prefix.v[call+4]);
    assert(turns.last().callers == saved) by { assert(turns[turns.len()-1] == turns.last()); }
    assert forall |i: int| call < i < turns.len()
        implies (#[trigger] turns[i]).callers.len() > caller.callers.len() by {
        if i < head.len()-1 {
            assert(turns[i] == head[i]);
        }
    }
}

spec fn ordinary_first_fields_input(
    h: &H, segment: &crate::scalar_closure::ReplaySegment,
    fs: Seq<procedure::Function>, bytes: Seq<u8>, parse: usize, trace: OrdinaryLineTrace,
    source: u64, cursor: ReplayWord, stop: ReplayWord,
) -> bool {
    let (w, o, path) = trace;
    let a = w.last();
    &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
    &&& crate::front_guard::ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int)
    &&& crate::front_guard::mode_zero_parse_prefix(fs, bytes, w, path)
    &&& crate::front_guard::ordinary_nonempty_fields_machine(a, parse)
    &&& a.vm.stack[0].value == source && a.vm.stack[1] == cursor && a.vm.stack[2] == stop
    &&& a.vm.fuel == h.fuel && a.heap.words() == h.heap@ && a.heap.free() == h.memory && a.heap.balanced()
    &&& a.segment == *segment
    &&& expansion::sourced(segment, cursor) && expansion::sourced(segment, stop)
    &&& h.mode == 0 && h.table == 0 && h.fault == 0 && h.fuel >= 34
    &&& h.stack@ == seq![source, cursor.value, stop.value, 1u64]
}

// Follow the actual nonempty call into its first byte visit on the same receiver.
#[verifier::spinoff_prover]
fn ordinary_nonempty_fields_first_visit(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    source: u64, cursor: ReplayWord, stop: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(u64, u64, bool, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.parse, files) && p.at[25].live
            && q.located(fs, compiler@, sites.fields, files),
        ordinary_first_fields_input(old(h), old(segment), fs, compiler@, sites.parse, trace, source, cursor, stop),
    ensures old(h).env(final(h)) && old(h).empty_added(final(h)) && final(segment).shaped(),
        expansion::sourced(final(segment), cursor) && expansion::sourced(final(segment), stop),
        out.is_ok() ==> ({
            let (table, byte, taken, view) = out.unwrap();
            let (turns, answers, extended) = view@;
            let (w, o, path) = trace;
            let start = w.len()-1;
            let entry = start+8;
            let last = turns.last();
            &&& ordinary_line_extends(trace, view@)
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& turns.len() == w.len()+8+(if taken { 11int } else { 10int })
            &&& answers.len() == turns.len()-1 && extended.v.len() == turns.len()
            &&& last.id == sites.fields && last.slots.len() == 7
            &&& extended.v[start].call(fs, extended.v[start+1])
            &&& turns[entry].vm.frame.pc == 9
            &&& q.at[83].live && q.at[21].live
            &&& (taken ==> crate::front_guard::ordinary_fields_resume_start(
                turns, extended, start, sites.parse, sites.fields, expansion::lit(table)))
            &&& extended.v.last().callers == path.v.last().callers.push(path.v.last().active)
            &&& table == old(h).heap@.len() && last.slots[4] == expansion::lit(table)
            &&& byte == final(h).view_cells(source)[cursor.value as int]
            &&& taken == (byte == 35)
            &&& last.vm.frame == (crate::control::ReplayFrame {
                pc: if taken { 83 } else { 21 }, base: 0, depth: 4 })
            &&& last.vm.stack.len() == 0
            &&& last.slots.take(4) == w.last().vm.stack && last.slots[5] == expansion::lit(byte)
            &&& ordinary_field_read_receiver(final(h), final(segment), last, source, cursor, expansion::lit(1))
            &&& final(h).fuel + 34 == old(h).fuel && last.heap.balanced()
        }),
{
    let ghost (w, o, path) = trace;
    proof { crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path); }
    let (table, _, _, Ghost(entry)) = ordinary_nonempty_fields_model(h, segment, source, cursor, stop, compiler,
        Ghost(fs), Ghost(files), Ghost(p), Ghost(q), Ghost(sites), Ghost(w), Ghost(o), Ghost(path))?;
    let ghost (head, receipts, prefix) = entry;
    let ghost opened = *h;
    let ghost recorded = *segment;
    let visit = ordinary_field_read_visit_model(h, segment, source, cursor,
        ReplayWord { value: 1, origin: None }, compiler,
        Ghost(fs), Ghost(files), Ghost(q), Ghost(sites), Ghost(head), Ghost(receipts), Ghost(prefix));
    proof {
        assert(expansion::sourced(&recorded, cursor) && expansion::sourced(&recorded, stop));
        assert(expansion::sourced(segment, cursor) && expansion::sourced(segment, stop));
    }
    let (byte, taken, _, Ghost(result)) = visit?;
    proof {
        let (turns, answers, extended) = result;
        let start = w.len()-1;
        let offset = head.len()-1;
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, head, prefix);
        ordinary_line_chain(trace, entry, result);
        assert(turns[offset] == head.last());
        assert(extended.v[start] == prefix.v[start] && extended.v[start+1] == prefix.v[start+1]);
        assert(extended.v[offset] == prefix.v.last());
        assert(extended.v[start] == path.v.last());
        assert(turns.last().slots.take(4) =~= head.last().slots.take(4));
        assert(opened.view_cells(source) == h.view_cells(source));
        assert(expansion::sourced(segment, expansion::lit(1)));
        let a = head.last();
        let last = turns.last();
        assert(offset == start+8);
        assert(turns[offset].vm.frame.pc == 9);
        assert(extended.v.last().callers == path.v.last().callers.push(path.v.last().active));
        assert(last.slots[4] == expansion::lit(table) && last.slots[5] == expansion::lit(byte));
        assert(last.vm.frame == (crate::control::ReplayFrame {
            pc: if taken { 83 } else { 21 }, base: 0, depth: 4 }));
        assert(last.slots[0] == a.slots[0] && last.slots[1] == a.slots[1] && last.slots[3] == a.slots[3]);
        assert(ordinary_field_read_receiver(h, segment, last, source, cursor, expansion::lit(1)));
        assert(h.fuel + 34 == old(h).fuel && last.heap.balanced());
        assert(last.id == sites.fields && last.slots.len() == 7);
        if taken {
            assert(last.heap.handle(table as int));
            ordinary_first_comment_resume(sites.parse, sites.fields, expansion::lit(table), trace, entry, result);
        }
    }
    Ok((table, byte, taken, Ghost(result)))
}

// Return the same table word to the waiting parse call without executing Set(6).
#[verifier::spinoff_prover]
fn ordinary_fields_resume_model(
    h: &mut H, segment: &crate::scalar_closure::ReplaySegment, table: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(call): Ghost<int>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Ghost<OrdinaryLineTrace>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.parse, files) && p.at[25].live
            && q.located(fs, compiler@, sites.fields, files) && q.at[83].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& crate::front_guard::ordinary_fields_resume_start(w, path, call, sites.parse, sites.fields, table)
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.vm.fuel == old(h).fuel && a.segment == *segment
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).fuel > 0,
    ensures ({
        let (w, o, path) = trace;
        let (turns, answers, extended) = out@;
        let j = w.len()-1;
        let a = w.last();
        let caller = w[call];
        let b = turns.last();
        let v = extended.v;
        let s = extended.seg;
        &&& ordinary_line_extends(trace, out@)
        &&& turns.len() == w.len()+2 && answers.len() == o.len()+2
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
        &&& v.len() == turns.len() && s.len() == turns.len()
        &&& turns[j+1] == (ModeMachine { vm: turns[j+1].vm, ..a })
        &&& turns[j+1].vm.frame == (crate::control::ReplayFrame { pc: 84, ..a.vm.frame })
        &&& turns[j+1].vm.stack == seq![table] && turns[j+1].vm.fuel == final(h).fuel
        &&& b == (ModeMachine { id: sites.parse, slots: caller.slots, callers: caller.callers, vm: b.vm, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 26, ..caller.vm.frame })
        &&& b.vm.stack == seq![path.v[call+4].active.slots[4]] && b.vm.stack == seq![table] && b.vm.fuel == final(h).fuel
        &&& v[call].call(fs, v[call+1]) && v[j+1].resume(fs, v[j+2])
        &&& v[j+1].callers == v[call].callers.push(v[call].active)
        &&& v.last().callers == v[call].callers && v.last().active.slots == v[call].active.slots
        &&& RowTrace::ordinary_shallower(v, call+1).index_of_first(true) == Some(j+1-call)
        &&& v[j+1].heaps == path.v.last().heaps && v.last().heaps == path.v.last().heaps
        &&& s[j+1] == *segment && s.last() == *segment
        &&& final(h).stack@ == seq![table.value] && final(h).fuel + 1 == old(h).fuel && final(h).fault == 0
        &&& old(h).env(final(h)) && final(h).heap == old(h).heap && final(h).heap@ == b.heap.words()
        &&& p.at[26].live && q.at[84].live
    }),
{
    proof {
        crate::front_guard::ordinary_zero_fields_code(fs, sites.parse, sites.line, sites.fields, sites.row);
    }
    binary::ordinary_fields_final_get(h, table.value,
        Ghost((fs, compiler@, files, sites.parse, sites.fields, p, q)));
    let ghost (w, o, path) = trace;
    let ghost receipt = crate::front_guard::ordinary_fields_resume_path(fs, compiler@,
        sites.parse, sites.line, sites.fields, sites.row, w, o, path, call, table, (h.stack@, h.fuel));
    Ghost(receipt)
}

// Complete the f51 call on a comment, or leave the same receiver at PC21.
#[verifier::spinoff_prover]
fn ordinary_nonempty_fields_start_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    source: u64, cursor: ReplayWord, stop: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(u64, u64, bool, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.parse, files) && p.at[25].live
            && q.located(fs, compiler@, sites.fields, files),
        ordinary_first_fields_input(old(h), old(segment), fs, compiler@, sites.parse, trace, source, cursor, stop),
        old(h).view_cells(source)[cursor.value as int] == 35 ==> old(h).fuel >= 35,
    ensures old(h).env(final(h)) && old(h).empty_added(final(h)) && final(segment).shaped(),
        expansion::sourced(final(segment), cursor) && expansion::sourced(final(segment), stop),
        out.is_ok() ==> ({
            let (table, byte, returned, view) = out.unwrap();
            let (turns, answers, path) = view@;
            let a = trace.0.last();
            let b = turns.last();
            let call = trace.0.len()-1;
            &&& ordinary_line_extends(trace, view@)
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, path)
            &&& answers.len() == turns.len()-1 && path.v.len() == turns.len()
            &&& path.v[call].call(fs, path.v[call+1])
            &&& table == old(h).heap@.len() && byte == final(h).view_cells(source)[cursor.value as int]
            &&& returned == (byte == 35)
            &&& b.heap.valid() && b.heap.kind() == 0 && b.heap.balanced()
            &&& b.heap.words() == final(h).heap@ && b.heap.free() == final(h).memory
            &&& b.vm.fuel == final(h).fuel && b.segment == *final(segment)
            &&& final(h).fault == 0 && final(h).fuel + (if returned { 35int } else { 34int }) == old(h).fuel
            &&& (if returned {
                let index = turns.len()-1;
                let word = expansion::lit(table);
                &&& turns.len() == trace.0.len()+21
                &&& b.id == sites.parse && b.callers == a.callers && b.slots == a.slots
                &&& b.vm.frame == (crate::control::ReplayFrame { pc: 26, ..a.vm.frame })
                &&& b.vm.stack == seq![word] && final(h).stack@ == seq![table]
                &&& path.v[call+4].active.slots[4] == word
                &&& path.v[index-1].resume(fs, path.v[index])
                &&& RowTrace::ordinary_shallower(path.v, call+1).index_of_first(true) == Some(index-call-1)
                &&& p.at[26].live
            } else {
                &&& turns.len() == trace.0.len()+18
                &&& b.id == sites.fields && b.vm.frame == (crate::control::ReplayFrame { pc: 21, base: 0, depth: 4 })
                &&& b.vm.stack.len() == 0 && b.slots.len() == 7
                &&& b.slots.len() == 7 && b.slots.take(4) == a.vm.stack
                &&& b.slots[4] == expansion::lit(table) && b.slots[5] == expansion::lit(byte)
                &&& ordinary_field_read_receiver(final(h), final(segment), b, source, cursor, expansion::lit(1))
                &&& q.at[21].live
            })
        }),
{
    let (table, byte, taken, Ghost(visit)) = ordinary_nonempty_fields_first_visit(h, segment,
        source, cursor, stop, compiler, Ghost(fs), Ghost(files), Ghost(p), Ghost(q), Ghost(sites), Ghost(trace))?;
    proof { crate::front_guard::ordinary_parse_path_heap(fs, compiler@, visit.0, visit.2); }
    if taken {
        let ghost call = trace.0.len()-1;
        let ghost fields = visit.0.last();
        proof {
            assert(old(h).view_cells(source) == h.view_cells(source));
            assert(h.fuel > 0);
        }
        let Ghost(resumed) = ordinary_fields_resume_model(h, segment, crate::control::literal(table), compiler,
            Ghost(fs), Ghost(files), Ghost(p), Ghost(q), Ghost(sites), Ghost(call), Ghost(visit));
        proof {
            ordinary_line_chain(trace, visit, resumed);
            assert(resumed.2.v[call+4] == visit.2.v[call+4]);
            assert(resumed.0.last().heap == fields.heap);
        }
        Ok((table, byte, true, Ghost(resumed)))
    } else {
        Ok((table, byte, false, Ghost(visit)))
    }
}

// The line scan supplies the two source words for the actual f51 call.
#[verifier::spinoff_prover]
fn ordinary_line_nonempty_fields_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, source: u64, start: ReplayWord,
    compiler: &[u8], Ghost(input): Ghost<Seq<u8>>,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(fields_at): Ghost<render::Positions>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(u64, u64, bool, ReplayWord, Ghost<(OrdinaryLineTrace, crate::front_guard::LineScan)>),
    crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.parse, files) && p.at[19].live
            && q.located(fs, compiler@, sites.line, files) && fields_at.located(fs, compiler@, sites.fields, files),
        ordinary_line_fields_input(old(h), old(segment), fs, compiler@, sites.parse, trace, source, start, input),
        trace.0.last().heap.balanced() && trace.0.last().heap.size() <= crate::buffer_rules::HANDLE_LIMIT,
        start.value < input.len() && input[start.value as int] != 10,
        old(h).fuel >= ordinary_line_fields_cost(input, start)
            + (if input[start.value as int] == 35 { 35int } else { 34int }),
    ensures final(segment).shaped() && old(h).env(final(h)),
        out.is_ok() ==> ({
            let (table, byte, returned, stop, observation) = out.unwrap();
            let ((turns, answers, path), scan) = observation@;
            let a = trace.0.last();
            let b = turns.last();
            let end = crate::front_guard::line_limit(input, start.value as int);
            &&& ordinary_line_extends(trace, (turns, answers, path))
            &&& turns.len() == answers.len()+1 && path.v.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, path)
            &&& stop == scan.end.slots[1] && stop.value == end && scan.passes.len() == end-start.value+1
            &&& expansion::sourced(final(segment), start) && expansion::sourced(final(segment), stop)
            &&& table == old(h).heap@.len() && old(h).empty_added(final(h))
            &&& byte == input[start.value as int] && returned == (byte == 35)
            &&& b.heap.valid() && b.heap.kind() == 0 && b.heap.balanced()
            &&& b.heap.words() == final(h).heap@ && b.heap.free() == final(h).memory
            &&& b.vm.fuel == final(h).fuel && b.segment == *final(segment)
            &&& final(h).fault == 0 && final(h).fuel + ordinary_line_fields_cost(input, start)
                + (if returned { 35int } else { 34int }) == old(h).fuel
            &&& (if returned {
                &&& b.id == sites.parse && b.callers == a.callers
                &&& b.vm.frame == (crate::control::ReplayFrame { pc: 26, ..a.vm.frame })
                &&& b.slots == a.slots.update(5, stop) && b.vm.stack == seq![expansion::lit(table)]
                &&& final(h).stack@ == seq![table] && p.at[26].live
            } else {
                &&& b.id == sites.fields && b.vm.frame == (crate::control::ReplayFrame { pc: 21, base: 0, depth: 4 })
                &&& b.vm.stack.len() == 0 && b.slots.len() == 7
                &&& b.slots.take(4) == seq![a.slots[0], start, stop, expansion::lit(1)]
                &&& b.slots[2] == stop && b.slots[4] == expansion::lit(table) && b.slots[5] == expansion::lit(byte)
                &&& expansion::sourced(final(segment), b.slots[5])
                &&& ordinary_field_read_receiver(final(h), final(segment), b, source, start, expansion::lit(1))
                &&& fields_at.at[21].live
            })
        }),
{
    proof {
        crate::front_guard::ordinary_line_limit_step(input, start.value as int);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, trace.0, trace.2);
        assert(h.view_cells(source)[start.value as int] == input[start.value as int]);
    }
    let (stop, Ghost(view)) = ordinary_line_fields_model(h, segment, source, start, compiler,
        Ghost(input), Ghost(fs), Ghost(files), Ghost(p), Ghost(q), Ghost(sites), Ghost(trace))?;
    let ghost (prepared, scan) = view;
    proof {
        let a = prepared.0.last();
        assert(a.heap == trace.0.last().heap && h.view_cells(source) == old(h).view_cells(source));
        assert(crate::front_guard::ordinary_nonempty_fields_machine(a, sites.parse));
        assert(ordinary_first_fields_input(h, segment, fs, compiler@, sites.parse, prepared, source, start, stop));
    }
    let ghost ready = *h;
    let (table, byte, returned, Ghost(completed)) = ordinary_nonempty_fields_start_model(h, segment,
        source, start, stop, compiler, Ghost(fs), Ghost(files), Ghost(p), Ghost(fields_at), Ghost(sites), Ghost(prepared))?;
    proof {
        ordinary_line_chain(trace, prepared, completed);
        assert(ready.heap@ == old(h).heap@ && ready.empty_added(h));
        if !returned {
            let b = completed.0.last();
            assert(b.slots.take(4) == prepared.0.last().vm.stack);
            assert(b.slots.take(4)[2] == b.slots[2]);
            assert(prepared.0.last().vm.stack[2] == stop);
            assert(b.slots[2] == stop);
        }
        assert(h.view_cells(source)[start.value as int] == input[start.value as int]);
    }
    Ok((table, byte, returned, stop, Ghost((completed, scan))))
}

// Continue the first non-comment byte through the actual whitespace call.
#[verifier::spinoff_prover]
fn ordinary_line_noncomment_space_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, source: u64, start: ReplayWord,
    compiler: &[u8], Ghost(input): Ghost<Seq<u8>>,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(fields_at): Ghost<render::Positions>, Ghost(space_at): Ghost<render::Positions>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(u64, u64, ReplayWord, ReplayWord, Ghost<(OrdinaryLineTrace, crate::front_guard::LineScan)>),
    crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.parse, files) && p.at[19].live
            && q.located(fs, compiler@, sites.line, files) && fields_at.located(fs, compiler@, sites.fields, files)
            && space_at.located(fs, compiler@, crate::front_guard::ordinary_field_space_id(fs, sites.fields), files),
        ordinary_line_fields_input(old(h), old(segment), fs, compiler@, sites.parse, trace, source, start, input),
        trace.0.last().heap.balanced() && trace.0.last().heap.size() <= crate::buffer_rules::HANDLE_LIMIT,
        start.value < input.len() && input[start.value as int] != 10 && input[start.value as int] != 35,
        old(h).fuel >= ordinary_line_fields_cost(input, start) + 72,
    ensures final(segment).shaped() && old(h).env(final(h)),
        out.is_ok() ==> ({
            let (table, byte, stop, word, observation) = out.unwrap();
            let a = trace.0.last();
            let ((turns, answers, path), scan) = observation@;
            let end = crate::front_guard::line_limit(input, start.value as int);
            let b = turns.last();
            &&& ordinary_line_extends(trace, (turns, answers, path))
            &&& turns.len() == answers.len()+1 && path.v.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, path)
            &&& stop == scan.end.slots[1] && stop.value == end && scan.passes.len() == end-start.value+1
            &&& table == old(h).heap@.len() && old(h).empty_added(final(h))
            &&& b.id == sites.fields && b.vm.frame == (crate::control::ReplayFrame { pc: 23, base: 0, depth: 4 })
            &&& byte == input[start.value as int] as u64 && b.slots.len() == 7
            &&& b.slots.take(4) == seq![a.slots[0], start, stop, expansion::lit(1)]
            &&& b.slots[2] == stop && b.slots[4] == expansion::lit(table) && b.slots[5] == expansion::lit(byte)
            &&& b.vm.stack == seq![word] && final(h).stack@ == seq![word.value]
            &&& word.value == ((byte == 32 || byte == 9 || byte == 10 || byte == 13) as u64)
            &&& expansion::sourced(final(segment), start) && expansion::sourced(final(segment), stop)
            &&& expansion::sourced(final(segment), word) && b.segment == *final(segment)
            &&& b.heap.words() == final(h).heap@ && b.heap.free() == final(h).memory && b.heap.balanced()
            &&& b.vm.fuel == final(h).fuel && fields_at.at[23].live
            &&& final(h).fault == 0 && final(h).fuel + ordinary_line_fields_cost(input, start) + 72 == old(h).fuel
        }),
{
    let (table, byte, returned, stop, Ghost(observed)) = ordinary_line_nonempty_fields_model(
        h, segment, source, start, compiler, Ghost(input), Ghost(fs), Ghost(files), Ghost(p), Ghost(q),
        Ghost(sites), Ghost(fields_at), Ghost(trace))?;
    let ghost (ready, scan) = observed;
    let ghost after_read = *h;
    proof { assert(!returned); }
    let dispatch = ordinary_field_space_model(h, segment, crate::control::literal(byte), compiler,
        Ghost(fs), Ghost(files), Ghost(fields_at), Ghost(space_at), Ghost(sites), Ghost(ready));
    let (word, Ghost(finished)) = dispatch?;
    proof {
        ordinary_line_chain(trace, ready, finished);
        assert(after_read.heap@ == h.heap@);
        assert(old(h).empty_added(h));
    }
    Ok((table, byte, stop, word, Ghost((finished, scan))))
}

// Project the f4 visit and mask from the same three consecutive prefixes.
#[verifier::spinoff_prover]
proof fn ordinary_field_outer_space_join(
    fs: Seq<procedure::Function>, bytes: Seq<u8>, sites: OrdinaryParseSites,
    start: OrdinaryLineTrace, spaced: OrdinaryLineTrace, next: OrdinaryLineTrace,
)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@), ordinary_line_extends(start, spaced),
        ordinary_line_extends(spaced, next),
        crate::front_guard::mode_zero_parse_prefix(fs, bytes, next.0, next.2),
        next.0.len() == next.2.v.len(),
        ({
            let j = start.0.len()-1;
            let k = spaced.0.len()-1;
            let a = start.0.last();
            &&& 120 <= j && a.id == sites.fields && a.vm.frame.pc == 21
            &&& k == j+18 && next.0.len() == k+6
            &&& spaced.0[j+1].id == a.id && spaced.0[j+1].slots == a.slots
            &&& spaced.0[j+1].vm.frame.pc == 22
            &&& spaced.0.last().id == a.id && spaced.0.last().slots == a.slots
            &&& forall |i: int| j+2 <= i <= j+17 ==> ({
                let point = #[trigger] spaced.0[i];
                &&& point.id == crate::front_guard::ordinary_field_space_id(fs, sites.fields)
                &&& point.vm.frame.pc == i-j-2 && point.slots == spaced.0[j+2].slots
            })
            &&& forall |i: int| 0 <= i < 5 ==> ({
                let point = #[trigger] next.0[k+i];
                &&& point.id == a.id && point.slots == a.slots && point.vm.frame.pc == 23+i
            })
        }),
    ensures crate::front_guard::ordinary_field_space_witness_sites(
        fs, next.2.v, sites.fields, crate::front_guard::ordinary_field_space_id(fs, sites.fields), start.0.len()-1, 21),
{
    ordinary_line_chain(start, spaced, next);
    let j = start.0.len()-1;
    let k = spaced.0.len()-1;
    let turns = next.0;
    assert forall |i: int| j+2 <= i <= j+17 implies ({
        let point = #[trigger] turns[i];
        &&& point.id == crate::front_guard::ordinary_field_space_id(fs, sites.fields)
        &&& point.vm.frame.pc == i-j-2 && point.slots == turns[j+2].slots
    }) by {
        assert(turns[i] == spaced.0[i] && turns[j+2] == spaced.0[j+2]);
    }
    assert forall |i: int| (j <= i <= j+1 || j+18 <= i <= j+22) implies ({
        let point = #[trigger] turns[i];
        &&& point.id == sites.fields && point.vm.frame.pc == 21+(if i < j+2 {i-j} else {i-j-16})
        &&& point.slots == turns[j].slots
    }) by {
        if i <= j+1 {
            assert(turns[i] == spaced.0[i] && turns[j] == start.0.last());
        } else {
            assert(turns[k+(i-k)] == turns[i]);
        }
    }
    crate::front_guard::ordinary_outer_field_decision_sites(
        fs, bytes, turns, next.2, sites.parse, sites.line, sites.fields, sites.row, j);
}

// Complete the mask only when the comment test reaches the original f4 call.
#[verifier::spinoff_prover]
fn ordinary_field_outer_space_decision_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, byte: ReplayWord, compiler: &[u8],
    Ghost(site): Ghost<(Seq<procedure::Function>, render::Output, render::Positions)>,
    Ghost(q): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(bool, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires ({
        let (fs, files, p) = site;
        let (w, o, path) = trace;
        let a = w.last();
        &&& crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row)
        &&& procedure::valid_program(fs, procedure::PRIMITIVES@)
        &&& p.located(fs, compiler@, sites.fields, files) && p.at[21].live
        &&& q.located(fs, compiler@, crate::front_guard::ordinary_field_space_id(fs, sites.fields), files)
        &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
        &&& a.id == sites.fields && a.vm.frame == (crate::control::ReplayFrame { pc: 21, base: 0, depth: 4 })
        &&& a.vm.stack.len() == 0 && a.slots.len() == 7 && a.slots[5] == byte
        &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
        &&& a.segment == *old(segment) && expansion::sourced(old(segment), byte)
        &&& old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).stack@.len() == 0
        &&& old(h).fuel >= 49
    }),
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (blank, evidence) = out.unwrap();
            let (turns, answers, path) = evidence@;
            let a = trace.0.last();
            let b = turns.last();
            let j = trace.0.len()-1;
            &&& blank == ordinary_field_inner_stops(byte.value, 0)
            &&& ordinary_line_extends(trace, evidence@)
            &&& turns.len() == trace.0.len()+23 && answers.len() == trace.1.len()+23
            &&& path.v.len() == turns.len() && path.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(site.0, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(site.0, compiler@, turns, path)
            &&& b == (ModeMachine { vm: b.vm, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: if blank { 28 } else { 33 }, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel && path.seg.last() == *final(segment)
            &&& final(h).stack@.len() == 0 && final(h).fuel + 49 == old(h).fuel
            &&& path.v.last().heaps == trace.2.v.last().heaps
            &&& site.2.at[if blank { 28int } else { 33 }].live
            &&& crate::front_guard::ordinary_field_space_witness_sites(
                site.0, path.v, sites.fields, crate::front_guard::ordinary_field_space_id(site.0, sites.fields), j, 21)
            &&& crate::front_guard::ordinary_field_blank_edges(site.0, sites.fields, path.v, j+18)
        }),
{
    let ghost (fs, files, p) = site;
    let (word, Ghost(spaced)) = ordinary_field_space_model(h, segment, byte, compiler, Ghost(fs), Ghost(files),
        Ghost(p), Ghost(q), Ghost(sites), Ghost(trace))?;
    let ghost middle = *segment;
    let result = ordinary_field_blank_model(h, segment, byte, word, compiler, Ghost(fs), Ghost(files),
        Ghost(p), Ghost(sites), Ghost(spaced));
    proof { ordinary_field_space_source_chain(*old(segment), middle, *segment); }
    let (blank, Ghost(next)) = result?;
    proof {
        ordinary_line_chain(trace, spaced, next);
        ordinary_field_outer_space_join(fs, compiler@, sites, trace, spaced, next);
        assert((byte.value == 35) as u64 & 0 == 0) by (bit_vector);
    }
    Ok((blank, Ghost(next)))
}

// Classify the actual byte at PC9 and keep the receipt for this outer visit.
#[verifier::spinoff_prover]
fn ordinary_field_outer_decision_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, source: u64, cursor: ReplayWord,
    comments: ReplayWord, compiler: &[u8],
    Ghost(site): Ghost<(Seq<procedure::Function>, render::Output, render::Positions)>,
    Ghost(q): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(Option<bool>, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires ({
        let (fs, files, p) = site;
        let (w, o, path) = trace;
        let a = w.last();
        let byte = old(h).view_cells(source)[cursor.value as int];
        &&& crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row)
        &&& procedure::valid_program(fs, procedure::PRIMITIVES@)
        &&& p.located(fs, compiler@, sites.fields, files) && p.at[9].live
        &&& q.located(fs, compiler@, crate::front_guard::ordinary_field_space_id(fs, sites.fields), files)
        &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
        &&& crate::front_guard::ordinary_field_read_start(a, sites.fields) && a.vm.frame.depth == 4
        &&& ordinary_field_read_receiver(old(h), old(segment), a, source, cursor, comments)
        &&& old(h).fuel >= if byte == 35 && comments.value == 1 { 19int } else { 68 }
    }),
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (decision, evidence) = out.unwrap();
            let (turns, answers, path) = evidence@;
            let a = trace.0.last();
            let b = turns.last();
            let byte = old(h).view_cells(source)[cursor.value as int];
            let j = trace.0.len()-1;
            let n = if decision is None { 11int } else { 33int };
            let pc = match decision { None => 83usize, Some(true) => 28usize, Some(false) => 33usize };
            &&& (decision.is_none() == (byte == 35 && comments.value == 1))
            &&& (decision.is_some() ==> decision.unwrap() == ordinary_field_inner_stops(byte, 0))
            &&& ordinary_line_extends(trace, evidence@)
            &&& turns.len() == trace.0.len()+n && answers.len() == trace.1.len()+n
            &&& path.v.len() == turns.len() && path.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(site.0, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(site.0, compiler@, turns, path)
            &&& path.seg.last() == *final(segment)
            &&& path.v.last().heaps == trace.2.v.last().heaps.push(trace.2.v.last().heaps.last())
            &&& b == (ModeMachine { vm: b.vm, slots: a.slots.update(5, expansion::lit(byte)),
                segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel
            &&& final(h).stack@.len() == 0 && final(h).fault == 0
            &&& final(h).fuel + (if decision is None {19int} else {68}) == old(h).fuel
            &&& site.2.at[pc as int].live
            &&& decision is Some ==> {
                let child = crate::front_guard::ordinary_field_space_id(site.0, sites.fields);
                &&& crate::front_guard::ordinary_field_space_witness_sites(site.0, path.v, sites.fields, child, j+10, 21)
                &&& crate::front_guard::ordinary_field_blank_edges(site.0, sites.fields, path.v, j+28)
            }
        }),
{
    let ghost (fs, files, p) = site;
    let ghost (w, o, path) = trace;
    let (byte, commented, _, Ghost(read)) = ordinary_field_read_visit_model(
        h, segment, source, cursor, comments, compiler, Ghost(fs), Ghost(files), Ghost(p),
        Ghost(sites), Ghost(w), Ghost(o), Ghost(path))?;
    if commented {
        proof { assert(ordinary_line_extends(trace, read)); }
        return Ok((None, Ghost(read)));
    }
    let ghost middle = *segment;
    let result = ordinary_field_outer_space_decision_model(
        h, segment, crate::control::literal(byte), compiler, Ghost(site), Ghost(q), Ghost(sites), Ghost(read));
    proof { ordinary_field_space_source_chain(*old(segment), middle, *segment); }
    let (blank, Ghost(next)) = result?;
    proof {
        ordinary_line_chain(trace, read, next);
        assert(read.0.len() == trace.0.len()+10);
        assert((byte == 35) as u64 & 0 == 0) by (bit_vector);
    }
    Ok((Some(blank), Ghost(next)))
}

// Record the increment and guard that ran on the same fields receiver.
#[verifier::spinoff_prover]
fn ordinary_field_blank_advance_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    cursor: &mut ReplayWord, stop: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(bool, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.fields, files) && p.at[28].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& crate::front_guard::ordinary_field_blank_advance_start(a, sites.fields)
            &&& a.slots[1] == *old(cursor) && a.slots[2] == stop
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory && a.vm.fuel == old(h).fuel
            &&& a.segment == *old(segment)
        }),
        old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel >= 15,
    ensures final(h).fault == 0 && final(h).stack@.len() == 0 && final(h).fuel + 15 == old(h).fuel,
        old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (done, view) = out.unwrap();
            let (turns, answers, extended) = view@;
            let a = trace.0.last();
            let b = turns.last();
            &&& done == (final(cursor).value == stop.value)
            &&& final(cursor).value as int == old(cursor).value as int + 1
            &&& expansion::sourced(final(segment), *final(cursor))
            &&& turns.len() == trace.0.len() + (if done { 12nat } else { 11nat })
            &&& ordinary_line_extends(trace, (turns, answers, extended))
            &&& answers.len()+1 == turns.len() && extended.v.len() == turns.len() && extended.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& forall |i: int| trace.0.len()-1 <= i < turns.len() ==> (#[trigger] turns[i]).callers == a.callers
            &&& b == (ModeMachine { vm: b.vm, segment: *final(segment),
                slots: a.slots.update(1, *final(cursor)), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: if done { 83 } else { 9 }, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel && extended.seg.last() == *final(segment)
            &&& p.at[if done { 83int } else { 9int }].live
            &&& !done ==> crate::front_guard::ordinary_field_read_start(b, sites.fields)
        }),
{
    let ghost (w, o, path) = trace;
    proof { crate::front_guard::ordinary_field_blank_advance_code(fs, sites.parse, sites.line, sites.fields, sites.row); }
    let mut actual = cursor.value;
    let (done, Ghost(states)) = binary::ordinary_field_blank_advance_read(h, &mut actual, stop.value,
        Ghost((fs, compiler@, files, sites.fields, p)));
    let add = segment.expand(expansion::Expansion::Numeric(0, *cursor, crate::control::literal(1)));
    let ghost added = *segment;
    let (seal, written) = add?;
    let written = written.unwrap();
    proof {
        assert(written.0.value == actual);
        assert(expansion::sourced(&added, written.0));
    }
    let (Ghost(compared), equal, condition) = ordinary_record_line_compare(segment, written.0, stop);
    proof {
        assert forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            implies expansion::sourced(segment, word) by {
            assert(expansion::sourced(&added, word));
        }
    }
    let (eq_seal, eq_word) = equal?;
    let (branch_seal, branch_word) = condition.unwrap()?;
    let ghost add_receipt = (seal, written, added);
    let ghost eq_receipt = (eq_seal, eq_word.unwrap(), compared);
    let ghost branch_receipt = (branch_seal, branch_word.unwrap(), *segment);
    let ghost measured = Seq::new(states.len(), |i: int| (states[i].stack@, states[i].fuel));
    proof {
        assert(crate::front_guard::ordinary_field_blank_advance_record(w.last(), add_receipt, eq_receipt, branch_receipt));
        assert(measured[2].0 == seq![written.0.value]);
        assert(measured[7].0 == seq![eq_word.unwrap().0.value]);
    }
    let ghost result = crate::front_guard::ordinary_field_blank_advance_path(
        fs, compiler@, sites.parse, sites.line, sites.fields, sites.row, w, o, path,
        measured, add_receipt, eq_receipt, branch_receipt);
    proof {
        let (turns, answers, extended) = result;
        let a = w.last();
        let b = turns.last();
        let word = written.0;
        assert(expansion::sourced(segment, word));
        assert(done == (word.value == stop.value));
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        assert(path.seg.len() == path.v.len());
        assert(ordinary_line_extends(trace, result));
        assert(b == (ModeMachine { vm: b.vm, segment: *segment, slots: a.slots.update(1, word), ..a }));
        assert(b.vm.fuel == h.fuel);
        assert(extended.seg.last() == *segment);
    }
    *cursor = written.0;
    Ok((done, Ghost(result)))
}

spec fn ordinary_outer_after_guard(
    h: &H, segment: &crate::scalar_closure::ReplaySegment, fs: Seq<procedure::Function>,
    bytes: Seq<u8>, fields: usize, source: ReplayWord, cursor: ReplayWord, stop: ReplayWord,
    comments: ReplayWord, input: Seq<u8>, trace: OrdinaryLineTrace, i: int, head: RowPoint,
) -> bool {
    let (w, o, path) = trace;
    let a = w.last();
    let equal = cursor.value == stop.value;
    &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len() && path.seg.len() == w.len()
    &&& crate::front_guard::ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int)
    &&& crate::front_guard::mode_zero_parse_prefix(fs, bytes, w, path)
    &&& 120 <= i && i+(if equal { 5int } else { 4 }) == w.len()-1
    &&& head == (RowPoint { heaps: head.heaps, ..path.v[i] })
    &&& path.v[i].heaps.len() > 0 && head.heaps.len() > 0 && head.heaps.last() == path.v[i].heaps.last()
    &&& crate::front_guard::FieldLead::ready_mode(head, fields, input, cursor.value as int, stop.value as int)
    &&& head.active.vm.frame.pc == 3 && head.active.slots == a.slots
    &&& a.id == fields && a.vm.frame == (crate::control::ReplayFrame { pc: if equal { 83 } else { 9 }, base: 0, depth: 4 })
    &&& a.vm.stack.len() == 0 && a.slots.len() == 7
    &&& a.slots[0] == source && a.slots[1] == cursor && a.slots[2] == stop && a.slots[3] == comments
    &&& a.vm.fuel == h.fuel && h.fuel+7 == head.active.vm.fuel
    &&& a.heap.words() == h.heap@ && a.heap.free() == h.memory && a.segment == *segment
    &&& path.v.last().heaps == path.v[i].heaps
    &&& !equal ==> crate::front_guard::ordinary_field_read_start(a, fields)
}

spec fn ordinary_outer_tail_cost(input: Seq<u8>, bound: int, stop: ReplayWord, comments: ReplayWord) -> int {
    if bound == stop.value { 0 } else if input[bound] == 35 && comments.value == 1 { 19 } else { 68 }
}

// Initialise the formal scan at the actual field call, after its first guard.
#[verifier::spinoff_prover]
fn ordinary_nonempty_field_scan_start(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, source: ReplayWord,
    cursor: ReplayWord, stop: ReplayWord, compiler: &[u8],
    Ghost(input): Ghost<Seq<u8>>, Ghost(observed): Ghost<crate::front_guard::LineScan>,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(u64, Ghost<(OrdinaryLineTrace, RowPoint, crate::front_guard::FieldTrace,
    crate::front_guard::FieldScan)>), crate::scalar_closure::SealFault>)
    requires ({
        let (w, o, path) = trace;
        let a = w.last();
        let i = path.v.len()-1;
        let before = &path.v.last().heaps.last();
        &&& crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row)
        &&& procedure::valid_program(fs, procedure::PRIMITIVES@)
        &&& fs[sites.parse as int].code@.len() <= usize::MAX
        &&& p.located(fs, compiler@, sites.parse, files) && p.at[25].live
        &&& q.located(fs, compiler@, sites.fields, files)
        &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
        &&& crate::front_guard::ordinary_nonempty_fields_machine(a, sites.parse)
        &&& a.slots[0] == source && a.slots[3] == cursor
        &&& a.vm.stack == seq![source, cursor, stop, expansion::lit(1)]
        &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
        &&& a.heap.balanced() && a.segment == *old(segment)
        &&& old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).fuel >= 15
        &&& old(h).stack@ == seq![source.value, cursor.value, stop.value, 1u64]
        &&& expansion::sourced(old(segment), cursor) && expansion::sourced(old(segment), stop)
        &&& crate::front_guard::token_bytes(before, source.value, input)
        &&& observed.end == path.v[i-7].active && observed.end.slots.len() == 2 && observed.end.slots[1] == stop
        &&& stop.value == crate::front_guard::line_limit(input, cursor.value as int)
        &&& observed.steps(fs, sites.line, before, source.value, cursor.value as int,
            observed.passes.len(), stop.value)
    }),
    ensures old(h).env(final(h)) && old(h).empty_added(final(h)) && final(segment).shaped(),
        final(h).stack@.len() == 0 && final(h).fault == 0 && final(h).fuel+15 == old(h).fuel,
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (table, evidence) = out.unwrap();
            let (next, head, run, scan) = evidence@;
            let i = trace.2.v.len()-1;
            let a = trace.0.last();
            let b = next.0.last();
            &&& ordinary_line_extends(trace, next)
            &&& b.heap.balanced() && b.heap.size() == a.heap.size()+1 && b.heap.active() == a.heap.active()
            &&& next.2.v.last().heaps.last().used() == trace.2.v.last().heaps.last().used()
            &&& b.callers == a.callers.push(crate::front_guard::Waiting { id: a.id, vm: a.vm, slots: a.slots })
            &&& table == old(h).heap@.len() && head.active.slots[4] == expansion::lit(table)
            &&& head.heaps == seq![run.heap[0]]
            &&& ordinary_outer_after_guard(final(h), final(segment), fs, compiler@, sites.fields,
                source, cursor, stop, expansion::lit(1), input, next, i+4, head)
            &&& q.at[9].live && p.at[26].live
            &&& scan.ordinary_prefix(fs, sites.fields, head, head, run, input, cursor.value as int, source.value, table)
            &&& scan.words.len() == 0 && run.log.len() == 0 && run.heap == head.heaps
            &&& run.line == observed && run.stop == stop.value
            &&& run.line.steps(fs, sites.line, &trace.2.v.last().heaps.last(), source.value, cursor.value as int,
                run.line_visits, run.stop)
            &&& run.entry.steps(fs, sites.fields, &trace.2.v.last().heaps.last(), &head.heaps[0], table)
        }),
{
    let ghost (w, o, path) = trace;
    let ghost i = path.v.len()-1;
    let (table, _, _, Ghost(next)) = ordinary_nonempty_fields_model(
        h, segment, source.value, cursor, stop, compiler, Ghost(fs), Ghost(files), Ghost(p), Ghost(q),
        Ghost(sites), Ghost(w), Ghost(o), Ghost(path))?;
    proof {
        assert(ordinary_line_extends(trace, next));
        crate::front_guard::ordinary_parse_row_frame(fs, compiler@, w, path, i);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        assert(next.2.v[i] == path.v[i] && next.2.v[i-7] == path.v[i-7]);
        assert(w[i] == w.last() && path.v[i] == path.v.last());
        assert(7 <= i && i+4 < next.2.v.len());
        let caller = next.2.v[i].active;
        assert(caller.id == sites.parse && caller.vm.frame.pc == 25 && caller.vm.frame.base == 0);
        assert(caller.slots.len() == 8 && caller.vm.stack.len() == caller.vm.frame.base+4);
        assert(caller.vm.stack.skip(caller.vm.frame.base as int) =~= caller.vm.stack);
        assert(caller.vm.stack == seq![caller.slots[0], caller.slots[3], observed.end.slots[1], expansion::lit(1)]);
        assert(crate::front_guard::FieldEntry::ordinary_call_site(next.2.v, i, sites.parse, observed));
    }
    let ghost (entry, before, head) = crate::front_guard::ordinary_field_entry_at(
        fs, compiler@, next.0, next.2, sites.parse, sites.line, sites.fields, sites.row, i, observed);
    let ghost (run, scan) = crate::front_guard::FieldScan::ordinary_begin(
        fs, sites.parse, sites.line, sites.fields, sites.row, head, observed, entry,
        &before, input, cursor.value as int, source.value, table);
    proof {
        let _ = scan.ordinary_next_range(fs, sites.parse, sites.line, sites.fields, sites.row, head, head,
            run, input, cursor.value as int, source.value, table);
        crate::front_guard::ordinary_outer_field_guard_history(fs, compiler@, next.0, next.2,
            sites.parse, sites.line, sites.fields, sites.row, i+4, head);
        crate::front_guard::ordinary_parse_row_frame(fs, compiler@, next.0, next.2, next.0.len()-1);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, next.0, next.2);
        let a = w.last();
        let b = next.0.last();
        assert(a.heap.opened(&b.heap, Seq::empty()) && a.heap.paid(&b.heap, table as int, 0));
        assert(before.added(&next.2.v[i+2].heaps.last(), Seq::empty()));
        assert(next.2.v.last().heaps.last().used() == before.used());
        assert(head.active.slots == next.0.last().slots);
        assert(next.2.v.last().heaps == next.2.v[i+4].heaps);
        assert(ordinary_outer_after_guard(h, segment, fs, compiler@, sites.fields, source, cursor,
            stop, expansion::lit(1), input, next, i+4, head));
    }
    Ok((table, Ghost((next, head, run, scan))))
}

// Consume the already executed guard on entry. A blank step executes and
// records the next guard, exactly where the original loop does.
#[verifier::spinoff_prover]
fn ordinary_field_outer_lead_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, source: ReplayWord,
    start: ReplayWord, stop: ReplayWord, comments: ReplayWord, compiler: &[u8],
    Ghost(input): Ghost<Seq<u8>>, Ghost(bound): Ghost<int>,
    Ghost(site): Ghost<(Seq<procedure::Function>, render::Output, render::Positions)>, Ghost(q): Ghost<render::Positions>,
    Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(trace): Ghost<OrdinaryLineTrace>,
    Ghost(index): Ghost<int>, Ghost(initial): Ghost<RowPoint>,
) -> (out: Result<(bool, ReplayWord, Ghost<(OrdinaryLineTrace, crate::front_guard::FieldLead)>),
    crate::scalar_closure::SealFault>)
    requires ({
        let (fs, files, p) = site;
        &&& crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row)
        &&& procedure::valid_program(fs, procedure::PRIMITIVES@)
        &&& fs[sites.parse as int].code@.len() <= usize::MAX
        &&& p.located(fs, compiler@, sites.fields, files) && p.at[trace.0.last().vm.frame.pc as int].live
        &&& q.located(fs, compiler@, crate::front_guard::ordinary_field_space_id(fs, sites.fields), files)
        &&& ordinary_outer_after_guard(old(h), old(segment), fs, compiler@, sites.fields, source,
            start, stop, comments, input, trace, index, initial)
        &&& stop.value == crate::front_guard::line_limit(input, start.value as int)
        &&& !crate::buffer_rules::is_stream_spec(0, source.value)
        &&& start.value <= bound <= stop.value <= input.len() <= 524288
        &&& forall |i: int| start.value <= i < bound ==>
            ordinary_field_inner_stops((#[trigger] input[i]) as u64, 0)
        &&& bound < stop.value ==> !ordinary_field_inner_stops(input[bound] as u64, 0)
        &&& old(h).fuel >= 83*(bound-start.value) + ordinary_outer_tail_cost(input, bound, stop, comments)
        &&& old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).stack@.len() == 0
        &&& old(segment).shaped() && expansion::sourced(old(segment), start)
        &&& expansion::sourced(old(segment), stop) && expansion::sourced(old(segment), comments)
    }),
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (word, position, proof) = out.unwrap();
            let (next, lead) = proof@;
            let a = trace.0.last();
            let b = next.0.last();
            let pc = if word { 33usize } else { 83 };
            &&& position.value == bound && expansion::sourced(final(segment), position)
            &&& word == (bound < stop.value && !(comments.value == 1 && input[bound] == 35))
            &&& ordinary_line_extends(trace, next)
            &&& next.0.len() == next.1.len()+1 && next.2.v.len() == next.0.len() && next.2.seg.len() == next.0.len()
            &&& crate::front_guard::ordinary_after_second_mode(site.0, compiler@, next.0, next.1, 5, next.1.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(site.0, compiler@, next.0, next.2)
            &&& next.2.seg.last() == *final(segment)
            &&& lead.steps(site.0, sites.fields, initial) && lead.visits.len() == bound-start.value+1
            &&& lead.heads.last() == (RowPoint { heaps: initial.heaps, ..next.2.v.last() })
            &&& lead.heads.last().heaps.last() == next.2.v.last().heaps.last()
            &&& b.id == a.id && b.callers == a.callers && b.vm.frame == (crate::control::ReplayFrame { pc, ..a.vm.frame })
            &&& b.slots.len() == 7 && b.slots.take(4) == seq![source, position, stop, comments] && b.slots[4] == a.slots[4]
            &&& b.heap == a.heap && b.segment == *final(segment) && b.vm.stack.len() == 0
            &&& b.vm.fuel == final(h).fuel && site.2.at[pc as int].live
            &&& final(h).stack@.len() == 0 && final(h).fault == 0
            &&& final(h).fuel + 83*(bound-start.value) + ordinary_outer_tail_cost(input, bound, stop, comments)
                == old(h).fuel
        }),
{
    let ghost (fs, files, p) = site;
    let mut cursor = start;
    let ghost first = start;
    let ghost beginning = *segment;
    let ghost mut current = trace;
    let ghost mut head_index = index;
    let ghost mut heads = seq![initial];
    let ghost mut visits = Seq::<crate::front_guard::FieldVisit>::empty();
    proof {
        assert(trace.0.last().id == sites.fields && trace.0.last().vm.frame.base == 0
            && trace.0.last().vm.frame.depth == 4);
        assert(trace.0.take(trace.0.len() as int) =~= trace.0);
        assert(trace.1.take(trace.1.len() as int) =~= trace.1);
        assert(trace.2.v.take(trace.2.v.len() as int) =~= trace.2.v);
        assert(trace.2.seg.take(trace.2.seg.len() as int) =~= trace.2.seg);
        assert(ordinary_line_extends(trace, trace));
    }
    loop
        invariant
            crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
            procedure::valid_program(fs, procedure::PRIMITIVES@), fs[sites.parse as int].code@.len() <= usize::MAX,
            site == (fs, files, p),
            p.located(fs, compiler@, sites.fields, files) && p.at[current.0.last().vm.frame.pc as int].live,
            q.located(fs, compiler@, crate::front_guard::ordinary_field_space_id(fs, sites.fields), files),
            beginning == *old(segment) && first == start,
            old(h).env(h) && h.heap@ == old(h).heap@ && h.fault == 0 && h.stack@.len() == 0,
            h.mode == 0 && h.table == 0,
            segment.shaped() && expansion::sourced(segment, cursor)
                && expansion::sourced(segment, stop) && expansion::sourced(segment, comments),
            forall |word: ReplayWord| #[trigger] expansion::sourced(&beginning, word) ==> expansion::sourced(segment, word),
            !crate::buffer_rules::is_stream_spec(0, source.value),
            first.value <= cursor.value <= bound <= stop.value <= input.len() <= 524288,
            stop.value == crate::front_guard::line_limit(input, cursor.value as int),
            forall |i: int| first.value <= i < bound ==> ordinary_field_inner_stops((#[trigger] input[i]) as u64, 0),
            bound < stop.value ==> !ordinary_field_inner_stops(input[bound] as u64, 0),
            h.fuel + 83*(cursor.value-first.value) == old(h).fuel,
            old(h).fuel >= 83*(bound-first.value) + ordinary_outer_tail_cost(input, bound, stop, comments),
            ordinary_line_extends(trace, current), current.0.last().heap == trace.0.last().heap,
            trace.0.last().id == sites.fields && trace.0.last().vm.frame.base == 0
                && trace.0.last().vm.frame.depth == 4,
            current.0.last().slots[4] == trace.0.last().slots[4],
            current.0.last().callers == trace.0.last().callers,
            ordinary_outer_after_guard(h, segment, fs, compiler@, sites.fields, source,
                cursor, stop, comments, input, current, head_index, heads.last()),
            heads.len() == visits.len()+1 && heads[0] == initial && heads.last().heaps == initial.heaps,
            visits.len() == cursor.value-first.value,
            forall |i: int| 0 <= i < visits.len() ==> ({
                let visit = #[trigger] visits[i];
                &&& heads[i].active.vm.frame.pc == 3 && heads[i+1].active.vm.frame.pc == 3
                &&& visit.steps(fs, sites.fields, heads[i], heads[i+1])
            }),
        decreases bound-cursor.value,
    {
        let ghost head = heads.last();
        let ghost before = *segment;
        let ghost byte = h.view_cells(source.value)[cursor.value as int];
        let at_limit = cursor.value == stop.value;
        let (decision, Ghost(decided)): (Option<bool>, Ghost<OrdinaryLineTrace>) = if at_limit {
            (None::<bool>, Ghost(current))
        } else {
            proof {
                crate::front_guard::ordinary_parse_path_heap(fs, compiler@, current.0, current.2);
                assert(crate::front_guard::token_bytes(&current.2.v.last().heaps.last(), source.value, input));
                assert(h.view_cells(source.value)[cursor.value as int] == input[cursor.value as int]);
                assert(current.0.last().slots[0] == source && current.0.last().slots[1] == cursor
                    && current.0.last().slots[3] == comments);
                assert(ordinary_field_read_receiver(h, segment, current.0.last(), source.value, cursor, comments));
                let byte = h.view_cells(source.value)[cursor.value as int];
                let cost = if byte == 35 && comments.value == 1 { 19int } else { 68 };
                assert(cursor.value < stop.value);
                let (w, o, path) = current;
                let a = w.last();
                assert(121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len());
                assert(crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int));
                assert(crate::front_guard::ordinary_field_read_start(a, sites.fields));
                assert(a.vm.frame.pc == 9 && a.vm.frame.depth == 4 && p.at[9].live);
                assert(crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path));
                if cursor.value < bound {
                    assert(83 <= h.fuel);
                } else {
                    assert(cursor.value == bound && bound < stop.value);
                    assert(ordinary_outer_tail_cost(input, bound, stop, comments) == cost);
                    assert(h.fuel >= ordinary_outer_tail_cost(input, bound, stop, comments));
                }
                assert(h.fuel >= cost);
            }
            let result = ordinary_field_outer_decision_model(h, segment, source.value, cursor, comments,
                compiler, Ghost(site), Ghost(q), Ghost(sites), Ghost(current));
            proof { ordinary_field_space_source_chain(beginning, before, *segment); }
            let (choice, Ghost(observed)) = result?;
            proof {
                assert(crate::front_guard::mode_zero_parse_prefix(fs, compiler@, observed.0, observed.2));
                assert(expansion::sourced(segment, cursor));
                assert(choice.is_none() == (byte == 35 && comments.value == 1));
                assert(choice.is_some() ==> choice.unwrap() == ordinary_field_inner_stops(byte, 0));
            }
            (choice, Ghost(observed))
        };
        let ghost point = decided.0.last();
        let ghost child = crate::front_guard::ordinary_field_space_id(fs, sites.fields);
        proof {
            if at_limit {
                assert(decision.is_none() && decided == current);
                assert(current.0.take(current.0.len() as int) =~= current.0);
                assert(current.1.take(current.1.len() as int) =~= current.1);
                assert(current.2.v.take(current.2.v.len() as int) =~= current.2.v);
                assert(current.2.seg.take(current.2.seg.len() as int) =~= current.2.seg);
            } else {
                assert(byte == input[cursor.value as int]);
                assert(decision.is_none() == (byte == 35 && comments.value == 1));
                assert(decision.is_some() ==> decision.unwrap() == ordinary_field_inner_stops(byte, 0));
            }
            assert(ordinary_line_extends(current, decided));
            assert(crate::front_guard::mode_zero_parse_prefix(fs, compiler@, decided.0, decided.2));
        }
        if decision == Some(true) {
            let ghost after_decision = *segment;
            proof {
                assert(cursor.value < bound);
                crate::front_guard::ordinary_line_limit_step(input, cursor.value as int);
                crate::front_guard::ordinary_parse_path_heap(fs, compiler@, decided.0, decided.2);
                assert(crate::front_guard::ordinary_field_blank_advance_start(point, sites.fields));
            }
            let next = ordinary_field_blank_advance_model(h, segment, &mut cursor, stop, compiler,
                Ghost(fs), Ghost(files), Ghost(p), Ghost(sites), Ghost(decided));
            proof { ordinary_field_space_source_chain(beginning, after_decision, *segment); }
            let (done, Ghost(advanced)) = next?;
            let ghost i = head_index;
            proof {
                ordinary_line_chain(current, decided, advanced);
                crate::front_guard::ordinary_outer_field_decision_prefix(
                    fs, decided.2.v, advanced.2.v, sites.fields, child, i+14);
                assert(advanced.2.v[i] == current.2.v[i]);
                assert(advanced.2.v.len() >= i+45 && decided.2.v.len() == i+38);
                crate::front_guard::ordinary_parse_row_frame(fs, compiler@, decided.0, decided.2, i+37);
                assert(advanced.2.v[i+37] == decided.2.v[i+37] && advanced.2.v[i+37].active.vm.frame.pc == 28);
            }
            let ghost (visit, following) = crate::front_guard::ordinary_outer_field_blank_visit(
                fs, compiler@, advanced.0, advanced.2, sites.parse, sites.line, sites.fields, sites.row,
                child, i, head, input);
            proof {
                ordinary_line_chain(current, decided, advanced);
                ordinary_line_chain(trace, current, advanced);
                assert(following.active.slots[1] == advanced.2.v[i+40].active.vm.stack.last());
                crate::front_guard::ordinary_outer_field_guard_history(fs, compiler@, advanced.0, advanced.2,
                    sites.parse, sites.line, sites.fields, sites.row, i+44, following);
                crate::front_guard::ordinary_parse_row_frame(fs, compiler@, advanced.0, advanced.2,
                    advanced.2.v.len()-1);
                assert(following.active.slots[1] == cursor);
                assert(done == (cursor.value == stop.value));
                let k = visits.len() as int;
                let next_visits = visits.push(visit);
                let next_heads = heads.push(following);
                assert forall |j: int| 0 <= j < k+1 implies ({
                    let step = #[trigger] next_visits[j];
                    &&& next_heads[j].active.vm.frame.pc == 3
                    &&& next_heads[j+1].active.vm.frame.pc == 3
                    &&& step.steps(fs, sites.fields, next_heads[j], next_heads[j+1])
                }) by {
                    if j < k { assert(next_visits[j] == visits[j]); }
                }
                current = advanced;
                head_index = i+44;
                heads = next_heads;
                visits = next_visits;
            }
        } else {
            let ghost i = head_index;
            proof {
                assert(decided.2.v[i] == current.2.v[i]);
                if decision == Some(false) {
                    assert(!at_limit && current.0.len() == i+5);
                    assert(decided.2.v.len() == i+38);
                    crate::front_guard::ordinary_parse_row_frame(fs, compiler@, decided.0, decided.2, i+37);
                    assert(decided.2.v[i+37].active.vm.frame.pc == 33);
                    assert(crate::front_guard::ordinary_field_space_witness_sites(
                        fs, decided.2.v, sites.fields, child, i+14, 21));
                    assert(crate::front_guard::ordinary_field_blank_edges(fs, sites.fields, decided.2.v, i+32));
                }
            }
            let ghost terminal = if at_limit {
                crate::front_guard::ordinary_outer_field_limit_lead(fs, compiler@, decided.0, decided.2,
                    sites.parse, sites.line, sites.fields, sites.row, i, head)
            } else if decision.is_none() {
                crate::front_guard::ordinary_outer_field_comment_lead(fs, compiler@, decided.0, decided.2,
                    sites.parse, sites.line, sites.fields, sites.row, i, head, input)
            } else {
                crate::front_guard::ordinary_outer_field_lead(fs, compiler@, decided.0, decided.2,
                    sites.parse, sites.line, sites.fields, sites.row, child, i, head, input)
            };
            let ghost lead = crate::front_guard::FieldLead::prepend_blank_visits(fs, sites.fields, heads, visits, terminal);
            proof {
                ordinary_line_chain(trace, current, decided);
                if cursor.value < bound {
                    assert(!at_limit && ordinary_field_inner_stops(input[cursor.value as int] as u64, 0));
                    assert((byte == 35) as u64 & 0 == 0) by (bit_vector);
                    assert(byte != 35 && decision == Some(true));
                }
                assert(cursor.value == bound);
                crate::front_guard::ordinary_parse_path_heap(fs, compiler@, decided.0, decided.2);
                assert(lead.visits.len() == bound-first.value+1 && lead.steps(fs, sites.fields, initial));
                assert(lead.heads.last() == (RowPoint { heaps: initial.heaps, ..decided.2.v.last() }));
                assert(lead.heads.last().heaps.last() == decided.2.v.last().heaps.last());
                assert(decided.0.last().slots.take(4) =~= seq![source, cursor, stop, comments]);
                assert(decided.0.last().slots[4] == trace.0.last().slots[4]);
                assert(decided.0.last().heap == trace.0.last().heap);
                assert(decided.2.seg.last() == *segment);
                assert(expansion::sourced(segment, cursor));
                assert((decision == Some(false)) == (bound < stop.value && !(comments.value == 1 && input[bound] == 35)));
                let pc = if decision == Some(false) { 33usize } else { 83 };
                let b = decided.0.last();
                assert(b.id == sites.fields && b.vm.frame.base == 0 && b.vm.frame.depth == 4);
                if at_limit {
                    assert(decided == current && decision.is_none() && b.vm.frame.pc == 83);
                } else {
                    assert(b.vm.frame.pc == if decision.is_none() { 83usize } else { 33 });
                }
                assert(b.id == trace.0.last().id && b.vm.frame == (crate::control::ReplayFrame {
                    pc, ..trace.0.last().vm.frame
                }));
                assert(b.vm.stack.len() == 0 && b.vm.fuel == h.fuel && b.segment == *segment);
                assert(p.at[pc as int].live && h.stack@.len() == 0 && h.fault == 0);
                assert(decided.0.len() == decided.1.len()+1 && decided.2.v.len() == decided.0.len()
                    && decided.2.seg.len() == decided.0.len());
                assert(crate::front_guard::ordinary_after_second_mode(fs, compiler@,
                    decided.0, decided.1, 5, decided.1.len() as int));
                assert(h.fuel + 83*(bound-first.value) + ordinary_outer_tail_cost(input, bound, stop, comments)
                    == old(h).fuel);
            }
            return Ok((decision == Some(false), cursor, Ghost((decided, lead))));
        }
    }
}

type OrdinaryFieldProgress = (
    OrdinaryLineTrace, RowPoint, crate::front_guard::FieldTrace, crate::front_guard::FieldScan,
);

// The field table is already allocated. The remaining bill starts before
// the current guard and reserves one additional tick for the final Get.
spec fn ordinary_field_scan_funded(
    h: &H, trace: OrdinaryLineTrace, input: Seq<u8>, cursor: int, stop: int, n: nat, paid: int,
) -> bool {
    let (ticks, cells, handles) = crate::front_guard::FieldTrace::ordinary_remaining(input, cursor, stop, n);
    let heap = trace.0.last().heap;
    &&& h.fuel + paid >= ticks + 1
    &&& h.memory >= 8*cells
    &&& heap.active() + cells <= 32_000_000
    &&& heap.size() + handles <= crate::buffer_rules::HANDLE_LIMIT + 1
    &&& trace.2.v.last().heaps.last().used() + cells <= crate::mode_transfer::quota()
}

// One field round consumes the guard already executed by its caller.
// A successful round carries the actual cursor word into the next guard.
#[verifier::spinoff_prover]
fn ordinary_field_scan_step_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    source: ReplayWord, cursor: ReplayWord, stop: ReplayWord, table: ReplayWord, compiler: &[u8],
    Ghost(input): Ghost<Seq<u8>>, Ghost(first): Ghost<int>,
    Ghost(initial): Ghost<RowPoint>, Ghost(before): Ghost<crate::buffer_rules::ReplayHeap>,
    Ghost(site): Ghost<(Seq<procedure::Function>, render::Output, render::Positions)>,
    Ghost(space): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(index): Ghost<int>, Ghost(progress): Ghost<OrdinaryFieldProgress>,
) -> (out: Result<(Option<ReplayWord>, Ghost<OrdinaryFieldProgress>), crate::scalar_closure::SealFault>)
    requires ({
        let (fs, files, p) = site;
        let (trace, head, run, scan) = progress;
        let a = trace.0.last();
        &&& crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row)
        &&& procedure::valid_program(fs, procedure::PRIMITIVES@)
        &&& fs[sites.parse as int].code@.len() <= usize::MAX
        &&& p.located(fs, compiler@, sites.fields, files) && p.at[a.vm.frame.pc as int].live
        &&& space.located(fs, compiler@, crate::front_guard::ordinary_field_space_id(fs, sites.fields), files)
        &&& ordinary_outer_after_guard(old(h), old(segment), fs, compiler@, sites.fields,
            source, cursor, stop, expansion::lit(1), input, trace, index, head)
        &&& scan.ordinary_prefix(fs, sites.fields, initial, head, run, input, first, source.value, table.value)
        &&& run.heap.len() > 0 && run.stop == stop.value && head.active.slots[4] == table
        &&& run.line.steps(fs, sites.line, &before, source.value, first, run.line_visits, run.stop)
        &&& run.entry.steps(fs, sites.fields, &before, &run.heap[0], table.value)
        &&& crate::front_guard::token_bytes(&before, source.value, input)
        &&& input.len() <= 524288 && !crate::buffer_rules::is_stream_spec(0, source.value)
        &&& a.heap.balanced() && a.heap.handle(table.value as int) && table != source
        &&& a.heap.words()[table.value as int]@.len() == scan.words.len()
        &&& !crate::buffer_rules::is_stream_spec(0, table.value)
        &&& ordinary_field_scan_funded(old(h), trace, input, cursor.value as int, stop.value as int, scan.words.len(), 7)
        &&& old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).stack@.len() == 0
        &&& old(segment).shaped() && expansion::sourced(old(segment), cursor)
        &&& expansion::sourced(old(segment), stop)
    }),
    ensures final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (following, receipt) = out.unwrap();
            let (next, head, run, scan) = receipt@;
            let fs = site.0;
            let a = next.0.last();
            let charge = crate::front_guard::FieldTrace::ordinary_remaining(
                input, cursor.value as int, stop.value as int, progress.3.words.len());
            let remaining = if let Some(word) = following {
                crate::front_guard::FieldTrace::ordinary_remaining(
                    input, word.value as int, stop.value as int, scan.words.len())
            } else { (0int, 0int, 0int) };
            &&& final(h).fuel + charge.0 == old(h).fuel + 7 + remaining.0
            &&& run.log.len() + remaining.2 == progress.3.words.len() + charge.2
            &&& ordinary_line_extends(progress.0, next)
            &&& next.0.len() == next.1.len()+1 && next.2.v.len() == next.0.len() && next.2.seg.len() == next.0.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, next.0, next.1, 5, next.1.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, next.0, next.2)
            &&& a.id == sites.fields && a.vm.frame.base == 0 && a.vm.frame.depth == 4 && a.vm.stack.len() == 0
            &&& a.callers == progress.0.0.last().callers
            &&& a.slots.len() == 7 && a.slots[0] == source && a.slots[2] == stop
            &&& a.slots[3] == expansion::lit(1) && a.slots[4] == table
            &&& a.heap.balanced() && a.heap.handle(table.value as int)
            &&& a.heap.words()[table.value as int]@.len() == run.log.len() <= 5
            &&& a.heap.words() == final(h).heap@ && a.heap.free() == final(h).memory
            &&& final(h).heap@.take(table.value as int) == old(h).heap@.take(table.value as int)
            &&& a.vm.fuel == final(h).fuel && a.segment == *final(segment)
            &&& final(h).mode == 0 && final(h).table == 0 && final(h).fuel > 0
            &&& final(h).fault == 0 && final(h).stack@.len() == 0
            &&& head == (RowPoint { heaps: head.heaps, ..next.2.v.last() })
            &&& head.heaps.len() > 0 && head.heaps.last() == next.2.v.last().heaps.last()
            &&& run.line == progress.2.line && run.entry == progress.2.entry
            &&& run.line_visits == progress.2.line_visits && run.stop == stop.value
            &&& run.heap.len() > 0 && run.heap[0] == progress.2.heap[0]
            &&& if let Some(word) = following {
                &&& a.slots[1] == word && expansion::sourced(final(segment), word)
                &&& a.vm.frame.pc == 3 && site.2.at[3].live
                &&& scan.ordinary_prefix(fs, sites.fields, initial, head, run, input, first, source.value, table.value)
                &&& scan.words.len() == progress.3.words.len()+1
                &&& a.heap.words()[table.value as int]@.len() == scan.words.len()
                &&& ordinary_field_scan_funded(final(h), next, input, word.value as int,
                    stop.value as int, scan.words.len(), 0)
            } else {
                &&& a.vm.frame.pc == 83 && site.2.at[83].live
                &&& head.heaps == run.heap
                &&& scan.steps(fs, sites.fields, initial, head, run)
                &&& crate::front_guard::front_execution(fs, sites.line, sites.fields,
                    input, first, source.value, table.value, &before, run)
            }
        }),
{
    let ghost (fs, files, p) = site;
    let ghost (trace, head, run, scan) = progress;
    let ghost c = cursor.value as int;
    let ghost lf = stop.value as int;
    let ghost n = scan.words.len();
    let ghost (q, r) = scan.ordinary_next_range(fs, sites.parse, sites.line, sites.fields, sites.row,
        initial, head, run, input, first, source.value, table.value);
    let ghost comments = expansion::lit(1);
    proof {
        crate::front_guard::FieldTrace::ordinary_remaining_step(input, c, lf, n, q, r);
        assert forall |i: int| c <= i < q implies ordinary_field_inner_stops((#[trigger] input[i]) as u64, 0) by {
            assert(crate::business_input::continues(input[i], crate::business_input::Scan::Blank));
        }
        if q < lf {
            assert(!crate::business_input::continues(input[q], crate::business_input::Scan::Blank) && input[q] != 10);
            assert((input[q] == 35) as u64 & 0 == 0) by (bit_vector);
            assert(!ordinary_field_inner_stops(input[q] as u64, 0));
        }
        assert(expansion::sourced(segment, comments));
        assert(h.fuel >= 83*(q-c) + ordinary_outer_tail_cost(input, q, stop, comments));
    }
    let (has_word, start, Ghost(lead_receipt)) = ordinary_field_outer_lead_model(
        h, segment, source, cursor, stop, crate::control::literal(1), compiler, Ghost(input), Ghost(q),
        Ghost(site), Ghost(space), Ghost(sites), Ghost(trace), Ghost(index), Ghost(head))?;
    let ghost (led, lead) = lead_receipt;
    let ghost middle = *segment;
    proof {
        assert(has_word == (q < r));
        crate::front_guard::ordinary_parse_row_frame(fs, compiler@, led.0, led.2, led.2.v.len()-1);
        assert(lead.steps(fs, sites.fields, head));
        assert(lead.heads.last().active.vm.frame.pc == if has_word { 33usize } else { 83 });
        assert(lead.heads.last().heaps.last() == trace.2.v.last().heaps.last());
        assert(led.2.v.last().heaps.last() == trace.2.v.last().heaps.last());
    }
    if !has_word {
        let ghost (run, scan, end) = scan.ordinary_end(fs, sites.parse, sites.line, sites.fields, sites.row,
            initial, head, run, &before, input, first, source.value, table.value, Some(lead));
        proof {
            assert(r == q);
            assert(h.fuel + crate::front_guard::FieldTrace::ordinary_remaining(input, c, lf, n).0 == old(h).fuel+7);
        }
        return Ok((None, Ghost((led, end, run, scan))));
    }
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, led.0, led.2);
        crate::buffer_rules::replay_limits();
        assert(crate::front_guard::token_bytes(&led.2.v.last().heaps.last(), source.value, input));
        let cells = h.view_cells(source.value);
        assert(cells.len() == input.len());
        assert forall |i: int| q <= i < r implies !ordinary_field_inner_stops(#[trigger] cells[i], 1) by {
            assert(input[i] != 10 && input[i] != 35);
            assert(!crate::business_input::continues(input[i], crate::business_input::Scan::Blank));
            assert(cells[i] == input[i] as u64);
            let byte = cells[i];
            assert(byte != 35);
            assert((byte == 35) as u64 & 1 == 0) by (bit_vector) requires byte != 35;
        }
        if r < lf {
            assert(cells[r] == input[r] as u64);
            assert(input[r] == 35 || crate::business_input::continues(input[r], crate::business_input::Scan::Blank));
            let byte = cells[r];
            assert(byte == 35 ==> (byte == 35) as u64 & 1 != 0) by (bit_vector);
            assert(ordinary_field_inner_stops(cells[r], 1));
        }
        assert(led.2.v.last().heaps.last() == trace.2.v.last().heaps.last());
        assert(ordinary_field_body_ready(h, segment, source, start, stop, comments, compiler@, r,
            fs, files, p, space, sites, led, lead.heads.last()));
    }
    let result = ordinary_nonempty_field_commit_model(
        h, segment, table, source, start, stop, crate::control::literal(1), compiler, Ghost(r),
        Ghost(site), Ghost(space), Ghost(sites), Ghost(led), Ghost(lead.heads.last()));
    proof { ordinary_field_space_source_chain(*old(segment), middle, *segment); }
    let (full, word, Ghost(commit)) = result?;
    let ghost (next, body, append, count) = commit;
    let ghost (committed, extended) = scan.ordinary_append(fs, sites.parse, sites.line, sites.fields, sites.row,
        initial, head, run, input, first, source.value, table.value, lead, body, append, count);
    proof {
        ordinary_line_chain(trace, led, next);
        assert(r > q && word.value == r && full == (n == 4));
        assert(next.0.last().heap.words().take(table.value as int)
            =~= trace.0.last().heap.words().take(table.value as int));
        assert(h.fuel + crate::front_guard::FieldTrace::ordinary_remaining(input, c, lf, n).0
            == old(h).fuel+7+crate::front_guard::FieldTrace::ordinary_remaining(input, r, lf, n+1).0);
        assert(committed.heap[0] == run.heap[0]);
        assert(next.2.seg.len() == next.2.v.len());
        assert(count.next == (RowPoint { heaps: count.next.heaps, ..next.2.v.last() }));
        assert(count.next.heaps.last() == next.2.v.last().heaps.last());
        crate::front_guard::ordinary_parse_row_frame(fs, compiler@, next.0, next.2, next.2.v.len()-1);
        assert(count.next.active.vm.frame.pc == if full { 83usize } else { 3 });
        assert(ordinary_field_scan_funded(h, next, input, word.value as int, lf, extended.words.len(), 0));
    }
    if full {
        let ghost (run, scan, end) = extended.ordinary_end(fs, sites.parse, sites.line, sites.fields, sites.row,
            initial, count.next, committed, &before, input, first, source.value, table.value, None);
        Ok((None, Ghost((next, end, run, scan))))
    } else {
        Ok((Some(word), Ghost((next, count.next, committed, extended))))
    }
}

// Iterate over the same f51 call. The original count branch stops after
// its fifth write. Otherwise the next iteration executes the next guard.
#[verifier::spinoff_prover]
fn ordinary_field_scan_loop_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    source: ReplayWord, start: ReplayWord, stop: ReplayWord, table: ReplayWord, compiler: &[u8],
    Ghost(input): Ghost<Seq<u8>>, Ghost(initial): Ghost<RowPoint>,
    Ghost(before): Ghost<crate::buffer_rules::ReplayHeap>,
    Ghost(site): Ghost<(Seq<procedure::Function>, render::Output, render::Positions)>,
    Ghost(space): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(at): Ghost<int>, Ghost(entry): Ghost<OrdinaryFieldProgress>,
) -> (out: Result<Ghost<OrdinaryFieldProgress>, crate::scalar_closure::SealFault>)
    requires ({
        let (fs, files, p) = site;
        let (trace, head, run, scan) = entry;
        let a = trace.0.last();
        &&& crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row)
        &&& procedure::valid_program(fs, procedure::PRIMITIVES@)
        &&& fs[sites.parse as int].code@.len() <= usize::MAX
        &&& p.located(fs, compiler@, sites.fields, files) && p.at[a.vm.frame.pc as int].live
        &&& space.located(fs, compiler@, crate::front_guard::ordinary_field_space_id(fs, sites.fields), files)
        &&& ordinary_outer_after_guard(old(h), old(segment), fs, compiler@, sites.fields,
            source, start, stop, expansion::lit(1), input, trace, at, head)
        &&& scan.ordinary_prefix(fs, sites.fields, initial, head, run, input, start.value as int, source.value, table.value)
        &&& run.heap.len() > 0 && run.stop == stop.value && head.active.slots[4] == table
        &&& run.line.steps(fs, sites.line, &before, source.value, start.value as int, run.line_visits, run.stop)
        &&& run.entry.steps(fs, sites.fields, &before, &run.heap[0], table.value)
        &&& crate::front_guard::token_bytes(&before, source.value, input)
        &&& input.len() <= 524288 && !crate::buffer_rules::is_stream_spec(0, source.value)
        &&& a.heap.balanced() && a.heap.handle(table.value as int) && table != source
        &&& a.heap.words()[table.value as int]@.len() == scan.words.len()
        &&& !crate::buffer_rules::is_stream_spec(0, table.value)
        &&& ordinary_field_scan_funded(old(h), trace, input, start.value as int, stop.value as int, scan.words.len(), 7)
        &&& old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).stack@.len() == 0
        &&& old(segment).shaped() && expansion::sourced(old(segment), start)
        &&& expansion::sourced(old(segment), stop)
    }),
    ensures final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (next, end, run, scan) = out.unwrap()@;
            let fs = site.0;
            let a = next.0.last();
            &&& final(h).fuel + crate::front_guard::FieldTrace::ordinary_remaining(
                input, start.value as int, stop.value as int, entry.3.words.len()).0 == old(h).fuel+7
            &&& run.log.len() == entry.3.words.len() + crate::front_guard::FieldTrace::ordinary_remaining(
                input, start.value as int, stop.value as int, entry.3.words.len()).2
            &&& ordinary_line_extends(entry.0, next)
            &&& next.0.len() == next.1.len()+1 && next.2.v.len() == next.0.len() && next.2.seg.len() == next.0.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, next.0, next.1, 5, next.1.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, next.0, next.2)
            &&& a.id == sites.fields && a.vm.frame.pc == 83 && a.vm.frame.base == 0 && a.vm.stack.len() == 0
            &&& a.callers == entry.0.0.last().callers
            &&& a.slots.len() == 7 && a.slots[4] == table && a.heap.handle(table.value as int)
            &&& a.heap.balanced()
            &&& a.heap.words()[table.value as int]@.len() == run.log.len() <= 5
            &&& a.heap.words() == final(h).heap@ && a.heap.free() == final(h).memory
            &&& final(h).heap@.take(table.value as int) == old(h).heap@.take(table.value as int)
            &&& a.vm.fuel == final(h).fuel && a.segment == *final(segment)
            &&& final(h).mode == 0 && final(h).table == 0 && final(h).fuel > 0 && site.2.at[83].live
            &&& final(h).fault == 0 && final(h).stack@.len() == 0
            &&& end == (RowPoint { heaps: end.heaps, ..next.2.v.last() })
            &&& end.heaps == run.heap && end.heaps.last() == next.2.v.last().heaps.last()
            &&& run.heap.len() > 0 && run.heap[0] == entry.2.heap[0]
            &&& run.line == entry.2.line
            &&& scan.steps(fs, sites.fields, initial, end, run)
            &&& crate::front_guard::front_execution(fs, sites.line, sites.fields,
                input, start.value as int, source.value, table.value, &before, run)
        }),
{
    let ghost (fs, files, p) = site;
    let ghost first = start.value as int;
    let ghost starting = *segment;
    let ghost mut current = entry;
    let ghost mut index = at;
    let mut cursor = start;
    proof {
        assert(entry.0.0.take(entry.0.0.len() as int) =~= entry.0.0);
        assert(entry.0.1.take(entry.0.1.len() as int) =~= entry.0.1);
        assert(entry.0.2.v.take(entry.0.2.v.len() as int) =~= entry.0.2.v);
        assert(entry.0.2.seg.take(entry.0.2.seg.len() as int) =~= entry.0.2.seg);
        assert(ordinary_line_extends(entry.0, entry.0));
        let _ = entry.3.ordinary_next_range(fs, sites.parse, sites.line, sites.fields, sites.row,
            initial, entry.1, entry.2, input, first, source.value, table.value);
    }
    loop
        invariant
            site == (fs, files, p),
            first == start.value as int,
            crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
            procedure::valid_program(fs, procedure::PRIMITIVES@),
            fs[sites.parse as int].code@.len() <= usize::MAX,
            p.located(fs, compiler@, sites.fields, files) && p.at[current.0.0.last().vm.frame.pc as int].live,
            space.located(fs, compiler@, crate::front_guard::ordinary_field_space_id(fs, sites.fields), files),
            ordinary_outer_after_guard(h, segment, fs, compiler@, sites.fields, source, cursor, stop,
                expansion::lit(1), input, current.0, index, current.1),
            current.3.ordinary_prefix(fs, sites.fields, initial, current.1, current.2,
                input, first, source.value, table.value),
            current.1.active.vm.frame.pc == 3 && current.3.words.len() < 5,
            current.2.heap.len() > 0 && current.2.heap[0] == entry.2.heap[0] && current.2.stop == stop.value,
            current.2.entry == entry.2.entry && current.2.line == entry.2.line && current.2.line_visits == entry.2.line_visits,
            current.2.line.steps(fs, sites.line, &before, source.value, first, current.2.line_visits, current.2.stop),
            current.2.entry.steps(fs, sites.fields, &before, &current.2.heap[0], table.value),
            current.1.active.slots[4] == table,
            crate::front_guard::token_bytes(&before, source.value, input) && input.len() <= 524288,
            !crate::buffer_rules::is_stream_spec(0, source.value) && !crate::buffer_rules::is_stream_spec(0, table.value),
            table != source,
            current.0.0.last().heap.balanced() && current.0.0.last().heap.handle(table.value as int),
            current.0.0.last().heap.words()[table.value as int]@.len() == current.3.words.len(),
            h.heap@.take(table.value as int) == old(h).heap@.take(table.value as int),
            ordinary_field_scan_funded(h, current.0, input, cursor.value as int, stop.value as int, current.3.words.len(), 7),
            h.fuel + crate::front_guard::FieldTrace::ordinary_remaining(
                input, first, stop.value as int, entry.3.words.len()).0 == old(h).fuel
                + crate::front_guard::FieldTrace::ordinary_remaining(
                    input, cursor.value as int, stop.value as int, current.3.words.len()).0,
            current.3.words.len() + crate::front_guard::FieldTrace::ordinary_remaining(
                input, cursor.value as int, stop.value as int, current.3.words.len()).2
                == entry.3.words.len() + crate::front_guard::FieldTrace::ordinary_remaining(
                    input, first, stop.value as int, entry.3.words.len()).2,
            ordinary_line_extends(entry.0, current.0),
            current.0.0.last().callers == entry.0.0.last().callers,
            h.mode == 0 && h.table == 0 && h.fault == 0 && h.stack@.len() == 0,
            segment.shaped() && expansion::sourced(segment, cursor) && expansion::sourced(segment, stop),
            starting == *old(segment),
            forall |word: ReplayWord| #[trigger] expansion::sourced(&starting, word) ==> expansion::sourced(segment, word),
        decreases 5-current.3.words.len() as int,
    {
        let ghost prior = *segment;
        let step = ordinary_field_scan_step_model(h, segment, source, cursor, stop, table, compiler,
            Ghost(input), Ghost(first), Ghost(initial), Ghost(before), Ghost(site), Ghost(space), Ghost(sites),
            Ghost(index), Ghost(current));
        proof { ordinary_field_space_source_chain(starting, prior, *segment); }
        let (following, Ghost(advanced)) = step?;
        proof { ordinary_line_chain(entry.0, current.0, advanced.0); }
        let Some(word) = following else { return Ok(Ghost(advanced)); };
        let ghost (next, head, run, scan) = advanced;
        let ghost prior = *segment;
        let ghost j = next.0.len()-1;
        proof {
            crate::front_guard::ordinary_parse_row_frame(fs, compiler@, next.0, next.2, j);
            assert(head.active.vm.frame.pc == 3);
            let range = scan.ordinary_next_range(fs, sites.parse, sites.line, sites.fields, sites.row,
                initial, head, run, input, first, source.value, table.value);
            assert(scan.words.len() == run.log.len());
            crate::front_guard::FieldTrace::ordinary_remaining_step(
                input, word.value as int, stop.value as int, scan.words.len(), range.0, range.1);
            assert(h.fuel >= 8);
            crate::front_guard::ordinary_parse_path_heap(fs, compiler@, next.0, next.2);
            assert(head.active.slots == next.0.last().slots);
            assert(crate::front_guard::token_bytes(&next.2.v.last().heaps.last(), source.value, input));
            assert(crate::front_guard::ordinary_field_outer_start(next.0.last(), sites.fields));
        }
        let guard = ordinary_field_outer_guard_model(h, segment, word, stop, compiler, Ghost(site), Ghost(sites), Ghost(next));
        proof { ordinary_field_space_source_chain(starting, prior, *segment); }
        let (_, Ghost(guarded)) = guard?;
        proof {
            ordinary_line_chain(entry.0, next, guarded);
            assert(guarded.2.v[j] == next.2.v.last());
            assert(ordinary_outer_after_guard(h, segment, fs, compiler@, sites.fields,
                source, word, stop, expansion::lit(1), input, guarded, j, head));
            current = (guarded, head, run, scan);
            index = j;
        }
        cursor = word;
    }
}

// Complete the original f51 call and restore its f52 caller at PC26.
#[verifier::spinoff_prover]
fn ordinary_nonempty_field_scan_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, source: ReplayWord,
    cursor: ReplayWord, stop: ReplayWord, compiler: &[u8],
    Ghost(input): Ghost<Seq<u8>>, Ghost(observed): Ghost<crate::front_guard::LineScan>,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>, Ghost(space): Ghost<render::Positions>,
    Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(ReplayWord, Ghost<OrdinaryFieldProgress>), crate::scalar_closure::SealFault>)
    requires ({
        let (w, o, path) = trace;
        let a = w.last();
        let i = path.v.len()-1;
        let before = &path.v.last().heaps.last();
        let (ticks, cells, handles) = crate::front_guard::FieldTrace::ordinary_remaining(
            input, cursor.value as int, stop.value as int, 0);
        &&& crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row)
        &&& procedure::valid_program(fs, procedure::PRIMITIVES@)
        &&& fs[sites.parse as int].code@.len() <= usize::MAX
        &&& p.located(fs, compiler@, sites.parse, files) && p.at[25].live
        &&& q.located(fs, compiler@, sites.fields, files)
        &&& space.located(fs, compiler@, crate::front_guard::ordinary_field_space_id(fs, sites.fields), files)
        &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
        &&& crate::front_guard::ordinary_nonempty_fields_machine(a, sites.parse)
        &&& a.slots[0] == source && a.slots[3] == cursor
        &&& a.vm.stack == seq![source, cursor, stop, expansion::lit(1)]
        &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
        &&& a.heap.balanced() && a.segment == *old(segment)
        &&& old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).fuel >= 15
        &&& old(h).stack@ == seq![source.value, cursor.value, stop.value, 1u64]
        &&& expansion::sourced(old(segment), cursor) && expansion::sourced(old(segment), stop)
        &&& crate::front_guard::token_bytes(before, source.value, input)
        &&& input.len() <= 524288 && !crate::buffer_rules::is_stream_spec(0, source.value)
        &&& observed.end == path.v[i-7].active && observed.end.slots.len() == 2 && observed.end.slots[1] == stop
        &&& stop.value == crate::front_guard::line_limit(input, cursor.value as int)
        &&& observed.steps(fs, sites.line, before, source.value, cursor.value as int,
            observed.passes.len(), stop.value)
        &&& ticks + 9 <= old(h).fuel && 8*cells <= old(h).memory
        &&& a.heap.active() + cells <= 32_000_000 && before.used() + cells <= crate::mode_transfer::quota()
        &&& a.heap.size()+1+handles <= crate::buffer_rules::HANDLE_LIMIT+1
    }),
    ensures final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (table, evidence) = out.unwrap();
            let (next, end, run, scan) = evidence@;
            let call = trace.0.len()-1;
            let a = trace.0.last();
            let b = next.0.last();
            &&& ordinary_line_extends(trace, next)
            &&& next.0.len() == next.1.len()+1 && next.2.v.len() == next.0.len() && next.2.seg.len() == next.0.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, next.0, next.1, 5, next.1.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, next.0, next.2)
            &&& b.id == sites.parse && b.vm.frame == (crate::control::ReplayFrame { pc: 26, ..a.vm.frame })
            &&& b.callers == a.callers && b.slots == a.slots && b.vm.stack == seq![table]
            &&& b.vm.fuel == final(h).fuel && b.heap.words() == final(h).heap@ && b.heap.free() == final(h).memory
            &&& b.heap.balanced()
            &&& b.heap.handle(table.value as int) && b.heap.words()[table.value as int]@.len() == run.log.len() <= 5
            &&& run.heap.len() > 0 && run.heap.last() == next.2.v.last().heaps.last()
            &&& final(h).heap@.take(table.value as int) == old(h).heap@
            &&& b.segment == *final(segment) && p.at[26].live
            &&& final(h).fault == 0 && final(h).mode == 0 && final(h).table == 0
            &&& final(h).stack@ == seq![table.value]
            &&& table == expansion::lit(old(h).heap@.len() as u64)
            &&& run.line == observed
            &&& run.log.len() == crate::front_guard::FieldTrace::ordinary_remaining(
                input, cursor.value as int, stop.value as int, 0).2
            &&& final(h).fuel + 9 + crate::front_guard::FieldTrace::ordinary_remaining(
                input, cursor.value as int, stop.value as int, 0).0 == old(h).fuel
            &&& scan.steps(fs, sites.fields, (RowPoint { heaps: seq![run.heap[0]], ..next.2.v[call+4] }), end, run)
            &&& crate::front_guard::front_execution(fs, sites.line, sites.fields, input,
                cursor.value as int, source.value, table.value, &trace.2.v.last().heaps.last(), run)
        }),
{
    let ghost before = trace.2.v.last().heaps.last();
    let ghost call = trace.0.len()-1;
    let (handle, Ghost(entry)) = ordinary_nonempty_field_scan_start(h, segment, source, cursor, stop,
        compiler, Ghost(input), Ghost(observed), Ghost(fs), Ghost(files), Ghost(p), Ghost(q), Ghost(sites), Ghost(trace))?;
    let table = crate::control::literal(handle);
    let ghost loaded = *segment;
    proof {
        let (next, head, run, scan) = entry;
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, trace.0, trace.2);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, next.0, next.2);
        crate::buffer_rules::replay_limits();
        assert(table.value == trace.0.last().heap.size());
        assert(source.value < table.value);
        assert(next.0.last().heap.words()[table.value as int]@.len() == 0);
        assert(ordinary_field_scan_funded(h, next, input, cursor.value as int, stop.value as int, scan.words.len(), 7));
        assert(head == (RowPoint { heaps: seq![run.heap[0]], ..next.2.v[call+4] }));
    }
    let result = ordinary_field_scan_loop_model(h, segment, source, cursor, stop, table, compiler,
        Ghost(input), Ghost(entry.1), Ghost(before), Ghost((fs, files, q)), Ghost(space), Ghost(sites),
        Ghost(call+4), Ghost(entry));
    proof { ordinary_field_space_source_chain(*old(segment), loaded, *segment); }
    let Ghost(receipt) = result?;
    let ghost (scanned, end, run, scan) = receipt;
    proof {
        ordinary_line_chain(trace, entry.0, scanned);
        assert(scanned.0[call] == trace.0.last());
        assert(scanned.2.v[call+4] == entry.0.2.v[call+4]);
        crate::front_guard::ordinary_fields_resume_wait(fs, compiler@, scanned.0, scanned.2,
            call, sites.parse, sites.line, sites.fields, sites.row);
        assert(crate::front_guard::ordinary_fields_resume_start(
            scanned.0, scanned.2, call, sites.parse, sites.fields, table));
    }
    let Ghost(next) = ordinary_fields_resume_model(h, segment, table, compiler,
        Ghost(fs), Ghost(files), Ghost(p), Ghost(q), Ghost(sites), Ghost(call), Ghost(scanned));
    proof {
        ordinary_line_chain(trace, scanned, next);
        assert(next.2.v[call+4] == entry.0.2.v[call+4]);
        assert(entry.0.0.last().heap.words().take(table.value as int) =~= old(h).heap@);
        assert(run.heap[0] == entry.2.heap[0]);
        assert(run.heap.last() == scanned.2.v.last().heaps.last());
        assert(scanned.2.v.last().heaps == next.2.v.last().heaps);
        assert(entry.1 == (RowPoint { heaps: seq![run.heap[0]], ..next.2.v[call+4] }));
        assert(scan.steps(fs, sites.fields, entry.1, end, run));
    }
    Ok((table, Ghost((next, end, run, scan))))
}

// Only the already-gated empty branch needs these physical words.
#[verifier::opaque]
spec fn ordinary_empty_scan_words(
    a: ModeMachine, source: ReplayWord, table: ReplayWord, stop: ReplayWord,
    run: crate::front_guard::FieldTrace, input: Seq<u8>, cursor: ReplayWord,
) -> bool {
    &&& a.vm.frame == (crate::control::ReplayFrame { pc: 38, base: 0, depth: 3 })
    &&& a.heap.valid() && a.slots.len() == 8 && a.slots[0] == source
    &&& a.heap.handle(source.value as int) && a.heap.words()[source.value as int]@.len() == input.len()
    &&& stop == run.line.end.slots[1] && stop.value == crate::front_guard::line_limit(input, cursor.value as int)
    &&& expansion::sourced(&a.segment, stop)
    &&& a.heap.handle(table.value as int) && a.heap.words()[table.value as int]@.len() == 0
}

type OrdinaryGateScan = (ReplayWord, u64, Ghost<OrdinaryFieldProgress>, ReplayWord);

#[verifier::opaque]
spec fn ordinary_line_gate_result(
    fs: Seq<procedure::Function>, bytes: Seq<u8>, parse_at: render::Positions, sites: OrdinaryParseSites,
    input: Seq<u8>, trace: OrdinaryLineTrace, source: ReplayWord, cursor: ReplayWord,
    before: &H, after: &H, segment: &crate::scalar_closure::ReplaySegment, result: OrdinaryGateScan,
) -> bool {
    let (table, length, receipt, stop) = result;
    let (next, _, run, _) = receipt@;
    let a = trace.0.last();
    let b = next.0.last();
    let lf = crate::front_guard::line_limit(input, cursor.value as int);
    let (ticks, _, handles) = crate::front_guard::FieldTrace::ordinary_remaining(input, cursor.value as int, lf, 0);
    &&& ordinary_line_extends(trace, next)
    &&& next.0.len() == next.1.len()+1 && next.2.v.len() == next.0.len() && next.2.seg.len() == next.0.len()
    &&& crate::front_guard::ordinary_after_second_mode(fs, bytes, next.0, next.1, 5, next.1.len() as int)
    &&& crate::front_guard::mode_zero_parse_prefix(fs, bytes, next.0, next.2)
    &&& b.id == sites.parse && b.vm.frame == (crate::control::ReplayFrame {
        pc: if length == 0 { 38 } else { 30 }, ..a.vm.frame })
    &&& b.slots == a.slots.update(5, run.line.end.slots[1]).update(6, table) && b.callers == a.callers
    &&& b.vm.stack.len() == 0 && b.vm.fuel == after.fuel
    &&& b.heap.words() == after.heap@ && b.heap.free() == after.memory && b.segment == *segment
    &&& b.heap.balanced()
    &&& b.heap.handle(table.value as int) && expansion::sourced(segment, table)
    &&& length == run.log.len() <= 5 && length == handles && length == b.heap.words()[table.value as int]@.len()
    &&& after.heap@.take(table.value as int) == before.heap@
    &&& table == expansion::lit(before.heap@.len() as u64)
    &&& after.fault == 0 && after.mode == 0 && after.table == 0 && after.stack@.len() == 0
    &&& after.fuel + ordinary_line_fields_cost(input, cursor) + ticks + 15 == before.fuel
    &&& parse_at.at[b.vm.frame.pc as int].live
    &&& length == 0 ==> ordinary_empty_scan_words(b, source, table, stop, run, input, cursor)
    &&& length > 0 ==> run.heap.len() > 0 && run.heap.last() == next.2.v.last().heaps.last()
    &&& crate::front_guard::front_execution(fs, sites.line, sites.fields, input, cursor.value as int,
        source.value, table.value, &trace.2.v.last().heaps.last(), run)
}

// Scan one line and select the next parser instruction on the live receiver.
#[verifier::spinoff_prover]
fn ordinary_line_scan_gate_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, source: ReplayWord,
    cursor: ReplayWord, compiler: &[u8], Ghost(input): Ghost<Seq<u8>>,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(parse_at): Ghost<render::Positions>, Ghost(line_at): Ghost<render::Positions>,
    Ghost(fields_at): Ghost<render::Positions>, Ghost(space_at): Ghost<render::Positions>,
    Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<OrdinaryGateScan, crate::scalar_closure::SealFault>)
    requires ({
        let a = trace.0.last();
        let lf = crate::front_guard::line_limit(input, cursor.value as int);
        let (ticks, cells, handles) = crate::front_guard::FieldTrace::ordinary_remaining(input, cursor.value as int, lf, 0);
        let before = trace.2.v.last().heaps.last();
        &&& crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row)
        &&& procedure::valid_program(fs, procedure::PRIMITIVES@)
        &&& fs[sites.parse as int].code@.len() <= usize::MAX
        &&& parse_at.located(fs, compiler@, sites.parse, files) && parse_at.at[19].live
        &&& line_at.located(fs, compiler@, sites.line, files)
        &&& fields_at.located(fs, compiler@, sites.fields, files)
        &&& space_at.located(fs, compiler@, crate::front_guard::ordinary_field_space_id(fs, sites.fields), files)
        &&& ordinary_line_fields_input(old(h), old(segment), fs, compiler@, sites.parse, trace, source.value, cursor, input)
        &&& a.slots[0] == source && a.heap.balanced() && a.heap.size() <= crate::buffer_rules::HANDLE_LIMIT
        &&& cursor.value < lf
        &&& old(h).fuel >= ordinary_line_fields_cost(input, cursor)+15
        &&& old(h).fuel >= ordinary_line_fields_cost(input, cursor)+ticks+15
        &&& 8*cells <= old(h).memory && a.heap.active()+cells <= 32_000_000
        &&& before.used()+cells <= crate::mode_transfer::quota()
        &&& a.heap.size()+1+handles <= crate::buffer_rules::HANDLE_LIMIT+1
    }),
    ensures final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ordinary_line_gate_result(fs, compiler@, parse_at, sites, input, trace,
            source, cursor, old(h), final(h), final(segment), out.unwrap()),
{
    let (stop, Ghost(line_evidence)) = ordinary_line_fields_model(h, segment, source.value, cursor,
        compiler, Ghost(input), Ghost(fs), Ghost(files), Ghost(parse_at), Ghost(line_at), Ghost(sites), Ghost(trace))?;
    let ghost (prepared, observed) = line_evidence;
    let ghost line_segment = *segment;
    proof {
        let a = prepared.0.last();
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, prepared.0, prepared.2);
        crate::front_guard::ordinary_line_limit_step(input, cursor.value as int);
        assert(crate::front_guard::token_bytes(&prepared.2.v.last().heaps.last(), source.value, input));
        assert(a.heap.handle(source.value as int) && a.heap.words()[source.value as int]@.len() == input.len());
        assert(a.slots[3] == cursor && a.slots[5] == stop && cursor.value < stop.value <= input.len());
        assert(crate::front_guard::ordinary_nonempty_fields_machine(a, sites.parse));
        assert(expansion::sourced(segment, cursor));
    }
    let result = ordinary_nonempty_field_scan_model(h, segment, source, cursor, stop, compiler,
        Ghost(input), Ghost(observed), Ghost(fs), Ghost(files), Ghost(parse_at), Ghost(fields_at), Ghost(space_at),
        Ghost(sites), Ghost(prepared));
    proof { ordinary_field_space_source_chain(*old(segment), line_segment, *segment); }
    let (table, Ghost(receipt)) = result?;
    proof {
        ordinary_line_chain(trace, prepared, receipt.0);
        assert(receipt.2.line == observed);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, receipt.0.0, receipt.0.2);
        assert(!crate::buffer_rules::is_stream_spec(0, table.value));
        assert(expansion::sourced(segment, table));
        assert(h.fuel >= 6);
    }
    let ghost after_fields = *segment;
    let result = ordinary_parse_fields_gate_model(h, segment, table.value, compiler, Ghost(table), Ghost(fs),
        Ghost(files), Ghost(parse_at), Ghost(sites), Ghost(receipt.0));
    proof { ordinary_field_space_source_chain(*old(segment), after_fields, *segment); }
    let (length, Ghost(gated)) = result?;
    proof {
        reveal(ordinary_line_gate_result);
        reveal(ordinary_empty_scan_words);
        ordinary_line_chain(trace, receipt.0, gated);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, gated.0, gated.2);
        assert(gated.2.v.last().heaps == receipt.0.2.v.last().heaps.push(receipt.0.2.v.last().heaps.last()));
        assert(expansion::sourced(&line_segment, stop));
        assert(expansion::sourced(&after_fields, stop));
        assert(expansion::sourced(segment, stop));
        assert(gated.0.last().heap.words()[source.value as int] == prepared.0.last().heap.words()[source.value as int]);
    }
    Ok((table, length, Ghost((gated, receipt.1, receipt.2, receipt.3)), stop))
}

type OrdinaryRowScan = (ReplayWord, u64, Option<([u64; 5], u64)>,
    Ghost<(OrdinaryFieldProgress, Option<crate::front_guard::RowEntry>)>, ReplayWord);

#[verifier::opaque]
spec fn ordinary_nonempty_line_scan_result(
    fs: Seq<procedure::Function>, bytes: Seq<u8>, parse_at: render::Positions, row_at: render::Positions,
    sites: OrdinaryParseSites, input: Seq<u8>, trace: OrdinaryLineTrace, source: ReplayWord, cursor: ReplayWord,
    row_locals: Seq<u64>, before: &H, after: &H, segment: &crate::scalar_closure::ReplaySegment, scan: OrdinaryRowScan,
) -> bool {
    let (table, length, actual, proof, stop) = scan;
    let ((next, _, run, _), row) = proof@;
    let a = trace.0.last();
    let b = next.0.last();
    let lf = crate::front_guard::line_limit(input, cursor.value as int);
    &&& ordinary_line_extends(trace, next)
    &&& next.0.len() == next.1.len()+1 && next.2.v.len() == next.0.len() && next.2.seg.len() == next.0.len()
    &&& crate::front_guard::ordinary_after_second_mode(fs, bytes, next.0, next.1, 5, next.1.len() as int)
    &&& crate::front_guard::mode_zero_parse_prefix(fs, bytes, next.0, next.2)
    &&& length == run.log.len() <= 5
    &&& length > 0 ==> run.heap.len() > 0 && run.heap.last() == next.2.v.last().heaps.last()
    &&& b.vm.stack.len() == 0 && b.vm.fuel == after.fuel
    &&& b.heap.words() == after.heap@ && b.heap.free() == after.memory && b.segment == *segment
    &&& after.heap@.take(table.value as int) == before.heap@
    &&& table == expansion::lit(before.heap@.len() as u64) && table.value < after.heap@.len()
    &&& after.fault == 0 && after.mode == 0 && after.table == 0
    &&& after.stack@.len() == 0
    &&& after.fuel + ordinary_line_fields_cost(input, cursor) + 15
        + crate::front_guard::FieldTrace::ordinary_remaining(input, cursor.value as int, lf, 0).0
        + (if length == 0 { 0int } else { 15 }) == before.fuel
    &&& crate::front_guard::front_execution(fs, sites.line, sites.fields, input, cursor.value as int,
        source.value, table.value, &trace.2.v.last().heaps.last(), run)
    &&& if length == 0 {
        &&& actual is None && row is None
        &&& b.id == sites.parse && b.vm.frame == (crate::control::ReplayFrame { pc: 38, ..a.vm.frame })
        &&& b.slots == a.slots.update(5, run.line.end.slots[1]).update(6, table)
        &&& b.callers == a.callers && parse_at.at[38].live
        &&& ordinary_empty_scan_words(b, source, table, stop, run, input, cursor)
    } else {
        let j = next.0.len() as int - 10;
        let parent = next.0[j];
        let call = next.0[j+5];
        let child = next.0[j+6];
        let slots = a.slots.update(5, run.line.end.slots[1]).update(6, table);
        let words = crate::front_guard::ordinary_row_call_setup_words(slots);
        let (arguments, rows_length) = actual.unwrap();
        &&& actual is Some && row is Some && j >= trace.0.len()
        &&& b.heap.balanced()
        &&& parent.id == sites.parse && parent.slots == slots && parent.callers == a.callers
        &&& parent.vm.frame == (crate::control::ReplayFrame { pc: 30, ..a.vm.frame })
        &&& call.id == sites.parse && call.slots == slots
        &&& call.vm.frame == (crate::control::ReplayFrame { pc: 35, ..a.vm.frame })
        &&& child.id == sites.row && child.vm.frame == (crate::control::ReplayFrame { pc: 0, base: 0, depth: 4 })
        &&& child.slots.len() == 24
        &&& b == (ModeMachine { vm: b.vm, slots: child.slots.update(5, expansion::lit(rows_length)), ..child })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 3, ..child.vm.frame })
        &&& b.callers == a.callers.push(crate::front_guard::Waiting { id: sites.parse, vm: call.vm, slots })
        &&& child.slots.take(5) == words && arguments@ == values(words)
        &&& rows_length == before.heap@[row_locals[0] as int]@.len()
        &&& next.2.v[j+5].call(fs, next.2.v[j+6])
        &&& next.2.v[j+5].heaps == next.2.v[j].heaps
        &&& next.2.v[j+6].heaps == next.2.v[j].heaps
        &&& next.2.v[j+7].heaps == next.2.v[j+6].heaps
        &&& next.2.v.last().heaps == next.2.v[j+6].heaps.push(next.2.v[j+6].heaps.last())
        &&& next.2.seg[j+5] == *segment && next.2.seg[j+6] == *segment
        &&& row.unwrap().states == Seq::new(6, |i: int| next.2.v[j+i].active.vm)
        &&& row.unwrap().slots == slots
        &&& row.unwrap().loads(fs, sites.parse, sites.row, next.2.v[j+6].active)
        &&& row_at.at[3].live
    }
}

#[verifier::spinoff_prover]
fn ordinary_positive_line_after_gate(
    h: &mut H, segment: &crate::scalar_closure::ReplaySegment, gate: OrdinaryGateScan,
    row_locals: [u64; 4], compiler: &[u8], Ghost(input): Ghost<Seq<u8>>,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(parse_at): Ghost<render::Positions>, Ghost(row_at): Ghost<render::Positions>,
    Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(trace): Ghost<OrdinaryLineTrace>,
    Ghost(before): Ghost<H>, Ghost(source): Ghost<ReplayWord>, Ghost(cursor): Ghost<ReplayWord>,
) -> (out: OrdinaryRowScan)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        crate::front_guard::parse_write_code(fs, sites.row), procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX && fs[sites.row as int].code@.len() <= usize::MAX,
        parse_at.located(fs, compiler@, sites.parse, files) && row_at.located(fs, compiler@, sites.row, files),
        ({
            let a = trace.0.last();
            &&& 121 <= trace.0.len() && a.slots.len() == 8
            &&& a.vm.frame == (crate::control::ReplayFrame { pc: 19, base: 0, depth: 3 })
            &&& row_locals@ == values(seq![a.slots[2], a.slots[1], a.slots[7], a.slots[4]])
            &&& 0 < row_locals[0] < before.heap@.len() && !crate::buffer_rules::is_stream_spec(0, row_locals[0])
            &&& expansion::sourced(segment, a.slots[2]) && expansion::sourced(segment, a.slots[1])
            &&& expansion::sourced(segment, a.slots[7]) && expansion::sourced(segment, a.slots[4])
        }),
        gate.1 > 0 && old(h).fuel >= 15 && segment.shaped(),
        ordinary_line_gate_result(fs, compiler@, parse_at, sites, input, trace,
            source, cursor, &before, old(h), segment, gate),
    ensures ordinary_nonempty_line_scan_result(fs, compiler@, parse_at, row_at, sites, input,
        trace, source, cursor, row_locals@, &before, final(h), segment, out),
{
    reveal(ordinary_line_gate_result);
    reveal(ordinary_nonempty_line_scan_result);
    let (table, length, Ghost(receipt), stop) = gate;
    let ghost gated = receipt.0;
    let words = [table.value, row_locals[0], row_locals[1], row_locals[2], row_locals[3]];
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, gated.0, gated.2);
        let slots = gated.0.last().slots;
        let args = crate::front_guard::ordinary_row_call_setup_words(slots);
        assert(words@ =~= values(args));
        assert(0 < row_locals[0] < table.value);
        assert(gated.0.last().heap.handle(words[1] as int));
        assert forall |i: int| 0 <= i < 5 implies expansion::sourced(segment, #[trigger] args[i]) by {
            assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
        }
    }
    let (actual, rows_length, Ghost(entered)) = ordinary_row_call_length_model(h, segment, words, compiler,
        Ghost(fs), Ghost(files), Ghost(parse_at), Ghost(row_at), Ghost(sites), Ghost(gated));
    let ghost (measured, row) = entered;
    proof {
        ordinary_line_chain(trace, gated, measured);
        let start = gated.0.len()-1;
        assert(measured.2.v.last().heaps
            == measured.2.v[start+6].heaps.push(measured.2.v[start+6].heaps.last()));
        assert(measured.2.v[start+6].heaps == gated.2.v.last().heaps);
        assert(h.heap@.take(table.value as int)[row_locals[0] as int] == h.heap@[row_locals[0] as int]);
    }
    (table, length, Some((actual, rows_length)), Ghost(((measured, receipt.1, receipt.2, receipt.3), Some(row))), stop)
}

// Carry the actual gate result to the empty branch or the row prologue.
#[verifier::spinoff_prover]
fn ordinary_nonempty_line_scan_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, source: ReplayWord,
    cursor: ReplayWord, row_locals: [u64; 4], compiler: &[u8], Ghost(input): Ghost<Seq<u8>>,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(parse_at): Ghost<render::Positions>, Ghost(line_at): Ghost<render::Positions>,
    Ghost(fields_at): Ghost<render::Positions>, Ghost(space_at): Ghost<render::Positions>,
    Ghost(row_at): Ghost<render::Positions>,
    Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<OrdinaryRowScan, crate::scalar_closure::SealFault>)
    requires ({
        let a = trace.0.last();
        let lf = crate::front_guard::line_limit(input, cursor.value as int);
        let (ticks, cells, handles) = crate::front_guard::FieldTrace::ordinary_remaining(
            input, cursor.value as int, lf, 0);
        let before = trace.2.v.last().heaps.last();
        &&& crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row)
        &&& procedure::valid_program(fs, procedure::PRIMITIVES@)
        &&& fs[sites.parse as int].code@.len() <= usize::MAX
        &&& parse_at.located(fs, compiler@, sites.parse, files) && parse_at.at[19].live
        &&& line_at.located(fs, compiler@, sites.line, files)
        &&& fields_at.located(fs, compiler@, sites.fields, files)
        &&& space_at.located(fs, compiler@, crate::front_guard::ordinary_field_space_id(fs, sites.fields), files)
        &&& row_at.located(fs, compiler@, sites.row, files)
        &&& crate::front_guard::parse_write_code(fs, sites.row) && fs[sites.row as int].code@.len() <= usize::MAX
        &&& ordinary_line_fields_input(old(h), old(segment), fs, compiler@, sites.parse, trace, source.value, cursor, input)
        &&& a.slots[0] == source && a.heap.balanced() && a.heap.size() <= crate::buffer_rules::HANDLE_LIMIT
        &&& row_locals@ == values(seq![a.slots[2], a.slots[1], a.slots[7], a.slots[4]])
        &&& a.heap.handle(row_locals[0] as int) && !crate::buffer_rules::is_stream_spec(0, row_locals[0])
        &&& expansion::sourced(old(segment), a.slots[2]) && expansion::sourced(old(segment), a.slots[1])
        &&& expansion::sourced(old(segment), a.slots[7]) && expansion::sourced(old(segment), a.slots[4])
        &&& cursor.value < lf
        &&& old(h).fuel >= ordinary_line_fields_cost(input, cursor)+15
        &&& old(h).fuel >= ordinary_line_fields_cost(input, cursor)+ticks+15
            +(if handles > 0 { 15int } else { 0 })
        &&& 8*cells <= old(h).memory && a.heap.active()+cells <= 32_000_000
        &&& before.used()+cells <= crate::mode_transfer::quota()
        &&& a.heap.size()+1+handles <= crate::buffer_rules::HANDLE_LIMIT+1
    }),
    ensures final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ordinary_nonempty_line_scan_result(fs, compiler@, parse_at, row_at, sites, input,
            trace, source, cursor, row_locals@, old(h), final(h), final(segment), out.unwrap()),
{
    hide(ordinary_line_fields_input);
    proof {
        let a = trace.0.last();
        assert(121 <= trace.0.len() && a.slots.len() == 8
            && a.vm.frame == (crate::control::ReplayFrame { pc: 19, base: 0, depth: 3 })
            && a.heap.words() == h.heap@) by {
            reveal(ordinary_line_fields_input);
        }
    }
    let ghost before = *h;
    let gate = ordinary_line_scan_gate_model(h, segment, source, cursor,
        compiler, Ghost(input), Ghost(fs), Ghost(files), Ghost(parse_at), Ghost(line_at), Ghost(fields_at),
        Ghost(space_at), Ghost(sites), Ghost(trace))?;
    let (table, length, Ghost(receipt), stop) = gate;
    if length == 0 {
        let result = (table, length, None, Ghost((receipt, None)), stop);
        proof {
            assert(ordinary_nonempty_line_scan_result(fs, compiler@, parse_at, row_at, sites, input,
                trace, source, cursor, row_locals@, old(h), h, segment, result)) by {
                reveal(ordinary_line_gate_result);
                reveal(ordinary_nonempty_line_scan_result);
            }
        }
        return Ok(result);
    }
    proof {
        assert(h.fuel >= 15) by {
            reveal(ordinary_line_gate_result);
        }
    }
    Ok(ordinary_positive_line_after_gate(h, segment, gate, row_locals, compiler,
        Ghost(input), Ghost(fs), Ghost(files), Ghost(parse_at), Ghost(row_at), Ghost(sites),
        Ghost(trace), Ghost(before), Ghost(source), Ghost(cursor)))
}

// The admitted first guard reaches PC19 with the real count operation and remaining budget.
#[verifier::spinoff_prover]
fn ordinary_first_row_count_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, count: &mut u64,
    compiler: &[u8], Ghost(input): Ghost<Seq<u8>>, Ghost(fs): Ghost<Seq<procedure::Function>>,
    Ghost(files): Ghost<render::Output>, Ghost(parse_at): Ghost<render::Positions>,
    Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(ReplayWord, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires ({
        let (w, o, path) = trace;
        let a = w.last();
        let heap = path.v.last().heaps.last();
        &&& crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row)
        &&& procedure::valid_program(fs, procedure::PRIMITIVES@)
        &&& fs[sites.parse as int].code@.len() <= usize::MAX
        &&& parse_at.located(fs, compiler@, sites.parse, files) && parse_at.at[13].live
        &&& 137 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
        &&& a.id == sites.parse && a.vm.frame == (crate::control::ReplayFrame { pc: 13, base: 0, depth: 3 })
        &&& a.vm.stack.len() == 0 && a.vm.fuel == old(h).fuel && a.slots.len() == 8
        &&& a.slots[0] == expansion::lit(1) && a.slots[3] == expansion::lit(0) && a.slots[4] == expansion::lit(0)
        &&& *old(count) == 0 && a.heap.kind() == 0 && a.heap.valid() && a.heap.size() == 44
        &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
        &&& path.v.last().heaps.len() > 0 && crate::front_guard::token_bytes(&heap, 1, input)
        &&& heap.used() <= ordinary_initial_replay_charge()+64 && input.len() <= 524288
        &&& a.segment == *old(segment) && a.segment.shaped()
        &&& old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0
        &&& old(h).stack@.len() == 0 && old(h).fuel == 499999777
    }),
    ensures final(segment).shaped(),
        out.is_ok() ==> ({
            let (counted, proof) = out.unwrap();
            let next = proof@;
            let a = next.0.last();
            let cursor = expansion::lit(0);
            let (ticks, cells, handles) = crate::front_guard::FieldTrace::ordinary_remaining(
                input, 0, crate::front_guard::line_limit(input, 0), 0);
            let need = ordinary_line_fields_cost(input, cursor)+ticks+15;
            &&& ordinary_line_extends(trace, next)
            &&& ordinary_line_fields_input(final(h), final(segment), fs, compiler@, sites.parse, next, 1, cursor, input)
            &&& counted.value == *final(count) == 1 && expansion::sourced(final(segment), counted)
            &&& a.slots == trace.0.last().slots.update(4, counted) && a.heap == trace.0.last().heap
            &&& next.2.v.last().heaps == trace.2.v.last().heaps
            &&& old(h).heap@ == final(h).heap@ && final(h).fuel == 499999768 && parse_at.at[19].live
            &&& final(h).fuel >= ordinary_line_fields_cost(input, cursor)+15
            &&& final(h).fuel >= need+(if handles > 0 { 15int } else { 0 })
            &&& 8*cells <= final(h).memory && a.heap.active()+cells <= 32_000_000
            &&& next.2.v.last().heaps.last().used()+cells <= crate::mode_transfer::quota()
            &&& a.heap.size()+1+handles <= crate::buffer_rules::HANDLE_LIMIT+1
        }),
{
    let zero = crate::control::literal(0);
    let (counted, Ghost(ready)) = ordinary_parse_count_model(h, segment, count, zero, 1, 0,
        compiler, Ghost(fs), Ghost(files), Ghost(parse_at), Ghost(sites), Ghost(trace.0), Ghost(trace.1), Ghost(trace.2))?;
    proof {
        assert(ordinary_line_extends(trace, ready));
        assert(ordinary_line_fields_input(h, segment, fs, compiler@, sites.parse, ready, 1, zero, input));
        ordinary_first_line_field_allowance(h, segment, fs, compiler@, sites.parse, ready, 1, zero, input);
    }
    Ok((counted, Ghost(ready)))
}

proof fn ordinary_first_counted_row_arguments(
    a: ModeMachine, rows: u64, names: u64, index: u64, counted: ReplayWord, locals: Seq<u64>,
)
    requires a.slots.len() == 8 && a.slots[2] == expansion::lit(rows) && a.slots[1] == expansion::lit(names)
        && a.slots[7] == expansion::lit(index) && a.slots[4] == counted,
        locals == seq![rows, names, index, counted.value],
    ensures locals == values(seq![a.slots[2], a.slots[1], a.slots[7], a.slots[4]]),
{
    let args = seq![a.slots[2], a.slots[1], a.slots[7], a.slots[4]];
    assert(locals =~= values(args));
}

// Use the admitted first guard to count and scan the first nonempty line.
#[verifier::spinoff_prover]
fn ordinary_first_counted_row_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, count: &mut u64,
    rows: u64, names: u64, index: u64, compiler: &[u8], Ghost(input): Ghost<Seq<u8>>,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(parse_at): Ghost<render::Positions>, Ghost(line_at): Ghost<render::Positions>,
    Ghost(fields_at): Ghost<render::Positions>, Ghost(space_at): Ghost<render::Positions>,
    Ghost(row_at): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(ReplayWord, OrdinaryRowScan, Ghost<(OrdinaryLineTrace, H)>), crate::scalar_closure::SealFault>)
    requires ({
        let (w, o, path) = trace;
        let a = w.last();
        let heap = path.v.last().heaps.last();
        &&& crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row)
        &&& crate::front_guard::parse_write_code(fs, sites.row) && procedure::valid_program(fs, procedure::PRIMITIVES@)
        &&& fs[sites.parse as int].code@.len() <= usize::MAX && fs[sites.row as int].code@.len() <= usize::MAX
        &&& parse_at.located(fs, compiler@, sites.parse, files) && parse_at.at[13].live
        &&& line_at.located(fs, compiler@, sites.line, files) && fields_at.located(fs, compiler@, sites.fields, files)
        &&& space_at.located(fs, compiler@, crate::front_guard::ordinary_field_space_id(fs, sites.fields), files)
        &&& row_at.located(fs, compiler@, sites.row, files)
        &&& 137 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
        &&& a.id == sites.parse && a.vm.frame == (crate::control::ReplayFrame { pc: 13, base: 0, depth: 3 })
        &&& a.vm.stack.len() == 0 && a.vm.fuel == old(h).fuel && a.slots.len() == 8
        &&& a.slots[0] == expansion::lit(1) && a.slots[1] == expansion::lit(names)
        &&& a.slots[2] == expansion::lit(rows) && a.slots[7] == expansion::lit(index)
        &&& a.slots[3] == expansion::lit(0) && a.slots[4] == expansion::lit(0) && *old(count) == 0
        &&& a.heap.kind() == 0 && a.heap.valid() && a.heap.balanced() && a.heap.size() == 44
        &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
        &&& a.heap.handle(rows as int) && !crate::buffer_rules::is_stream_spec(0, rows)
        &&& path.v.last().heaps.len() > 0 && crate::front_guard::token_bytes(&heap, 1, input)
        &&& heap.used() <= ordinary_initial_replay_charge()+64
        &&& 0 < crate::front_guard::line_limit(input, 0) <= input.len() <= 524288
        &&& a.segment == *old(segment) && a.segment.shaped()
        &&& old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0
        &&& old(h).stack@.len() == 0 && old(h).fuel == 499999777
    }),
    ensures final(segment).shaped(),
        out.is_ok() ==> ({
            let (counted, scan, receipt) = out.unwrap();
            let (ready, before) = receipt@;
            &&& ordinary_line_extends(trace, ready) && ready.0.len() >= 121
            &&& before.heap@ == old(h).heap@ && before.fuel == 499999768
            &&& ready.2.v.last().heaps.last().used() <= ordinary_initial_replay_charge()+64
            &&& ready.2.v.last().heaps.last().words().len() == 44
            &&& ready.0.last().slots == trace.0.last().slots.update(4, counted)
            &&& *final(count) == 1
            &&& counted.value == *final(count) && expansion::sourced(final(segment), counted)
            &&& ordinary_nonempty_line_scan_result(fs, compiler@, parse_at, row_at, sites, input,
                ready, expansion::lit(1), expansion::lit(0), seq![rows, names, index, counted.value],
                &before, final(h), final(segment), scan)
        }),
{
    hide(ordinary_line_fields_input);
    hide(ordinary_line_extends);
    hide(ordinary_line_fields_cost);
    let (counted, Ghost(ready)) = ordinary_first_row_count_model(h, segment, count, compiler, Ghost(input),
        Ghost(fs), Ghost(files), Ghost(parse_at), Ghost(sites), Ghost(trace))?;
    let zero = crate::control::literal(0);
    let source = crate::control::literal(1);
    let locals = [rows, names, index, counted.value];
    proof {
        let a = ready.0.last();
        crate::buffer_rules::replay_limits();
        assert(ready.0.len() >= 121) by { reveal(ordinary_line_fields_input); }
        assert(a.slots[0] == source && a.heap.handle(rows as int));
        assert(a.heap.balanced() && a.heap.size() <= crate::buffer_rules::HANDLE_LIMIT);
        assert(ordinary_line_fields_input(h, segment, fs, compiler@, sites.parse, ready, source.value, zero, input));
        ordinary_first_counted_row_arguments(a, rows, names, index, counted, locals@);
        assert(expansion::sourced(segment, a.slots[2]) && expansion::sourced(segment, a.slots[1]));
        assert(expansion::sourced(segment, a.slots[7]) && expansion::sourced(segment, a.slots[4]));
        let lf = crate::front_guard::line_limit(input, zero.value as int);
        let (ticks, cells, handles) = crate::front_guard::FieldTrace::ordinary_remaining(input, zero.value as int, lf, 0);
        assert(zero.value < lf && h.fuel >= ordinary_line_fields_cost(input, zero)+15);
        assert(h.fuel >= ordinary_line_fields_cost(input, zero)+ticks+15+(if handles > 0 { 15int } else { 0 }));
        assert(8*cells <= h.memory && a.heap.active()+cells <= 32_000_000);
        assert(ready.2.v.last().heaps.last().used()+cells <= crate::mode_transfer::quota());
        assert(a.heap.size()+1+handles <= crate::buffer_rules::HANDLE_LIMIT+1);
    }
    let ghost before = *h;
    proof {
        assert(ordinary_line_extends(trace, ready) && ready.0.len() >= 121);
        assert(before.heap@ == old(h).heap@ && before.fuel == 499999768);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, trace.0, trace.2);
        assert(ready.2.v.last().heaps == trace.2.v.last().heaps);
        assert(trace.2.v.last().heaps.last().words() == trace.0.last().heap.words());
        assert(ready.2.v.last().heaps.last().words().len() == 44);
        assert(ready.0.last().slots == trace.0.last().slots.update(4, counted));
        assert(counted.value == *count == 1 && expansion::sourced(segment, counted));
        assert(locals@ =~= seq![rows, names, index, counted.value]);
    }
    let scan = ordinary_nonempty_line_scan_model(h, segment, source, zero,
        locals, compiler, Ghost(input), Ghost(fs), Ghost(files), Ghost(parse_at), Ghost(line_at), Ghost(fields_at),
        Ghost(space_at), Ghost(row_at), Ghost(sites), Ghost(ready))?;
    proof {
        assert(expansion::sourced(segment, counted));
        assert(ordinary_nonempty_line_scan_result(fs, compiler@, parse_at, row_at, sites, input,
            ready, source, zero, seq![rows, names, index, counted.value], &before, h, segment, scan));
    }
    Ok((counted, scan, Ghost((ready, before))))
}

// The first row measures the originally empty table before the capacity branch.
#[verifier::spinoff_prover]
proof fn ordinary_first_row_capacity_start(
    fs: Seq<procedure::Function>, bytes: Seq<u8>, parse_at: render::Positions, row_at: render::Positions,
    sites: OrdinaryParseSites, input: Seq<u8>, trace: OrdinaryLineTrace, rows: u64, row_locals: Seq<u64>,
    before: &H, h: &H, segment: &crate::scalar_closure::ReplaySegment, scan: OrdinaryRowScan,
)
    requires 0 < crate::front_guard::line_limit(input, 0) <= input.len() <= 524288,
        before.fuel == 499999768,
        121 <= trace.0.len() && trace.0.last().slots.len() == 8,
        0 < rows < before.heap@.len() && before.heap@[rows as int]@.len() == 0,
        row_locals == values(seq![trace.0.last().slots[2], trace.0.last().slots[1],
            trace.0.last().slots[7], trace.0.last().slots[4]]),
        rows == trace.0.last().slots[2].value,
        scan.1 > 0,
        ordinary_nonempty_line_scan_result(fs, bytes, parse_at, row_at, sites, input, trace,
            expansion::lit(1), expansion::lit(0), row_locals, before, h, segment, scan),
    ensures ({
        let next = scan.3@.0.0;
        let a = next.0.last();
        &&& crate::front_guard::ordinary_after_second_mode(fs, bytes, next.0, next.1, 5, next.1.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, bytes, next.0, next.2)
        &&& 121 <= next.0.len() && next.0.len() == next.1.len()+1 && next.2.v.len() == next.0.len()
        &&& crate::front_guard::ordinary_row_limit_start(a, sites.row, 0)
        &&& scan.2 is Some && scan.2.unwrap().1 == 0
        &&& a.slots[1].value == rows && a.heap.words() == h.heap@ && a.heap.free() == h.memory
        &&& a.vm.fuel == h.fuel && a.segment == *segment && row_at.at[3].live
        &&& h.mode == 0 && h.table == 0 && h.fault == 0 && h.stack@.len() == 0 && h.fuel >= 7
    }),
{
    reveal(ordinary_nonempty_line_scan_result);
    let (table, _, actual, receipt, _) = scan;
    let (next, _, run, _) = receipt@.0;
    let j = next.0.len() as int-10;
    let child = next.0[j+6];
    let a = next.0.last();
    let slots = trace.0.last().slots.update(5, run.line.end.slots[1]).update(6, table);
    let args = crate::front_guard::ordinary_row_call_setup_words(slots);
    assert(args[1] == trace.0.last().slots[2]);
    assert(row_locals[0] == rows && child.slots[1] == args[1]);
    assert(a.slots[1] == child.slots[1]);
    assert(actual.unwrap().1 == 0 && a.slots[5] == expansion::lit(0));
    assert(rows < table.value <= h.heap@.len());
    assert(h.heap@.take(table.value as int)[rows as int] == before.heap@[rows as int]);
    assert(a.heap.handle(rows as int) && a.heap.words()[rows as int]@.len() == 0);
    assert(crate::front_guard::ordinary_row_limit_start(a, sites.row, 0));
    assert(121 <= next.0.len() && next.0.len() == next.1.len()+1 && next.2.v.len() == next.0.len());
    crate::front_guard::ordinary_parse_path_heap(fs, bytes, next.0, next.2);
    let lf = crate::front_guard::line_limit(input, 0);
    crate::front_guard::FieldTrace::ordinary_remaining_nonnegative(input, 0, lf, 0);
    assert(h.fuel >= 7);
}

// Continue the positive field-table branch through the original capacity decision.
#[verifier::spinoff_prover]
fn ordinary_first_row_capacity_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, scan: OrdinaryRowScan,
    compiler: &[u8], Ghost(input): Ghost<Seq<u8>>, Ghost(fs): Ghost<Seq<procedure::Function>>,
    Ghost(files): Ghost<render::Output>, Ghost(parse_at): Ghost<render::Positions>, Ghost(row_at): Ghost<render::Positions>,
    Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(trace): Ghost<OrdinaryLineTrace>, Ghost(before): Ghost<H>,
    Ghost(rows): Ghost<u64>, Ghost(locals): Ghost<Seq<u64>>,
) -> (out: Result<Ghost<OrdinaryLineTrace>, crate::scalar_closure::SealFault>)
    requires crate::front_guard::parse_write_code(fs, sites.row), procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.row as int].code@.len() <= usize::MAX && row_at.located(fs, compiler@, sites.row, files),
        0 < crate::front_guard::line_limit(input, 0) <= input.len() <= 524288,
        before.fuel == 499999768 && old(segment).shaped(),
        121 <= trace.0.len() && trace.0.last().slots.len() == 8,
        0 < rows < before.heap@.len() && before.heap@[rows as int]@.len() == 0,
        locals == values(seq![trace.0.last().slots[2], trace.0.last().slots[1],
            trace.0.last().slots[7], trace.0.last().slots[4]]), rows == trace.0.last().slots[2].value,
        scan.1 > 0,
        ordinary_nonempty_line_scan_result(fs, compiler@, parse_at, row_at, sites, input, trace,
            expansion::lit(1), expansion::lit(0), locals, &before, old(h), old(segment), scan),
    ensures final(segment).shaped() && old(h).env(final(h)) && final(h).heap@ == old(h).heap@,
        final(h).fault == 0 && final(h).stack@.len() == 0 && final(h).fuel+7 == old(h).fuel,
        out.is_ok() ==> ({
            let start = scan.3@.0.0;
            let next = out.unwrap()@;
            let a = next.0.last();
            &&& ordinary_line_extends(start, next)
            &&& next.0.len() == next.1.len()+1 && next.2.v.len() == next.0.len()
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, next.0, next.2)
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, next.0, next.1, 5, next.1.len() as int)
            &&& a.id == sites.row && row_at.at[12].live
            &&& a.vm.frame == (crate::control::ReplayFrame { pc: 12, ..start.0.last().vm.frame })
            &&& a.vm.frame.base == 0 && a.vm.stack.len() == 0 && a.vm.fuel == final(h).fuel
            &&& a.heap == start.0.last().heap
            &&& a.slots == start.0.last().slots && a.callers == start.0.last().callers
            &&& next.2.v.last().heaps == start.2.v.last().heaps && a.segment == *final(segment)
        }),
{
    proof {
        ordinary_first_row_capacity_start(fs, compiler@, parse_at, row_at, sites, input, trace,
            rows, locals, &before, h, segment, scan);
    }
    let (_, length) = scan.2.unwrap();
    let ghost start = scan.3@.0.0;
    let (_, Ghost(next)) = ordinary_row_limit_model(h, segment, length, compiler,
        Ghost(fs), Ghost(files), Ghost(row_at), Ghost(sites.row), Ghost(0nat), Ghost(start))?;
    Ok(Ghost(next))
}

// Read the operation field from the same table returned by fields_of.
#[verifier::spinoff_prover]
fn ordinary_first_row_operation_field(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, scan: OrdinaryRowScan,
    compiler: &[u8], Ghost(input): Ghost<Seq<u8>>, Ghost(fs): Ghost<Seq<procedure::Function>>,
    Ghost(files): Ghost<render::Output>, Ghost(parse_at): Ghost<render::Positions>, Ghost(row_at): Ghost<render::Positions>,
    Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(trace): Ghost<OrdinaryLineTrace>, Ghost(before): Ghost<H>,
    Ghost(rows): Ghost<u64>, Ghost(locals): Ghost<Seq<u64>>,
) -> (out: Result<(u64, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        crate::front_guard::parse_write_code(fs, sites.row), procedure::valid_program(fs, procedure::PRIMITIVES@),
        sites.row < fs.len(),
        crate::front_guard::operation_site(fs[sites.row as int].code@),
        fs[sites.row as int].code@.len() <= usize::MAX && row_at.located(fs, compiler@, sites.row, files),
        0 < crate::front_guard::line_limit(input, 0) <= input.len() <= 524288,
        before.fuel == 499999768 && before.heap@.len() == 44 && old(segment).shaped(),
        121 <= trace.0.len() && trace.0.last().slots.len() == 8,
        0 < rows < before.heap@.len() && before.heap@[rows as int]@.len() == 0,
        locals == values(seq![trace.0.last().slots[2], trace.0.last().slots[1],
            trace.0.last().slots[7], trace.0.last().slots[4]]), rows == trace.0.last().slots[2].value,
        trace.0.last().slots[0] == expansion::lit(1) && trace.0.last().slots[3] == expansion::lit(0),
        scan.1 > 0,
        ordinary_nonempty_line_scan_result(fs, compiler@, parse_at, row_at, sites, input, trace,
            expansion::lit(1), expansion::lit(0), locals, &before, old(h), old(segment), scan),
    ensures out.is_ok() ==> ({
        let (field, view) = out.unwrap();
        let (w, o, path) = view@;
        let a = w.last();
        let run = scan.3@.0.2;
        &&& ordinary_line_extends(scan.3@.0.0, view@)
        &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
        &&& a.id == sites.row && row_at.at[17].live
        &&& a.vm.frame == (crate::control::ReplayFrame { pc: 17, base: 0, depth: 4 })
        &&& a.slots.len() == 24
        &&& a.vm.stack == seq![a.slots[2], a.slots[3], expansion::lit(field)]
        &&& a.slots[2] == trace.0.last().slots[1]
        &&& a.slots[3] == trace.0.last().slots[7]
        &&& field > scan.0.value && a.slots[4] == trace.0.last().slots[4]
        &&& final(h).stack@ == values(a.vm.stack) && a.vm.fuel == final(h).fuel
        &&& a.heap.words() == final(h).heap@ && a.heap.free() == final(h).memory
        &&& a.heap.balanced()
        &&& a.segment == *final(segment) && final(segment).shaped()
        &&& ordinary_launch_names(trace.2, before.heap@) ==> {
            &&& ordinary_launch_names(path, final(h).heap@)
            &&& crate::front_guard::op_names_table(path.v.last().heaps.last(), 7)
        }
        &&& final(h).heap@ == old(h).heap@ && old(h).env(final(h))
        &&& final(h).fault == 0 && final(h).fuel + 15 == old(h).fuel
        &&& run.log.len() == scan.1 <= 5
        &&& crate::front_guard::scan_cost(input, 0, &trace.2.v.last().heaps.last(), run)
        &&& path.v.last().heaps.last() == run.heap.last()
        &&& crate::front_guard::token_bytes(&path.v.last().heaps.last(), field,
            crate::front_guard::source_field(input, 0, 0nat))
    }),
{
    reveal(ordinary_nonempty_line_scan_result);
    let ghost table = scan.0;
    let ghost ((start, _, run, _), _) = scan.3@;
    let ghost field_bytes = crate::front_guard::source_field(input, 0, 0nat);
    let ghost field_heap = run.heap.last();
    let ghost initial = *h;
    let ghost read_words = start.0.last().slots;
    let (actual, _) = scan.2.unwrap();
    let operands = [actual[2], actual[3], actual[0]];
    proof {
        let lf = crate::front_guard::line_limit(input, 0);
        crate::front_guard::FieldTrace::ordinary_remaining_nonnegative(input, 0, lf, 0);
        assert(initial.fuel >= 15);
        let frame = values(trace.0.last().slots);
        let call = start.0.len() as int-5;
        let child = start.0[call+1];
        assert(child.slots[2] == trace.0.last().slots[1] && read_words[2] == child.slots[2]);
        assert(read_words[3] == trace.0.last().slots[7]);
        crate::front_guard::source_fields(fs, sites.parse, sites.line, sites.fields, sites.row,
            frame, input, 0, 1, table.value, &trace.2.v.last().heaps.last(), run);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, start.0, start.2);
        assert(read_words[0] == table && 0 < field_heap.words()[table.value as int]@.len());
        assert(operands@ =~= values(seq![read_words[2], read_words[3], read_words[0]]));
        assert(crate::front_guard::token_bytes(&field_heap, field_heap.words()[table.value as int]@[0], field_bytes));
    }
    let Ghost(ready) = ordinary_first_row_capacity_model(h, segment, scan, compiler,
        Ghost(input), Ghost(fs), Ghost(files), Ghost(parse_at), Ghost(row_at), Ghost(sites),
        Ghost(trace), Ghost(before), Ghost(rows), Ghost(locals))?;
    proof {
        let a = ready.0.last();
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, ready.0, ready.2);
        assert(a.slots == read_words && a.heap.words() == h.heap@);
        assert(a.heap.free() == initial.memory && a.heap.free() == h.memory);
        assert(ready.2.v.last().heaps.last() == field_heap);
        assert(!crate::buffer_rules::is_stream_spec(0, table.value));
        assert(crate::front_guard::ordinary_row_first_field_start(a, sites.row));
    }
    let (field, Ghost(selected)) = ordinary_row_first_field_model(h, operands, compiler, Ghost(fs),
        Ghost(files), Ghost(row_at), Ghost(sites.row), Ghost(ready), Ghost(field_bytes));
    proof {
        ordinary_line_chain(start, ready, selected);
        assert(selected.2.v.last().heaps.last() == field_heap);
        if ordinary_launch_names(trace.2, before.heap@) {
            assert(ordinary_line_extends(trace, start));
            ordinary_line_chain(trace, start, selected);
            assert(h.heap@.take(table.value as int) == before.heap@);
            ordinary_scanned_names_at_operation(fs, compiler@, trace, selected, before.heap@, h.heap@, table.value);
        }
        assert(field == field_heap.words()[table.value as int]@[0] && field > table.value);
    }
    Ok((field, Ghost(selected)))
}

// The same scanned heap reaches either missing-operation branch. Its original
// first-line debit leaves room for the diagnostic with count equal to one.
#[verifier::spinoff_prover]
proof fn ordinary_first_row_diagnostic_allowance(
    fs: Seq<procedure::Function>, bytes: Seq<u8>, input: Seq<u8>, ready: OrdinaryLineTrace,
    run: crate::front_guard::FieldTrace, resumed: OrdinaryLineTrace, h: &H,
)
    requires 0 < crate::front_guard::line_limit(input, 0) <= input.len() <= 524288,
        crate::front_guard::mode_zero_parse_prefix(fs, bytes, resumed.0, resumed.2),
        resumed.2.v.len() == resumed.0.len(),
        ({
            let before = ready.2.v.last().heaps.last();
            let point = resumed.0.last();
            let limit = crate::front_guard::line_limit(input, 0);
            let (ticks, _, _) = crate::front_guard::FieldTrace::ordinary_remaining(input, 0, limit, 0);
            &&& before.used() <= ordinary_initial_replay_charge()+64 && before.words().len() == 44
            &&& crate::front_guard::scan_cost(input, 0, &before, run) && run.log.len() <= 5
            &&& run.heap.last() == resumed.2.v.last().heaps.last()
            &&& point.vm.frame.pc == 22 && point.slots.len() == 24 && point.slots[4].value == 1
            &&& point.heap.words() == h.heap@ && point.heap.free() == h.memory && point.vm.fuel == h.fuel
            &&& h.fault == 0 && h.stack@.len() == 0
            &&& h.fuel + ordinary_line_fields_cost(input, expansion::lit(0)) + ticks + 144 >= 499999768
        }),
    ensures ({
        let heap = resumed.2.v.last().heaps.last();
        let point = resumed.0.last();
        &&& heap.used() <= 1574013 && h.heap@.len() == 45+run.log.len() <= 50
        &&& heap.used()+17 <= crate::mode_transfer::quota()
        &&& heap.used()+36 <= crate::mode_transfer::quota()
        &&& point.heap.active()+36 <= 32_000_000
        &&& 6 <= point.heap.size() && point.heap.size()+2 <= crate::buffer_rules::HANDLE_LIMIT+1
        &&& h.admissible() && h.memory >= 136 && h.memory >= 288 && h.fuel >= 439181239 && h.fuel >= 17
        &&& crate::business_render::decimal(point.slots[4].value) == seq![49u8]
    }),
{
    crate::front_guard::ordinary_parse_path_heap(fs, bytes, resumed.0, resumed.2);
    crate::buffer_rules::byte_units();
    let before = ready.2.v.last().heaps.last();
    let heap = resumed.2.v.last().heaps.last();
    let point = resumed.0.last();
    let fields = run.log.len();
    assert(before.used() <= 1049720);
    assert(run.bytes(fields) <= input.len());
    assert(heap.used() <= 1574013 && heap.active() <= heap.used());
    assert(h.heap@.len() == 45+fields <= 50);
    assert(crate::mode_heap::covered(&heap, &point.heap));
    assert(256_000_000 - h.memory <= 8 * heap.used());
    assert(h.memory >= 243407896);

    let limit = crate::front_guard::line_limit(input, 0);
    crate::front_guard::FieldTrace::ordinary_remaining_nonnegative(input, 0, limit, 0);
    assert(ordinary_line_fields_cost(input, expansion::lit(0)) <= 30*limit+31);
    assert(h.fuel >= 439181239);
    assert(crate::business_render::decimal(1) == seq![49u8]);
}

type NativeOrdinaryFirstLine = (crate::scalar_closure::ReplaySegment, ReplayWord, OrdinaryRowScan,
    Ghost<(OrdinaryLineTrace, H, render::Positions)>);

// Use the admitted native PC13 state as the actual first nonempty line's caller.
#[verifier::spinoff_prover]
fn ordinary_first_line_from_native_guard(
    h: &mut H, entered: NativeOrdinaryGuarded, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(root): Ghost<crate::procedure::ReplayStart>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(input): Ghost<Seq<u8>>,
) -> (out: Result<NativeOrdinaryFirstLine, crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        crate::front_guard::parse_write_code(fs, sites.row), procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX && fs[sites.row as int].code@.len() <= usize::MAX,
        ordinary_native_guarded(fs, compiler@, files, root, sites.parse, input, old(h), entered),
        !entered.2 && 0 < crate::front_guard::line_limit(input, 0),
    ensures out.is_ok() ==> ({
        let (segment, counted, scan, view) = out.unwrap();
        let (ready, before, row_at) = view@;
        let (admitted, parse_at, _) = entered.3@;
        &&& ordinary_line_extends(admitted, ready) && ready.0.len() >= 121
        &&& ordinary_launch_names(ready.2, before.heap@)
        &&& before.fuel == 499999768 && before.heap@ == old(h).heap@
        &&& ready.2.v.last().heaps.last().used() <= ordinary_initial_replay_charge()+64
        &&& ready.2.v.last().heaps.last().words().len() == 44
        &&& before.heap@[42]@.len() == 0 && counted.value == 1 && expansion::sourced(&segment, counted)
        &&& before.heap@[43]@.len() == 64
        &&& before.heap@[43]@ == ordinary_index_cells(fs, compiler@, sites.parse)
        &&& ready.0.last().slots == admitted.0.last().slots.update(4, counted)
        &&& row_at.located(fs, compiler@, sites.row, files) && segment.shaped()
        &&& ordinary_nonempty_line_scan_result(fs, compiler@, parse_at, row_at, sites, input,
            ready, expansion::lit(1), expansion::lit(0), seq![42u64, 7u64, 43u64, counted.value],
            &before, final(h), &segment, scan)
    }),
{
    reveal(ordinary_native_guarded);
    let (mut segment, handles, _, Ghost(entry)) = entered;
    let ghost (trace, parse_at, _) = entry;
    let ghost space = crate::front_guard::ordinary_field_space_id(fs, sites.fields);
    proof {
        crate::front_guard::ordinary_parse_count_code(fs, sites.parse, sites.line, sites.fields, sites.row);
        crate::front_guard::ordinary_row_call_setup_code(fs, sites.parse, sites.line, sites.fields, sites.row);
        crate::front_guard::ordinary_field_space_code(fs, sites.parse, sites.line, sites.fields, sites.row);
        assert(render::has_positions(fs, compiler@, files, sites.line));
        assert(render::has_positions(fs, compiler@, files, sites.fields));
        assert(render::has_positions(fs, compiler@, files, space));
        assert(render::has_positions(fs, compiler@, files, sites.row));
        assert(trace.0.last().heap.handle(42));
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, trace.0, trace.2);
        crate::front_guard::ordinary_line_limit_step(input, 0);
        assert(!crate::buffer_rules::is_stream_spec(0, handles[0]));
    }
    let ghost line_at = choose |p: render::Positions| #[trigger] p.located(fs, compiler@, sites.line, files);
    let ghost fields_at = choose |p: render::Positions| #[trigger] p.located(fs, compiler@, sites.fields, files);
    let ghost space_at = choose |p: render::Positions| #[trigger] p.located(fs, compiler@, space, files);
    let ghost row_at = choose |p: render::Positions| #[trigger] p.located(fs, compiler@, sites.row, files);
    let mut count = 0;
    let (counted, scan, Ghost(receipt)) = ordinary_first_counted_row_model(h, &mut segment, &mut count,
        handles[0], 7, handles[1], compiler, Ghost(input), Ghost(fs), Ghost(files), Ghost(parse_at), Ghost(line_at),
        Ghost(fields_at), Ghost(space_at), Ghost(row_at), Ghost(sites), Ghost(trace))?;
    let ghost (ready, before) = receipt;
    proof { ordinary_launch_names_keep(trace.2, ready.2, old(h).heap@, before.heap@); }
    Ok((segment, counted, scan, Ghost((ready, before, row_at))))
}

type NativeOrdinaryFirstLf = (crate::scalar_closure::ReplaySegment, bool, ReplayWord, ReplayWord,
    Ghost<(OrdinaryLineTrace, crate::front_guard::LineScan, render::Positions)>);

// Consume the initial empty physical line on the admitted native receiver.
#[verifier::spinoff_prover]
fn ordinary_first_lf_from_native_guard(
    h: &mut H, entered: NativeOrdinaryGuarded, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(root): Ghost<crate::procedure::ReplayStart>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(input): Ghost<Seq<u8>>,
) -> (out: Result<NativeOrdinaryFirstLf, crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@), fs[sites.parse as int].code@.len() <= usize::MAX,
        ordinary_native_guarded(fs, compiler@, files, root, sites.parse, input, old(h), entered),
        0 < input.len() && input[0] == 10,
    ensures old(h).env(final(h)) && final(h).fault == 0,
        out.is_ok() ==> ({
            let (segment, at_end, current, counted, view) = out.unwrap();
            let (resumed, scan, parse_at) = view@;
            let (admitted, original_at, _) = entered.3@;
            let a = admitted.0.last();
            let b = resumed.0.last();
            &&& parse_at == original_at && ordinary_line_extends(admitted, resumed)
            &&& resumed.0.len() == resumed.1.len()+1 && resumed.2.v.len() == resumed.0.len()
            &&& resumed.2.seg.len() == resumed.0.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, resumed.0, resumed.1, 5, resumed.1.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, resumed.0, resumed.2)
            &&& scan.passes.len() == 1 && scan.end.slots[1].value == 0
            &&& counted.value == 1 && current.value == 1 && at_end == (input.len() == 1)
            &&& b.id == sites.parse && b.vm.frame == (crate::control::ReplayFrame {
                pc: if at_end { 43 } else { 13 }, ..a.vm.frame })
            &&& b.callers == a.callers
            &&& b.slots == a.slots.update(3, current).update(4, counted)
                .update(5, scan.end.slots[1]).update(6, expansion::lit(44))
            &&& b.segment == segment && resumed.2.seg.last() == segment && segment.shaped()
            &&& expansion::sourced(&segment, current) && expansion::sourced(&segment, counted)
            &&& b.heap.kind() == 0 && b.heap.valid() && b.heap.balanced()
            &&& b.heap.words() == final(h).heap@ && b.heap.free() == final(h).memory
            &&& old(h).empty_added(final(h)) && final(h).heap@[42]@.len() == 0
            &&& b.vm.fuel == final(h).fuel && final(h).fuel == 499999690
            &&& b.vm.stack.len() == 0 && final(h).stack@.len() == 0
            &&& (if at_end { parse_at.at[43].live } else { parse_at.at[13].live })
        }),
{
    reveal(ordinary_native_guarded);
    let (mut segment, _, _, Ghost(entry)) = entered;
    let ghost (trace, parse_at, _) = entry;
    proof {
        crate::front_guard::ordinary_parse_count_code(fs, sites.parse, sites.line, sites.fields, sites.row);
        crate::front_guard::ordinary_zero_fields_code(fs, sites.parse, sites.line, sites.fields, sites.row);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, trace.0, trace.2);
        crate::buffer_rules::replay_limits();
        assert(render::has_positions(fs, compiler@, files, sites.line));
        assert(render::has_positions(fs, compiler@, files, sites.fields));
        assert(h.heap@.len() == 44);
    }
    let ghost line_at = choose |p: render::Positions| #[trigger] p.located(fs, compiler@, sites.line, files);
    let ghost fields_at = choose |p: render::Positions| #[trigger] p.located(fs, compiler@, sites.fields, files);
    let zero = crate::control::literal(0);
    let mut count = 0;
    let mut cursor = 0;
    let (at_end, current, counted, Ghost(view)) = ordinary_counted_empty_visit_model(
        h, &mut segment, &mut count, zero, &mut cursor, zero, compiler, Ghost(input),
        Ghost(fs), Ghost(files), Ghost(parse_at), Ghost(line_at), Ghost(fields_at), Ghost(sites), Ghost(trace))?;
    let ghost (resumed, scan) = view;
    Ok((segment, at_end, current, counted, Ghost((resumed, scan, parse_at))))
}

enum NativeOrdinaryFirstVisit {
    Rejected(NativeOrdinaryEmptyRejection),
    Lf(NativeOrdinaryFirstLf),
    NoFields(NativeOrdinaryNoFields),
    Operation(NativeOrdinaryFirstOperation),
    WidthEntry(NativeOrdinaryWidthEntry),
    UnknownArguments(NativeOrdinaryUnknownPrefix),
    UnknownCall(NativeOrdinaryUnknownCall),
    UnknownTerminal(NativeOrdinaryUnknownTerminal),
}

type NativeOrdinaryEmptyRejection = (u64, crate::scalar_closure::ReplaySegment,
    Ghost<(OrdinaryLineTrace, OrdinaryLineTrace)>);

type NativeOrdinaryNoFields = (crate::scalar_closure::ReplaySegment, bool, ReplayWord, ReplayWord,
    Ghost<(OrdinaryLineTrace, render::Positions)>);

type NativeOrdinaryFirstOperation = (crate::scalar_closure::ReplaySegment, u64, u64, ReplayWord,
    Option<(u64, bool)>, ReplayWord, Ghost<(OrdinaryLineTrace, render::Positions)>);

type NativeOrdinaryWidthEntry = (crate::scalar_closure::ReplaySegment, ReplayWord,
    Ghost<(OrdinaryLineTrace, OrdinaryLineTrace, render::Positions, render::Positions)>);

spec fn ordinary_index_cells(fs: Seq<procedure::Function>, bytes: Seq<u8>, parse: usize) -> Seq<u64> {
    let payload = crate::front_guard::lookup_index_payload(fs, bytes, parse);
    Seq::new(payload.len(), |i: int| payload[i] as u64)
}

#[verifier::opaque]
spec fn ordinary_native_first_visit(
    fs: Seq<procedure::Function>, bytes: Seq<u8>, files: render::Output, root: crate::procedure::ReplayStart,
    sites: OrdinaryParseSites, input: Seq<u8>, h: &H, visit: NativeOrdinaryFirstVisit,
) -> bool {
    match visit {
        NativeOrdinaryFirstVisit::Rejected((handle, segment, view)) => {
            let (guard, (turns, answers, path)) = view@;
            let last = path.v.len()-1;
            &&& input.len() == 0 && path.start == root && path.budget == 500_000_000
            &&& path.v.len() == 147 && path.seg.len() == path.v.len()
            &&& turns.len() == 148 && answers.len() == 147
            &&& crate::front_guard::mode_zero_parse_prefix(fs, bytes, turns, path)
            &&& path.v[last].active.id == sites.parse && path.v[last].active.vm.frame.pc == 48
            &&& crate::front_guard::ordinary_rows_diagnostic_receipt(
                fs, bytes, guard.0, guard.1, guard.2, view@.1, handle,
                turns[last].vm.fuel as u64, h.fuel, turns.last().heap)
            &&& path.seg.last() == segment && segment.shaped()
            &&& h.mode == 0 && h.table == 0 && h.fault == 23
            &&& h.fuel == 499999762 && h.stack@.len() == 0 && h.pending@ == crate::front_guard::NO_ROWS@
            &&& turns.last().heap.words() == h.heap@ && turns.last().heap.free() == h.memory
            &&& forall |next: RowPoint| !(#[trigger] path.v[last].vm_step(fs, bytes, next))
        },
        NativeOrdinaryFirstVisit::Lf((segment, at_end, current, counted, view)) => {
            let (resumed, scan, parse_at) = view@;
            let a = resumed.0.last();
            &&& 0 < input.len() <= 524288 && input[0] == 10
            &&& parse_at.located(fs, bytes, sites.parse, files)
            &&& at_end == (input.len() == 1) && current.value == 1 && counted.value == 1
            &&& resumed.2.start == root && resumed.2.budget == 500_000_000
            &&& resumed.0.len() == resumed.1.len()+1 && resumed.2.v.len() == resumed.0.len()
            &&& resumed.2.seg.len() == resumed.0.len()
            &&& crate::front_guard::mode_zero_parse_prefix(fs, bytes, resumed.0, resumed.2)
            &&& crate::front_guard::ordinary_after_second_mode(fs, bytes, resumed.0, resumed.1, 5, resumed.1.len() as int)
            &&& a.id == sites.parse && a.vm.frame == (crate::control::ReplayFrame {
                pc: if at_end { 43 } else { 13 }, base: 0, depth: 3 })
            &&& a.slots[3] == current && a.slots[4] == counted && a.slots[5] == scan.end.slots[1]
            &&& scan.passes.len() == 1 && scan.end.slots[1].value == 0
            &&& a.segment == segment && segment.shaped()
            &&& expansion::sourced(&segment, current) && expansion::sourced(&segment, counted)
            &&& a.heap.words() == h.heap@ && a.heap.free() == h.memory
            &&& a.vm.fuel == h.fuel && h.fuel == 499999690
            &&& h.mode == 0 && h.table == 0 && h.fault == 0 && h.stack@.len() == 0
            &&& (if at_end { parse_at.at[43].live } else { parse_at.at[13].live })
        },
        NativeOrdinaryFirstVisit::NoFields((segment, at_end, current, counted, view)) => {
            let (resumed, parse_at) = view@;
            let (w, o, path) = resumed;
            let a = w.last();
            let limit = crate::front_guard::line_limit(input, 0);
            let (ticks, _, _) = crate::front_guard::FieldTrace::ordinary_remaining(input, 0, limit, 0);
            &&& 0 < limit <= input.len() <= 524288 && current.value == limit+1 && counted.value == 1
            &&& at_end == (current.value >= input.len())
            &&& parse_at.located(fs, bytes, sites.parse, files)
            &&& path.start == root && path.budget == 500_000_000
            &&& w.len() == o.len()+1 && path.v.len() == w.len() && path.seg.len() == w.len()
            &&& crate::front_guard::mode_zero_parse_prefix(fs, bytes, w, path)
            &&& crate::front_guard::ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int)
            &&& a.id == sites.parse && a.vm.frame == (crate::control::ReplayFrame {
                pc: if at_end { 43 } else { 13 }, base: 0, depth: 3 })
            &&& a.slots[3] == current && a.slots[4] == counted && a.slots[5].value == limit
            &&& a.segment == segment && segment.shaped()
            &&& expansion::sourced(&segment, current) && expansion::sourced(&segment, counted)
            &&& a.heap.words() == h.heap@ && a.heap.free() == h.memory
            &&& a.vm.fuel == h.fuel && h.mode == 0 && h.table == 0 && h.fault == 0 && h.stack@.len() == 0
            &&& h.fuel + 40 + ordinary_line_fields_cost(input, expansion::lit(0)) + ticks == 499999768
            &&& (if at_end { parse_at.at[43].live } else { parse_at.at[13].live })
        },
        NativeOrdinaryFirstVisit::UnknownArguments((segment, handle, line, view)) => {
            let (origin, trace, pos) = view@;
            let a = origin.0.last();
            let b = trace.0.last();
            &&& 0 < input.len() <= 524288 && line == 1
            &&& ordinary_line_extends(origin, trace) && trace.0.len() == origin.0.len()+2
            &&& 121 <= trace.0.len() && trace.0.len() == trace.1.len()+1 && trace.2.v.len() == trace.0.len()
            &&& crate::front_guard::mode_zero_parse_prefix(fs, bytes, trace.0, trace.2)
            &&& crate::front_guard::ordinary_after_second_mode(fs, bytes, trace.0, trace.1, 5, trace.1.len() as int)
            &&& trace.2.start == root && trace.2.budget == 500_000_000
            &&& a.id == sites.row && a.vm.frame.pc == 22 && a.slots[6].value == 0
            &&& b.id == a.id && b.vm.frame == (crate::control::ReplayFrame { pc: 24, ..a.vm.frame })
            &&& b.vm.frame.base == 0 && b.vm.frame.depth == 4
            &&& b.slots == a.slots && b.slots.len() == 24 && b.slots[4].value == line
            &&& b.callers == a.callers && b.vm.stack == seq![expansion::lit(handle), a.slots[4]]
            &&& a.segment == segment && b.segment == segment && segment.shaped()
            &&& pos.located(fs, bytes, sites.row, files) && pos.at[24].live
            &&& h.stack@ == seq![handle, line] && h.fault == 0 && h.mode == 0 && h.table == 0
            &&& b.vm.fuel == h.fuel && h.fuel+2 == a.vm.fuel && h.fuel >= 15
            &&& b.heap.words() == h.heap@ && b.heap.free() == h.memory && b.heap.balanced() && h.memory >= 152
            &&& 6 <= handle < h.heap@.len() <= 51
            &&& trace.2.v.last().heaps.last().used()+19 <= crate::mode_transfer::quota()
            &&& crate::front_guard::token_bytes(&trace.2.v.last().heaps.last(), handle, crate::front_guard::UNKNOWN@)
        },
        NativeOrdinaryFirstVisit::UnknownCall((segment, args, view)) => {
            let (origin, trace, parent, child) = view@;
            let a = origin.0.last();
            let b = trace.0.last();
            &&& 0 < input.len() <= 524288 && args@[1] == 1
            &&& ordinary_line_extends(origin, trace) && trace.0.len() == origin.0.len()+1
            &&& 121 <= origin.0.len() && 121 <= trace.0.len() && trace.0.len() == trace.1.len()+1
            &&& trace.2.v.len() == trace.0.len() && trace.2.seg.len() == trace.0.len()
            &&& crate::front_guard::mode_zero_parse_prefix(fs, bytes, trace.0, trace.2)
            &&& crate::front_guard::ordinary_after_second_mode(fs, bytes, trace.0, trace.1, 5, trace.1.len() as int)
            &&& trace.2.start == root && trace.2.budget == 500_000_000
            &&& a.id == sites.row && a.vm.frame.pc == 24 && a.vm.frame.base == 0 && a.vm.frame.depth == 4
            &&& a.slots.len() == 24 && a.slots[4].value == args@[1] && a.slots[6].value == 0
            &&& a.vm.stack == seq![expansion::lit(args@[0]), a.slots[4]]
            &&& a.id < fs.len() && 25 < fs[a.id as int].code@.len()
            &&& fs[a.id as int].code@[24].kind == Kind::Call(b.id)
            &&& fs[a.id as int].code@[25].kind == Kind::Op(23)
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 0, base: 0, depth: 5 })
            &&& b.slots == a.vm.stack && b.vm.stack.len() == 0
            &&& b.callers == a.callers.push(crate::front_guard::Waiting { id: a.id, vm: a.vm, slots: a.slots })
            &&& parent.located(fs, bytes, a.id, files) && parent.at[25].live
            &&& child.located(fs, bytes, b.id, files) && child.at[0].live
            &&& origin.2.v.last().call(fs, trace.2.v.last())
            &&& a.segment == segment && b.segment == segment && segment.shaped()
            &&& b.heap == a.heap && b.heap.balanced() && trace.2.v.last().heaps == origin.2.v.last().heaps
            &&& h.stack@.len() == 0 && h.fault == 0 && h.mode == 0 && h.table == 0
            &&& b.vm.fuel == h.fuel && h.fuel+2 == a.vm.fuel && h.fuel >= 13
            &&& b.heap.words() == h.heap@ && b.heap.free() == h.memory && h.memory >= 152
            &&& 6 <= args@[0] < h.heap@.len() <= 51
            &&& trace.2.v.last().heaps.last().used()+19 <= crate::mode_transfer::quota()
            &&& crate::front_guard::token_bytes(&trace.2.v.last().heaps.last(), args@[0], crate::front_guard::UNKNOWN@)
        },
        NativeOrdinaryFirstVisit::UnknownTerminal((segment, handle, view)) => {
            let (origin, (w, o, path), parent) = view@;
            let i = path.v.len()-1;
            let actual = path.v.last();
            let a = origin.0.last();
            let b = w.last();
            &&& 0 < input.len() <= 524288 && path.start == root && path.budget == 500_000_000
            &&& path.v.len() == origin.0.len()+9 && path.seg.len() == path.v.len()
            &&& w.len() == path.v.len()+1 && o.len()+1 == w.len()
            &&& crate::front_guard::mode_zero_parse_prefix(fs, bytes, w, path)
            &&& w.take(origin.0.len() as int) == origin.0 && o.take(origin.1.len() as int) == origin.1
            &&& path.v.take(origin.2.v.len() as int) == origin.2.v
            &&& path.seg.take(origin.2.seg.len() as int) == origin.2.seg
            &&& a.id == sites.row && a.vm.frame.pc == 24 && a.slots[4].value == 1
            &&& a.vm.stack == seq![expansion::lit(handle), a.slots[4]]
            &&& actual.active.id == sites.row
            &&& actual.active.vm.frame == (crate::control::ReplayFrame { pc: 25, ..a.vm.frame })
            &&& actual.active.slots == a.slots && actual.active.vm.stack == seq![expansion::lit(handle)]
            &&& parent.located(fs, bytes, sites.row, files) && parent.at[25].live
            &&& h.fault == 23 && h.mode == 0 && h.table == 0 && h.stack@.len() == 0
            &&& h.fuel+15 == a.vm.fuel && actual.active.vm.fuel == h.fuel+2 && b.vm.fuel == h.fuel
            &&& b.heap.words() == h.heap@ && b.heap.free() == h.memory && path.seg[i] == segment
            &&& h.pending@ == crate::front_guard::UNKNOWN@ + crate::front_guard::ON_LINE@ + seq![49u8]
            &&& o.last().told == crate::front_guard::Answer::Failed(expansion::lit(handle))
            &&& forall |next: RowPoint| !(#[trigger] actual.vm_step(fs, bytes, next))
        },
        NativeOrdinaryFirstVisit::WidthEntry((segment, operation, view)) => {
            let (origin, next, parent, child) = view@;
            let (w, o, path) = next;
            let a = origin.0.last();
            let saved = w[origin.0.len() as int];
            let b = w.last();
            &&& 1 <= operation.value <= 33 && expansion::sourced(&segment, operation)
            &&& origin.2.start == root && path.start == root && path.budget == 500_000_000
            &&& ordinary_line_extends(origin, next)
            &&& w.len() == origin.0.len()+2 && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, bytes, w, path)
            &&& a.id == sites.row && a.vm.frame.pc == 27 && a.slots[6] == operation
            &&& a.slots.len() == 24 && a.vm.frame.base == 0
            &&& saved == (ModeMachine { vm: saved.vm, ..a })
            &&& saved.vm.frame == (crate::control::ReplayFrame { pc: 28, ..a.vm.frame })
            &&& saved.vm.stack == seq![operation] && saved.vm.fuel == b.vm.fuel+1
            &&& fs[sites.row as int].code@[28].kind == Kind::Call(b.id)
            &&& fs[sites.row as int].code@[29].kind == Kind::Local(crate::control::Local::Set(7))
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 0, base: 0, depth: 5 })
            &&& b.vm.stack.len() == 0 && b.slots == seq![operation]
            &&& b.callers == a.callers.push(crate::front_guard::Waiting {
                id: sites.row, vm: saved.vm, slots: a.slots })
            &&& b.vm.fuel == h.fuel && b.vm.fuel+2 == a.vm.fuel
            &&& h.fuel >= 439181237 && w.len() >= 122
            &&& parent.located(fs, bytes, sites.row, files) && parent.at[28].live
            &&& child.located(fs, bytes, b.id, files) && child.at[0].live
            &&& path.v[origin.0.len() as int].call(fs, path.v.last())
            &&& path.v.last().heaps == origin.2.v.last().heaps
            &&& b.heap == a.heap && b.files == a.files && b.segment == segment && segment.shaped()
            &&& path.seg.last() == segment
            &&& b.heap.words() == h.heap@ && b.heap.free() == h.memory
            &&& h.mode == 0 && h.table == 0 && h.fault == 0 && h.stack@.len() == 0
        },
        NativeOrdinaryFirstVisit::Operation((segment, field, length, operation, comparison, counted, view)) => {
            let ((w, o, path), row_at) = view@;
            let a = w.last();
            let short = length < 2;
            let compared = comparison.is_some();
            let same = compared && comparison.unwrap().1;
            let indexed = if compared { w[w.len()-(if same { 19nat } else { 20nat })] } else { w[w.len()-11] };
            let next_pc = if operation.value == 0 { 22usize } else { 27usize };
            let first = crate::front_guard::source_field(input, 0, 0nat);
            let limit = crate::front_guard::line_limit(input, 0);
            let (ticks, _, _) = crate::front_guard::FieldTrace::ordinary_remaining(input, 0, limit, 0);
            &&& 0 < limit <= input.len() <= 524288
            &&& path.start == root && path.budget == 500_000_000
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::mode_zero_parse_prefix(fs, bytes, w, path)
            &&& crate::front_guard::ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int)
            &&& row_at.located(fs, bytes, sites.row, files) && counted.value == 1
            &&& crate::front_guard::token_bytes(&path.v.last().heaps.last(), field, first)
            &&& length == first.len() && (short ==> !compared)
            &&& operation.value <= 33 && expansion::sourced(&segment, operation)
            &&& (!same ==> operation == expansion::lit(0))
            &&& a.heap.words() == h.heap@ && a.heap.free() == h.memory
            &&& a.segment == segment && segment.shaped() && a.vm.fuel == h.fuel
            &&& h.mode == 0 && h.table == 0 && h.fault == 0 && h.stack@.len() == 0
            &&& h.fuel + 60 + (if short { 11int } else if !compared { 67 } else { 84 })
                + ordinary_line_fields_cost(input, expansion::lit(0))
                + ticks == 499999768
            &&& a.id == sites.row && a.vm.frame.pc == next_pc && row_at.at[next_pc as int].live
            &&& a.slots[4] == counted && a.slots[6] == operation && a.vm.stack.len() == 0
            &&& a.vm.frame.base == 0 && a.vm.frame.depth == 4 && a.slots.len() == 24
            &&& h.fuel >= 439181239
            &&& (operation.value == 0 ==> ({
                &&& a.heap.balanced() && a.heap.size() <= 50
                &&& path.v.last().heaps.last().used()+36 <= crate::mode_transfer::quota()
                &&& h.memory >= 288 && h.fuel >= 17
            }))
            &&& (compared ==> ({
                let (name, same) = comparison.unwrap();
                &&& 1 <= indexed.slots[5].value <= 33
                &&& (same ==> operation == indexed.slots[5])
                &&& crate::front_guard::token_bytes(&path.v.last().heaps.last(), name,
                    crate::business_verdict::names()[(indexed.slots[5].value-1) as int])
                &&& same == (h.heap@[name as int]@ == h.heap@[field as int]@)
            }))
            &&& (!short ==> ({
                &&& w.len() >= 20
                &&& fs[sites.row as int].code@[17].kind == Kind::Call(indexed.id)
                &&& indexed.vm.frame.pc == (if compared { 36usize } else { 48usize })
                &&& indexed.callers.last().slots[4] == counted && indexed.slots[2].value == field
                &&& indexed.slots[3] == expansion::lit(length) && indexed.slots[1] == expansion::lit(43)
                &&& indexed.slots[4].value < 64 && expansion::sourced(&indexed.segment, indexed.slots[4])
                &&& h.heap@[43]@.len() == 64 && h.heap@[43]@ == ordinary_index_cells(fs, bytes, sites.parse)
                &&& indexed.slots[5].value == h.heap@[43]@[indexed.slots[4].value as int].wrapping_sub(48)
                &&& (indexed.slots[5].value != 0) == compared
                &&& expansion::sourced(&indexed.segment, indexed.slots[5])
                &&& indexed.vm.stack.len() == 0
            }))
        },
    }
}

// Continue a scanned first line whose actual field table is empty.
#[verifier::spinoff_prover]
fn ordinary_first_scanned_no_fields(
    h: &mut H, visit: NativeOrdinaryFirstLine, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(root): Ghost<crate::procedure::ReplayStart>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(p): Ghost<render::Positions>, Ghost(input): Ghost<Seq<u8>>,
) -> (out: Result<NativeOrdinaryFirstVisit, crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX && render::indexed(fs, compiler@, files),
        p.located(fs, compiler@, sites.parse, files),
        0 < crate::front_guard::line_limit(input, 0) <= input.len() <= 524288,
        ({
            let (segment, counted, scan, view) = visit;
            let (ready, before, row_at) = view@;
            &&& ready.2.start == root && ready.2.budget == 500_000_000
            &&& ready.0.len() >= 121 && ready.0.last().slots[4] == counted
            &&& counted.value == 1 && expansion::sourced(&segment, counted) && segment.shaped()
            &&& before.fuel == 499999768 && scan.1 == 0
            &&& ordinary_nonempty_line_scan_result(fs, compiler@, p, row_at, sites, input,
                ready, expansion::lit(1), expansion::lit(0), seq![42u64, 7u64, 43u64, counted.value],
                &before, old(h), &segment, scan)
        }),
    ensures out.is_ok() ==> ordinary_native_first_visit(fs, compiler@, files, root, sites, input, final(h), out.unwrap()),
{
    let (mut segment, counted, scan, Ghost(view)) = visit;
    let ghost (ready, before, row_at) = view;
    let ghost gated = scan.3@.0.0;
    proof {
        reveal(ordinary_nonempty_line_scan_result);
        reveal(ordinary_empty_scan_words);
    }
    let mut cursor = 0;
    let ghost locals = seq![42u64, 7u64, 43u64, counted.value];
    let (at_end, current, Ghost(resumed)) = ordinary_first_empty_scan_guard_model(
        h, &mut segment, scan, &mut cursor, compiler, Ghost(input), Ghost(fs), Ghost(files),
        Ghost(p), Ghost(row_at), Ghost(sites), Ghost(ready), Ghost(before), Ghost(locals))?;
    proof {
        reveal(ordinary_native_first_visit);
        ordinary_line_chain(ready, gated, resumed);
    }
    Ok(NativeOrdinaryFirstVisit::NoFields((segment, at_end, current, counted, Ghost((resumed, p)))))
}

// Use the actual nonempty field table as the lookup caller.
#[verifier::spinoff_prover]
fn ordinary_first_scanned_operation(
    h: &mut H, visit: NativeOrdinaryFirstLine, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(root): Ghost<crate::procedure::ReplayStart>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(p): Ghost<render::Positions>, Ghost(input): Ghost<Seq<u8>>,
) -> (out: Result<NativeOrdinaryFirstVisit, crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        crate::front_guard::parse_write_code(fs, sites.row) && crate::front_guard::lookup_body(fs, sites.row),
        sites.row < fs.len() && crate::front_guard::operation_site(fs[sites.row as int].code@),
        20 < fs[sites.row as int].code@.len()
            && fs[sites.row as int].code@[19].kind == Kind::Local(crate::control::Local::Get(6)),
        crate::front_guard::name_branch(fs, sites.row, sites.neg) && crate::front_guard::neg_code(fs, sites.neg),
        crate::front_guard::lookup_index(fs, compiler@, sites.parse),
        procedure::valid_program(fs, procedure::PRIMITIVES@) && fs[sites.row as int].code@.len() <= usize::MAX,
        render::indexed(fs, compiler@, files),
        0 < crate::front_guard::line_limit(input, 0) <= input.len() <= 524288,
        ({
            let (segment, counted, scan, view) = visit;
            let (ready, before, row_at) = view@;
            let slots = ready.0.last().slots;
            &&& ready.2.start == root && ready.2.budget == 500_000_000
            &&& ready.0.len() >= 121 && slots.len() == 8
            &&& slots[0] == expansion::lit(1) && slots[3] == expansion::lit(0)
            &&& slots[1] == expansion::lit(7) && slots[2] == expansion::lit(42) && slots[7] == expansion::lit(43)
            &&& slots[4] == counted && counted.value == 1
            &&& before.heap@.len() == 44 && before.heap@[42]@.len() == 0 && before.fuel == 499999768
            &&& before.heap@[43]@.len() == 64
            &&& before.heap@[43]@ == ordinary_index_cells(fs, compiler@, sites.parse)
            &&& ordinary_launch_names(ready.2, before.heap@)
            &&& ready.2.v.last().heaps.last().used() <= ordinary_initial_replay_charge()+64
            &&& ready.2.v.last().heaps.last().words().len() == 44
            &&& segment.shaped() && scan.1 > 0 && row_at.located(fs, compiler@, sites.row, files)
            &&& ordinary_nonempty_line_scan_result(fs, compiler@, p, row_at, sites, input,
                ready, expansion::lit(1), expansion::lit(0), seq![42u64, 7u64, 43u64, counted.value],
                &before, old(h), &segment, scan)
        }),
    ensures out.is_ok() ==> ordinary_native_first_visit(fs, compiler@, files, root, sites, input, final(h), out.unwrap()),
{
    let (mut segment, counted, scan, Ghost(view)) = visit;
    let ghost (ready, before, row_at) = view;
    let ghost scanned = scan.3@.0.0;
    let ghost fields = scan.3@.0.2;
    let ghost table = scan.0;
    let ghost locals = seq![42u64, 7u64, 43u64, counted.value];
    proof {
        reveal(ordinary_nonempty_line_scan_result);
        ordinary_first_counted_row_arguments(ready.0.last(), 42, 7, 43, counted, locals);
        let limit = crate::front_guard::line_limit(input, 0);
        crate::front_guard::FieldTrace::ordinary_remaining_nonnegative(input, 0, limit, 0);
        assert(114 <= h.fuel < 500_000_000 && table.value == 44);
        assert(h.heap@[43] == before.heap@[43]);
    }
    let (field, Ghost(selected)) = ordinary_first_row_operation_field(
        h, &mut segment, scan, compiler, Ghost(input), Ghost(fs), Ghost(files), Ghost(p), Ghost(row_at),
        Ghost(sites), Ghost(ready), Ghost(before), Ghost(42u64), Ghost(locals))?;
    let ghost first = crate::front_guard::source_field(input, 0, 0nat);
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, selected.0, selected.2);
        assert(selected.0.last().heap.handle(field as int) && field > 44);
        assert(h.heap@[field as int]@.len() == first.len());
        assert(selected.0.last().vm.stack[0] == expansion::lit(7));
        assert(selected.0.last().vm.stack[1] == expansion::lit(43));
        ordinary_line_chain(ready, scanned, selected);
    }
    let ((length, operation, comparison), Ghost(resumed)) = ordinary_operation_lookup_model(
        h, &mut segment, field, compiler, Ghost(fs), Ghost(files), Ghost(sites.parse), Ghost(sites.row), Ghost(sites.neg),
        Ghost(row_at), Ghost(selected))?;
    proof {
        reveal(ordinary_native_first_visit);
        ordinary_line_chain(ready, selected, resumed);
        assert(crate::front_guard::token_bytes(&resumed.2.v.last().heaps.last(), field, first));
        assert(length == first.len());
        let last = resumed.0.last();
        assert(last.heap.words() == h.heap@ && last.heap.free() == h.memory);
        assert(last.slots[4] == counted);
        let limit = crate::front_guard::line_limit(input, 0);
        crate::front_guard::FieldTrace::ordinary_remaining_nonnegative(input, 0, limit, 0);
        assert(ordinary_line_fields_cost(input, expansion::lit(0)) <= 30*limit+31);
        assert(h.fuel >= 439181239);
        if length >= 2 {
            let indexed = if comparison.is_none() { resumed.0[resumed.0.len()-11] } else {
                resumed.0[resumed.0.len()-(if comparison.unwrap().1 { 19nat } else { 20nat })]
            };
            let caller = selected.0.last();
            assert(indexed.callers.last() == (crate::front_guard::Waiting {
                id: sites.row, vm: caller.vm, slots: caller.slots }));
            assert(indexed.callers.last().slots[4] == counted);
            assert(indexed.slots.take(3)[2] == indexed.slots[2]);
            assert(indexed.slots[2].value == field);
        }
        if operation.value == 0 {
            ordinary_first_row_diagnostic_allowance(fs, compiler@, input, ready, fields, resumed, h);
        }
    }
    Ok(NativeOrdinaryFirstVisit::Operation((
        segment, field, length, operation, comparison, counted, Ghost((resumed, row_at)))))
}

// Enter width on the accepted row's original receiver.
#[verifier::spinoff_prover]
fn ordinary_native_width_enter(
    h: &mut H, visit: NativeOrdinaryFirstOperation, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(root): Ghost<crate::procedure::ReplayStart>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(input): Ghost<Seq<u8>>, Ghost(parser): Ghost<crate::front_guard::Parser>,
) -> (out: NativeOrdinaryWidthEntry)
    requires sites.row == parser.row,
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        crate::front_guard::parser_code(fs, compiler@, parser),
        fs[parser.row as int].code@.len() <= usize::MAX,
        render::indexed(fs, compiler@, files),
        ordinary_native_first_visit(fs, compiler@, files, root, sites, input, old(h),
            NativeOrdinaryFirstVisit::Operation(visit)),
        visit.3.value != 0,
    ensures ordinary_native_first_visit(fs, compiler@, files, root, sites, input, final(h),
        NativeOrdinaryFirstVisit::WidthEntry(out)),
{
    reveal(ordinary_native_first_visit);
    let (segment, _, _, operation, _, _, Ghost(observed)) = visit;
    let ghost (origin, parent) = observed;
    proof {
        crate::front_guard::ordinary_row_width_code(fs, compiler@, parser);
        assert(render::has_positions(fs, compiler@, files, parser.width));
    }
    let ghost child = choose |p: render::Positions| #[trigger] p.located(fs, compiler@, parser.width, files);
    let (_, Ghost(next)) = ordinary_row_width_call_model(h, &segment, operation, compiler,
        Ghost(fs), Ghost(files), Ghost(parser), Ghost(parent), Ghost(child), Ghost(origin));
    (segment, operation, Ghost((origin, next, parent, child)))
}

// Consume the existing width-entry witness on the original row receiver.
#[verifier::spinoff_prover]
fn ordinary_native_width_zero_complete(
    h: &mut H, entry: NativeOrdinaryWidthEntry, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(root): Ghost<crate::procedure::ReplayStart>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(input): Ghost<Seq<u8>>, Ghost(parser): Ghost<crate::front_guard::Parser>,
) -> (out: Result<(crate::scalar_closure::ReplaySegment, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires sites.row == parser.row,
        crate::front_guard::parser_code(fs, compiler@, parser), procedure::valid_program(fs, procedure::PRIMITIVES@),
        crate::front_guard::ordinary_width_zero_return_site(fs, parser.row, parser.width),
        30 < fs[parser.row as int].code@.len() <= usize::MAX,
        entry.1.value == 19,
        ordinary_native_first_visit(fs, compiler@, files, root, sites, input, old(h),
            NativeOrdinaryFirstVisit::WidthEntry(entry)),
    ensures final(h).fault == 0 && final(h).heap@ == old(h).heap@ && old(h).env(final(h)),
        out.is_err() ==> final(h).fuel+6 == old(h).fuel || final(h).fuel+7 == old(h).fuel,
        out.is_ok() ==> ({
            let (origin, width, parent, child) = entry.2@;
            let (segment, view) = out.unwrap();
            let (w, o, path) = view@;
            let a = origin.0.last();
            let b = w.last();
            &&& ordinary_line_extends(origin, view@) && ordinary_line_extends(width, view@)
            &&& w.len() == origin.0.len()+9 && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& b == (ModeMachine { vm: b.vm, slots: a.slots.update(7, expansion::lit(0)), segment: segment, ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 30, ..a.vm.frame })
            &&& final(h).stack@.len() == 0 && b.vm.stack.len() == 0 && parent.at[30].live
            &&& b.vm.fuel == final(h).fuel && final(h).fuel+9 == old(h).fuel && b.vm.fuel+11 == a.vm.fuel
            &&& segment.shaped() && path.seg.last() == segment && path.v.last().heaps == origin.2.v.last().heaps
            &&& crate::front_guard::RowTrace::ordinary_shallower(path.v, origin.0.len() as int+1).index_of_first(true) == Some(6)
        }),
{
    reveal(ordinary_native_first_visit);
    let (mut segment, operation, Ghost(view)) = entry;
    let ghost (origin, width, parent, child) = view;
    proof {
        crate::front_guard::ordinary_row_width_code(fs, compiler@, parser);
        assert(width.0.last().id == parser.width);
        assert(width.0[width.0.len()-2] == width.0[origin.0.len() as int]);
    }
    let Ghost(next) = ordinary_row_width_zero_model(h, &mut segment, operation, compiler,
        Ghost(fs), Ghost(files), Ghost(parser), Ghost(parent), Ghost(child), Ghost(width))?;
    proof {
        ordinary_line_chain(origin, width, next);
    }
    Ok((segment, Ghost(next)))
}

// The admitted empty source reaches the original terminal on its own receiver.
#[verifier::spinoff_prover]
fn ordinary_native_empty_source_rejection(
    h: &mut H, entered: NativeOrdinaryGuarded, program: &[procedure::Function], compiler: &[u8],
    parse: usize,
    Ghost(files): Ghost<render::Output>, Ghost(root): Ghost<crate::procedure::ReplayStart>,
    Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(parser): Ghost<crate::front_guard::Parser>,
) -> (out: Result<NativeOrdinaryFirstVisit, crate::scalar_closure::SealFault>)
    requires ordinary_native_guarded(program@, compiler@, files, root, sites.parse, Seq::empty(), old(h), entered),
        procedure::valid_program(program@, procedure::PRIMITIVES@),
        crate::front_guard::field_sites(program@, sites.parse, sites.line, sites.fields, sites.row),
        crate::front_guard::parser_code(program@, compiler@, parser)
            && parser.parse == sites.parse && parser.line == sites.line
            && parser.fields == sites.fields && parser.row == sites.row,
        parse == sites.parse && program@[parse as int].code@.len() <= usize::MAX,
    ensures out.is_ok() ==> ordinary_native_first_visit(
        program@, compiler@, files, root, sites, Seq::empty(), final(h), out.unwrap()),
{
    reveal(ordinary_native_guarded);
    let (mut segment, handles, _, Ghost(view)) = entered;
    let ghost (origin, p, scan) = view;
    let ghost fs = program@;
    let ghost terminal_sites = OrdinaryParseSites { renderer: scan.render.active.id, ..sites };
    let ghost range = crate::front_guard::ordinary_rows_diagnostic_range(fs, compiler@, parser);
    let (start, end) = match program[parse].code[47].kind {
        Kind::Text { start, end } => (start, end),
        _ => { assert(false); (0, 0) },
    };
    proof {
        let i = origin.2.v.len()-1;
        let a = origin.0.last();
        let heaps = origin.2.v.last().heaps;
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, origin.0, origin.2);
        crate::front_guard::ordinary_parse_row_frame(fs, compiler@, origin.0, origin.2, i);
        crate::buffer_rules::byte_units();
        assert(start == range.0 && end == range.1);
        assert(a.heap.handle(42) && a.heap.free() >= 104 && heaps.last().used()+13 <= crate::mode_transfer::quota());
        assert(crate::front_guard::ordinary_rows_rejection_start(
            fs, origin.2, scan, terminal_sites.renderer, sites.parse, sites.row, Seq::empty())) by {
            reveal(ordinary_parse_launch_scan);
            reveal(crate::front_guard::ordinary_rows_rejection_start);
            assert(scan.line == sites.line && scan.fields == sites.fields);
        }
    }
    let Ghost(guard) = ordinary_parse_empty_rows_model(h, &mut segment, handles[0], compiler,
        Ghost(fs), Ghost(files), Ghost(p), Ghost(terminal_sites), Ghost(origin))?;
    proof {
        let i = origin.2.v.len()-1;
        let j = guard.2.v.len()-1;
        let before = origin.0.last();
        let after = guard.0.last();
        crate::front_guard::ordinary_parse_row_frame(fs, compiler@, origin.0, origin.2, i);
        crate::front_guard::ordinary_parse_row_frame(fs, compiler@, guard.0, guard.2, j);
        crate::front_guard::ordinary_parse_path_same_callers(fs, compiler@, origin.0, origin.2, guard.0, guard.2);
        assert(after.vm.stack =~= before.vm.stack);
        assert(guard.2.v.last().active.vm.stack == origin.2.v.last().active.vm.stack);
        assert(crate::front_guard::ordinary_rows_rejection_boundary(origin.2, guard.2));
    }
    let (handle, Ghost(stopped)) = ordinary_parse_empty_rejection_model(
        h, &segment, compiler, start, end, Ghost(fs), Ghost(files), Ghost(p), Ghost(terminal_sites),
        Ghost(origin), Ghost(guard), Ghost(scan), Ghost(Seq::<u8>::empty()));
    proof {
        ordinary_line_chain(origin, guard, stopped);
        let last = stopped.2.v.len()-1;
        crate::front_guard::ordinary_parse_row_frame(fs, compiler@, stopped.0, stopped.2, last);
        reveal(ordinary_native_first_visit);
        assert(stopped.2.start == root && stopped.2.budget == 500_000_000);
        assert(stopped.2.v.len() == 147 && stopped.0.len() == 148 && stopped.1.len() == 147);
        assert(stopped.2.v[last].active.id == sites.parse);
    }
    Ok(NativeOrdinaryFirstVisit::Rejected((handle, segment, Ghost((guard, stopped)))))
}

// Read the original row's diagnostic bytes from the checked program.
#[verifier::spinoff_prover]
fn ordinary_native_unknown_message_code(
    program: &[procedure::Function], compiler: &[u8], parse: usize,
    Ghost(parser): Ghost<crate::front_guard::Parser>,
) -> (out: (usize, usize, usize))
    requires parse == parser.parse,
        procedure::valid_program(program@, procedure::PRIMITIVES@),
        crate::front_guard::parser_code(program@, compiler@, parser),
        crate::front_guard::field_sites(program@, parse, parser.line, parser.fields, parser.row),
        program@[parse as int].code@.len() <= usize::MAX
            && program@[parser.row as int].code@.len() <= usize::MAX,
    ensures out.0 == parser.row,
        crate::front_guard::ordinary_unknown_message_site(
            program@, compiler@, out.0, parser.message, out.1, out.2),
{
    proof { crate::front_guard::ordinary_row_call_setup_code(program@, parse, parser.line, parser.fields, parser.row); }
    let row = match program[parse].code[35].kind {
        Kind::Call(row) => row,
        _ => { assert(false); 0 },
    };
    let ghost range = crate::front_guard::ordinary_unknown_message_range(program@, compiler@, parser);
    match program[row].code[22].kind {
        Kind::Text { start, end } => {
            proof { assert((start, end) == range); }
            (row, start, end)
        },
        _ => { assert(false); (row, 0, 0) },
    }
}

type NativeOrdinaryUnknownPrefix = (
    crate::scalar_closure::ReplaySegment, u64, u64,
    Ghost<(OrdinaryLineTrace, OrdinaryLineTrace, render::Positions)>,
);

// Use the original PC22 receiver and line word for the diagnostic arguments.
#[verifier::spinoff_prover]
fn ordinary_native_unknown_message_prefix(
    h: &mut H, visit: NativeOrdinaryFirstOperation, program: &[procedure::Function], compiler: &[u8], parse: usize,
    Ghost(files): Ghost<render::Output>, Ghost(root): Ghost<crate::procedure::ReplayStart>,
    Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(input): Ghost<Seq<u8>>,
    Ghost(parser): Ghost<crate::front_guard::Parser>,
) -> (out: NativeOrdinaryUnknownPrefix)
    requires parse == sites.parse && parse == parser.parse && sites.row == parser.row
        && sites.line == parser.line && sites.fields == parser.fields,
        procedure::valid_program(program@, procedure::PRIMITIVES@),
        crate::front_guard::parser_code(program@, compiler@, parser),
        crate::front_guard::field_sites(program@, parse, sites.line, sites.fields, sites.row),
        program@[parse as int].code@.len() <= usize::MAX
            && program@[sites.row as int].code@.len() <= usize::MAX,
        ordinary_native_first_visit(program@, compiler@, files, root, sites, input, old(h),
            NativeOrdinaryFirstVisit::Operation(visit)),
        visit.3.value == 0,
    ensures ordinary_native_first_visit(program@, compiler@, files, root, sites, input, final(h),
        NativeOrdinaryFirstVisit::UnknownArguments(out)),
{
    reveal(ordinary_native_first_visit);
    let (segment, _, _, _, _, counted, Ghost(observed)) = visit;
    let ghost (trace, pos) = observed;
    let (row, start, end) = ordinary_native_unknown_message_code(program, compiler, parse, Ghost(parser));
    let line = counted.value;
    proof {
        let a = trace.0.last();
        assert(a.slots[4].value == line && a.vm.frame.base == 0 && a.vm.frame.depth == 4);
        assert(a.slots.len() == 24 && a.heap.size() <= 50);
        assert(121 <= trace.0.len());
        crate::front_guard::ordinary_parse_path_heap(program@, compiler@, trace.0, trace.2);
        assert(a.heap.valid() && a.heap.kind() == 0 && a.heap.size() >= 6);
    }
    let (handle, Ghost(next)) = ordinary_unknown_message_args_model(
        h, &segment, line, compiler, start, end, Ghost(program@), Ghost(files),
        Ghost(row), Ghost(parser.message), Ghost(pos), Ghost(trace));
    proof {
        assert(next.0.last().vm.stack =~= seq![expansion::lit(handle), trace.0.last().slots[4]]);
        assert(next.2.v.last().heaps.last().used() == trace.2.v.last().heaps.last().used()+17);
        assert(next.2.v.last().heaps.last().used()+19 <= crate::mode_transfer::quota());
    }
    (segment, handle, line, Ghost((trace, next, pos)))
}

type NativeOrdinaryUnknownCall = (
    crate::scalar_closure::ReplaySegment, [u64; 2],
    Ghost<(OrdinaryLineTrace, OrdinaryLineTrace, render::Positions, render::Positions)>,
);

// Use the original PC24 Call after the two diagnostic arguments are prepared.
#[verifier::spinoff_prover]
fn ordinary_native_unknown_message_enter(
    h: &mut H, prefix: NativeOrdinaryUnknownPrefix, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(root): Ghost<crate::procedure::ReplayStart>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(input): Ghost<Seq<u8>>, Ghost(parser): Ghost<crate::front_guard::Parser>,
) -> (out: NativeOrdinaryUnknownCall)
    requires sites.row == parser.row,
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        crate::front_guard::parser_code(fs, compiler@, parser),
        fs[parser.row as int].code@.len() <= usize::MAX,
        render::indexed(fs, compiler@, files),
        ordinary_native_first_visit(fs, compiler@, files, root, sites, input, old(h),
            NativeOrdinaryFirstVisit::UnknownArguments(prefix)),
    ensures ordinary_native_first_visit(fs, compiler@, files, root, sites, input, final(h),
        NativeOrdinaryFirstVisit::UnknownCall(out)),
{
    reveal(ordinary_native_first_visit);
    let (segment, handle, line, Ghost(view)) = prefix;
    let ghost (_, origin, p) = view;
    proof {
        crate::front_guard::ordinary_unknown_message_call_code(fs, compiler@, parser);
        let a = origin.0.last();
        assert(values(a.vm.stack) =~= seq![handle, line]);
    }
    let (args, Ghost(call)) = ordinary_unknown_message_call_model(h, &segment, compiler,
        Ghost(fs), Ghost(files), Ghost(parser), Ghost(p), Ghost(origin));
    let ghost (next, child) = call;
    (segment, args, Ghost((origin, next, p, child)))
}

// Continue the same message receiver up to Cat with the exact compiler text.
#[verifier::spinoff_prover]
fn ordinary_message_text_model(
    h: &mut H, segment: &crate::scalar_closure::ReplaySegment, handle: u64, id: usize,
    program: &[procedure::Function], compiler: &[u8],
    Ghost(files): Ghost<render::Output>, Ghost(parser): Ghost<crate::front_guard::Parser>,
    Ghost(p): Ghost<render::Positions>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: (u64, Ghost<OrdinaryLineTrace>))
    requires id == parser.message && id < program@.len(),
        crate::front_guard::parser_code(program@, compiler@, parser),
        procedure::valid_program(program@, procedure::PRIMITIVES@),
        program@[id as int].code@.len() <= usize::MAX,
        p.located(program@, compiler@, id, files) && p.at[0].live,
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).stack@.len() == 0,
        6 <= handle < old(h).heap@.len() <= crate::buffer_rules::HANDLE_LIMIT,
        old(h).memory >= 72 && 2 <= old(h).fuel <= usize::MAX,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::mode_zero_parse_prefix(program@, compiler@, w, path)
            &&& crate::front_guard::ordinary_after_second_mode(program@, compiler@, w, o, 5, o.len() as int)
            &&& a.id == id && a.vm.frame.pc == 0 && a.vm.frame.base == 0 && a.vm.stack.len() == 0
            &&& a.slots.len() == 2 && a.slots[0].value == handle && a.segment == *segment
            &&& a.vm.fuel == old(h).fuel && a.heap.free() == old(h).memory
            &&& a.heap.words() == old(h).heap@ && a.heap.balanced()
            &&& path.v.last().heaps.last().used()+9 <= crate::mode_transfer::quota()
        }),
    ensures ({
        let (fresh, receipt) = out;
        let (w, o, path) = receipt@;
        let a = trace.0.last();
        let b = w.last();
        &&& ordinary_line_extends(trace, receipt@) && w.len() == trace.0.len()+2
        &&& w.len() == o.len()+1 && path.v.len() == w.len() && path.seg.len() == w.len()
        &&& crate::front_guard::mode_zero_parse_prefix(program@, compiler@, w, path)
        &&& crate::front_guard::ordinary_after_second_mode(program@, compiler@, w, o, 5, o.len() as int)
        &&& b.id == a.id && b.vm.frame == (crate::control::ReplayFrame { pc: 2, ..a.vm.frame })
        &&& b.slots == a.slots && b.callers == a.callers && b.segment == *segment
        &&& w[trace.0.len() as int].callers == a.callers
        &&& b.vm.stack == seq![a.slots[0], expansion::lit(fresh)]
        &&& final(h).stack@ == seq![handle, fresh] && final(h).fault == 0
        &&& final(h).mode == 0 && final(h).table == 0 && p.at[2].live
        &&& b.vm.fuel == final(h).fuel && final(h).fuel+2 == old(h).fuel
        &&& b.heap.words() == final(h).heap@ && b.heap.free() == final(h).memory && b.heap.balanced()
        &&& final(h).memory+72 == old(h).memory
        &&& fresh == old(h).heap@.len() && fresh+1 == final(h).heap@.len()
        &&& final(h).heap@[fresh as int]@ == Seq::new(9, |i: int| crate::front_guard::ON_LINE@[i] as u64)
        &&& forall |i: int| 0 <= i < old(h).heap@.len() ==> (#[trigger] final(h).heap@[i]) == old(h).heap@[i]
        &&& path.v.last().heaps.last().used() <= trace.2.v.last().heaps.last().used()+9
    }),
{
    let ghost span = crate::front_guard::ordinary_message_body_range(program@, compiler@, parser);
    let (start, end) = match program[id].code[1].kind {
        Kind::Text { start, end } => (start, end),
        _ => { assert(false); (0, 0) },
    };
    proof { assert((start, end) == span); }
    let fresh = binary::ordinary_message_text_read(h, handle, compiler, start, end,
        Ghost((program@, files, id, p)));
    let ghost a = trace.0.last();
    let ghost heap = {
        crate::front_guard::ordinary_parse_path_heap(program@, compiler@, trace.0, trace.2);
        let replay = trace.2.v.last().heaps.last();
        assert(replay.active() == a.heap.active() && replay.active() <= replay.used());
        let literal = compiler@.subrange(start as int, end as int);
        assert(h.heap@[fresh as int]@ =~= Seq::new(9, |i: int| literal[i] as u64));
        a.heap.ordinary_text_heap(h.heap, h.memory as usize, literal)
    };
    let ghost next = crate::front_guard::ordinary_message_text_path(
        program@, compiler@, parser, trace.0, trace.1, trace.2, heap, h.fuel as usize);
    (fresh, Ghost(next))
}

// Project the write made by the original Cat or Num, using its real operands.
#[verifier::spinoff_prover]
fn ordinary_message_append_model(
    h: &mut H, segment: &crate::scalar_closure::ReplaySegment,
    operation: u64, destination: u64, argument: u64,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(bytes): Ghost<Seq<u8>>,
    Ghost(files): Ghost<render::Output>, Ghost(p): Ghost<render::Positions>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Ghost<OrdinaryLineTrace>)
    requires operation == 17 || operation == 21,
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@ == seq![destination, argument] && 3 <= old(h).fuel <= usize::MAX,
        6 <= destination < old(h).heap@.len(),
        ({
            let (w, o, path) = trace;
            let a = w.last();
            let pc = if operation == 17 { 2int } else { 5int };
            let cells = if operation == 17 { old(h).heap@[argument as int]@ }
                else { crate::mode_heap::digits(argument) };
            let size = old(h).heap@[destination as int]@.len();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::mode_zero_parse_prefix(fs, bytes, w, path)
            &&& crate::front_guard::ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int)
            &&& a.id < fs.len() && pc+1 < fs[a.id as int].code@.len() <= usize::MAX
            &&& fs[a.id as int].code@[pc].kind == Kind::Op(operation as usize)
            &&& fs[a.id as int].code@[pc].depth == 2
            &&& a.vm.frame.pc == pc && a.vm.frame.base == 0 && a.vm.stack.len() == 2
            &&& p.located(fs, bytes, a.id, files) && p.at[pc].live
            &&& old(h).stack@ == values(a.vm.stack) && a.vm.fuel == old(h).fuel
            &&& a.segment == *segment && a.heap.balanced()
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.heap.active()+cells.len() <= 32_000_000
            &&& path.v.last().heaps.last().used()+cells.len() <= crate::mode_transfer::quota()
            &&& 8*cells.len() <= old(h).memory
            &&& if operation == 17 {
                &&& 6 <= argument < old(h).heap@.len()
                &&& size+cells.len() <= usize::MAX
            } else { size+20 <= usize::MAX }
        }),
    ensures ({
        let (w, o, path) = out@;
        let a = trace.0.last();
        let b = w.last();
        let cells = if operation == 17 { old(h).heap@[argument as int]@ }
            else { crate::mode_heap::digits(argument) };
        &&& ordinary_line_extends(trace, out@) && w.len() == trace.0.len()+1
        &&& w.len() == o.len()+1 && path.v.len() == w.len() && path.seg.len() == w.len()
        &&& crate::front_guard::mode_zero_parse_prefix(fs, bytes, w, path)
        &&& crate::front_guard::ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int)
        &&& b.id == a.id && b.callers == a.callers && b.slots == a.slots && b.segment == *segment
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc+1) as usize, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel && final(h).fuel+3 == old(h).fuel
        &&& final(h).stack@.len() == 0 && final(h).fault == 0 && final(h).mode == 0 && final(h).table == 0
        &&& p.at[b.vm.frame.pc as int].live
        &&& b.heap.words() == final(h).heap@ && b.heap.free() == final(h).memory && b.heap.balanced()
        &&& final(h).heap@[destination as int]@ == old(h).heap@[destination as int]@ + cells
        &&& final(h).heap@.len() == old(h).heap@.len()
        &&& forall |i: int| 0 <= i < old(h).heap@.len() && i != destination ==>
            (#[trigger] final(h).heap@[i]) == old(h).heap@[i]
        &&& final(h).memory+8*cells.len() == old(h).memory
        &&& path.v.last().heaps.last().used() <= trace.2.v.last().heaps.last().used()+cells.len()
    }),
{
    let ghost a = trace.0.last();
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, bytes, trace.0, trace.2);
        crate::buffer_rules::byte_units();
        crate::buffer_rules::buffer_bound(a.heap.words(), destination as int, a.heap.size());
        assert(h.heap@[destination as int]@.len() <= a.heap.active() <= 32_000_000);
    }
    binary::ordinary_message_append_read(h, operation, destination, argument,
        Ghost((fs, bytes, files, a.id, p)));
    let ghost next = crate::front_guard::ordinary_message_append_path(
        fs, bytes, trace.0, trace.1, trace.2, operation as usize, h.heap, h.memory as usize, h.fuel as usize);
    Ghost(next)
}

#[verifier::spinoff_prover]
fn ordinary_message_get_model(
    h: &mut H, segment: &crate::scalar_closure::ReplaySegment, destination: u64, line: u64,
    with_line: bool, Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(bytes): Ghost<Seq<u8>>,
    Ghost(files): Ghost<render::Output>, Ghost(parser): Ghost<crate::front_guard::Parser>,
    Ghost(p): Ghost<render::Positions>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Ghost<OrdinaryLineTrace>)
    requires crate::front_guard::parser_code(fs, bytes, parser), procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[parser.message as int].code@.len() <= usize::MAX,
        p.located(fs, bytes, parser.message, files) && p.at[if with_line { 3int } else { 6int }].live,
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).stack@.len() == 0,
        (if with_line { 2int } else { 1 }) <= old(h).fuel <= usize::MAX,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::mode_zero_parse_prefix(fs, bytes, w, path)
            &&& crate::front_guard::ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int)
            &&& a.id == parser.message && a.vm.frame.pc == (if with_line { 3usize } else { 6usize })
            &&& a.vm.frame.base == 0 && a.vm.stack.len() == 0 && a.vm.fuel == old(h).fuel
            &&& a.slots.len() == 2 && a.slots[0].value == destination && a.slots[1].value == line
            &&& a.segment == *segment && a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
        }),
    ensures old(h).env(final(h)) && final(h).heap == old(h).heap && final(h).fault == 0,
        final(h).stack@ == if with_line { seq![destination, line] } else { seq![destination] },
        final(h).fuel + (if with_line { 2int } else { 1 }) == old(h).fuel,
        p.at[if with_line { 5int } else { 7int }].live,
        ({
            let (w, o, path) = out@;
            let a = trace.0.last();
            let b = w.last();
            &&& ordinary_line_extends(trace, out@) && w.len() == trace.0.len()+(if with_line { 2nat } else { 1 })
            &&& w.len() == o.len()+1 && path.v.len() == w.len() && path.seg.len() == w.len()
            &&& crate::front_guard::mode_zero_parse_prefix(fs, bytes, w, path)
            &&& crate::front_guard::ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int)
            &&& b == (ModeMachine { vm: b.vm, ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: if with_line { 5 } else { 7 }, ..a.vm.frame })
            &&& b.vm.stack == (if with_line { seq![a.slots[0], a.slots[1]] } else { seq![a.slots[0]] })
            &&& b.vm.fuel == final(h).fuel && path.v.last().heaps == trace.2.v.last().heaps
            &&& forall |i: int| trace.0.len() <= i < w.len() ==> (#[trigger] w[i]).callers == a.callers
        }),
{
    proof { crate::front_guard::ordinary_message_body_range(fs, bytes, parser); }
    binary::ordinary_message_get_read(h, destination, line, with_line,
        Ghost((fs, bytes, files, parser.message, p)));
    let ghost next = crate::front_guard::ordinary_message_get_path(
        fs, bytes, parser, trace.0, trace.1, trace.2, with_line, h.fuel as usize);
    proof {
        let (w, o, path) = next;
        crate::front_guard::ordinary_parse_path_heap(fs, bytes, trace.0, trace.2);
        assert(ordinary_line_extends(trace, next)) by {
            assert(trace.2.seg.len() == trace.2.v.len() && path.seg.len() >= trace.2.seg.len());
            assert(w.len() >= trace.0.len() && o.len() >= trace.1.len() && path.v.len() >= trace.2.v.len());
            assert(w.take(trace.0.len() as int) =~= trace.0);
            assert(o.take(trace.1.len() as int) =~= trace.1);
            assert(path.v.take(trace.2.v.len() as int) =~= trace.2.v);
            assert(path.seg.take(trace.2.seg.len() as int) =~= trace.2.seg);
        }
    }
    Ghost(next)
}

// Complete the original first-line message body on the already entered child.
#[verifier::spinoff_prover]
fn ordinary_first_message_body_model(
    h: &mut H, segment: &crate::scalar_closure::ReplaySegment, args: [u64; 2], id: usize,
    program: &[procedure::Function], compiler: &[u8],
    Ghost(files): Ghost<render::Output>, Ghost(parser): Ghost<crate::front_guard::Parser>,
    Ghost(p): Ghost<render::Positions>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Ghost<OrdinaryLineTrace>)
    requires id == parser.message && id < program@.len() && args@[1] == 1,
        crate::front_guard::parser_code(program@, compiler@, parser),
        procedure::valid_program(program@, procedure::PRIMITIVES@),
        program@[id as int].code@.len() <= usize::MAX,
        p.located(program@, compiler@, id, files) && p.at[0].live,
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).stack@.len() == 0,
        6 <= args@[0] < old(h).heap@.len() <= crate::buffer_rules::HANDLE_LIMIT,
        old(h).memory >= 152 && 13 <= old(h).fuel <= usize::MAX,
        old(h).heap@[args@[0] as int]@ == Seq::new(17, |i: int| crate::front_guard::UNKNOWN@[i] as u64),
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::mode_zero_parse_prefix(program@, compiler@, w, path)
            &&& crate::front_guard::ordinary_after_second_mode(program@, compiler@, w, o, 5, o.len() as int)
            &&& a.id == id && a.vm.frame.pc == 0 && a.vm.frame.base == 0 && a.vm.stack.len() == 0
            &&& a.slots.len() == 2 && values(a.slots) == args@ && a.segment == *segment
            &&& a.vm.fuel == old(h).fuel && a.heap.free() == old(h).memory
            &&& a.heap.words() == old(h).heap@ && a.heap.balanced()
            &&& path.v.last().heaps.last().used()+19 <= crate::mode_transfer::quota()
        }),
    ensures ({
        let (w, o, path) = out@;
        let a = trace.0.last();
        let b = w.last();
        let cells = final(h).heap@[args@[0] as int]@;
        &&& ordinary_line_extends(trace, out@) && w.len() == trace.0.len()+7
        &&& w.len() == o.len()+1 && path.v.len() == w.len() && path.seg.len() == w.len()
        &&& crate::front_guard::mode_zero_parse_prefix(program@, compiler@, w, path)
        &&& crate::front_guard::ordinary_after_second_mode(program@, compiler@, w, o, 5, o.len() as int)
        &&& b.id == a.id && b.vm.frame == (crate::control::ReplayFrame { pc: 7, ..a.vm.frame })
        &&& b.slots == a.slots && b.segment == *segment
        &&& b.vm.stack == seq![a.slots[0]] && final(h).stack@ == seq![args@[0]]
        &&& forall |i: int| trace.0.len()-1 <= i < w.len() ==> (#[trigger] w[i]).callers == a.callers
        &&& b.vm.fuel == final(h).fuel && final(h).fuel+11 == old(h).fuel && p.at[7].live
        &&& b.heap.words() == final(h).heap@ && b.heap.free() == final(h).memory && b.heap.balanced()
        &&& final(h).memory+152 == old(h).memory && final(h).heap@.len() == old(h).heap@.len()+1
        &&& final(h).mode == 0 && final(h).table == 0 && final(h).fault == 0
        &&& path.v.last().heaps.last().used() <= trace.2.v.last().heaps.last().used()+19
        &&& cells.len() == 27 && crate::procedure::byte_cells(cells)
        &&& crate::procedure::byte_values(cells) == crate::front_guard::UNKNOWN@ + crate::front_guard::ON_LINE@ + seq![49u8]
    }),
{
    let destination = args[0];
    let line = args[1];
    proof {
        crate::buffer_rules::byte_units();
        crate::front_guard::ordinary_message_body_range(program@, compiler@, parser);
        assert(crate::procedure::valid_function(program@, procedure::PRIMITIVES@, id as int));
        crate::procedure::next_depth(program@, procedure::PRIMITIVES@, id as int, 0, false, 0, 1);
        crate::procedure::next_depth(program@, procedure::PRIMITIVES@, id as int, 1, false, 0, 1);
        crate::procedure::buffer_arity(Kind::Op(17));
        crate::procedure::next_depth(program@, procedure::PRIMITIVES@, id as int, 2, false, 2, 0);
        crate::procedure::next_depth(program@, procedure::PRIMITIVES@, id as int, 3, false, 0, 1);
        crate::procedure::next_depth(program@, procedure::PRIMITIVES@, id as int, 4, false, 0, 1);
        assert(crate::business_render::decimal(line) == seq![49u8]);
    }
    let (tail, Ghost(opened)) = ordinary_message_text_model(h, segment, destination, id, program, compiler,
        Ghost(files), Ghost(parser), Ghost(p), Ghost(trace));
    proof {
        crate::front_guard::ordinary_parse_path_heap(program@, compiler@, opened.0, opened.2);
        let a = opened.0.last();
        let heap = opened.2.v.last().heaps.last();
        assert(heap.used()+10 <= crate::mode_transfer::quota());
        assert(a.heap.active() == heap.active() <= heap.used());
        assert(a.heap.active()+9 <= 32_000_000);
        assert(h.heap@[tail as int]@.len() == 9 && h.heap@[destination as int]@.len() == 17);
        assert(h.memory >= 80 && 6 <= tail < h.heap@.len());
        assert(values(a.vm.stack) =~= h.stack@);
    }
    let ghost before_cat = *h;
    let Ghost(cat) = ordinary_message_append_model(h, segment, 17, destination, tail,
        Ghost(program@), Ghost(compiler@), Ghost(files), Ghost(p), Ghost(opened));
    let Ghost(reloaded) = ordinary_message_get_model(h, segment, destination, line, true,
        Ghost(program@), Ghost(compiler@), Ghost(files), Ghost(parser), Ghost(p), Ghost(cat));
    proof {
        crate::front_guard::ordinary_parse_path_heap(program@, compiler@, reloaded.0, reloaded.2);
        let a = reloaded.0.last();
        let heap = reloaded.2.v.last().heaps.last();
        assert(heap.used()+1 <= crate::mode_transfer::quota());
        assert(h.heap@[destination as int]@ == before_cat.heap@[destination as int]@ + before_cat.heap@[tail as int]@);
        assert(h.heap@[destination as int]@.len() == 26);
        assert(crate::mode_heap::digits(line).len() == 1 && h.memory >= 8);
        assert(a.heap.active() == heap.active() <= heap.used());
        assert(a.heap.active()+1 <= 32_000_000);
        assert(values(a.vm.stack) =~= h.stack@);
    }
    let Ghost(numbered) = ordinary_message_append_model(h, segment, 21, destination, line,
        Ghost(program@), Ghost(compiler@), Ghost(files), Ghost(p), Ghost(reloaded));
    let Ghost(end) = ordinary_message_get_model(h, segment, destination, line, false,
        Ghost(program@), Ghost(compiler@), Ghost(files), Ghost(parser), Ghost(p), Ghost(numbered));
    proof {
        ordinary_line_chain(trace, opened, cat);
        ordinary_line_chain(trace, cat, reloaded);
        ordinary_line_chain(trace, reloaded, numbered);
        ordinary_line_chain(trace, numbered, end);
        ordinary_line_chain(reloaded, numbered, end);
        ordinary_line_chain(cat, reloaded, end);
        ordinary_line_chain(opened, cat, end);
        let j = trace.0.len()-1;
        let a = trace.0.last();
        assert forall |i: int| j <= i < end.0.len() implies (#[trigger] end.0[i]).callers == a.callers by {
            if i == j {
                assert(end.0[i] == trace.0[i] && trace.0[i] == a);
            } else if i < opened.0.len() {
                assert(end.0[i] == opened.0[i]);
                assert(i == opened.0.len()-2 || i == opened.0.len()-1);
            } else if i < cat.0.len() {
                assert(end.0[i] == cat.0.last());
            } else if i < reloaded.0.len() {
                assert(end.0[i] == reloaded.0[i]);
            } else if i < numbered.0.len() {
                assert(end.0[i] == numbered.0.last());
            } else {
                assert(end.0[i] == end.0.last());
            }
        };
        assert(end.0.last().id == a.id && end.0.last().slots == a.slots);
        assert(end.0.last().vm.frame == (crate::control::ReplayFrame { pc: 7, ..a.vm.frame }));
        assert(h.memory+152 == old(h).memory && h.fuel+11 == old(h).fuel);
        let original = Seq::new(17, |i: int| crate::front_guard::UNKNOWN@[i] as u64);
        let middle = Seq::new(9, |i: int| crate::front_guard::ON_LINE@[i] as u64);
        let cells = h.heap@[destination as int]@;
        assert(cells =~= original + middle + seq![49u64]);
        assert(cells.len() == 27);
        assert forall |i: int| 0 <= i < cells.len() implies #[trigger] cells[i] <= 255 by {
            if i < 17 { assert(cells[i] == crate::front_guard::UNKNOWN@[i] as u64); }
            else if i < 26 { assert(cells[i] == crate::front_guard::ON_LINE@[i-17] as u64); }
            else { assert(i == 26); }
        };
        assert(crate::procedure::byte_values(cells) =~=
            crate::front_guard::UNKNOWN@ + crate::front_guard::ON_LINE@ + seq![49u8]);
    }
    Ghost(end)
}

type NativeOrdinaryUnknownTerminal = (
    crate::scalar_closure::ReplaySegment, u64,
    Ghost<(OrdinaryLineTrace, OrdinaryLineTrace, render::Positions)>,
);

// Finish the original child and report through the saved parent's Op23.
#[verifier::spinoff_prover]
fn ordinary_native_unknown_message_complete(
    h: &mut H, entered: NativeOrdinaryUnknownCall, program: &[procedure::Function], compiler: &[u8], parse: usize,
    Ghost(files): Ghost<render::Output>, Ghost(root): Ghost<crate::procedure::ReplayStart>,
    Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(input): Ghost<Seq<u8>>,
    Ghost(parser): Ghost<crate::front_guard::Parser>,
) -> (out: NativeOrdinaryUnknownTerminal)
    requires parse == sites.parse && parse == parser.parse && sites.row == parser.row
        && sites.line == parser.line && sites.fields == parser.fields,
        procedure::valid_program(program@, procedure::PRIMITIVES@),
        crate::front_guard::parser_code(program@, compiler@, parser),
        crate::front_guard::field_sites(program@, parse, sites.line, sites.fields, sites.row),
        program@[parse as int].code@.len() <= usize::MAX
            && program@[sites.row as int].code@.len() <= usize::MAX,
        ordinary_native_first_visit(program@, compiler@, files, root, sites, input, old(h),
            NativeOrdinaryFirstVisit::UnknownCall(entered)),
    ensures ordinary_native_first_visit(program@, compiler@, files, root, sites, input, final(h),
        NativeOrdinaryFirstVisit::UnknownTerminal(out)),
{
    reveal(ordinary_native_first_visit);
    let (segment, args, Ghost(view)) = entered;
    let ghost (origin, child_entry, parent, child) = view;
    let (row, _, _) = ordinary_native_unknown_message_code(program, compiler, parse, Ghost(parser));
    proof {
        crate::buffer_rules::byte_units();
        crate::front_guard::ordinary_unknown_message_call_code(program@, compiler@, parser);
        crate::front_guard::ordinary_parse_path_heap(program@, compiler@, child_entry.0, child_entry.2);
        assert(values(child_entry.0.last().slots) =~= args@);
        let message = h.heap@[args@[0] as int]@;
        assert(crate::front_guard::UNKNOWN@.len() == 17);
        assert(message =~= Seq::new(17, |i: int| crate::front_guard::UNKNOWN@[i] as u64));
    }
    let id = match program[row].code[24].kind {
        Kind::Call(id) => id,
        _ => { assert(false); 0 },
    };
    let child_len = program[id].code.len();
    proof { assert(child_len == program@[id as int].code@.len()); }
    let Ghost(body) = ordinary_first_message_body_model(h, &segment, args, id, program, compiler,
        Ghost(files), Ghost(parser), Ghost(child), Ghost(child_entry));
    let ghost call = origin.0.len()-1;
    proof {
        ordinary_line_chain(origin, child_entry, body);
        assert(120 <= call && call+8 == body.0.len()-1);
        assert(body.0[call] == origin.0.last());
        assert forall |i: int| call+1 <= i < body.0.len() implies (#[trigger] body.0[i]).callers ==
            origin.0.last().callers.push(crate::front_guard::Waiting {
                id: row, vm: origin.0.last().vm, slots: origin.0.last().slots
            }) by {
            assert(call+1 == child_entry.0.len()-1);
        };
    }
    let ghost returned = crate::front_guard::ordinary_message_resume_path(
        program@, compiler@, parser, body.0, body.1, body.2, call);
    let ghost finished = *h;
    proof {
        let cells = finished.heap@[args@[0] as int]@;
        assert(cells.len() == 27);
    }
    binary::ordinary_message_fail_read(h, args[0],
        Ghost((program@, compiler@, files, row, parent)));
    let ghost terminal = crate::front_guard::ordinary_message_fail_path(
        program@, compiler@, parser, returned.0, returned.1, returned.2, h.fuel as usize);
    proof {
        ordinary_line_chain(origin, body, returned);
        assert(ordinary_line_extends(returned, terminal)) by {
            assert(terminal.0.take(returned.0.len() as int) =~= returned.0);
            assert(terminal.1.take(returned.1.len() as int) =~= returned.1);
            assert(terminal.2 == returned.2);
            assert(terminal.2.v.take(returned.2.v.len() as int) =~= returned.2.v);
            assert(terminal.2.seg.take(returned.2.seg.len() as int) =~= returned.2.seg);
        }
        ordinary_line_chain(origin, returned, terminal);
        crate::front_guard::ordinary_parse_row_frame(
            program@, compiler@, terminal.0, terminal.2, terminal.2.v.len()-1);
        assert(h.pending@ == crate::procedure::byte_values(finished.heap@[args@[0] as int]@));
    }
    (segment, args[0], Ghost((origin, terminal, parent)))
}

// Select a verified first visit using the bytes from the original read.
#[verifier::spinoff_prover]
fn ordinary_first_visit_from_native_guard(
    h: &mut H, entered: NativeOrdinaryGuarded, compiler: &[u8], input: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(root): Ghost<crate::procedure::ReplayStart>, Ghost(sites): Ghost<OrdinaryParseSites>,
) -> (out: Result<NativeOrdinaryFirstVisit, crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        crate::front_guard::parse_write_code(fs, sites.row), procedure::valid_program(fs, procedure::PRIMITIVES@),
        sites.row < fs.len() && crate::front_guard::lookup_body(fs, sites.row),
        crate::front_guard::operation_site(fs[sites.row as int].code@),
        20 < fs[sites.row as int].code@.len()
            && fs[sites.row as int].code@[19].kind == Kind::Local(crate::control::Local::Get(6)),
        crate::front_guard::name_branch(fs, sites.row, sites.neg) && crate::front_guard::neg_code(fs, sites.neg),
        crate::front_guard::lookup_index(fs, compiler@, sites.parse),
        fs[sites.parse as int].code@.len() <= usize::MAX && fs[sites.row as int].code@.len() <= usize::MAX,
        !entered.2,
        ordinary_native_guarded(fs, compiler@, files, root, sites.parse, input@, old(h), entered),
    ensures out.is_ok() ==> ordinary_native_first_visit(fs, compiler@, files, root, sites, input@,
        final(h), out.unwrap()),
{
    reveal(ordinary_native_guarded);
    reveal(ordinary_native_first_visit);
    let ghost (_, at, _) = entered.3@;
    proof {
        crate::front_guard::ordinary_line_limit_step(input@, 0);
    }
    if input[0] == b'\n' {
        let visit = ordinary_first_lf_from_native_guard(h, entered, compiler, Ghost(fs), Ghost(files),
            Ghost(root), Ghost(sites), Ghost(input@))?;
        Ok(NativeOrdinaryFirstVisit::Lf(visit))
    } else {
        let visit = ordinary_first_line_from_native_guard(h, entered, compiler, Ghost(fs), Ghost(files),
            Ghost(root), Ghost(sites), Ghost(input@))?;
        if visit.2.1 == 0 {
            ordinary_first_scanned_no_fields(h, visit, compiler, Ghost(fs), Ghost(files),
                Ghost(root), Ghost(sites), Ghost(at), Ghost(input@))
        } else {
            ordinary_first_scanned_operation(h, visit, compiler, Ghost(fs), Ghost(files),
                Ghost(root), Ghost(sites), Ghost(at), Ghost(input@))
        }
    }
}

// Feed the actual f4 result and saved byte to the original blank decision.
#[verifier::spinoff_prover]
fn ordinary_line_noncomment_blank_decide(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, source: u64, start: ReplayWord,
    compiler: &[u8], Ghost(input): Ghost<Seq<u8>>,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(fields_at): Ghost<render::Positions>, Ghost(space_at): Ghost<render::Positions>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(u64, ReplayWord, bool, Ghost<(OrdinaryLineTrace, crate::front_guard::LineScan)>),
    crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.parse, files) && p.at[19].live
            && q.located(fs, compiler@, sites.line, files) && fields_at.located(fs, compiler@, sites.fields, files)
            && space_at.located(fs, compiler@, crate::front_guard::ordinary_field_space_id(fs, sites.fields), files),
        ordinary_line_fields_input(old(h), old(segment), fs, compiler@, sites.parse, trace, source, start, input),
        trace.0.last().heap.balanced() && trace.0.last().heap.size() <= crate::buffer_rules::HANDLE_LIMIT,
        start.value < input.len() && input[start.value as int] != 10 && input[start.value as int] != 35,
        old(h).fuel >= ordinary_line_fields_cost(input, start) + 83,
    ensures final(segment).shaped() && old(h).env(final(h)),
        out.is_ok() ==> ({
            let (table, stop, blank, observation) = out.unwrap();
            let ((turns, answers, path), scan) = observation@;
            let a = trace.0.last();
            let b = turns.last();
            let byte = input[start.value as int] as u64;
            let end = crate::front_guard::line_limit(input, start.value as int);
            &&& ordinary_line_extends(trace, (turns, answers, path))
            &&& turns.len() == answers.len()+1 && path.v.len() == turns.len() && path.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, path)
            &&& stop == scan.end.slots[1] && stop.value == end && scan.passes.len() == end-start.value+1
            &&& table == old(h).heap@.len() && old(h).empty_added(final(h))
            &&& blank == (byte == 32 || byte == 9 || byte == 10 || byte == 13 || byte == 12)
            &&& b.id == sites.fields && b.vm.frame == (crate::control::ReplayFrame {
                pc: if blank { 28 } else { 33 }, base: 0, depth: 4 })
            &&& b.slots.len() == 7 && b.slots.take(4) == seq![a.slots[0], start, stop, expansion::lit(1)]
            &&& b.slots[4] == expansion::lit(table) && b.slots[5] == expansion::lit(byte)
            &&& b.vm.stack.len() == 0 && final(h).stack@.len() == 0
            &&& expansion::sourced(final(segment), start) && expansion::sourced(final(segment), stop)
            &&& b.segment == *final(segment) && path.seg.last() == *final(segment)
            &&& b.heap.words() == final(h).heap@ && b.heap.free() == final(h).memory && b.heap.balanced()
            &&& b.vm.fuel == final(h).fuel && fields_at.at[if blank { 28int } else { 33int }].live
            &&& final(h).fault == 0 && final(h).fuel + ordinary_line_fields_cost(input, start) + 83 == old(h).fuel
        }),
{
    let (table, byte, stop, space, Ghost(observed)) = ordinary_line_noncomment_space_model(
        h, segment, source, start, compiler, Ghost(input), Ghost(fs), Ghost(files), Ghost(p), Ghost(q),
        Ghost(sites), Ghost(fields_at), Ghost(space_at), Ghost(trace))?;
    let ghost (ready, scan) = observed;
    let ghost after_space = *h;
    let (blank, Ghost(finished)) = ordinary_field_blank_model(
        h, segment, crate::control::literal(byte), space, compiler, Ghost(fs), Ghost(files),
        Ghost(fields_at), Ghost(sites), Ghost(ready))?;
    proof {
        ordinary_line_chain(trace, ready, finished);
        assert(after_space.heap@ == h.heap@);
        assert(old(h).empty_added(h));
    }
    Ok((table, stop, blank, Ghost((finished, scan))))
}

// Complete the first blank visit through the next actual fields guard.
#[verifier::spinoff_prover]
fn ordinary_line_noncomment_blank_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, source: u64, start: ReplayWord,
    compiler: &[u8], Ghost(input): Ghost<Seq<u8>>,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(fields_at): Ghost<render::Positions>, Ghost(space_at): Ghost<render::Positions>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(u64, ReplayWord, ReplayWord, bool, Ghost<(OrdinaryLineTrace, crate::front_guard::LineScan)>),
    crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.parse, files) && p.at[19].live
            && q.located(fs, compiler@, sites.line, files) && fields_at.located(fs, compiler@, sites.fields, files)
            && space_at.located(fs, compiler@, crate::front_guard::ordinary_field_space_id(fs, sites.fields), files),
        ordinary_line_fields_input(old(h), old(segment), fs, compiler@, sites.parse, trace, source, start, input),
        trace.0.last().heap.balanced() && trace.0.last().heap.size() <= crate::buffer_rules::HANDLE_LIMIT,
        start.value < input.len() && input[start.value as int] != 10 && input[start.value as int] != 35,
        old(h).fuel >= ordinary_line_fields_cost(input, start) + 83
            + if input[start.value as int] == 32 || input[start.value as int] == 9
                || input[start.value as int] == 13 || input[start.value as int] == 12 { 15int } else { 0int },
    ensures final(segment).shaped() && old(h).env(final(h)),
        out.is_ok() ==> ({
            let (table, stop, cursor, blank, observation) = out.unwrap();
            let ((turns, answers, path), scan) = observation@;
            let a = trace.0.last();
            let b = turns.last();
            let byte = input[start.value as int] as u64;
            let end = crate::front_guard::line_limit(input, start.value as int);
            &&& ordinary_line_extends(trace, (turns, answers, path))
            &&& turns.len() == answers.len()+1 && path.v.len() == turns.len() && path.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, path)
            &&& stop == scan.end.slots[1] && stop.value == end && scan.passes.len() == end-start.value+1
            &&& table == old(h).heap@.len() && old(h).empty_added(final(h))
            &&& blank == (byte == 32 || byte == 9 || byte == 10 || byte == 13 || byte == 12)
            &&& b.id == sites.fields && b.vm.frame == (crate::control::ReplayFrame {
                pc: if blank { if cursor.value == stop.value { 83 } else { 9 } } else { 33 }, base: 0, depth: 4 })
            &&& b.slots.len() == 7 && b.slots.take(4) == seq![a.slots[0], cursor, stop, expansion::lit(1)]
            &&& if blank { cursor.value as int == start.value as int + 1 } else { cursor == start }
            &&& expansion::sourced(final(segment), cursor)
            &&& blank && cursor.value < stop.value ==> crate::front_guard::ordinary_field_read_start(b, sites.fields)
            &&& b.slots[4] == expansion::lit(table) && b.slots[5] == expansion::lit(byte)
            &&& b.vm.stack.len() == 0 && final(h).stack@.len() == 0
            &&& expansion::sourced(final(segment), start) && expansion::sourced(final(segment), stop)
            &&& b.segment == *final(segment) && path.seg.last() == *final(segment)
            &&& b.heap.words() == final(h).heap@ && b.heap.free() == final(h).memory && b.heap.balanced()
            &&& b.vm.fuel == final(h).fuel && fields_at.at[b.vm.frame.pc as int].live
            &&& final(h).fault == 0 && final(h).fuel + ordinary_line_fields_cost(input, start) + 83
                + (if blank { 15int } else { 0int }) == old(h).fuel
        }),
{
    let (table, stop, blank, Ghost(observed)) = ordinary_line_noncomment_blank_decide(
        h, segment, source, start, compiler, Ghost(input), Ghost(fs), Ghost(files), Ghost(p), Ghost(q),
        Ghost(sites), Ghost(fields_at), Ghost(space_at), Ghost(trace))?;
    let ghost (decided, scan) = observed;
    let mut cursor = start;
    if blank {
        let ghost after_decision = *h;
        proof {
            let before = trace.0.last();
            let point = decided.0.last();
            crate::front_guard::ordinary_line_limit_step(input, start.value as int);
            crate::front_guard::ordinary_parse_path_heap(fs, compiler@, trace.0, trace.2);
            crate::front_guard::ordinary_parse_path_heap(fs, compiler@, decided.0, decided.2);
            assert(point.slots[0] == before.slots[0] && point.slots[1] == start && point.slots[2] == stop);
            assert(point.slots[3] == expansion::lit(1));
            assert(0 < source < old(h).heap@.len());
            assert(h.heap@[source as int] == old(h).heap@[source as int]);
            assert(point.heap.words()[source as int]@.len() == input.len());
            assert(point.heap.handle(source as int));
            assert(point.vm.fuel == h.fuel && point.heap.words() == h.heap@ && point.heap.free() == h.memory);
            assert(crate::front_guard::ordinary_field_blank_advance_start(point, sites.fields));
        }
        let (done, Ghost(finished)) = ordinary_field_blank_advance_model(
            h, segment, &mut cursor, stop, compiler, Ghost(fs), Ghost(files),
            Ghost(fields_at), Ghost(sites), Ghost(decided))?;
        proof {
            ordinary_line_chain(trace, decided, finished);
            assert(after_decision.heap@ == h.heap@);
            assert(old(h).empty_added(h));
            assert(done == (cursor.value == stop.value));
            assert(finished.0.last().slots.take(4) =~= seq![trace.0.last().slots[0], cursor, stop, expansion::lit(1)]);
        }
        Ok((table, stop, cursor, blank, Ghost((finished, scan))))
    } else {
        Ok((table, stop, cursor, blank, Ghost((decided, scan))))
    }
}

#[verifier::spinoff_prover]
fn ordinary_observed_zero_fields(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    source: u64, cursor: ReplayWord, stop: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(w): Ghost<Seq<ModeMachine>>, Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>,
    Ghost(path): Ghost<crate::front_guard::DrivePath>,
) -> (out: Result<(u64, Ghost<(Seq<ModeMachine>, Seq<crate::front_guard::ModeAnswer>,
    crate::front_guard::DrivePath)>), crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.parse, files) && p.at[25].live
            && q.located(fs, compiler@, sites.fields, files),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int),
        crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path),
        crate::front_guard::ordinary_zero_fields_machine(w.last(), sites.parse),
        ({
            let a = w.last();
            &&& a.vm.stack[0].value == source && a.vm.stack[1] == cursor && a.vm.stack[2] == stop
            &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@
            &&& a.heap.free() == old(h).memory && a.heap.balanced()
            &&& a.segment == *old(segment)
            &&& expansion::sourced(old(segment), cursor) && expansion::sourced(old(segment), stop)
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).fuel >= 16,
        old(h).stack@ == seq![source, cursor.value, stop.value, 1u64],
    ensures final(h).fuel + 16 == old(h).fuel && final(h).fault == 0 && old(h).env(final(h)),
        old(h).empty_added(final(h)) && final(h).stack@ == seq![old(h).heap@.len() as u64],
        final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (table, view) = out.unwrap();
            let (turns, answers, extended) = view@;
            let a = w.last();
            let b = turns.last();
            let v = extended.v;
            let j = w.len()-1;
            &&& table == old(h).heap@.len()
            &&& turns.len() == w.len()+11 && answers.len() == o.len()+11
            &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& extended.start == path.start && extended.budget == path.budget
            &&& v.len() == turns.len() && extended.seg.len() == turns.len()
            &&& v.take(w.len() as int) == path.v && extended.seg.take(w.len() as int) == path.seg
            &&& b.id == sites.parse && b.vm.frame == (crate::control::ReplayFrame { pc: 26, ..a.vm.frame })
            &&& b.vm.stack == seq![expansion::lit(table)] && b.vm.fuel == final(h).fuel
            &&& b.callers == a.callers && b.slots == a.slots && b.files == a.files
            &&& a.heap.text_effect(&b.heap, Seq::empty(), Ok(table as usize))
            &&& b.heap.valid() && b.heap.balanced() && b.heap.kind() == 0
            &&& b.heap.words() == final(h).heap@ && b.heap.free() == final(h).memory
            &&& b.segment == *final(segment) && extended.seg.last() == *final(segment)
            &&& v[j].call(fs, v[j+1]) && v[j+10].resume(fs, v[j+11])
            &&& RowTrace::ordinary_shallower(v, j+1).index_of_first(true) == Some(10)
            &&& v[j+1].active.slots.take(4) == a.vm.stack && v[j+1].active.id == sites.fields
            &&& v[j+10].callers == v[j].callers.push(v[j].active)
            &&& v[j+11].callers == v[j].callers
            &&& v[j+4].active.vm.frame.pc == 3 && v[j+9].active.vm.frame.pc == 83
            &&& v[j+9].active.vm.fuel + 7 == v[j+4].active.vm.fuel
            &&& v[j+6].active.vm.stack == seq![cursor, stop] && p.at[26].live
        }),
{
    let ghost a = w.last();
    proof {
        crate::front_guard::ordinary_zero_fields_code(fs, sites.parse, sites.line, sites.fields, sites.row);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        let before = path.v.last().heaps.last();
        assert(before.active() == a.heap.active() && before.active() <= before.used() <= 32_000_000);
    }
    let (table, Ghost(states)) = binary::ordinary_zero_fields_read_at(h, source, cursor.value, stop.value,
        Ghost((fs, compiler@, files, sites.parse, sites.fields, p, q)));
    let ghost heap = {
        let opened = states[1];
        let bytes = Seq::<u8>::empty();
        crate::buffer_rules::byte_units();
        assert(opened.heap@[table as int]@ =~= Seq::new(bytes.len(), |i: int| bytes[i] as u64));
        a.heap.ordinary_text_heap(opened.heap, opened.memory as usize, bytes)
    };
    let (Ghost(compared), equal, condition) = ordinary_record_line_compare(segment, cursor, stop);
    let (seal, equal) = equal?;
    let (branch_seal, branch_word) = condition.unwrap()?;
    let ghost steps = Seq::new(states.len(), |i: int| (states[i].stack@, states[i].fuel));
    proof { assert(steps[6] == (seq![1u64], states[6].fuel)); }
    let ghost result = crate::front_guard::ordinary_zero_fields_path(fs, compiler@,
        sites.parse, sites.line, sites.fields, sites.row, w, o, path, steps,
        heap, compared, *segment, (seal, equal.unwrap()), (branch_seal, branch_word.unwrap()));
    Ok((table, Ghost(result)))
}

#[verifier::spinoff_prover]
fn ordinary_zero_fields_record(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>,
    Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(heap): Ghost<crate::mode_heap::ModeHeap>,
) -> (out: Ghost<(Seq<H>, crate::mode_heap::ModeHeap, crate::scalar_closure::ReplaySegment,
    expansion::Written, expansion::Written)>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.parse, files) && p.at[20].live
            && q.located(fs, compiler@, sites.fields, files),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@ == seq![0u64] && old(h).fuel == 499999742 && old(h).heap@.len() == 44,
        heap.valid() && heap.balanced() && heap.kind() == 0 && heap.size() == 44,
        heap.words() == old(h).heap@ && heap.free() == old(h).memory && heap.active() <= 32_000_000,
        old(segment).shaped() && old(segment).nodes().len() + 8 <= crate::audit_rules::K5_ROWS,
    ensures ({
        let (states, result_heap, compared, equal, condition) = out@;
        &&& states.len() == 15
        &&& states[0].stack@.len() == 0 && states[0].fuel == 499999741
        &&& states[1].stack@ == seq![1u64] && states[1].fuel == 499999740
        &&& states[2].stack@ == seq![1u64, 0] && states[2].fuel == 499999739
        &&& states[3].stack@ == seq![1u64, 0, 0] && states[3].fuel == 499999738
        &&& states[4].stack@ == seq![1u64, 0, 0, 1] && states[4].fuel == 499999737
        &&& states[5].stack@.len() == 0 && states[5].fuel == 499999733
        &&& states[6].stack@ == seq![44u64] && states[6].fuel == 499999731
        &&& states[7].stack@.len() == 0 && states[7].fuel == 499999730
        &&& states[8].stack@.len() == 0 && states[8].fuel == 499999729
        &&& states[9].stack@ == seq![0u64] && states[9].fuel == 499999728
        &&& states[10].stack@ == seq![0u64, 0] && states[10].fuel == 499999727
        &&& states[11].stack@ == seq![1u64] && states[11].fuel == 499999723
        &&& states[12].stack@.len() == 0 && states[12].fuel == 499999722
        &&& states[13] == states[12] && states[14] == *final(h)
        &&& final(h).stack@ == seq![44u64] && final(h).fuel == 499999721 && final(h).fault == 0
        &&& old(h).env(final(h)) && old(h).empty_added(final(h))
        &&& result_heap.valid() && result_heap.balanced() && result_heap.kind() == 0
        &&& result_heap.words() == final(h).heap@ && result_heap.free() == final(h).memory
        &&& heap.text_effect(&result_heap, Seq::empty(), Ok(44))
        &&& expansion::emitted(old(segment), &compared,
            expansion::Expansion::Numeric(10, expansion::lit(0), expansion::lit(0)), equal)
        &&& expansion::emitted(&compared, final(segment), expansion::Expansion::Condition(equal.0), condition)
        &&& final(segment).shaped() && final(segment).nodes().len() == old(segment).nodes().len() + 8
    }),
{
    proof { crate::front_guard::ordinary_zero_fields_code(fs, sites.parse, sites.line, sites.fields, sites.row); }
    let ((start, stop), Ghost(states)) = binary::ordinary_zero_fields_read(h,
        Ghost((fs, compiler@, files, sites.parse, sites.fields, p, q)));
    let ghost next = {
        let opened = states[6];
        let bytes = Seq::<u8>::empty();
        crate::buffer_rules::byte_units();
        assert(opened.heap@[44]@ =~= Seq::new(bytes.len(), |i: int| bytes[i] as u64));
        heap.ordinary_text_heap(opened.heap, opened.memory as usize, bytes)
    };
    let (Ghost(compared), equal, condition) = ordinary_line_compare(segment, start, stop);
    Ghost((states, next, compared, equal, condition))
}

#[verifier::spinoff_prover]
fn ordinary_first_zero_fields_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>,
    Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(w): Ghost<Seq<ModeMachine>>, Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>,
    Ghost(path): Ghost<crate::front_guard::DrivePath>,
) -> (out: Ghost<(Seq<ModeMachine>, Seq<crate::front_guard::ModeAnswer>, crate::front_guard::DrivePath)>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.parse, files) && p.at[20].live
            && q.located(fs, compiler@, sites.fields, files),
        w.len() == 159 && o.len() == 158 && path.v.len() == 159,
        crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, 158),
        crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path),
        RowTrace::ordinary_shallower(path.v, 122).index_of_first(true) == Some(2),
        RowTrace::ordinary_shallower(path.v, 131).index_of_first(true) == Some(4),
        RowTrace::ordinary_shallower(path.v, 143).index_of_first(true) == Some(15),
        ({
            let a = w[158];
            &&& a.id == sites.parse && a.vm.frame == (crate::control::ReplayFrame { pc: 20, base: 0, depth: 3 })
            &&& a.vm.fuel == 499999742 && a.vm.stack == seq![expansion::lit(0)]
            &&& a.slots.len() == 8 && a.slots[0].value == 1 && a.slots[3] == expansion::lit(0)
            &&& a.heap.kind() == 0 && a.heap.valid() && a.heap.balanced() && a.heap.size() == 44
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& *old(segment) == a.segment && a.segment.shaped()
            &&& a.segment.nodes().len() + 8 <= crate::audit_rules::K5_ROWS
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@ == seq![0u64] && old(h).fuel == 499999742 && old(h).heap@.len() == 44,
    ensures ({
        let (turns, answers, extended) = out@;
        let v = extended.v;
        let b = turns[174];
        &&& turns.len() == 175 && answers.len() == 174 && turns.take(159) == w && answers.take(158) == o
        &&& v.len() == 175 && v.take(159) == path.v && extended.seg.take(159) == path.seg
        &&& extended.start == path.start && extended.budget == path.budget
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, 174)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
        &&& RowTrace::ordinary_prefix(fs, compiler@, v) && v[163].call(fs, v[164])
        &&& v[173].resume(fs, v[174]) && RowTrace::ordinary_shallower(v, 164).index_of_first(true) == Some(10)
        &&& RowTrace::ordinary_shallower(v, 122).index_of_first(true) == Some(2)
        &&& RowTrace::ordinary_shallower(v, 131).index_of_first(true) == Some(4)
        &&& RowTrace::ordinary_shallower(v, 143).index_of_first(true) == Some(15)
        &&& b.id == sites.parse && b.vm.frame == (crate::control::ReplayFrame { pc: 26, base: 0, depth: 3 })
        &&& b.vm.stack == seq![expansion::lit(44)] && b.vm.fuel == final(h).fuel && final(h).fuel == 499999721
        &&& b.callers == w[158].callers && b.slots == w[158].slots.update(5, expansion::lit(0))
        &&& w[158].heap.text_effect(&b.heap, Seq::empty(), Ok(44))
        &&& b.heap.words() == final(h).heap@ && b.heap.free() == final(h).memory
        &&& b.heap.valid() && b.heap.balanced() && b.heap.size() == 45 && b.heap.words()[44]@.len() == 0
        &&& b.segment == *final(segment) && b.segment.shaped()
        &&& b.segment.nodes().len() == old(segment).nodes().len() + 8
        &&& final(h).stack@ == seq![44u64] && final(h).fault == 0
        &&& old(h).env(final(h)) && old(h).empty_added(final(h))
    }),
{
    let ghost a = w[158];
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        let heap = path.v.last().heaps.last();
        assert(heap.words() == a.heap.words());
        assert(heap.active() == a.heap.active());
        assert(heap.active() <= heap.used() <= 32_000_000);
    }
    let Ghost(view) = ordinary_zero_fields_record(h, segment, compiler, Ghost(fs), Ghost(files),
        Ghost(p), Ghost(q), Ghost(sites), Ghost(a.heap));
    let ghost (states, heap, compared, equal, condition) = view;
    let ghost steps = Seq::new(states.len(), |i: int| (states[i].stack@, states[i].fuel));
    proof { assert(steps[11] == (seq![1u64], 499999723u64)); }
    let ghost (turns, answers, returned) = crate::front_guard::ordinary_zero_fields_finish(
        fs, compiler@, sites.parse, sites.line, sites.fields, sites.row, w, o, path, steps,
        heap, compared, *segment, (equal, condition));
    Ghost((turns, answers, returned))
}
#[verifier::spinoff_prover]
fn ordinary_parse_fields_gate_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, table: u64, compiler: &[u8],
    Ghost(word): Ghost<ReplayWord>,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(u64, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.parse, files) && p.at[26].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == sites.parse && a.vm.frame.pc == 26 && a.vm.frame.base == 0
            &&& a.vm.stack == seq![word] && word.value == table && a.slots.len() == 8
            &&& expansion::sourced(old(segment), word)
            &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.segment == *old(segment) && a.segment.shaped()
            &&& a.heap.valid() && a.heap.handle(table as int) && !crate::buffer_rules::is_stream_spec(0, table)
            &&& a.heap.words()[table as int]@.len() <= 524288
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@ == seq![table] && old(h).fuel >= 6,
    ensures final(h).fault == 0 && final(h).stack@.len() == 0 && final(h).fuel + 6 == old(h).fuel,
        old(h).env(final(h)) && old(h).heap@ == final(h).heap@ && final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (length, receipt) = out.unwrap();
            let (turns, answers, extended) = receipt@;
            let a = trace.0.last();
            let b = turns.last();
            &&& length == old(h).heap@[table as int]@.len()
            &&& ordinary_line_extends(trace, (turns, answers, extended))
            &&& turns.len() == trace.0.len()+4 && answers.len()+1 == turns.len()
            &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& b == (ModeMachine { slots: a.slots.update(6, word), vm: b.vm, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame {
                pc: if old(h).heap@[table as int]@.len() == 0 { 38 } else { 30 }, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel && extended.seg.last() == *final(segment)
            &&& extended.v.last().heaps == trace.2.v.last().heaps.push(trace.2.v.last().heaps.last())
            &&& expansion::sourced(final(segment), word) && p.at[b.vm.frame.pc as int].live
        }),
{
    let ghost (w, o, path) = trace;
    proof {
        crate::front_guard::ordinary_empty_skip_code(fs, sites.parse, sites.line, sites.fields, sites.row);
        crate::buffer_rules::byte_units();
        assert(h.valid(table));
    }
    let (condition, Ghost(states)) = binary::ordinary_parse_fields_gate_read(h, table,
        Ghost((fs, compiler@, files, sites.parse, p)));
    let (seal, written) = segment.expand(expansion::Expansion::Condition(crate::control::literal(condition)))?;
    let ghost steps = Seq::new(states.len(), |i: int| (states[i].stack@, states[i].fuel));
    let ghost result = crate::front_guard::ordinary_parse_fields_gate_path(
        fs, compiler@, sites.parse, sites.line, sites.fields, sites.row, w, o, path,
        word, steps, *segment, (seal, written.unwrap()));
    Ok((condition, Ghost(result)))
}


// Continue the nonempty gate on its live H through the row-call prologue.
#[verifier::spinoff_prover]
fn ordinary_row_call_setup_model(
    h: &mut H, segment: &crate::scalar_closure::ReplaySegment, words: [u64; 5], compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: ([u64; 5], Ghost<(OrdinaryLineTrace, crate::front_guard::RowEntry)>))
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.parse, files) && p.at[30].live
            && q.located(fs, compiler@, sites.row, files),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0
            && old(h).stack@.len() == 0 && old(h).fuel >= 10,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            let args = crate::front_guard::ordinary_row_call_setup_words(a.slots);
            let t = a.slots[6].value as int;
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == sites.parse && a.vm.frame.pc == 30 && a.vm.frame.base == 0
            &&& 1 <= a.vm.frame.depth <= 4 && a.vm.stack.len() == 0 && a.slots.len() == 8
            &&& a.heap.handle(t) && a.heap.words()[t]@.len() > 0
            &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.segment == *segment && words@ == values(args)
            &&& forall |i:int| 0 <= i < 5 ==> expansion::sourced(segment, #[trigger] args[i])
        }),
    ensures ({
        let (actual, view) = out;
        let (extended, entry) = view@;
        let (turns, answers, path) = extended;
        let a = trace.0.last();
        let b = turns.last();
        let j = trace.0.len()-1;
        let c = turns[j+5];
        let args = crate::front_guard::ordinary_row_call_setup_words(a.slots);
        &&& ordinary_line_extends(trace, extended)
        &&& turns.len() == trace.0.len()+6 && answers.len()+1 == turns.len()
        &&& path.v.len() == turns.len() && path.seg.len() == turns.len()
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, path)
        &&& c == (ModeMachine { vm: c.vm, ..a })
        &&& c.vm.frame == (crate::control::ReplayFrame { pc: 35, ..a.vm.frame })
        &&& c.vm.stack == args && c.vm.fuel+5 == a.vm.fuel
        &&& path.v[j+5].call(fs,path.v[j+6])
        &&& path.v[j+5].heaps == trace.2.v.last().heaps && path.v[j+6].heaps == trace.2.v.last().heaps
        &&& b.id == sites.row && b.vm.frame == (crate::control::ReplayFrame {
            pc: 0, base: 0, depth: (a.vm.frame.depth+1) as usize })
        &&& actual@ == words@ && b.slots.len() == fs[sites.row as int].slots && b.slots.take(5) == args
        &&& b.callers == a.callers.push(crate::front_guard::Waiting {
            id: sites.parse, vm: c.vm, slots: a.slots })
        &&& b.heap == a.heap && b.heap.words() == final(h).heap@ && b.heap.free() == final(h).memory
        &&& b.segment == *segment && b.files == a.files && path.seg[j+5] == *segment && path.seg[j+6] == *segment
        &&& forall |i:int| 0 <= i < 5 ==> expansion::sourced(segment, #[trigger] b.slots[i])
        &&& entry.states == Seq::new(6, |i:int| path.v[j+i].active.vm)
        &&& entry.slots == a.slots && entry.loads(fs,sites.parse,sites.row,path.v[j+6].active)
        &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel
        &&& final(h).fault == 0 && final(h).stack@.len() == 0 && final(h).fuel+10 == old(h).fuel
        &&& old(h).env(final(h)) && final(h).heap == old(h).heap && q.at[0].live
    }),
{
    let ghost (w, o, path) = trace;
    proof { crate::front_guard::ordinary_row_call_setup_code(fs,sites.parse,sites.line,sites.fields,sites.row); }
    let Ghost(pushed) = binary::ordinary_row_call_setup_push(h, words,
        Ghost((fs,compiler@,files,sites.parse,sites.row,p)));
    let actual = binary::ordinary_row_call_setup_enter(h, Ghost((fs,compiler@,files,sites.parse,sites.row,p,q)));
    let ghost fuel = Seq::new(5, |i:int| pushed[i].fuel);
    let ghost observed = render::entry_slots(fs[sites.row as int], actual@, 5);
    let ghost (turns, answers, extended, entry) = crate::front_guard::ordinary_row_call_setup_path(
        fs,compiler@,sites.parse,sites.line,sites.fields,sites.row,w,o,path,fuel,h.fuel,observed);
    proof {
        let b = turns.last();
        let args = crate::front_guard::ordinary_row_call_setup_words(w.last().slots);
        assert forall |i:int| 0 <= i < 5 implies expansion::sourced(segment, #[trigger] b.slots[i]) by {
            assert(b.slots.take(5)[i] == b.slots[i]);
            assert(b.slots[i] == args[i]);
        }
    }
    (actual, Ghost(((turns, answers, extended), entry)))
}

// Enter parse_row and measure the original rows buffer on that receiver.
#[verifier::spinoff_prover]
fn ordinary_row_call_length_model(
    h: &mut H, segment: &crate::scalar_closure::ReplaySegment, words: [u64; 5], compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: ([u64; 5], u64, Ghost<(OrdinaryLineTrace, crate::front_guard::RowEntry)>))
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        crate::front_guard::parse_write_code(fs, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX, fs[sites.row as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.parse, files) && p.at[30].live
            && q.located(fs, compiler@, sites.row, files),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0
            && old(h).stack@.len() == 0 && old(h).fuel >= 15,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            let args = crate::front_guard::ordinary_row_call_setup_words(a.slots);
            let t = a.slots[6].value as int;
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == sites.parse && a.vm.frame.pc == 30 && a.vm.frame.base == 0
            &&& 1 <= a.vm.frame.depth <= 4 && a.vm.stack.len() == 0 && a.slots.len() == 8
            &&& a.heap.handle(t) && a.heap.words()[t]@.len() > 0
            &&& a.heap.handle(words[1] as int) && !crate::buffer_rules::is_stream_spec(0, words[1])
            &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.segment == *segment && words@ == values(args)
            &&& forall |i: int| 0 <= i < 5 ==> expansion::sourced(segment, #[trigger] args[i])
        }),
    ensures ({
        let (actual, length, result) = out;
        let ((turns, answers, path), entry) = result@;
        let a = trace.0.last();
        let j = trace.0.len()-1;
        let c = turns[j+5];
        let child = turns[j+6];
        let b = turns.last();
        let args = crate::front_guard::ordinary_row_call_setup_words(a.slots);
        &&& ordinary_line_extends(trace, (turns, answers, path))
        &&& turns.len() == trace.0.len()+9 && answers.len()+1 == turns.len()
        &&& path.v.len() == turns.len() && path.seg.len() == turns.len()
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, path)
        &&& turns[j] == a
        &&& c == (ModeMachine { vm: c.vm, ..a })
        &&& c.vm.frame == (crate::control::ReplayFrame { pc: 35, ..a.vm.frame })
        &&& child.id == sites.row && child.vm.frame == (crate::control::ReplayFrame {
            pc: 0, base: 0, depth: (a.vm.frame.depth+1) as usize })
        &&& child.slots.len() == 24
        &&& child.callers == a.callers.push(crate::front_guard::Waiting { id: sites.parse, vm: c.vm, slots: a.slots })
        &&& child.slots.take(5) == args && actual@ == words@
        &&& b == (ModeMachine { vm: b.vm, slots: child.slots.update(5, expansion::lit(length)), ..child })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 3, ..child.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel
        &&& b.heap == a.heap
        &&& b.heap.words() == final(h).heap@ && b.heap.free() == final(h).memory && b.segment == *segment
        &&& path.v[j+5].call(fs, path.v[j+6])
        &&& path.v[j+5].heaps == path.v[j].heaps && path.v[j+6].heaps == path.v[j].heaps
        &&& path.v[j+7].heaps == path.v[j+6].heaps
        &&& path.v.last().heaps == path.v[j+6].heaps.push(path.v[j+6].heaps.last())
        &&& path.seg[j+5] == *segment && path.seg[j+6] == *segment
        &&& entry.states == Seq::new(6, |i: int| path.v[j+i].active.vm)
        &&& entry.slots == a.slots && entry.loads(fs, sites.parse, sites.row, path.v[j+6].active)
        &&& length == old(h).heap@[words[1] as int]@.len()
        &&& final(h).fault == 0 && final(h).stack@.len() == 0 && final(h).fuel+15 == old(h).fuel
        &&& old(h).env(final(h)) && final(h).heap == old(h).heap && q.at[3].live
    }),
{
    let (actual, Ghost(entered)) = ordinary_row_call_setup_model(h, segment, words, compiler,
        Ghost(fs), Ghost(files), Ghost(p), Ghost(q), Ghost(sites), Ghost(trace));
    let ghost (next, entry) = entered;
    proof {
        crate::front_guard::ordinary_row_length_code(fs, sites.row);
        assert(actual[1] == words[1]);
        assert(next.0.last().slots[1].value == actual[1]);
    }
    let (length, Ghost(measured)) = ordinary_row_length_model(h, segment, actual[1], compiler,
        Ghost(fs), Ghost(files), Ghost(q), Ghost(sites.row), Ghost(next));
    proof {
        ordinary_line_chain(trace, next, measured);
        let j = trace.0.len()-1;
        assert(measured.0[j] == trace.0.last() && measured.2.v[j] == trace.2.v.last());
        assert(measured.0[j+6] == next.0.last() && measured.2.v[j+6] == next.2.v.last());
    }
    (actual, length, Ghost((measured, entry)))
}

// The original row argument supplies the handle to the Len instruction.
#[verifier::spinoff_prover]
fn ordinary_row_length_model(
    h: &mut H, segment: &crate::scalar_closure::ReplaySegment, rows: u64, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(row): Ghost<usize>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: (u64, Ghost<OrdinaryLineTrace>))
    requires crate::front_guard::parse_write_code(fs,row), procedure::valid_program(fs,procedure::PRIMITIVES@),
        fs[row as int].code@.len() <= usize::MAX, p.located(fs,compiler@,row,files) && p.at[0].live,
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0
            && old(h).stack@.len() == 0 && old(h).fuel >= 5,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs,compiler@,w,o,5,o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs,compiler@,w,path)
            &&& a.id == row && a.vm.frame.pc == 0 && a.vm.frame.base == 0
            &&& a.vm.stack.len() == 0 && a.slots.len() == 24 && a.slots[1].value == rows
            &&& a.heap.handle(rows as int) && !crate::buffer_rules::is_stream_spec(0,rows)
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.vm.fuel == old(h).fuel && a.segment == *segment
        }),
    ensures ({
        let (length, view) = out;
        let (turns, answers, path) = view@;
        let a = trace.0.last();
        let j = trace.0.len()-1;
        let b = turns.last();
        let h0 = trace.2.v.last().heaps;
        &&& ordinary_line_extends(trace,view@)
        &&& turns.len() == trace.0.len()+3 && answers.len()+1 == turns.len()
        &&& path.v.len() == turns.len() && path.seg.len() == turns.len()
        &&& crate::front_guard::ordinary_after_second_mode(fs,compiler@,turns,answers,5,answers.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs,compiler@,turns,path)
        &&& length == old(h).heap@[rows as int]@.len()
        &&& path.v[j+1].active.vm.stack == seq![a.slots[1]] && path.v[j+1].heaps == h0
        &&& path.v[j+2].active.vm.stack == seq![expansion::lit(length)] && path.v[j+2].heaps == h0.push(h0.last())
        &&& b == (ModeMachine { vm: b.vm, slots: a.slots.update(5,expansion::lit(length)), ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 3, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel
        &&& b.heap.words() == final(h).heap@ && b.heap.free() == final(h).memory
        &&& path.v.last().heaps == h0.push(h0.last())
        &&& path.seg[j+1] == *segment && path.seg[j+2] == *segment && path.seg.last() == *segment
        &&& final(h).fault == 0 && final(h).stack@.len() == 0 && final(h).fuel+5 == old(h).fuel
        &&& old(h).env(final(h)) && final(h).heap == old(h).heap && p.at[3].live
    }),
{
    let ghost (w, o, path) = trace;
    proof {
        let a = w.last();
        crate::front_guard::ordinary_row_length_code(fs,row);
        crate::front_guard::ordinary_parse_path_heap(fs,compiler@,w,path);
        crate::buffer_rules::byte_units();
        assert(a.heap.valid());
        assert(0 < rows as int && rows < a.heap.size() <= 2_000_001);
        crate::buffer_rules::buffer_bound(a.heap.words(),rows as int,a.heap.size());
        assert(h.view_cells(rows) == h.heap@[rows as int]@);
        assert(h.view_cells(rows).len() <= a.heap.active());
        assert(h.valid(rows));
    }
    let (length, Ghost(measured)) =
        binary::ordinary_row_length_read(h,rows,Ghost((fs,compiler@,files,row,p)));
    let ghost out = crate::front_guard::ordinary_row_length_path(fs,compiler@,row,w,o,path,measured);
    (length, Ghost(out))
}

// Extend the current parse trace through its empty Rows branch. The caller
// owns the subsequent diagnostic and still has the same H and segment.
#[verifier::spinoff_prover]
fn ordinary_parse_empty_rows_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, rows: u64, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<Ghost<OrdinaryLineTrace>, crate::scalar_closure::SealFault>)
    requires procedure::valid_program(fs, procedure::PRIMITIVES@),
        crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        fs[sites.parse as int].code@.len() <= usize::MAX && render::indexed(fs, compiler@, files),
        p.located(fs, compiler@, sites.parse, files) && p.at[43].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& crate::front_guard::ordinary_empty_rows_start(a, sites.parse)
            &&& a.slots[2].value == rows
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.vm.fuel == old(h).fuel && a.segment == *old(segment)
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).fuel >= 12,
    ensures old(h).env(final(h)) && old(h).heap@ == final(h).heap@ && final(h).fault == 0,
        final(h).stack@.len() == 0 && final(h).fuel+12 == old(h).fuel && p.at[47].live,
        final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let receipt = out.unwrap()@;
            let (turns, answers, path) = receipt;
            let a = trace.0.last();
            let b = turns.last();
            let heaps = trace.2.v.last().heaps;
            &&& ordinary_line_extends(trace, receipt)
            &&& turns.len() == trace.0.len()+8 && answers.len() == trace.1.len()+8
            &&& path.v.len() == turns.len() && path.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_empty_rows_guard_receipts(fs, compiler@, turns, answers, trace.2.v.len()-1)
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, path)
            &&& b == (ModeMachine { vm: b.vm, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 47, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel
            &&& path.v.last() == b.launch_point(heaps.push(heaps.last()))
            &&& path.v.last().heaps == heaps.push(heaps.last()) && path.seg.last() == *final(segment)
        }),
{
    let ghost (w, o, path) = trace;
    let ghost a = w.last();
    let ghost parse = sites.parse;
    let ghost neg = crate::front_guard::ordinary_parse_exit_site_checked(fs, parse, sites.line, sites.fields, sites.row);
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        assert(render::has_positions(fs, compiler@, files, neg));
        crate::buffer_rules::replay_limits();
        assert(0 < rows < a.heap.size() <= crate::buffer_rules::HANDLE_LIMIT+1 <= usize::MAX);
        assert(h.view_cells(rows) == h.heap@[rows as int]@);
        assert(h.valid(rows));
    }
    let ghost q = choose |q: render::Positions| #[trigger] q.located(fs, compiler@, neg, files);
    let Ghost(steps) = binary::ordinary_parse_empty_rows_read(h, rows, Ghost((fs, compiler@, files, parse, neg, p, q)));
    let zero = crate::control::literal(0);
    let (Ghost(compared), equal, condition) = ordinary_record_line_compare(segment, zero, zero);
    let (eq_seal, eq) = equal?;
    let (branch_seal, branch) = condition.unwrap()?;
    let ghost next = crate::front_guard::ordinary_parse_empty_rows_guard_path(
        fs, compiler@, parse, neg, w, o, path, steps, compared, *segment,
        (eq_seal, eq.unwrap()), (branch_seal, branch.unwrap()));
    proof {
        assert(path.seg.len() == path.v.len());
        assert(next.2.seg.len() == next.0.len());
        assert(next.2.seg.take(path.seg.len() as int) == path.seg);
        assert(ordinary_line_extends(trace, next));
    }
    Ok(Ghost(next))
}

// Finish the already observed empty-Rows guard on its original receiver.
// The segment from the If is borrowed because Text and Fail record no rows.
#[verifier::spinoff_prover]
fn ordinary_parse_empty_rejection_model(
    h: &mut H, segment: &crate::scalar_closure::ReplaySegment, compiler: &[u8], start: usize, end: usize,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(origin): Ghost<OrdinaryLineTrace>, Ghost(guard): Ghost<OrdinaryLineTrace>,
    Ghost(scan): Ghost<crate::front_guard::ParseLines>, Ghost(source): Ghost<Seq<u8>>,
) -> (out: (u64, Ghost<OrdinaryLineTrace>))
    requires procedure::valid_program(fs, procedure::PRIMITIVES@),
        crate::front_guard::ordinary_rows_diagnostic_site(fs, compiler@, sites.parse, start, end),
        crate::front_guard::ordinary_rows_rejection_start(
            fs, origin.2, scan, sites.renderer, sites.parse, sites.row, source),
        p.located(fs, compiler@, sites.parse, files) && p.at[47].live,
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).fuel >= 3 && old(h).memory >= 104,
        ({
            let (w, o, path) = guard;
            let a = w.last();
            &&& ordinary_line_extends(origin, guard)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, origin.0, origin.2)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& 121 <= origin.2.v.len() && origin.2.v.len() == origin.0.len() && origin.2.v.len()+8 == path.v.len()
            &&& path.v.len() == w.len() && w.len() == o.len()+1
            &&& crate::front_guard::ordinary_empty_rows_guard_receipts(fs, compiler@, w, o, origin.2.v.len()-1)
            &&& crate::front_guard::ordinary_rows_rejection_boundary(origin.2, path)
            &&& a.id == sites.parse && a.vm.frame.pc == 47 && a.vm.frame.base == 0 && a.vm.stack.len() == 0
            &&& a.heap.balanced() && a.heap.size() <= 2_000_000
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.vm.fuel == old(h).fuel && a.segment == *segment
        }),
    ensures ({
        let (handle, receipt) = out;
        let (turns, answers, path) = receipt@;
        let a = guard.0.last();
        let b = turns[turns.len()-2];
        let c = turns.last();
        &&& crate::front_guard::ordinary_rows_diagnostic_receipt(
            fs, compiler@, guard.0, guard.1, guard.2, receipt@, handle,
            b.vm.fuel as u64, final(h).fuel, c.heap)
        &&& ordinary_line_extends(guard, receipt@)
        &&& path.v.take(origin.2.v.len() as int) == origin.2.v
        &&& path.seg.take(origin.2.seg.len() as int) == origin.2.seg
        &&& a.segment == path.seg.last() && path.seg.last() == c.segment && c.segment == *segment
        &&& c.heap.words() == final(h).heap@ && c.heap.free() == final(h).memory
        &&& final(h).fault == 23 && final(h).pending@ == crate::front_guard::NO_ROWS@
        &&& final(h).stack@.len() == 0 && final(h).fuel+3 == old(h).fuel
        &&& final(h).fuel+15 == origin.2.v.last().active.vm.fuel
        &&& final(h).memory+104 == old(h).memory
        &&& final(h).heap@[handle as int]@ == Seq::new(13, |i: int| crate::front_guard::NO_ROWS@[i] as u64)
        &&& forall |i: int| 0 <= i < old(h).heap@.len() ==> #[trigger] final(h).heap@[i] == old(h).heap@[i]
        &&& final(h).files == old(h).files && final(h).name == old(h).name && final(h).budget == old(h).budget
        &&& final(h).mode == 0 && final(h).table == 0 && final(h).bytes == old(h).bytes
    }),
{
    let ghost (w, o, path) = guard;
    let ghost a = w.last();
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, origin.0, origin.2);
        crate::procedure::value_limit();
        crate::buffer_rules::byte_units();
        let prior = origin.2.v.last().heaps.last();
        let current = path.v.last().heaps.last();
        crate::front_guard::ordinary_rows_rejection_budget(fs, origin.2, path, scan,
            sites.renderer, sites.parse, sites.row, source);
        assert(prior == current);
        assert(current.active() == a.heap.active() && current.active() <= current.used());
    }
    let (handle, Ghost(text)) =
        binary::ordinary_parse_diagnostic_read(h, compiler, start, end, Ghost((fs, files, sites.parse, p)));
    let ghost heap = {
        let literal = compiler@.subrange(start as int, end as int);
        assert(handle == a.heap.size());
        a.heap.ordinary_text_heap(text.heap, text.memory as usize, literal)
    };
    proof {
        assert(origin.2.seg.len() == origin.2.v.len());
    }
    let ghost receipt = crate::front_guard::ordinary_finish_rows_rejection(
        fs, compiler@, w, o, origin.2, path, scan, sites.renderer, sites.parse, sites.row, source,
        start, end, heap, handle, text.fuel, h.fuel);
    proof { assert(ordinary_line_extends(guard, receipt)); }
    (handle, Ghost(receipt))
}

// The row count is supplied by the already committed table prefix. The
// result and the recorded condition both come from this receiver's Len.
#[verifier::spinoff_prover]
fn ordinary_row_limit_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, length: u64, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(row): Ghost<usize>, Ghost(completed): Ghost<nat>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(bool, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires crate::front_guard::parse_write_code(fs,row), procedure::valid_program(fs,procedure::PRIMITIVES@),
        fs[row as int].code@.len() <= usize::MAX, p.located(fs,compiler@,row,files) && p.at[3].live,
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0
            && old(h).stack@.len() == 0 && old(h).fuel >= 7,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs,compiler@,w,o,5,o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs,compiler@,w,path)
            &&& crate::front_guard::ordinary_row_limit_start(a,row,completed)
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& length == old(h).heap@[a.slots[1].value as int]@.len()
            &&& a.vm.fuel == old(h).fuel && a.segment == *old(segment) && a.segment.shaped()
        }),
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(h).stack@.len() == 0 && final(h).fuel+7 == old(h).fuel && final(segment).shaped(),
        out.is_ok() ==> ({
            let (full, view) = out.unwrap();
            let (turns, answers, path) = view@;
            let a = trace.0.last();
            let b = turns.last();
            let j = trace.0.len()-1;
            &&& full == (length == 45056) && full == (completed == 4096)
            &&& ordinary_line_extends(trace,view@)
            &&& turns.len() == trace.0.len()+4 && path.v.len() == turns.len() && path.seg.len() == turns.len()
            &&& answers.len()+1 == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs,compiler@,turns,answers,5,answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs,compiler@,turns,path)
            &&& b == (ModeMachine { vm: b.vm, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: if full { 7 } else { 12 }, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel
            &&& path.v[j+3].active.vm.stack.last().value == full as u64
            &&& path.v.last().heaps == trace.2.v.last().heaps && path.seg.last() == *final(segment)
            &&& p.at[if full { 7int } else { 12 }].live
        }),
{
    let ghost (w, o, path) = trace;
    let ghost a = w.last();
    proof {
        crate::front_guard::ordinary_row_limit_code(fs,row);
        crate::front_guard::ordinary_parse_path_heap(fs,compiler@,w,path);
        assert(path.seg.len() == w.len());
        assert(a.slots[5] == expansion::lit(length));
    }
    let (full, Ghost(measured)) = binary::ordinary_row_limit_read(h,length,Ghost((fs,compiler@,files,row,p)));
    let (Ghost(compared), equal, condition) = ordinary_record_line_compare(
        segment, crate::control::literal(length), crate::control::literal(45056));
    let (eq_seal, eq) = equal?;
    let (branch_seal, branch) = condition.unwrap()?;
    let ghost next = crate::front_guard::ordinary_row_limit_path(
        fs,compiler@,row,completed,w,o,path,measured,h.fuel,
        (eq_seal,eq.unwrap(),compared),(branch_seal,branch.unwrap(),*segment),
    );
    proof {
        let j = w.len()-1;
        assert(ordinary_line_extends(trace,next));
        assert(length == 11*completed);
        assert(full == (completed == 4096));
        assert(next.2.v[j+3].active.vm.stack == seq![eq.unwrap().0]);
        assert(next.2.v[j+3].active.vm.stack.last().value == full as u64);
    }
    Ok((full,Ghost(next)))
}

// Connect the physical read to the ordinary trace before entering operation_id.
#[verifier::spinoff_prover]
fn ordinary_row_first_field_model(
    h: &mut H, locals: [u64; 3], compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(row): Ghost<usize>,
    Ghost(trace): Ghost<OrdinaryLineTrace>, Ghost(field_bytes): Ghost<Seq<u8>>,
) -> (out: (u64, Ghost<OrdinaryLineTrace>))
    requires row < fs.len(), crate::front_guard::parse_write_code(fs, row),
        crate::front_guard::operation_site(fs[row as int].code@),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[row as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, row, files) && p.at[12].live, ({
            let (w, o, path) = trace;
            let a = w.last();
            let table = a.slots[0].value;
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& crate::front_guard::ordinary_row_first_field_start(a, row)
            &&& locals@ == values(seq![a.slots[2], a.slots[3], a.slots[0]])
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.vm.fuel == old(h).fuel
            &&& crate::front_guard::token_bytes(&path.v.last().heaps.last(),
                a.heap.words()[table as int]@[0], field_bytes)
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).fuel >= 8,
    ensures ({
        let (field, receipt) = out;
        let (turns, answers, path) = receipt@;
        let a = trace.0.last();
        let b = turns.last();
        &&& field == old(h).heap@[locals[2] as int]@[0]
        &&& final(h).stack@ == seq![locals[0], locals[1], field]
        &&& old(h).env(final(h)) && final(h).heap@ == old(h).heap@
        &&& final(h).fault == 0 && final(h).fuel+8 == old(h).fuel && p.at[17].live
        &&& ordinary_line_extends(trace, receipt@)
        &&& turns.len() == trace.0.len()+5 && answers.len() == trace.1.len()+5
        &&& path.v.len() == turns.len() && path.seg.len() == turns.len()
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, path)
        &&& b == (ModeMachine { vm: b.vm, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 17, ..a.vm.frame })
        &&& b.vm.stack == seq![a.slots[2], a.slots[3], expansion::lit(field)]
        &&& b.vm.fuel == final(h).fuel
        &&& path.v.last().heaps == trace.2.v.last().heaps.push(trace.2.v.last().heaps.last())
        &&& path.seg.last() == trace.2.seg.last()
        &&& crate::front_guard::token_bytes(&path.v.last().heaps.last(), field, field_bytes)
    }),
{
    let ghost (w, o, path) = trace;
    let ghost a = w.last();
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        crate::buffer_rules::replay_limits();
        let table = locals[2];
        assert(table == a.slots[0].value);
        assert(0 < table < a.heap.size() <= crate::buffer_rules::HANDLE_LIMIT+1 <= usize::MAX);
        assert(h.view_cells(table) == h.heap@[table as int]@);
        assert(h.valid(table));
    }
    let (field, Ghost(measured)) = binary::ordinary_row_first_field_read(
        h, locals, Ghost((fs, compiler@, files, row, p)));
    proof {
        assert(crate::front_guard::ordinary_row_first_field_measurement(a, measured));
    }
    let ghost next = crate::front_guard::ordinary_row_first_field_path(
        fs, compiler@, row, field_bytes, w, o, path, measured);
    proof { assert(ordinary_line_extends(trace, next)); }
    (field, Ghost(next))
}

// Record the measured Lt and the condition on its exact returned word.
#[verifier::spinoff_prover]
fn ordinary_lookup_first_branch_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, word: u64, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(row): Ghost<usize>, Ghost(lookup): Ghost<usize>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<((u64, bool), Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires lookup < row < fs.len(), crate::front_guard::lookup_body(fs, row),
        17 < fs[row as int].code@.len() && fs[row as int].code@[17].kind == Kind::Call(lookup),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        p.located(fs, compiler@, lookup, files) && p.at[0].live, ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& crate::front_guard::ordinary_lookup_first_branch_start(a, lookup)
            &&& a.slots[2].value == word
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.vm.fuel == old(h).fuel && a.segment == *old(segment) && a.segment.shaped()
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).fuel >= 12,
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(h).stack@.len() == 0 && final(h).fuel+12 == old(h).fuel && final(segment).shaped(),
        out.is_ok() ==> ({
            let ((length, short), receipt) = out.unwrap();
            let (turns, answers, path) = receipt@;
            let a = trace.0.last();
            let b = turns.last();
            &&& length == old(h).heap@[word as int]@.len() && short == (length < 2)
            &&& ordinary_line_extends(trace, receipt@)
            &&& turns.len() == trace.0.len()+7 && answers.len() == trace.1.len()+7
            &&& path.v.len() == turns.len() && path.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, path)
            &&& b == (ModeMachine { vm: b.vm, slots: a.slots.update(3, expansion::lit(length)),
                segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: if short { 7 } else { 10 }, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel
            &&& path.v.last().heaps == trace.2.v.last().heaps.push(trace.2.v.last().heaps.last())
            &&& path.seg.last() == *final(segment) && p.at[if short { 7int } else { 10 }].live
        }),
{
    let ghost (w, o, path) = trace;
    let ghost a = w.last();
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        crate::buffer_rules::replay_limits();
        assert(0 < word < a.heap.size() <= crate::buffer_rules::HANDLE_LIMIT+1 <= usize::MAX);
        crate::buffer_rules::buffer_bound(a.heap.words(), word as int, a.heap.size());
        assert(h.view_cells(word) == h.heap@[word as int]@);
        assert(h.view_cells(word).len() <= a.heap.active());
        assert(h.valid(word));
    }
    let ((length, short), Ghost(measured)) = binary::ordinary_lookup_first_branch_read(
        h, word, Ghost((fs, compiler@, files, row, lookup, p)));
    let (lt_seal, lt_word) = segment.expand(expansion::Expansion::Numeric(
        11, crate::control::literal(length), crate::control::literal(2)))?;
    let lt_word = lt_word.unwrap();
    let ghost compared = *segment;
    let (branch_seal, branch_word) = segment.expand(expansion::Expansion::Condition(lt_word.0))?;
    let branch_word = branch_word.unwrap();
    proof {
        assert(crate::front_guard::ordinary_lookup_first_branch_measured(a, measured));
        assert(crate::front_guard::ordinary_lookup_first_branch_record(
            a, compared, *segment, (lt_seal, lt_word), (branch_seal, branch_word)));
    }
    let ghost next = crate::front_guard::ordinary_lookup_first_branch_path(
        fs, compiler@, row, lookup, w, o, path, measured,
        compared, *segment, (lt_seal, lt_word), (branch_seal, branch_word));
    proof { assert(ordinary_line_extends(trace, next)); }
    Ok(((length, short), Ghost(next)))
}

// Carry the returned lookup word through the original Set and Get.
#[verifier::spinoff_prover]
fn ordinary_row_name_result_model(
    h: &mut H, segment: &crate::scalar_closure::ReplaySegment, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(row): Ghost<usize>, Ghost(p): Ghost<render::Positions>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Ghost<OrdinaryLineTrace>)
    requires crate::front_guard::parse_write_code(fs, row) && crate::front_guard::lookup_body(fs, row),
        crate::front_guard::operation_site(fs[row as int].code@),
        procedure::valid_program(fs, procedure::PRIMITIVES@), 20 < fs[row as int].code@.len() <= usize::MAX,
        fs[row as int].code@[19].kind == Kind::Local(crate::control::Local::Get(6)),
        p.located(fs, compiler@, row, files) && p.at[18].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == row && a.vm.frame.pc == 18 && a.vm.frame.base == 0
            &&& a.vm.stack.len() == 1 && a.slots.len() == 24
            &&& a.vm.fuel == old(h).fuel && values(a.vm.stack) == old(h).stack@
            &&& a.segment == *segment && segment.shaped()
        }),
        old(h).fault == 0 && old(h).stack@.len() == 1 && 2 <= old(h).fuel <= usize::MAX,
    ensures old(h).env(final(h)) && final(h).heap == old(h).heap && final(h).heap@ == old(h).heap@,
        final(h).fault == 0 && final(h).stack@ == old(h).stack@ && final(h).fuel+2 == old(h).fuel, ({
            let (turns, answers, extended) = out@;
            let a = trace.0.last();
            let b = turns.last();
            &&& ordinary_line_extends(trace, out@)
            &&& turns.len() == trace.0.len()+2 && answers.len() == trace.1.len()+2
            &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& b == (ModeMachine { vm: b.vm, slots: a.slots.update(6, a.vm.stack.last()), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 20, ..a.vm.frame }) && p.at[20].live
            &&& b.vm.stack == a.vm.stack && b.vm.fuel == final(h).fuel
            &&& extended.v.last().heaps == trace.2.v.last().heaps && extended.seg.last() == *segment
        }),
{
    let Ghost(stored) = binary::ordinary_row_name_result_read(h, Ghost((fs, compiler@, files, row, p)));
    let ghost (w, o, path) = trace;
    let ghost next = crate::front_guard::ordinary_row_name_result_path(
        fs, compiler@, row, w, o, path, stored as usize, h.fuel as usize);
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        assert(ordinary_line_extends(trace, next));
    }
    Ghost(next)
}

// The original handle and its bounded cell count survive the two numeric writes.
#[verifier::spinoff_prover]
proof fn ordinary_lookup_tail_after_slot(
    fs: Seq<procedure::Function>, bytes: Seq<u8>, lookup: usize, prior: ModeMachine,
    w: Seq<ModeMachine>, path: crate::front_guard::DrivePath,
)
    requires crate::front_guard::ordinary_lookup_slot_prefix_start(prior, lookup),
        crate::front_guard::mode_zero_parse_prefix(fs, bytes, w, path) && path.v.len() == w.len(),
        ({
            let a = w.last();
            &&& a == (ModeMachine { vm: a.vm, segment: a.segment, ..prior })
            &&& a.vm.frame.pc == 17 && a.vm.frame.base == 0 && a.vm.stack.len() == 1
        }),
    ensures crate::front_guard::ordinary_lookup_tail_cell_start(w.last(), lookup),
{
    let a = w.last();
    let word = a.slots[2].value as int;
    crate::front_guard::ordinary_parse_path_heap(fs, bytes, w, path);
    crate::buffer_rules::byte_units();
    crate::buffer_rules::buffer_bound(a.heap.words(), word, a.heap.size());
    assert(2 <= a.heap.words()[word]@.len() <= a.heap.active() <= 256_000_000 <= usize::MAX);
}

// Stop at the original Call with its fresh message and unchanged line word.
#[verifier::spinoff_prover]
fn ordinary_unknown_message_args_model(
    h: &mut H, segment: &crate::scalar_closure::ReplaySegment, line: u64,
    compiler: &[u8], start: usize, end: usize,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(row): Ghost<usize>, Ghost(message): Ghost<usize>, Ghost(p): Ghost<render::Positions>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: (u64, Ghost<OrdinaryLineTrace>))
    requires procedure::valid_program(fs, procedure::PRIMITIVES@),
        crate::front_guard::ordinary_unknown_message_site(fs, compiler@, row, message, start, end),
        p.located(fs, compiler@, row, files) && p.at[22].live,
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).memory >= 136 && old(h).fuel >= 2,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == row && a.vm.frame.pc == 22 && a.vm.frame.base == 0 && a.vm.stack.len() == 0
            &&& a.slots.len() == 24 && a.slots[6].value == 0 && a.slots[4].value == line
            &&& a.heap.balanced() && a.heap.size() <= 2_000_000
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.vm.fuel == old(h).fuel && a.segment == *segment
            &&& path.v.last().heaps.last().used()+17 <= crate::mode_transfer::quota()
        }),
    ensures ({
        let (handle, receipt) = out;
        let (turns, answers, path) = receipt@;
        let j = trace.2.v.len()-1;
        let a = trace.0.last();
        let b = turns[j+1];
        let c = turns.last();
        &&& ordinary_line_extends(trace, receipt@)
        &&& turns.len() == trace.0.len()+2 && answers.len() == trace.1.len()+2
        &&& path.v.len() == turns.len() && path.seg.len() == turns.len()
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, path)
        &&& b == (ModeMachine { vm: b.vm, heap: c.heap, ..a })
        &&& c == (ModeMachine { vm: c.vm, ..b }) && c.heap.valid() && c.heap.balanced()
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 23, ..a.vm.frame })
        &&& c.vm.frame == (crate::control::ReplayFrame { pc: 24, ..a.vm.frame })
        &&& b.vm.stack == seq![expansion::lit(handle)]
        &&& c.vm.stack == b.vm.stack.push(a.slots[4]) && c.vm.fuel == final(h).fuel
        &&& handle == old(h).heap@.len() && final(h).stack@ == seq![handle, line]
        &&& final(h).memory+136 == old(h).memory && final(h).fuel+2 == old(h).fuel
        &&& final(h).heap@.len() == old(h).heap@.len()+1
        &&& final(h).fault == 0 && final(h).mode == 0 && final(h).table == 0
        &&& final(h).pending == old(h).pending
        &&& final(h).files == old(h).files && final(h).name == old(h).name
        &&& final(h).budget == old(h).budget && final(h).bytes == old(h).bytes
        &&& c.heap.words() == final(h).heap@ && c.heap.free() == final(h).memory
        &&& path.seg[j+1] == *segment && path.seg.last() == *segment
        &&& path.v.last().heaps == path.v[j+1].heaps
        &&& path.v.last().heaps.last().used() == trace.2.v.last().heaps.last().used()+17
        &&& crate::front_guard::token_bytes(&path.v.last().heaps.last(), handle, crate::front_guard::UNKNOWN@)
        &&& p.at[24].live
    }),
{
    let ghost (w, o, path) = trace;
    let ghost a = w.last();
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        crate::procedure::value_limit();
        crate::buffer_rules::byte_units();
        let replay = path.v.last().heaps.last();
        assert(replay.active() == a.heap.active() && replay.active() <= replay.used());
        assert(path.seg.len() == path.v.len());
    }
    let (handle, Ghost(text)) = binary::ordinary_unknown_message_args_read(
        h, line, compiler, start, end, Ghost((fs, files, row, message, p)));
    let ghost heap = {
        let literal = compiler@.subrange(start as int, end as int);
        assert(handle == a.heap.size());
        a.heap.ordinary_text_heap(text.heap, text.memory as usize, literal)
    };
    let ghost receipt = crate::front_guard::ordinary_unknown_message_args_path(
        fs, compiler@, row, message, start, end, w, o, path, heap, handle, text.fuel, h.fuel);
    proof { assert(ordinary_line_extends(trace, receipt)); }
    (handle, Ghost(receipt))
}

// Carry the two actual argument takes into the first child state of the same path.
#[verifier::spinoff_prover]
fn ordinary_unknown_message_call_model(
    h: &mut H, segment: &crate::scalar_closure::ReplaySegment, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(parser): Ghost<crate::front_guard::Parser>, Ghost(p): Ghost<render::Positions>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: ([u64; 2], Ghost<(OrdinaryLineTrace, render::Positions)>))
    requires procedure::valid_program(fs, procedure::PRIMITIVES@),
        crate::front_guard::parser_code(fs, compiler@, parser),
        fs[parser.row as int].code@.len() <= usize::MAX,
        render::indexed(fs, compiler@, files) && p.located(fs, compiler@, parser.row, files) && p.at[24].live,
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && 2 <= old(h).fuel <= usize::MAX,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == parser.row && a.vm.frame.pc == 24 && a.vm.frame.base == 0
            &&& 1 <= a.vm.frame.depth <= 4 && a.vm.stack.len() == 2 && a.slots.len() == 24
            &&& a.vm.stack[1] == a.slots[4]
            &&& old(h).stack@ == values(a.vm.stack) && old(h).fuel == a.vm.fuel
            &&& old(h).heap@ == a.heap.words() && old(h).memory == a.heap.free() && a.segment == *segment
        }),
    ensures old(h).env(final(h)) && final(h).heap == old(h).heap && final(h).fault == 0,
        final(h).stack@.len() == 0 && final(h).fuel+2 == old(h).fuel,
        ({
            let (slots, receipt) = out;
            let (next, q) = receipt@;
            let (w, o, path) = next;
            let a = trace.0.last();
            let child = w.last();
            &&& slots@ == old(h).stack@
            &&& ordinary_line_extends(trace, next)
            &&& w.len() == trace.0.len()+1 && o.len() == trace.1.len()+1
            &&& path.v.len() == w.len() && path.seg.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& child.id == parser.message && child.vm.frame.pc == 0 && child.vm.frame.base == 0
            &&& child.vm.frame.depth == a.vm.frame.depth+1 && child.vm.stack.len() == 0
            &&& child.slots == a.vm.stack && child.slots[1] == a.slots[4] && values(child.slots) == slots@
            &&& child.vm.fuel == final(h).fuel && child.heap == a.heap && child.files == a.files
            &&& child.heap.words() == final(h).heap@ && child.heap.free() == final(h).memory
            &&& child.segment == *segment && path.seg.last() == *segment
            &&& path.v.last().heaps == trace.2.v.last().heaps
            &&& trace.2.v.last().call(fs, path.v.last())
            &&& child.callers == a.callers.push(crate::front_guard::Waiting {
                id: parser.row, vm: a.vm, slots: a.slots,
            })
            &&& child.callers.last().vm.frame.pc+1 == 25
            &&& fs[parser.row as int].code@[25].kind == procedure::Kind::Op(23)
            &&& p.at[25].live && q.located(fs, compiler@, parser.message, files) && q.at[0].live
        }),
{
    let ghost (w, o, path) = trace;
    proof {
        crate::front_guard::ordinary_unknown_message_call_code(fs, compiler@, parser);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        assert(render::has_positions(fs, compiler@, files, parser.message));
    }
    let ghost q = choose |q: render::Positions| #[trigger] q.located(fs, compiler@, parser.message, files);
    let (slots, _) = binary::ordinary_unknown_message_call_enter(
        h, Ghost((fs, compiler@, files, parser.row, parser.message, p, q)));
    let ghost receipt = crate::front_guard::ordinary_unknown_message_call_path(
        fs, compiler@, parser.row, parser.message, w, o, path, h.fuel as usize, slots@);
    proof { assert(ordinary_line_extends(trace, receipt)); }
    (slots, Ghost((receipt, q)))
}

// Test the returned word with the original not call and the row's If.
#[verifier::spinoff_prover]
fn ordinary_row_name_guard_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, word: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(row): Ghost<usize>, Ghost(neg): Ghost<usize>, Ghost(p): Ghost<render::Positions>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(bool, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires crate::front_guard::parse_write_code(fs, row),
        crate::front_guard::name_branch(fs, row, neg) && crate::front_guard::neg_code(fs, neg),
        procedure::valid_program(fs, procedure::PRIMITIVES@), fs[row as int].code@.len() <= usize::MAX,
        render::indexed(fs, compiler@, files) && p.located(fs, compiler@, row, files) && p.at[20].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == row && a.vm.frame.pc == 20 && a.vm.frame.base == 0
            &&& 1 <= a.vm.frame.depth <= 4 && a.vm.stack == seq![word] && a.vm.fuel == old(h).fuel
            &&& a.segment == *old(segment) && a.segment.shaped()
        }),
        old(h).fault == 0 && old(h).stack@ == seq![word.value] && old(h).fuel >= 8,
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(h).stack@.len() == 0 && final(h).fuel+8 == old(h).fuel && final(segment).shaped(),
        forall |source: ReplayWord| #[trigger] expansion::sourced(old(segment), source)
            ==> expansion::sourced(final(segment), source),
        out.is_ok() ==> ({
            let (took, view) = out.unwrap();
            let (turns, answers, extended) = view@;
            let a = trace.0.last();
            let b = turns.last();
            &&& ordinary_line_extends(trace, view@)
            &&& turns.len() == trace.0.len()+6 && answers.len() == trace.1.len()+6
            &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& took == (word.value == 0)
            &&& b == (ModeMachine { vm: b.vm, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: if took { 22 } else { 27 }, ..a.vm.frame })
            &&& p.at[if took { 22int } else { 27int }].live
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel
            &&& extended.v.last().heaps == trace.2.v.last().heaps && extended.seg.last() == *final(segment)
        }),
{
    let ghost (w, o, path) = trace;
    proof {
        crate::front_guard::ordinary_row_name_guard_code(fs, row, neg);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        assert(render::has_positions(fs, compiler@, files, neg));
    }
    let ghost q = choose |q: render::Positions| #[trigger] q.located(fs, compiler@, neg, files);
    let (took, Ghost(observed)) =
        binary::ordinary_not_if_read(h, Ghost((fs, compiler@, files, row, neg, p, q)), Ghost(20), Ghost(27));
    let ghost (entered, read, zero, eq) = observed;
    let (Ghost(compared), equal, conditional) =
        ordinary_record_line_compare(segment, word, crate::control::literal(0));
    let (eq_seal, eq_word) = equal?;
    let (if_seal, if_word) = conditional.unwrap()?;
    let ghost measured = seq![(entered.stack@, entered.fuel), (read.stack@, read.fuel),
        (zero.stack@, zero.fuel), (eq.stack@, eq.fuel), (h.stack@, h.fuel)];
    let ghost next = crate::front_guard::ordinary_row_name_guard_path(
        fs, compiler@, row, neg, w, o, path, measured, compared, *segment,
        (eq_seal, eq_word.unwrap()), (if_seal, if_word.unwrap()));
    proof { assert(ordinary_line_extends(trace, next)); }
    Ok((took, Ghost(next)))
}

// Store and test the complete word returned to the original row caller.
#[verifier::spinoff_prover]
fn ordinary_row_finish_lookup(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, word: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(row): Ghost<usize>, Ghost(neg): Ghost<usize>, Ghost(p): Ghost<render::Positions>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<Ghost<OrdinaryLineTrace>, crate::scalar_closure::SealFault>)
    requires row < fs.len(), crate::front_guard::parse_write_code(fs, row) && crate::front_guard::lookup_body(fs, row),
        crate::front_guard::operation_site(fs[row as int].code@), procedure::valid_program(fs, procedure::PRIMITIVES@),
        20 < fs[row as int].code@.len() <= usize::MAX,
        fs[row as int].code@[19].kind == Kind::Local(crate::control::Local::Get(6)),
        crate::front_guard::name_branch(fs, row, neg) && crate::front_guard::neg_code(fs, neg),
        render::indexed(fs, compiler@, files) && p.located(fs, compiler@, row, files) && p.at[18].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == row && a.vm.frame.pc == 18 && a.vm.frame.base == 0
            &&& 1 <= a.vm.frame.depth <= 4 && a.slots.len() == 24 && a.vm.stack == seq![word]
            &&& a.segment == *old(segment) && a.vm.fuel == old(h).fuel
        }),
        old(h).fault == 0 && old(h).stack@ == seq![word.value] && 10 <= old(h).fuel <= usize::MAX,
        old(segment).shaped() && expansion::sourced(old(segment), word),
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(h).stack@.len() == 0 && final(h).fuel+10 == old(h).fuel && final(segment).shaped(),
        expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (w, o, path) = out.unwrap()@;
            let a = trace.0.last();
            let b = w.last();
            let next_pc = if word.value == 0 { 22usize } else { 27usize };
            &&& ordinary_line_extends(trace, out.unwrap()@)
            &&& w.len() == trace.0.len()+8 && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& b == (ModeMachine { vm: b.vm, slots: a.slots.update(6, word), segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: next_pc, ..a.vm.frame }) && p.at[next_pc as int].live
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel
            &&& path.v.last().heaps == trace.2.v.last().heaps
        }),
{
    proof { assert(values(trace.0.last().vm.stack) =~= h.stack@); }
    let Ghost(reloaded) = ordinary_row_name_result_model(
        h, segment, compiler, Ghost(fs), Ghost(files), Ghost(row), Ghost(p), Ghost(trace));
    let (_, Ghost(tested)) = ordinary_row_name_guard_model(h, segment, word, compiler,
        Ghost(fs), Ghost(files), Ghost(row), Ghost(neg), Ghost(p), Ghost(reloaded))?;
    proof { ordinary_line_chain(trace, reloaded, tested); }
    Ok(Ghost(tested))
}

// Carry the accepted operation's original word into the same width call.
#[verifier::spinoff_prover]
fn ordinary_row_width_call_model(
    h: &mut H, segment: &crate::scalar_closure::ReplaySegment, operation: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(parser): Ghost<crate::front_guard::Parser>,
    Ghost(p): Ghost<render::Positions>, Ghost(child): Ghost<render::Positions>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: (u64, Ghost<OrdinaryLineTrace>))
    requires crate::front_guard::parser_code(fs, compiler@, parser), procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[parser.row as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, parser.row, files) && p.at[27].live,
        child.located(fs, compiler@, parser.width, files),
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == parser.row && a.vm.frame.pc == 27 && a.vm.frame.base == 0
            &&& 1 <= a.vm.frame.depth <= 4 && a.slots.len() == 24 && a.slots[6] == operation
            &&& a.vm.stack.len() == 0 && a.segment == *segment && a.vm.fuel == old(h).fuel
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && 2 <= old(h).fuel <= usize::MAX,
    ensures old(h).env(final(h)) && final(h).heap == old(h).heap,
        final(h).fault == 0 && final(h).stack@.len() == 0 && final(h).fuel+2 == old(h).fuel,
        out.0 == operation.value && p.at[28].live && child.at[0].live,
        ({
            let (w, o, path) = out.1@;
            let a = trace.0.last();
            let saved = w[trace.0.len() as int];
            let b = w.last();
            &&& ordinary_line_extends(trace, out.1@)
            &&& w.len() == trace.0.len()+2 && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& b.id == parser.width && b.vm.frame.pc == 0 && b.vm.frame.base == 0
            &&& b.vm.frame.depth == a.vm.frame.depth+1
            &&& b.vm.fuel == final(h).fuel && b.vm.stack.len() == 0 && b.slots == seq![operation]
            &&& saved == (ModeMachine { vm: saved.vm, ..a })
            &&& saved.vm.frame == (crate::control::ReplayFrame { pc: 28, ..a.vm.frame })
            &&& saved.vm.stack == seq![operation] && saved.vm.fuel == final(h).fuel+1
            &&& b.callers == a.callers.push(crate::front_guard::Waiting {
                id: parser.row, vm: saved.vm, slots: a.slots })
            &&& path.v[trace.0.len() as int].call(fs, path.v.last())
            &&& b.heap == a.heap && b.files == a.files && b.segment == *segment
            &&& path.v.last().heaps == trace.2.v.last().heaps && path.seg.last() == *segment
        }),
{
    let value = binary::ordinary_row_width_call_read(h, operation.value,
        Ghost((fs, compiler@, files, parser, p, child)));
    let ghost (w, o, path) = trace;
    let ghost next = crate::front_guard::ordinary_row_width_call_path(
        fs, compiler@, parser, w, o, path, h.fuel as usize, value);
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        let (turns, answers, extended) = next;
        assert(path.seg.last() == w.last().segment && extended.seg.last() == *segment);
        assert(ordinary_line_extends(trace, next));
        assert(turns.len() == answers.len()+1 && extended.v.len() == turns.len());
    }
    (value, Ghost(next))
}

// Consume the original tagged operation and record Eq before taking the If.
#[verifier::spinoff_prover]
fn ordinary_width_zero_test_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, operation: ReplayWord,
    compiler: &[u8], Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(width): Ghost<usize>, Ghost(p): Ghost<render::Positions>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(bool, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires crate::front_guard::ordinary_width_zero_code(fs, width),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        p.located(fs, compiler@, width, files) && p.at[0].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == width && a.vm.frame.pc == 0 && a.vm.frame.base == 0
            &&& a.vm.stack.len() == 0 && a.slots == seq![operation]
            &&& a.vm.fuel == old(h).fuel && a.segment == *old(segment) && a.segment.shaped()
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
        }),
        old(h).fault == 0 && old(h).stack@.len() == 0 && 7 <= old(h).fuel <= usize::MAX,
    ensures final(h).fault == 0 && final(h).heap@ == old(h).heap@,
        old(h).env(final(h)) && final(segment).shaped(),
        out.is_err() ==> final(h).fuel+6 == old(h).fuel || final(h).fuel+7 == old(h).fuel,
        out.is_ok() ==> ({
            let (zero, view) = out.unwrap();
            let (w, o, path) = view@;
            let a = trace.0.last();
            let b = w.last();
            &&& ordinary_line_extends(trace, view@)
            &&& w.len() == trace.0.len()+4 && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& zero == (operation.value == 19)
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: if zero { 4 } else { 7 }, ..a.vm.frame })
            &&& b == (ModeMachine { vm: b.vm, segment: *final(segment), ..a })
            &&& b.vm.stack.len() == 0 && final(h).stack@.len() == 0
            &&& b.vm.fuel == final(h).fuel && final(h).fuel+7 == old(h).fuel
            &&& path.v.last().heaps == trace.2.v.last().heaps && path.seg.last() == *final(segment)
            &&& p.at[b.vm.frame.pc as int].live
            &&& ordinary_line_keeps_frame(trace, view@, false)
        }),
{
    binary::ordinary_width_zero_eq_read(h, operation.value, Ghost((fs, compiler@, files, width, p)));
    let ghost measured = (h.stack@, h.fuel);
    let (eq_seal, eq) = segment.expand(expansion::Expansion::Numeric(10, operation, crate::control::literal(19)))?;
    let eq = eq.unwrap();
    let ghost compared = *segment;
    let zero = binary::ordinary_width_zero_if_read(h, Ghost((fs, compiler@, files, width, p)));
    let (branch_seal, branch) = segment.expand(expansion::Expansion::Condition(eq.0))?;
    let branch = branch.unwrap();
    let ghost (w, o, path) = trace;
    let ghost next = crate::front_guard::ordinary_width_zero_test_path(
        fs, compiler@, width, w, o, path, measured, h.fuel as usize, compared, *segment,
        (eq_seal, eq), (branch_seal, branch));
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        assert(ordinary_line_extends(trace, next));
        assert(w[w.len()-1] == w.last() && next.0[w.len()-1] == w.last());
        assert(ordinary_line_keeps_frame(trace, next, false));
    }
    Ok((zero, Ghost(next)))
}

// Return the literal width zero to the original parse_row Set(7) instruction.
#[verifier::spinoff_prover]
fn ordinary_width_zero_return_model(
    h: &mut H, segment: &crate::scalar_closure::ReplaySegment, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(row): Ghost<usize>, Ghost(width): Ghost<usize>, Ghost(parent): Ghost<render::Positions>,
    Ghost(child): Ghost<render::Positions>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: (ReplayWord, Ghost<OrdinaryLineTrace>))
    requires crate::front_guard::ordinary_width_zero_return_site(fs, row, width),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        parent.located(fs, compiler@, row, files) && parent.at[28].live,
        child.located(fs, compiler@, width, files) && child.at[4].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            let saved = w[w.len()-6];
            &&& 126 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& saved.id == row && saved.vm.frame.pc == 28 && saved.vm.frame.base == 0
            &&& a.id == width && a.vm.frame.pc == 4 && a.vm.frame.base == 0
            &&& a.vm.stack.len() == 0 && a.slots.len() == 1 && a.slots[0].value == 19
            &&& saved.vm.stack == a.slots && saved.vm.fuel == a.vm.fuel+8
            &&& a.callers == saved.callers.push(crate::front_guard::Waiting { id: row, vm: saved.vm, slots: saved.slots })
            &&& a.vm.fuel == old(h).fuel && a.segment == *segment && a.segment.shaped()
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
        }),
        old(h).fault == 0 && old(h).stack@.len() == 0 && 1 <= old(h).fuel <= usize::MAX,
    ensures final(h).fault == 0 && final(h).stack@ == seq![0u64],
        final(h).fuel+1 == old(h).fuel && old(h).env(final(h)) && final(h).heap == old(h).heap,
        out.0 == expansion::lit(0) && parent.at[29].live,
        ({
            let (word, view) = out;
            let (w, o, path) = view@;
            let a = trace.0.last();
            let call = trace.0.len()-6;
            let saved = trace.0[call];
            let b = w.last();
            &&& ordinary_line_extends(trace, view@)
            &&& w.len() == trace.0.len()+2 && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& b == (ModeMachine { id: row, vm: b.vm, slots: saved.slots, callers: saved.callers, ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 29, ..saved.vm.frame })
            &&& word.value == crate::business_graph::machine_arity(a.slots[0].value)
            &&& b.vm.stack == seq![word] && b.vm.fuel == final(h).fuel && b.vm.fuel+9 == saved.vm.fuel
            &&& path.v.last().heaps == trace.2.v.last().heaps && path.seg.last() == *segment
            &&& path.v[call].call(fs, path.v[call+1]) && path.v[path.v.len()-2].resume(fs, path.v.last())
            &&& crate::front_guard::RowTrace::ordinary_shallower(path.v, call+1).index_of_first(true) == Some(6)
        }),
{
    binary::ordinary_width_zero_return_read(h, Ghost((fs, compiler@, files, row, width, parent, child)));
    let ghost (w, o, path) = trace;
    let ghost next = crate::front_guard::ordinary_width_zero_return_path(
        fs, compiler@, row, width, w, o, path, h.fuel as usize);
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        assert(ordinary_line_extends(trace, next));
    }
    (crate::control::literal(0), Ghost(next))
}

// Carry the original width result into slot 7 before the row header.
#[verifier::spinoff_prover]
fn ordinary_row_width_store_model(
    h: &mut H, segment: &crate::scalar_closure::ReplaySegment, word: ReplayWord,
    compiler: &[u8], Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(parser): Ghost<crate::front_guard::Parser>, Ghost(p): Ghost<render::Positions>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: (u64, Ghost<OrdinaryLineTrace>))
    requires crate::front_guard::parser_code(fs, compiler@, parser), procedure::valid_program(fs, procedure::PRIMITIVES@),
        30 < fs[parser.row as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, parser.row, files) && p.at[29].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == parser.row && a.vm.frame.pc == 29 && a.vm.frame.base == 0
            &&& a.vm.stack == seq![word] && a.slots.len() == 24
            &&& word.value == crate::business_graph::machine_arity(a.slots[6].value)
            &&& a.vm.fuel == old(h).fuel && a.segment == *segment
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
        }),
        old(h).fault == 0 && old(h).stack@ == seq![word.value] && 1 <= old(h).fuel <= usize::MAX,
    ensures out.0 == word.value && p.at[30].live && final(h).stack@.len() == 0,
        final(h).fault == 0 && final(h).fuel+1 == old(h).fuel && old(h).env(final(h)) && final(h).heap == old(h).heap,
        ({
            let (w, o, path) = out.1@;
            let a = trace.0.last();
            let b = w.last();
            &&& ordinary_line_extends(trace, out.1@)
            &&& w.len() == trace.0.len()+1 && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& b == (ModeMachine { vm: b.vm, slots: a.slots.update(7, word), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 30, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel
            &&& b.slots[7].value == crate::business_graph::machine_arity(b.slots[6].value)
            &&& path.v.last().heaps == trace.2.v.last().heaps && path.seg.last() == *segment
        }),
{
    let value = binary::ordinary_row_width_store_read(h, Ghost((fs, compiler@, files, parser, p)));
    let ghost (w, o, path) = trace;
    let ghost next = crate::front_guard::ordinary_row_width_store_path(
        fs, compiler@, parser, w, o, path, h.fuel as usize);
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        assert(ordinary_line_extends(trace, next));
    }
    (value, Ghost(next))
}

// Execute the checked width-zero arm through the original row's saved width slot.
#[verifier::spinoff_prover]
fn ordinary_row_width_zero_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, operation: ReplayWord,
    compiler: &[u8], Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(parser): Ghost<crate::front_guard::Parser>, Ghost(parent): Ghost<render::Positions>,
    Ghost(child): Ghost<render::Positions>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<Ghost<OrdinaryLineTrace>, crate::scalar_closure::SealFault>)
    requires crate::front_guard::parser_code(fs, compiler@, parser), procedure::valid_program(fs, procedure::PRIMITIVES@),
        crate::front_guard::ordinary_width_zero_return_site(fs, parser.row, parser.width),
        30 < fs[parser.row as int].code@.len() <= usize::MAX,
        parent.located(fs, compiler@, parser.row, files) && parent.at[28].live,
        child.located(fs, compiler@, parser.width, files) && child.at[0].live,
        operation.value == 19,
        ({
            let (w, o, path) = trace;
            let saved = w[w.len()-2];
            let a = w.last();
            &&& 122 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& saved.id == parser.row && saved.vm.frame.pc == 28 && saved.vm.frame.base == 0
            &&& saved.slots.len() == 24 && saved.slots[6] == operation && saved.vm.stack == seq![operation]
            &&& a.id == parser.width && a.vm.frame.pc == 0 && a.vm.frame.base == 0
            &&& a.vm.stack.len() == 0 && a.slots == seq![operation] && a.vm.fuel+1 == saved.vm.fuel
            &&& a.callers == saved.callers.push(crate::front_guard::Waiting {
                id: parser.row, vm: saved.vm, slots: saved.slots })
            &&& a.vm.fuel == old(h).fuel && a.segment == *old(segment) && a.segment.shaped()
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
        }),
        old(h).fault == 0 && old(h).stack@.len() == 0 && 9 <= old(h).fuel <= usize::MAX,
    ensures final(h).fault == 0 && final(h).heap@ == old(h).heap@ && old(h).env(final(h)) && final(segment).shaped(),
        out.is_err() ==> final(h).fuel+6 == old(h).fuel || final(h).fuel+7 == old(h).fuel,
        out.is_ok() ==> ({
            let (w, o, path) = out.unwrap()@;
            let a = trace.0.last();
            let call = trace.0.len()-2;
            let saved = trace.0[call];
            let b = w.last();
            &&& ordinary_line_extends(trace, out.unwrap()@)
            &&& w.len() == trace.0.len()+7 && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& b == (ModeMachine { id: parser.row, vm: b.vm, slots: saved.slots.update(7, expansion::lit(0)),
                callers: saved.callers, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 30, ..saved.vm.frame })
            &&& b.vm.stack.len() == 0 && final(h).stack@.len() == 0
            &&& b.vm.fuel == final(h).fuel && final(h).fuel+9 == old(h).fuel
            &&& b.slots[7].value == crate::business_graph::machine_arity(b.slots[6].value)
            &&& parent.at[30].live && path.v.last().heaps == trace.2.v.last().heaps
            &&& path.seg.last() == *final(segment) && path.v[call].call(fs, path.v[call+1])
            &&& crate::front_guard::RowTrace::ordinary_shallower(path.v, call+1).index_of_first(true) == Some(6)
        }),
{
    let (_, Ghost(guarded)) = ordinary_width_zero_test_model(
        h, segment, operation, compiler, Ghost(fs), Ghost(files), Ghost(parser.width), Ghost(child), Ghost(trace))?;
    proof {
        assert(guarded.0[guarded.0.len()-6] == trace.0[trace.0.len()-2]);
    }
    let (width, Ghost(returned)) = ordinary_width_zero_return_model(
        h, segment, compiler, Ghost(fs), Ghost(files), Ghost(parser.row), Ghost(parser.width),
        Ghost(parent), Ghost(child), Ghost(guarded));
    let (_, Ghost(next)) = ordinary_row_width_store_model(
        h, segment, width, compiler, Ghost(fs), Ghost(files), Ghost(parser), Ghost(parent), Ghost(returned));
    proof {
        ordinary_line_chain(trace, guarded, returned);
        ordinary_line_chain(trace, returned, next);
        crate::front_guard::RowTrace::ordinary_shallower_prefix(returned.2.v, next.2.v, trace.0.len()-1);
    }
    Ok(Ghost(next))
}

// Finish a short lookup and use its original zero as the parent's condition.
#[verifier::spinoff_prover]
fn ordinary_operation_lookup_short_case(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(row): Ghost<usize>, Ghost(neg): Ghost<usize>, Ghost(lookup): Ghost<usize>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<Ghost<OrdinaryLineTrace>, crate::scalar_closure::SealFault>)
    requires lookup < row < fs.len(), procedure::valid_program(fs, procedure::PRIMITIVES@),
        crate::front_guard::parse_write_code(fs, row) && crate::front_guard::lookup_body(fs, row),
        crate::front_guard::operation_site(fs[row as int].code@) && fs[row as int].code@.len() <= usize::MAX,
        20 < fs[row as int].code@.len() && fs[row as int].code@[19].kind == Kind::Local(crate::control::Local::Get(6)),
        fs[row as int].code@[17].kind == Kind::Call(lookup),
        crate::front_guard::name_branch(fs, row, neg) && crate::front_guard::neg_code(fs, neg),
        render::indexed(fs, compiler@, files) && p.located(fs, compiler@, row, files) && p.at[17].live,
        q.located(fs, compiler@, lookup, files) && q.at[7].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            let caller = w[w.len()-9];
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& crate::front_guard::ordinary_lookup_short_start(w, row, lookup)
            &&& 1 <= caller.vm.frame.depth <= 4 && caller.slots.len() == 24
            &&& a.vm.fuel == old(h).fuel && a.segment == *old(segment) && a.segment.shaped()
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).stack@.len() == 0,
        11 <= old(h).fuel <= usize::MAX,
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(segment).shaped(), final(h).stack@.len() == 0 && final(h).fuel+11 == old(h).fuel,
        out.is_ok() ==> ({
            let (w, o, path) = out.unwrap()@;
            let b = w.last();
            let caller = trace.0[trace.0.len()-9];
            &&& ordinary_line_extends(trace, out.unwrap()@)
            &&& w.len() == trace.0.len()+10 && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& b.heap == trace.0.last().heap && b.segment == *final(segment) && b.vm.fuel == final(h).fuel
            &&& b.id == row && b.vm.frame == (crate::control::ReplayFrame { pc: 22, ..caller.vm.frame })
            &&& b.vm.stack.len() == 0 && b.slots == caller.slots.update(6, expansion::lit(0))
            &&& b.callers == caller.callers && p.at[22].live
            &&& path.v.last().heaps == trace.2.v.last().heaps
        }),
{
    let Ghost(returned) = ordinary_lookup_short_return_model(h, segment, compiler, Ghost(fs),
        Ghost(files), Ghost(p), Ghost(q), Ghost(row), Ghost(lookup), Ghost(trace));
    let Ghost(tested) = ordinary_row_finish_lookup(h, segment, crate::control::literal(0), compiler,
        Ghost(fs), Ghost(files), Ghost(row), Ghost(neg), Ghost(p), Ghost(returned))?;
    proof { ordinary_line_chain(trace, returned, tested); }
    Ok(Ghost(tested))
}

// Read the saved slot and retain the precise branch needed by the zero return.
#[verifier::spinoff_prover]
fn ordinary_lookup_index_decision_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, table: u64, slot: ReplayWord,
    compiler: &[u8], Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(q): Ghost<render::Positions>, Ghost(row): Ghost<usize>, Ghost(lookup): Ghost<usize>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<((ReplayWord, bool), Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires lookup < row < fs.len(), crate::front_guard::lookup_body(fs, row),
        fs[row as int].code@[17].kind == Kind::Call(lookup), 17 < fs[row as int].code@.len(),
        procedure::valid_program(fs, procedure::PRIMITIVES@), q.located(fs, compiler@, lookup, files) && q.at[28].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            let caller = w[w.len()-27];
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& crate::front_guard::ordinary_lookup_index_read_start(a, lookup)
            &&& a.slots[1].value == table && a.slots[4] == slot && a.slots.len() == 6
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.vm.fuel == old(h).fuel && a.segment == *old(segment) && a.segment.shaped()
            &&& caller.id == row && caller.vm.frame.pc == 17 && caller.vm.frame.base == 0
            &&& a.callers == caller.callers.push(crate::front_guard::Waiting { id: row, vm: caller.vm, slots: caller.slots })
            &&& a.vm.fuel+57 == caller.vm.fuel
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).stack@.len() == 0,
        14 <= old(h).fuel <= usize::MAX,
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(h).stack@.len() == 0 && final(h).fuel+14 == old(h).fuel && final(segment).shaped(),
        out.is_ok() ==> ({
            let ((hit, taken), view) = out.unwrap();
            let (w, o, path) = view@;
            let a = trace.0.last();
            let b = w.last();
            &&& ordinary_line_extends(trace, view@)
            &&& w.len() == trace.0.len()+8 && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& b == (ModeMachine { vm: b.vm, segment: *final(segment), slots: a.slots.update(5, hit), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: if taken { 36 } else { 48 }, ..a.vm.frame })
            &&& q.at[if taken { 36 } else { 48 }].live
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel
            &&& hit.value == old(h).heap@[table as int]@[slot.value as int].wrapping_sub(48)
            &&& taken == (hit.value != 0) && expansion::sourced(final(segment), hit)
            &&& expansion::sourced(final(segment), slot)
            &&& path.v.last().heaps == trace.2.v.last().heaps.push(trace.2.v.last().heaps.last())
            &&& (!taken ==> crate::front_guard::ordinary_lookup_zero_return_start(w, row, lookup))
        }),
{
    let (raw, Ghost(indexed)) = ordinary_lookup_index_read_model(
        h, segment, table, slot, compiler, Ghost(fs), Ghost(files), Ghost(q), Ghost(row), Ghost(lookup), Ghost(trace));
    proof { assert(crate::front_guard::ordinary_lookup_hit_branch_start(indexed.0.last(), lookup)); }
    let ((hit, taken), Ghost(decided)) = ordinary_lookup_hit_branch_model(
        h, segment, raw, compiler, Ghost(fs), Ghost(files), Ghost(q), Ghost(row), Ghost(lookup), Ghost(indexed))?;
    proof {
        ordinary_line_chain(trace, indexed, decided);
        if !taken {
            let caller = trace.0[trace.0.len()-27];
            assert(decided.0[decided.0.len()-35] == caller);
            assert(decided.0.last().slots[5] == hit);
            assert(crate::front_guard::ordinary_lookup_zero_return_start(decided.0, row, lookup));
        }
    }
    Ok(((hit, taken), Ghost(decided)))
}

// Read the original lookup result up to the short return or the decoded long branch.
#[verifier::spinoff_prover]
fn ordinary_operation_lookup_search(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(row): Ghost<usize>, Ghost(neg): Ghost<usize>, Ghost(p): Ghost<render::Positions>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<((u64, bool, Option<ReplayWord>), Ghost<(OrdinaryLineTrace, render::Positions)>),
    crate::scalar_closure::SealFault>)
    requires row < fs.len(), procedure::valid_program(fs, procedure::PRIMITIVES@),
        crate::front_guard::parse_write_code(fs, row) && crate::front_guard::lookup_body(fs, row),
        crate::front_guard::operation_site(fs[row as int].code@) && fs[row as int].code@.len() <= usize::MAX,
        20 < fs[row as int].code@.len() && fs[row as int].code@[19].kind == Kind::Local(crate::control::Local::Get(6)),
        crate::front_guard::name_branch(fs, row, neg) && crate::front_guard::neg_code(fs, neg),
        render::indexed(fs, compiler@, files) && p.located(fs, compiler@, row, files) && p.at[17].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            let word = a.vm.stack[2].value;
            let table = a.vm.stack[1].value;
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == row && a.vm.frame.pc == 17 && a.vm.frame.base == 0
            &&& 1 <= a.vm.frame.depth <= 4 && a.vm.stack.len() == 3 && a.slots.len() == 24
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.heap.handle(word as int) && !crate::buffer_rules::is_stream_spec(0, word)
            &&& a.heap.handle(table as int) && !crate::buffer_rules::is_stream_spec(0, table)
            &&& a.heap.words()[table as int]@.len() == 64
            &&& a.vm.fuel == old(h).fuel && a.segment == *old(segment) && a.segment.shaped()
            &&& old(h).stack@ == values(a.vm.stack)
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && 71 <= old(h).fuel <= usize::MAX,
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(segment).shaped(),
        if out.is_ok() && out.unwrap().0.1 {
            final(h).stack@.len() == 0 && final(h).fuel+26 == old(h).fuel
        } else if out.is_ok() {
            final(h).stack@.len() == 0 && final(h).fuel+71 == old(h).fuel
        } else {
            final(h).stack@.len() == 0 && final(h).fuel+15 == old(h).fuel
                || final(h).stack@.len() == 0 && final(h).fuel+26 == old(h).fuel
                || final(h).stack@.len() == 1 && final(h).fuel+31 == old(h).fuel
                || final(h).stack@.len() == 2 && final(h).fuel+42 == old(h).fuel
                || final(h).stack@.len() == 0 && final(h).fuel+57 == old(h).fuel
                || final(h).stack@.len() == 0 && final(h).fuel+71 == old(h).fuel
        },
        out.is_ok() ==> ({
            let ((length, short, hit), view) = out.unwrap();
            let ((w, o, path), child_at) = view@;
            let a = trace.0.last();
            let b = w.last();
            let word = a.vm.stack[2].value;
            let heaps = trace.2.v.last().heaps;
            &&& length == old(h).heap@[word as int]@.len() && short == (length < 2)
            &&& ordinary_line_extends(trace, view@.0) && w.len() == trace.0.len()+(if short { 18nat } else { 34nat })
            &&& w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& b.heap == a.heap && b.segment == *final(segment) && b.vm.fuel == final(h).fuel
            &&& if short {
                &&& hit.is_none()
                &&& b.id == row && b.vm.frame == (crate::control::ReplayFrame { pc: 22, ..a.vm.frame })
                &&& b.vm.stack.len() == 0 && b.slots == a.slots.update(6, expansion::lit(0))
                &&& b.callers == a.callers && p.at[22].live
                &&& path.v.last().heaps == heaps.push(heaps.last())
            } else {
                &&& hit == Some(b.slots[5]) && b.vm.frame.base == 0
                &&& child_at.located(fs, compiler@, b.id, files)
                &&& child_at.at[if b.slots[5].value == 0 { 48 } else { 36 }].live
                &&& (b.slots[5].value == 0 ==> crate::front_guard::ordinary_lookup_zero_return_start(w, row, b.id))
                &&& b.id < row && fs[row as int].code@[17].kind == Kind::Call(b.id)
                &&& b.vm.frame.pc == (if b.slots[5].value == 0 { 48usize } else { 36usize })
                &&& b.slots.len() == 6
                &&& b.slots.take(3) == a.vm.stack && b.slots[3] == expansion::lit(length)
                &&& b.callers == a.callers.push(crate::front_guard::Waiting { id: row, vm: a.vm, slots: a.slots })
                &&& b.slots[4].value < 64
                &&& expansion::sourced(final(segment), b.slots[4])
                &&& b.slots[5].value == old(h).heap@[b.slots[1].value as int]@[b.slots[4].value as int].wrapping_sub(48)
                &&& expansion::sourced(final(segment), b.slots[5]) && b.vm.stack.len() == 0
                &&& path.v.last().heaps == heaps.push(heaps.last()).push(heaps.last()).push(heaps.last()).push(heaps.last())
            }
        }),
{
    let ghost (w, o, path) = trace;
    let ghost a = w.last();
    let ghost lookup = crate::front_guard::ordinary_operation_call_site(fs, row);
    proof {
        crate::front_guard::ordinary_row_first_field_code(fs, row);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        assert(render::has_positions(fs, compiler@, files, lookup));
    }
    let ghost q = choose |q: render::Positions| #[trigger] q.located(fs, compiler@, lookup, files);
    let arguments = binary::ordinary_operation_call_enter(h, Ghost((fs, compiler@, files, row, lookup, p, q)));
    let ghost observed = arguments@ + seq![0u64, 0u64, 0u64];
    let ghost entered = crate::front_guard::ordinary_operation_call_path(
        fs, compiler@, row, lookup, w, o, path, h.fuel as usize, observed);
    proof {
        let child = entered.0.last();
        assert(ordinary_line_extends(trace, entered));
        assert(child.slots.take(3) =~= a.vm.stack && child.slots[2].value == arguments[2]);
        assert(crate::front_guard::ordinary_lookup_first_branch_start(child, lookup));
    }
    let ((length, short), Ghost(next)) = ordinary_lookup_first_branch_model(h, segment, arguments[2], compiler,
        Ghost(fs), Ghost(files), Ghost(q), Ghost(row), Ghost(lookup), Ghost(entered))?;
    proof {
        ordinary_line_chain(trace, entered, next);
        assert(next.0.last().slots.take(3) =~= a.vm.stack);
    }
    if short {
        proof {
            assert(next.0[next.0.len()-9] == a);
            assert(crate::front_guard::ordinary_lookup_short_start(next.0, row, lookup));
        }
        let Ghost(tested) = ordinary_operation_lookup_short_case(h, segment, compiler, Ghost(fs), Ghost(files),
            Ghost(row), Ghost(neg), Ghost(lookup), Ghost(p), Ghost(q), Ghost(next))?;
        proof { ordinary_line_chain(trace, next, tested); }
        return Ok(((length, short, None), Ghost((tested, q))));
    }
    proof {
        let start = next.0.last();
        assert(start.slots[2].value == arguments[2]);
        assert(crate::front_guard::ordinary_lookup_long_first_start(start, lookup));
    }
    let (first, Ghost(read)) = ordinary_lookup_long_first_model(h, segment, arguments[2], compiler,
        Ghost(fs), Ghost(files), Ghost(q), Ghost(row), Ghost(lookup), Ghost(next));
    proof {
        ordinary_line_chain(trace, next, read);
        let last = read.0.last();
        assert(last.slots == next.0.last().slots);
        let word = a.vm.stack[2].value;
        assert(last.slots[2].value == word && last.heap == a.heap);
        assert(crate::front_guard::ordinary_lookup_slot_prefix_start(last, lookup));
    }
    let (sum, Ghost(advanced)) = ordinary_lookup_slot_prefix_model(h, segment, first, length, compiler,
        Ghost(fs), Ghost(files), Ghost(q), Ghost(row), Ghost(lookup), Ghost(read))?;
    proof {
        ordinary_line_chain(trace, read, advanced);
        ordinary_lookup_tail_after_slot(fs, compiler@, lookup, read.0.last(), advanced.0, advanced.2);
    }
    let (last_cell, Ghost(tail)) = ordinary_lookup_tail_cell_model(h, segment, sum, arguments[2], length, compiler,
        Ghost(fs), Ghost(files), Ghost(q), Ghost(row), Ghost(lookup), Ghost(advanced))?;
    proof {
        ordinary_line_chain(trace, advanced, tail);
        assert(crate::front_guard::ordinary_lookup_slot_store_start(tail.0.last(), lookup));
    }
    let (slot, Ghost(stored)) = ordinary_lookup_slot_store_model(h, segment, sum, last_cell, compiler,
        Ghost(fs), Ghost(files), Ghost(q), Ghost(row), Ghost(lookup), Ghost(tail))?;
    proof {
        ordinary_line_chain(trace, tail, stored);
        assert(stored.0.last().slots[1] == a.vm.stack[1]);
        assert(stored.0.last().slots[1].value == arguments[1]);
        assert(crate::front_guard::ordinary_lookup_index_read_start(stored.0.last(), lookup));
    }
    let ((hit, _), Ghost(decided)) = ordinary_lookup_index_decision_model(h, segment, arguments[1], slot, compiler,
        Ghost(fs), Ghost(files), Ghost(q), Ghost(row), Ghost(lookup), Ghost(stored))?;
    proof { ordinary_line_chain(trace, stored, decided); }
    Ok(((length, short, Some(hit)), Ghost((decided, q))))
}

// Complete the lookup and branch on the operation returned to the row caller.
#[verifier::spinoff_prover]
fn ordinary_operation_lookup_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, word: u64, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(parse): Ghost<usize>, Ghost(row): Ghost<usize>, Ghost(neg): Ghost<usize>, Ghost(p): Ghost<render::Positions>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<((u64, ReplayWord, Option<(u64, bool)>), Ghost<OrdinaryLineTrace>),
    crate::scalar_closure::SealFault>)
    requires row < fs.len(), procedure::valid_program(fs, procedure::PRIMITIVES@),
        crate::front_guard::parse_write_code(fs, row) && crate::front_guard::lookup_body(fs, row),
        crate::front_guard::operation_site(fs[row as int].code@) && fs[row as int].code@.len() <= usize::MAX,
        20 < fs[row as int].code@.len() && fs[row as int].code@[19].kind == Kind::Local(crate::control::Local::Get(6)),
        crate::front_guard::name_branch(fs, row, neg) && crate::front_guard::neg_code(fs, neg),
        crate::front_guard::lookup_index(fs, compiler@, parse),
        render::indexed(fs, compiler@, files) && p.located(fs, compiler@, row, files) && p.at[17].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            let table = a.vm.stack[1].value;
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == row && a.vm.frame.pc == 17 && a.vm.frame.base == 0
            &&& 1 <= a.vm.frame.depth <= 4 && a.vm.stack.len() == 3 && a.slots.len() == 24
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.vm.stack[0] == expansion::lit(7) && ordinary_launch_names(path, old(h).heap@)
            &&& a.heap.words()[table as int]@ == ordinary_index_cells(fs, compiler@, parse)
            &&& a.vm.stack[2].value == word
            &&& a.heap.handle(word as int) && !crate::buffer_rules::is_stream_spec(0, word)
            &&& a.heap.handle(table as int) && !crate::buffer_rules::is_stream_spec(0, table)
            &&& a.heap.words()[table as int]@.len() == 64
            &&& a.vm.fuel == old(h).fuel && a.segment == *old(segment) && a.segment.shaped()
            &&& old(h).stack@ == values(a.vm.stack)
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && 99 <= old(h).fuel <= usize::MAX,
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(segment).shaped(),
        if out.is_ok() {
            let (length, _, comparison) = out.unwrap().0;
            let cost = if length < 2 { 26int } else if comparison.is_none() { 82 } else { 99 };
            &&& final(h).stack@.len() == 0
            &&& final(h).fuel+cost == old(h).fuel
        } else {
            final(h).stack@.len() == 0 && final(h).fuel+15 == old(h).fuel
                || final(h).stack@.len() == 0 && final(h).fuel+26 == old(h).fuel
                || final(h).stack@.len() == 1 && final(h).fuel+31 == old(h).fuel
                || final(h).stack@.len() == 2 && final(h).fuel+42 == old(h).fuel
                || final(h).stack@.len() == 0 && final(h).fuel+57 == old(h).fuel
                || final(h).stack@.len() == 0 && final(h).fuel+71 == old(h).fuel
                || final(h).stack@.len() == 0 && final(h).fuel+82 == old(h).fuel
                || final(h).stack@.len() == 1 && final(h).fuel+82 == old(h).fuel
                || final(h).stack@.len() == 0 && final(h).fuel+88 == old(h).fuel
                || final(h).stack@.len() == 0 && final(h).fuel+99 == old(h).fuel
        },
        out.is_ok() ==> ({
            let ((length, operation, comparison), view) = out.unwrap();
            let (w, o, path) = view@;
            let a = trace.0.last();
            let b = w.last();
            let short = length < 2;
            let compared = comparison.is_some();
            let same = compared && comparison.unwrap().1;
            let indexed = if compared { w[w.len()-(if same { 19nat } else { 20nat })] } else { w[w.len()-11] };
            let next_pc = if operation.value == 0 { 22usize } else { 27usize };
            let heaps = trace.2.v.last().heaps;
            &&& length == old(h).heap@[word as int]@.len() && (short ==> !compared)
            &&& operation.value <= 33 && expansion::sourced(final(segment), operation)
            &&& (!same ==> operation == expansion::lit(0))
            &&& ordinary_line_extends(trace, view@)
            &&& w.len() == trace.0.len()+(
                if short { 18nat } else if !compared { 44nat } else if same { 52nat } else { 53nat })
            &&& w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& b.heap == a.heap && b.segment == *final(segment) && b.vm.fuel == final(h).fuel
            &&& b.id == row && b.vm.frame == (crate::control::ReplayFrame { pc: next_pc, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.slots == a.slots.update(6, operation)
            &&& b.callers == a.callers && p.at[next_pc as int].live
            &&& (compared ==> ({
                let (name, same) = comparison.unwrap();
                &&& 1 <= indexed.slots[5].value <= 33
                &&& (same ==> operation == indexed.slots[5])
                &&& crate::front_guard::token_bytes(&path.v.last().heaps.last(), name,
                    crate::business_verdict::names()[(indexed.slots[5].value-1) as int])
                &&& same == (final(h).heap@[name as int]@ == final(h).heap@[word as int]@)
            }))
            &&& if short {
                &&& path.v.last().heaps == heaps.push(heaps.last())
            } else {
                &&& fs[row as int].code@[17].kind == Kind::Call(indexed.id)
                &&& indexed.vm.frame.pc == (if compared { 36usize } else { 48usize })
                &&& indexed.slots.len() == 6
                &&& indexed.slots.take(3) == a.vm.stack && indexed.slots[3] == expansion::lit(length)
                &&& indexed.callers == a.callers.push(crate::front_guard::Waiting { id: row, vm: a.vm, slots: a.slots })
                &&& indexed.slots[4].value < 64
                &&& expansion::sourced(&indexed.segment, indexed.slots[4])
                &&& indexed.slots[5].value == old(h).heap@[indexed.slots[1].value as int]@[indexed.slots[4].value as int].wrapping_sub(48)
                &&& (indexed.slots[5].value != 0) == compared
                &&& expansion::sourced(&indexed.segment, indexed.slots[5]) && indexed.vm.stack.len() == 0
                &&& (!compared ==> path.v.last().heaps ==
                    heaps.push(heaps.last()).push(heaps.last()).push(heaps.last()).push(heaps.last()))
                &&& (compared ==> path.v.last().heaps ==
                    heaps.push(heaps.last()).push(heaps.last()).push(heaps.last())
                        .push(heaps.last()).push(heaps.last()).push(heaps.last()))
            }
        }),
{
    let ((length, short, hit), Ghost(lookup_result)) = ordinary_operation_lookup_search(
        h, segment, compiler, Ghost(fs), Ghost(files), Ghost(row), Ghost(neg), Ghost(p), Ghost(trace))?;
    let ghost (found, child_at) = lookup_result;
    if short {
        return Ok(((length, crate::control::literal(0), None), Ghost(found)));
    }
    let hit = hit.unwrap();
    let ghost lookup = found.0.last().id;
    let ((operation, comparison), Ghost(returned)):
        ((ReplayWord, Option<(u64, bool)>), Ghost<OrdinaryLineTrace>) = if hit.value != 0 {
        proof {
            let b = found.0.last();
            let slot = b.slots[4].value as int;
            let table = b.slots[1].value as int;
            crate::front_guard::lookup_index_cell_bound(fs, compiler@, parse, slot);
            assert(ordinary_index_cells(fs, compiler@, parse)[slot]
                == crate::front_guard::lookup_index_payload(fs, compiler@, parse)[slot] as u64);
            assert(h.heap@[table]@[slot].wrapping_sub(48) == hit.value);
            assert(crate::front_guard::ordinary_lookup_name_read_start(b, lookup));
            crate::front_guard::ordinary_parse_path_heap(fs, compiler@, found.0, found.2);
            ordinary_launch_names_keep(trace.2, found.2, old(h).heap@, h.heap@);
            ordinary_launch_names_table(found.2, found.2.v.last().heaps.last());
        }
        let (name, Ghost(named)) = ordinary_lookup_name_read_model(h, segment, 7, hit, compiler,
            Ghost(fs), Ghost(files), Ghost(child_at), Ghost(row), Ghost(lookup), Ghost(found))?;
        proof {
            ordinary_line_chain(trace, found, named);
            assert(named.0[named.0.len()-6] == found.0.last());
            let last = named.0.last();
            assert(last.slots[2].value == word);
            assert(crate::front_guard::ordinary_lookup_compare_start(last, lookup));
            assert(expansion::sourced(segment, last.slots[5]));
            assert(h.stack@ =~= values(last.vm.stack));
            assert(last.heap.words() == h.heap@ && last.heap.free() == h.memory);
            assert(last.vm.fuel == h.fuel && last.segment == *segment);
        }
        let (same, Ghost(compared)) = ordinary_lookup_compare_model(h, segment, word, compiler,
            Ghost(fs), Ghost(files), Ghost(child_at), Ghost(row), Ghost(lookup), Ghost(named))?;
        proof {
            ordinary_line_chain(trace, named, compared);
            let caller = trace.0.last();
            let last = compared.0.last();
            let j = compared.0.len()-1;
            let call = j-(if same { 42int } else { 43int });
            let tested = compared.0[call+41];
            let before = named.0.last();
            assert(compared.0[compared.0.len()-(if same { 9nat } else { 10nat })] == found.0.last());
            assert(call == trace.0.len()-1 && compared.0[call] == caller);
            assert(call+41 == named.0.len()+1);
            assert(tested == (ModeMachine { vm: tested.vm, ..before }));
            assert(last == (ModeMachine { vm: last.vm, segment: last.segment, ..before }));
            assert(tested == (ModeMachine { vm: tested.vm, segment: tested.segment, ..last }));
            assert(tested.vm.frame == (crate::control::ReplayFrame { pc: 43, ..last.vm.frame }));
            assert(tested.vm.stack == seq![expansion::lit(same as u64)] && tested.vm.fuel == last.vm.fuel+1);
            if !same {
                let end = compared.0[j-1];
                assert(j-1 == named.0.len()+2);
                assert(end == (ModeMachine { vm: end.vm, ..last }));
                assert(end.vm.frame == (crate::control::ReplayFrame { pc: 47, ..last.vm.frame }));
                assert(end.vm.stack.len() == 0 && end.vm.fuel == last.vm.fuel);
            }
            assert(last.callers == caller.callers.push(crate::front_guard::Waiting {
                id: row, vm: caller.vm, slots: caller.slots }));
            assert(last.vm.fuel+88 == caller.vm.fuel);
            assert(crate::front_guard::ordinary_lookup_compare_return_start(compared.0, row, lookup, same));
        }
        let Ghost(returned) = ordinary_lookup_compare_return_model(h, segment, compiler, same, hit.value,
            Ghost(fs), Ghost(files), Ghost(p), Ghost(child_at), Ghost(row), Ghost(lookup), Ghost(compared));
        proof { ordinary_line_chain(trace, compared, returned); }
        let operation = if same { hit } else { crate::control::literal(0) };
        ((operation, Some((name, same))), Ghost(returned))
    } else {
        let Ghost(returned) = ordinary_lookup_zero_return_model(h, segment, compiler, Ghost(fs),
            Ghost(files), Ghost(p), Ghost(child_at), Ghost(row), Ghost(lookup), Ghost(found));
        proof { ordinary_line_chain(trace, found, returned); }
        ((crate::control::literal(0), None), Ghost(returned))
    };
    let Ghost(tested) = ordinary_row_finish_lookup(h, segment, operation, compiler,
        Ghost(fs), Ghost(files), Ghost(row), Ghost(neg), Ghost(p), Ghost(returned))?;
    proof {
        ordinary_line_chain(trace, returned, tested);
        let distance = if let Some((_, same)) = comparison { if same { 19nat } else { 20nat } } else { 11nat };
        assert(tested.0[tested.0.len()-distance] == found.0.last());
    }
    Ok(((length, operation, comparison), Ghost(tested)))
}

// The physical push and the proof of return use the same existing receiver.
#[verifier::spinoff_prover]
fn ordinary_lookup_short_return_model(
    h: &mut H, segment: &crate::scalar_closure::ReplaySegment, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(child): Ghost<render::Positions>,
    Ghost(row): Ghost<usize>, Ghost(lookup): Ghost<usize>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Ghost<OrdinaryLineTrace>)
    requires lookup < row < fs.len(), crate::front_guard::lookup_body(fs, row),
        crate::front_guard::operation_site(fs[row as int].code@),
        18 < fs[row as int].code@.len() <= usize::MAX,
        fs[row as int].code@[17].kind == Kind::Call(lookup),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        p.located(fs, compiler@, row, files) && p.at[17].live,
        child.located(fs, compiler@, lookup, files) && child.at[7].live, ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& crate::front_guard::ordinary_lookup_short_start(w, row, lookup)
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.vm.fuel == old(h).fuel && a.segment == *segment
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).fuel > 0,
    ensures old(h).env(final(h)) && final(h).heap == old(h).heap && final(h).fault == 0,
        final(h).stack@ == seq![0u64] && final(h).fuel+1 == old(h).fuel, ({
            let (turns, answers, path) = out@;
            let j = trace.0.len()-1;
            let call = j-8;
            let a = trace.0.last();
            let caller = turns[call];
            let back = turns.last();
            &&& ordinary_line_extends(trace, out@)
            &&& turns.len() == trace.0.len()+2 && answers.len() == trace.1.len()+2
            &&& path.v.len() == turns.len() && path.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, path)
            &&& turns[j+1].id == lookup && turns[j+1].vm.frame.pc == 8 && child.at[8].live
            &&& back == (ModeMachine { id: row, vm: back.vm, slots: caller.slots, callers: caller.callers, ..a })
            &&& back.vm.frame == (crate::control::ReplayFrame { pc: 18, ..caller.vm.frame }) && p.at[18].live
            &&& back.vm.stack == seq![expansion::lit(0)] && back.vm.fuel == final(h).fuel
            &&& back.vm.fuel+16 == caller.vm.fuel
            &&& path.v[call].call(fs, path.v[call+1]) && path.v[j+1].resume(fs, path.v[j+2])
            &&& crate::front_guard::RowTrace::ordinary_shallower(path.v, call+1).index_of_first(true) == Some(j+1-call)
            &&& path.v.last().heaps == trace.2.v.last().heaps && path.seg.last() == *segment
        }),
{
    binary::ordinary_lookup_short_return_read(h, Ghost((fs, compiler@, files, row, lookup, p, child)));
    let ghost (w, o, path) = trace;
    let ghost next = crate::front_guard::ordinary_lookup_short_return_path(
        fs, compiler@, row, lookup, w, o, path, h.fuel as usize);
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        assert(path.seg.len() == w.len());
        assert(ordinary_line_extends(trace, next));
    }
    Ghost(next)
}

// Feed the slot calculation with the first cell of the admitted word.
#[verifier::spinoff_prover]
fn ordinary_lookup_long_first_model(
    h: &mut H, segment: &crate::scalar_closure::ReplaySegment, word: u64, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(child): Ghost<render::Positions>, Ghost(row): Ghost<usize>, Ghost(lookup): Ghost<usize>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: (u64, Ghost<OrdinaryLineTrace>))
    requires lookup < row < fs.len(), crate::front_guard::lookup_body(fs, row),
        17 < fs[row as int].code@.len() && fs[row as int].code@[17].kind == Kind::Call(lookup),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        child.located(fs, compiler@, lookup, files) && child.at[10].live, ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& crate::front_guard::ordinary_lookup_long_first_start(a, lookup)
            &&& a.slots[2].value == word && a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.vm.fuel == old(h).fuel && a.segment == *segment
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).fuel >= 6,
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(h).stack@ == seq![out.0] && final(h).fuel+6 == old(h).fuel, ({
            let (first, receipt) = out;
            let (turns, answers, path) = receipt@;
            let a = trace.0.last();
            let b = turns.last();
            &&& first == old(h).heap@[word as int]@[0]
            &&& ordinary_line_extends(trace, receipt@)
            &&& turns.len() == trace.0.len()+3 && answers.len() == trace.1.len()+3
            &&& path.v.len() == turns.len() && path.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, path)
            &&& b == (ModeMachine { vm: b.vm, ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 13, ..a.vm.frame }) && child.at[13].live
            &&& b.vm.stack == seq![expansion::lit(first)] && b.vm.fuel == final(h).fuel
            &&& path.v.last().heaps == trace.2.v.last().heaps.push(trace.2.v.last().heaps.last())
            &&& path.seg.last() == *segment
        }),
{
    let ghost (w, o, path) = trace;
    let ghost a = w.last();
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        crate::buffer_rules::replay_limits();
        assert(0 < word < a.heap.size() <= crate::buffer_rules::HANDLE_LIMIT+1 <= usize::MAX);
        crate::buffer_rules::buffer_bound(a.heap.words(), word as int, a.heap.size());
        assert(h.view_cells(word) == h.heap@[word as int]@);
        assert(h.view_cells(word).len() <= a.heap.active());
        assert(h.valid(word));
    }
    let (first, Ghost(measures)) = binary::ordinary_lookup_long_first_read(
        h, word, Ghost((fs, compiler@, files, row, lookup, child)));
    proof { assert(crate::front_guard::ordinary_lookup_long_first_measured(a, measures)); }
    let ghost next = crate::front_guard::ordinary_lookup_long_first_path(
        fs, compiler@, row, lookup, w, o, path, measures);
    proof { assert(ordinary_line_extends(trace, next)); }
    (first, Ghost(next))
}

// Record the same multiplication and addition that the admitted lookup executed.
#[verifier::spinoff_prover]
fn ordinary_lookup_slot_prefix_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    first: u64, length: u64, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(child): Ghost<render::Positions>, Ghost(row): Ghost<usize>, Ghost(lookup): Ghost<usize>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(ReplayWord, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires lookup < row < fs.len(), crate::front_guard::lookup_body(fs, row),
        17 < fs[row as int].code@.len() && fs[row as int].code@[17].kind == Kind::Call(lookup),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        child.located(fs, compiler@, lookup, files) && child.at[13].live, ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& crate::front_guard::ordinary_lookup_slot_prefix_start(a, lookup)
            &&& a.vm.stack[0].value == first && a.slots[3].value == length
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.vm.fuel == old(h).fuel && a.segment == *old(segment)
        }),
        old(segment).shaped(),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@ == seq![first] && old(h).fuel >= 10,
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(h).stack@.len() == 1 && final(h).fuel+10 == old(h).fuel && final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (sum, receipt) = out.unwrap();
            let (turns, answers, path) = receipt@;
            let j = trace.0.len()-1;
            let a = trace.0.last();
            let b = turns.last();
            let product = turns[j+3].vm.stack[1];
            &&& ordinary_line_extends(trace, receipt@)
            &&& turns.len() == trace.0.len()+4 && answers.len() == trace.1.len()+4
            &&& path.v.len() == turns.len() && path.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, path)
            &&& turns[j+2].vm.stack == seq![a.vm.stack[0], a.slots[3], expansion::lit(12)]
            &&& turns[j+3].vm.stack == seq![a.vm.stack[0], product]
            &&& crate::audit_rules::word_result(2, length, 12, product.value)
            &&& crate::audit_rules::word_result(0, first, product.value, sum.value)
            &&& path.seg[j+2] == *old(segment) && path.seg.last() == *final(segment)
            &&& crate::front_guard::record_result(Kind::Op(2), path.v[j+2].active.vm, path.v[j+3].active.vm,
                &path.seg[j+2], &path.seg[j+3])
            &&& crate::front_guard::record_result(Kind::Op(0), path.v[j+3].active.vm, path.v[j+4].active.vm,
                &path.seg[j+3], &path.seg[j+4])
            &&& expansion::sourced(&path.seg[j+3], product) && expansion::sourced(final(segment), sum)
            &&& b == (ModeMachine { vm: b.vm, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 17, ..a.vm.frame }) && child.at[17].live
            &&& b.vm.stack == seq![sum] && b.vm.fuel == final(h).fuel
            &&& final(h).stack@ == seq![sum.value]
            &&& path.v.last().heaps == trace.2.v.last().heaps
        }),
{
    let ghost (w, o, path) = trace;
    let ghost a = w.last();
    let Ghost(steps) = binary::ordinary_lookup_slot_prefix_run(
        h, first, length, Ghost((fs, compiler@, files, row, lookup, child)));
    let (mul_seal, product) = segment.expand(expansion::Expansion::Numeric(
        2, crate::control::literal(length), crate::control::literal(12)))?;
    let product = product.unwrap();
    let ghost multiplied = *segment;
    let addition = segment.expand(expansion::Expansion::Numeric(0, crate::control::literal(first), product.0));
    proof {
        ordinary_field_space_source_chain(*old(segment), multiplied, *segment);
    }
    let (add_seal, sum) = addition?;
    let sum = sum.unwrap();
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        assert(path.seg.len() == w.len());
        assert(crate::front_guard::ordinary_lookup_slot_prefix_measured(a, steps));
        assert(crate::front_guard::ordinary_space_numeric(
            a.segment, 2, a.slots[3], expansion::lit(12), (mul_seal, product, multiplied)));
        assert(crate::front_guard::ordinary_space_numeric(
            multiplied, 0, a.vm.stack[0], product.0, (add_seal, sum, *segment)));
    }
    let ghost next = crate::front_guard::ordinary_lookup_slot_prefix_path(
        fs, compiler@, row, lookup, w, o, path, steps,
        (mul_seal, product, multiplied), (add_seal, sum, *segment));
    proof { assert(ordinary_line_extends(trace, next)); }
    Ok((sum.0, Ghost(next)))
}

// Keep the first partial sum while the measured index selects the last cell.
#[verifier::spinoff_prover]
fn ordinary_lookup_tail_cell_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    sum: ReplayWord, word: u64, size: u64, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(child): Ghost<render::Positions>, Ghost(row): Ghost<usize>, Ghost(lookup): Ghost<usize>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(u64, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires lookup < row < fs.len(), crate::front_guard::lookup_body(fs, row),
        17 < fs[row as int].code@.len() && fs[row as int].code@[17].kind == Kind::Call(lookup),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        child.located(fs, compiler@, lookup, files) && child.at[17].live, ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& crate::front_guard::ordinary_lookup_tail_cell_start(a, lookup)
            &&& a.vm.stack == seq![sum] && a.slots[2].value == word && a.slots[3].value == size
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.vm.fuel == old(h).fuel && a.segment == *old(segment)
        }),
        old(segment).shaped(), expansion::sourced(old(segment), sum),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@ == seq![sum.value] && old(h).fuel >= 11,
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(h).stack@.len() == 2 && final(h).fuel+11 == old(h).fuel && final(segment).shaped(),
        forall |w: ReplayWord| #[trigger] expansion::sourced(old(segment), w)
            ==> expansion::sourced(final(segment), w),
        expansion::sourced(final(segment), sum), out.is_ok() ==> ({
            let (tail, receipt) = out.unwrap();
            let (turns, answers, path) = receipt@;
            let j = trace.0.len()-1;
            let a = trace.0.last();
            let b = turns.last();
            let index = turns[j+4].vm.stack[2];
            &&& ordinary_line_extends(trace, receipt@)
            &&& turns.len() == trace.0.len()+5 && answers.len() == trace.1.len()+5
            &&& path.v.len() == turns.len() && path.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, path)
            &&& turns[j+4].vm.stack == seq![sum, a.slots[2], index]
            &&& index.value+1 == size && expansion::sourced(&path.seg[j+4], index)
            &&& crate::front_guard::record_result(Kind::Op(1), path.v[j+3].active.vm, path.v[j+4].active.vm,
                &path.seg[j+3], &path.seg[j+4])
            &&& b == (ModeMachine { vm: b.vm, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 22, ..a.vm.frame }) && child.at[22].live
            &&& tail == old(h).heap@[word as int]@.last()
            &&& b.vm.stack == seq![sum, expansion::lit(tail)] && b.vm.fuel == final(h).fuel
            &&& final(h).stack@ == seq![sum.value, tail]
            &&& path.v.last().heaps == trace.2.v.last().heaps.push(trace.2.v.last().heaps.last())
            &&& path.seg[j+4] == *final(segment) && path.seg.last() == *final(segment)
        }),
{
    let ghost (w, o, path) = trace;
    let ghost a = w.last();
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        crate::buffer_rules::replay_limits();
        assert(path.seg.len() == w.len());
        assert(0 < word < a.heap.size() <= crate::buffer_rules::HANDLE_LIMIT+1 <= usize::MAX);
        crate::buffer_rules::buffer_bound(a.heap.words(), word as int, a.heap.size());
        assert(h.view_cells(word) == h.heap@[word as int]@);
        assert(h.view_cells(word).len() <= a.heap.active());
        assert(h.valid(word));
    }
    let (tail, Ghost(steps)) = binary::ordinary_lookup_tail_cell_read(
        h, sum.value, word, size, Ghost((fs, compiler@, files, row, lookup, child)));
    let (seal, index) = segment.expand(expansion::Expansion::Numeric(
        1, crate::control::literal(size), crate::control::literal(1)))?;
    let index = index.unwrap();
    proof {
        assert(crate::front_guard::ordinary_lookup_tail_cell_measured(a, steps));
        assert(crate::front_guard::ordinary_space_numeric(
            a.segment, 1, a.slots[3], expansion::lit(1), (seal, index, *segment)));
    }
    let ghost next = crate::front_guard::ordinary_lookup_tail_cell_path(
        fs, compiler@, row, lookup, w, o, path, steps, (seal, index, *segment));
    proof { assert(ordinary_line_extends(trace, next)); }
    Ok((tail, Ghost(next)))
}

// Carry the same three physical results into the original expansions and Set.
#[verifier::spinoff_prover]
fn ordinary_lookup_slot_store_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    sum: ReplayWord, tail: u64, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(child): Ghost<render::Positions>, Ghost(row): Ghost<usize>, Ghost(lookup): Ghost<usize>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(ReplayWord, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires lookup < row < fs.len(), crate::front_guard::lookup_body(fs, row),
        17 < fs[row as int].code@.len() && fs[row as int].code@[17].kind == Kind::Call(lookup),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        child.located(fs, compiler@, lookup, files) && child.at[22].live, ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& crate::front_guard::ordinary_lookup_slot_store_start(a, lookup)
            &&& a.vm.stack == seq![sum, expansion::lit(tail)]
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.vm.fuel == old(h).fuel && a.segment == *old(segment)
        }),
        old(segment).shaped(), expansion::sourced(old(segment), sum),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@ == seq![sum.value, tail] && old(h).fuel >= 15,
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(h).stack@.len() == 0 && final(h).fuel+15 == old(h).fuel && final(segment).shaped(),
        forall |w: ReplayWord| #[trigger] expansion::sourced(old(segment), w)
            ==> expansion::sourced(final(segment), w),
        out.is_ok() ==> ({
            let (slot, receipt) = out.unwrap();
            let (turns, answers, path) = receipt@;
            let j = trace.0.len()-1;
            let a = trace.0.last();
            let b = turns.last();
            let shifted = turns[j+2].vm.stack[1];
            let difference = turns[j+3].vm.stack[0];
            &&& ordinary_line_extends(trace, receipt@)
            &&& turns.len() == trace.0.len()+6 && answers.len() == trace.1.len()+6
            &&& path.v.len() == turns.len() && path.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, path)
            &&& turns[j+1].vm.stack == seq![sum, expansion::lit(tail), expansion::lit(4)]
            &&& turns[j+2].vm.stack == seq![sum, shifted]
            &&& turns[j+3].vm.stack == seq![difference]
            &&& turns[j+4].vm.stack == seq![difference, expansion::lit(63)]
            &&& turns[j+5].vm.stack == seq![slot]
            &&& shifted.value == tail << 4u64
            &&& crate::audit_rules::word_result(1, sum.value, shifted.value, difference.value)
            &&& slot.value == difference.value & 63u64 && slot.value < 64
            &&& expansion::sourced(final(segment), slot)
            &&& crate::front_guard::record_result(Kind::Op(5), path.v[j+1].active.vm, path.v[j+2].active.vm,
                &path.seg[j+1], &path.seg[j+2])
            &&& crate::front_guard::record_result(Kind::Op(1), path.v[j+2].active.vm, path.v[j+3].active.vm,
                &path.seg[j+2], &path.seg[j+3])
            &&& crate::front_guard::record_result(Kind::Op(7), path.v[j+4].active.vm, path.v[j+5].active.vm,
                &path.seg[j+4], &path.seg[j+5])
            &&& b == (ModeMachine { vm: b.vm, slots: a.slots.update(4, slot), segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 28, ..a.vm.frame }) && child.at[28].live
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel
            &&& path.v.last().heaps == trace.2.v.last().heaps
            &&& path.seg[j+1] == *old(segment) && path.seg[j+5] == *final(segment) && path.seg.last() == *final(segment)
        }),
{
    let ghost (w, o, path) = trace;
    let ghost a = w.last();
    let (observed, Ghost(steps)) = binary::ordinary_lookup_slot_store_run(
        h, sum.value, tail, Ghost((fs, compiler@, files, row, lookup, child)));
    let (shift_seal, shifted) = segment.expand(expansion::Expansion::Numeric(
        5, crate::control::literal(tail), crate::control::literal(4)))?;
    let shifted = shifted.unwrap();
    let ghost after_shift = *segment;
    let subtraction = segment.expand(expansion::Expansion::Numeric(1, sum, shifted.0));
    proof { ordinary_field_space_source_chain(*old(segment), after_shift, *segment); }
    let (minus_seal, difference) = subtraction?;
    let difference = difference.unwrap();
    let ghost after_minus = *segment;
    let masking = segment.expand(expansion::Expansion::Numeric(7, difference.0, crate::control::literal(63)));
    proof { ordinary_field_space_source_chain(*old(segment), after_minus, *segment); }
    let (mask_seal, slot) = masking?;
    let slot = slot.unwrap();
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        assert(path.seg.len() == w.len());
        assert(crate::front_guard::ordinary_lookup_slot_store_measured(a, steps));
        assert(crate::front_guard::ordinary_space_numeric(
            a.segment, 5, a.vm.stack[1], expansion::lit(4), (shift_seal, shifted, after_shift)));
        assert(crate::front_guard::ordinary_space_numeric(
            after_shift, 1, a.vm.stack[0], shifted.0, (minus_seal, difference, after_minus)));
        assert(crate::front_guard::ordinary_space_numeric(
            after_minus, 7, difference.0, expansion::lit(63), (mask_seal, slot, *segment)));
        assert(slot.0.value == observed);
    }
    let ghost next = crate::front_guard::ordinary_lookup_slot_store_path(
        fs, compiler@, row, lookup, w, o, path, steps,
        (shift_seal, shifted, after_shift), (minus_seal, difference, after_minus), (mask_seal, slot, *segment));
    proof { assert(ordinary_line_extends(trace, next)); }
    Ok((slot.0, Ghost(next)))
}

// Preserve the sourced slot through the read. PC31 still holds the raw cell.
#[verifier::spinoff_prover]
fn ordinary_lookup_index_read_model(
    h: &mut H, segment: &crate::scalar_closure::ReplaySegment, table: u64, slot: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(child): Ghost<render::Positions>, Ghost(row): Ghost<usize>, Ghost(lookup): Ghost<usize>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: (u64, Ghost<OrdinaryLineTrace>))
    requires lookup < row < fs.len(), crate::front_guard::lookup_body(fs, row),
        17 < fs[row as int].code@.len() && fs[row as int].code@[17].kind == Kind::Call(lookup),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        child.located(fs, compiler@, lookup, files) && child.at[28].live, ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& crate::front_guard::ordinary_lookup_index_read_start(a, lookup)
            &&& a.slots[1].value == table && a.slots[4] == slot
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.vm.fuel == old(h).fuel && a.segment == *segment
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).fuel >= 6,
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(h).stack@ == seq![out.0] && final(h).fuel+6 == old(h).fuel, ({
            let (candidate, receipt) = out;
            let (turns, answers, path) = receipt@;
            let a = trace.0.last();
            let j = trace.0.len() as int - 1;
            let b = turns.last();
            &&& candidate == old(h).heap@[table as int]@[slot.value as int]
            &&& ordinary_line_extends(trace, receipt@)
            &&& turns.len() == trace.0.len()+3 && answers.len() == trace.1.len()+3
            &&& path.v.len() == turns.len() && path.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, path)
            &&& b == (ModeMachine { vm: b.vm, ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 31, ..a.vm.frame }) && child.at[31].live
            &&& b.vm.stack == seq![expansion::lit(candidate)] && b.vm.fuel == final(h).fuel
            &&& path.v.last().heaps == trace.2.v.last().heaps.push(trace.2.v.last().heaps.last())
            &&& path.seg.last() == *segment && expansion::sourced(segment, slot)
            &&& turns[j+1].vm.stack == seq![a.slots[1]]
            &&& turns[j+2].vm.stack == seq![a.slots[1], slot]
            &&& path.v[j+2].active.vm.stack == seq![a.slots[1], slot]
        }),
{
    let ghost (w, o, path) = trace;
    let ghost a = w.last();
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        crate::buffer_rules::replay_limits();
        assert(0 < table < a.heap.size() <= crate::buffer_rules::HANDLE_LIMIT+1 <= usize::MAX);
        crate::buffer_rules::buffer_bound(a.heap.words(), table as int, a.heap.size());
        assert(h.view_cells(table) == h.heap@[table as int]@);
        assert(h.view_cells(table).len() <= a.heap.active());
        assert(h.valid(table));
    }
    let (candidate, Ghost(measures)) = binary::ordinary_lookup_index_read(
        h, table, slot.value, Ghost((fs, compiler@, files, row, lookup, child)));
    proof { assert(crate::front_guard::ordinary_lookup_index_read_measured(a, measures)); }
    let ghost next = crate::front_guard::ordinary_lookup_index_read_path(
        fs, compiler@, row, lookup, w, o, path, measures);
    proof { assert(ordinary_line_extends(trace, next)); }
    (candidate, Ghost(next))
}

// Use the exact subtraction result for both the local store and the branch.
#[verifier::spinoff_prover]
fn ordinary_lookup_hit_branch_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    raw: u64, compiler: &[u8], Ghost(fs): Ghost<Seq<procedure::Function>>,
    Ghost(files): Ghost<render::Output>, Ghost(child): Ghost<render::Positions>,
    Ghost(row): Ghost<usize>, Ghost(lookup): Ghost<usize>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<((ReplayWord, bool), Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires lookup < row < fs.len(), crate::front_guard::lookup_body(fs, row),
        17 < fs[row as int].code@.len() && fs[row as int].code@[17].kind == Kind::Call(lookup),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        child.located(fs, compiler@, lookup, files) && child.at[31].live, ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& crate::front_guard::ordinary_lookup_hit_branch_start(a, lookup)
            &&& a.vm.stack == seq![expansion::lit(raw)]
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.vm.fuel == old(h).fuel && a.segment == *old(segment)
        }),
        old(segment).shaped(),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@ == seq![raw] && old(h).fuel >= 8,
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(h).stack@.len() == 0 && final(h).fuel+8 == old(h).fuel && final(segment).shaped(),
        forall |w: ReplayWord| #[trigger] expansion::sourced(old(segment), w)
            ==> expansion::sourced(final(segment), w),
        out.is_ok() ==> ({
            let ((hit, taken), receipt) = out.unwrap();
            let (turns, answers, path) = receipt@;
            let j = trace.0.len()-1;
            let a = trace.0.last();
            let b = turns.last();
            let locals = a.slots.update(5, hit);
            &&& ordinary_line_extends(trace, receipt@)
            &&& turns.len() == trace.0.len()+5 && answers.len() == trace.1.len()+5
            &&& path.v.len() == turns.len() && path.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, path)
            &&& hit.value == raw.wrapping_sub(48) && taken == (hit.value != 0)
            &&& expansion::sourced(final(segment), hit)
            &&& turns[j+2].vm.stack == seq![hit] && turns[j+3].slots == locals
            &&& path.v[j+4].active.vm.stack == seq![hit]
            &&& turns[j+4] == (ModeMachine { vm: turns[j+4].vm, slots: locals, segment: path.seg[j+4], ..a })
            &&& turns[j+4].vm.frame == (crate::control::ReplayFrame { pc: 35, ..a.vm.frame })
            &&& turns[j+4].vm.stack == seq![hit] && turns[j+4].vm.fuel == b.vm.fuel+1
            &&& crate::front_guard::record_result(Kind::Op(1), path.v[j+1].active.vm, path.v[j+2].active.vm,
                &path.seg[j+1], &path.seg[j+2])
            &&& (exists |out: expansion::Receipt| #[trigger] expansion::transition(
                &path.seg[j+4], &path.seg[j+5], expansion::Expansion::Condition(hit), out)
                && out.is_ok() && out.unwrap().1.is_some())
            &&& b == (ModeMachine { vm: b.vm, slots: locals, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: if taken { 36 } else { 48 }, ..a.vm.frame })
            &&& child.at[if taken { 36 } else { 48 }].live
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel
            &&& path.v.last().heaps == trace.2.v.last().heaps
            &&& path.seg[j+1] == *old(segment) && path.seg[j+4] == path.seg[j+2]
            &&& path.seg.last() == *final(segment)
        }),
{
    let ghost (w, o, path) = trace;
    let ghost a = w.last();
    let ((observed, taken), Ghost(steps)) = binary::ordinary_lookup_hit_branch_run(
        h, raw, Ghost((fs, compiler@, files, row, lookup, child)));
    let (minus_seal, written) = segment.expand(expansion::Expansion::Numeric(
        1, crate::control::literal(raw), crate::control::literal(48)))?;
    let hit = written.unwrap();
    let ghost decoded = *segment;
    let decision = segment.expand(expansion::Expansion::Condition(hit.0));
    proof { ordinary_field_space_source_chain(*old(segment), decoded, *segment); }
    let (branch_seal, condition) = decision?;
    let condition = condition.unwrap();
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        assert(path.seg.len() == w.len());
        assert(crate::front_guard::ordinary_lookup_hit_branch_measured(a, steps));
        assert(crate::front_guard::ordinary_space_numeric(
            a.segment, 1, a.vm.stack[0], expansion::lit(48), (minus_seal, hit, decoded)));
        assert(hit.0.value == observed);
    }
    let ghost next = crate::front_guard::ordinary_lookup_hit_branch_path(
        fs, compiler@, row, lookup, w, o, path, steps,
        (minus_seal, hit, decoded), *segment, (branch_seal, condition));
    proof {
        let j = w.len()-1;
        assert(ordinary_line_extends(trace, next));
        assert(exists |r: expansion::Receipt| #[trigger] expansion::transition(
            &next.2.seg[j+4], &next.2.seg[j+5], expansion::Expansion::Condition(hit.0), r)
            && r.is_ok() && r.unwrap().1.is_some()) by {
            assert(expansion::transition(&next.2.seg[j+4], &next.2.seg[j+5],
                expansion::Expansion::Condition(hit.0), Ok((branch_seal, Some(condition)))));
        }
    }
    Ok(((hit.0, taken), Ghost(next)))
}

// Carry the PC35 zero result through Finish on the same receiver and path.
#[verifier::spinoff_prover]
fn ordinary_lookup_zero_return_model(
    h: &mut H, segment: &crate::scalar_closure::ReplaySegment, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(child): Ghost<render::Positions>,
    Ghost(row): Ghost<usize>, Ghost(lookup): Ghost<usize>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Ghost<OrdinaryLineTrace>)
    requires lookup < row < fs.len(), crate::front_guard::lookup_body(fs, row),
        crate::front_guard::operation_site(fs[row as int].code@),
        18 < fs[row as int].code@.len() <= usize::MAX,
        fs[row as int].code@[17].kind == Kind::Call(lookup),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        p.located(fs, compiler@, row, files) && p.at[17].live,
        child.located(fs, compiler@, lookup, files) && child.at[48].live, ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& crate::front_guard::ordinary_lookup_zero_return_start(w, row, lookup)
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.vm.fuel == old(h).fuel && a.segment == *segment
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).fuel > 0,
    ensures old(h).env(final(h)) && final(h).heap == old(h).heap && final(h).fault == 0,
        final(h).stack@ == seq![0u64] && final(h).fuel+1 == old(h).fuel, ({
            let (turns, answers, path) = out@;
            let j = trace.0.len()-1;
            let call = j-34;
            let a = trace.0.last();
            let caller = trace.0[call];
            let back = turns.last();
            &&& ordinary_line_extends(trace, out@)
            &&& turns.len() == trace.0.len()+2 && answers.len() == trace.1.len()+2
            &&& path.v.len() == turns.len() && path.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, path)
            &&& turns[j+1].id == lookup && turns[j+1].vm.frame.pc == 49 && child.at[49].live
            &&& back == (ModeMachine { id: row, vm: back.vm, slots: caller.slots, callers: caller.callers, ..a })
            &&& back.vm.frame == (crate::control::ReplayFrame { pc: 18, ..caller.vm.frame }) && p.at[18].live
            &&& back.vm.stack == seq![expansion::lit(0)] && back.vm.fuel == final(h).fuel
            &&& back.vm.fuel+72 == caller.vm.fuel
            &&& path.v[call].call(fs, path.v[call+1]) && path.v[j+1].resume(fs, path.v[j+2])
            &&& path.v[j+1].callers == path.v[call].callers.push(path.v[call].active)
            &&& crate::front_guard::RowTrace::ordinary_shallower(path.v, call+1).index_of_first(true) == Some(35)
            &&& path.v.last().heaps == trace.2.v.last().heaps && path.seg.last() == *segment
        }),
{
    binary::ordinary_lookup_zero_return_read(h, Ghost((fs, compiler@, files, row, lookup, p, child)));
    let ghost (w, o, path) = trace;
    let ghost next = crate::front_guard::ordinary_lookup_zero_return_path(
        fs, compiler@, row, lookup, w, o, path, h.fuel as usize);
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        assert(path.seg.len() == path.v.len());
        assert(ordinary_line_extends(trace, next));
    }
    Ghost(next)
}

// Read the original names table and stop before loading the word to compare.
#[verifier::spinoff_prover]
fn ordinary_lookup_name_read_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    names: u64, hit: ReplayWord, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(child): Ghost<render::Positions>, Ghost(row): Ghost<usize>, Ghost(lookup): Ghost<usize>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(u64, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires lookup < row < fs.len(), crate::front_guard::lookup_body(fs, row),
        17 < fs[row as int].code@.len() && fs[row as int].code@[17].kind == Kind::Call(lookup),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        child.located(fs, compiler@, lookup, files) && child.at[36].live, ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& crate::front_guard::ordinary_lookup_name_read_start(a, lookup)
            &&& a.slots[0].value == names && a.slots[5] == hit
            &&& crate::front_guard::op_names_table(path.v.last().heaps.last(), names as int)
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.vm.fuel == old(h).fuel && a.segment == *old(segment)
        }),
        old(segment).shaped(),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).fuel >= 11,
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(h).stack@.len() == 1 && final(h).fuel+11 == old(h).fuel && final(segment).shaped(),
        forall |w: ReplayWord| #[trigger] expansion::sourced(old(segment), w)
            ==> expansion::sourced(final(segment), w),
        out.is_ok() ==> ({
            let (name, receipt) = out.unwrap();
            let (turns, answers, path) = receipt@;
            let j = trace.0.len()-1;
            let a = trace.0.last();
            let b = turns.last();
            let index = turns[j+4].vm.stack[1];
            &&& ordinary_line_extends(trace, receipt@)
            &&& turns.len() == trace.0.len()+5 && answers.len() == trace.1.len()+5
            &&& path.v.len() == turns.len() && path.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, path)
            &&& turns[j+3].vm.stack == seq![a.slots[0], hit, expansion::lit(1)]
            &&& path.v[j+4].active.vm.stack == seq![a.slots[0], index]
            &&& index.value+1 == hit.value && expansion::sourced(&path.seg[j+4], index)
            &&& crate::front_guard::record_result(Kind::Op(1), path.v[j+3].active.vm, path.v[j+4].active.vm,
                &path.seg[j+3], &path.seg[j+4])
            &&& b == (ModeMachine { vm: b.vm, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 41, ..a.vm.frame }) && child.at[41].live
            &&& name == old(h).heap@[names as int]@[index.value as int]
            &&& crate::front_guard::token_bytes(&path.v.last().heaps.last(), name,
                crate::business_verdict::names()[index.value as int])
            &&& b.vm.stack == seq![expansion::lit(name)] && b.vm.fuel == final(h).fuel
            &&& final(h).stack@ == seq![name]
            &&& path.v[j+4].heaps == trace.2.v.last().heaps
            &&& path.v.last().heaps == path.v[j+4].heaps.push(path.v[j+4].heaps.last())
            &&& path.seg[j+4] == *final(segment) && path.seg.last() == *final(segment)
        }),
{
    let ghost (w, o, path) = trace;
    let ghost a = w.last();
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        crate::buffer_rules::replay_limits();
        assert(path.seg.len() == w.len());
        assert(0 < names < a.heap.size() <= crate::buffer_rules::HANDLE_LIMIT+1 <= usize::MAX);
        crate::buffer_rules::buffer_bound(a.heap.words(), names as int, a.heap.size());
        assert(h.view_cells(names) == h.heap@[names as int]@);
        assert(h.view_cells(names).len() <= a.heap.active());
        assert(h.valid(names));
    }
    let (name, Ghost(steps)) = binary::ordinary_lookup_name_read(
        h, names, hit.value, Ghost((fs, compiler@, files, row, lookup, child)));
    let (seal, index) = segment.expand(expansion::Expansion::Numeric(
        1, hit, crate::control::literal(1)))?;
    let index = index.unwrap();
    proof {
        assert(crate::front_guard::ordinary_lookup_name_read_measured(a, steps));
        assert(crate::front_guard::ordinary_space_numeric(
            a.segment, 1, a.slots[5], expansion::lit(1), (seal, index, *segment)));
    }
    let ghost next = crate::front_guard::ordinary_lookup_name_read_path(
        fs, compiler@, row, lookup, w, o, path, steps, (seal, index, *segment));
    proof { assert(ordinary_line_extends(trace, next)); }
    Ok((name, Ghost(next)))
}

// Compare the selected name with the original input word on the same H.
#[verifier::spinoff_prover]
fn ordinary_lookup_compare_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    word: u64, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(child): Ghost<render::Positions>, Ghost(row): Ghost<usize>, Ghost(lookup): Ghost<usize>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(bool, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires lookup < row < fs.len(), crate::front_guard::lookup_body(fs, row),
        17 < fs[row as int].code@.len() && fs[row as int].code@[17].kind == Kind::Call(lookup),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        child.located(fs, compiler@, lookup, files) && child.at[41].live, ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& crate::front_guard::ordinary_lookup_compare_start(a, lookup)
            &&& a.slots[2].value == word
            &&& expansion::sourced(old(segment), a.slots[5])
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& old(h).stack@ == values(a.vm.stack)
            &&& a.vm.fuel == old(h).fuel && a.segment == *old(segment)
        }),
        old(segment).shaped(), old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 1 && old(h).fuel >= 6,
    ensures old(h).env(final(h)) && final(h).heap@ == old(h).heap@ && final(h).fault == 0,
        final(h).stack@.len() == 0 && final(h).fuel+6 == old(h).fuel && final(segment).shaped(),
        forall |source: ReplayWord| #[trigger] expansion::sourced(old(segment), source)
            ==> expansion::sourced(final(segment), source),
        out.is_ok() ==> ({
            let (same, receipt) = out.unwrap();
            let (turns, answers, path) = receipt@;
            let j = trace.0.len()-1;
            let a = trace.0.last();
            let b = turns.last();
            let count = if same { 3nat } else { 4nat };
            let comparison = path.v[j+2].active.vm.stack[0];
            &&& same == (old(h).heap@[a.vm.stack[0].value as int]@ == old(h).heap@[word as int]@)
            &&& ordinary_line_extends(trace, receipt@)
            &&& turns.len() == trace.0.len()+count && answers.len() == trace.1.len()+count
            &&& path.v.len() == turns.len() && path.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, path)
            &&& path.v[j+1].active.vm.stack == seq![a.vm.stack[0], a.slots[2]]
            &&& path.v[j+2].active.vm.stack == seq![expansion::lit(same as u64)]
            &&& turns[j+2].vm.stack == seq![expansion::lit(same as u64)]
            &&& turns[j+2] == (ModeMachine { vm: turns[j+2].vm, ..a })
            &&& turns[j+2].vm.frame == (crate::control::ReplayFrame { pc: 43, ..a.vm.frame })
            &&& turns[j+2].vm.fuel == b.vm.fuel+1
            &&& path.v[j+1].moved(fs, compiler@, path.v[j+2],
                path.v[j+1].dispatch_input(fs, path.v[j+2]))
            &&& (exists |r: expansion::Receipt| #[trigger] expansion::transition(
                &path.seg[j+2], &path.seg[j+3], expansion::Expansion::Condition(comparison), r)
                && r.is_ok() && r.unwrap().1.is_some())
            &&& turns[j+3].vm.frame == (crate::control::ReplayFrame {
                pc: if same { 44 } else { 47 }, ..a.vm.frame
            })
            &&& turns[j+3] == (ModeMachine { vm: turns[j+3].vm, ..b })
            &&& turns[j+3].vm.stack.len() == 0 && turns[j+3].vm.fuel == b.vm.fuel
            &&& b == (ModeMachine { vm: b.vm, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: if same { 44 } else { 48 }, ..a.vm.frame })
            &&& b.vm.fuel == final(h).fuel && b.vm.stack.len() == 0
            &&& child.at[if same { 44 } else { 48 }].live
            &&& path.v.last().heaps == trace.2.v.last().heaps.push(trace.2.v.last().heaps.last())
            &&& path.seg[j+2] == *old(segment) && path.seg[j+3] == *final(segment)
            &&& path.seg.last() == *final(segment)
            &&& expansion::sourced(final(segment), b.slots[5])
        }),
{
    let ghost (w, o, path) = trace;
    let ghost a = w.last();
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        crate::buffer_rules::replay_limits();
        assert(path.seg.len() == w.len());
        let name = a.vm.stack[0].value;
        assert(a.heap.size() <= crate::buffer_rules::HANDLE_LIMIT+1 <= usize::MAX);
        crate::buffer_rules::buffer_bound(a.heap.words(), name as int, a.heap.size());
        crate::buffer_rules::buffer_bound(a.heap.words(), word as int, a.heap.size());
        assert(h.view_cells(name) == h.heap@[name as int]@ && h.view_cells(word) == h.heap@[word as int]@);
        assert(h.view_cells(name).len() <= a.heap.active() && h.view_cells(word).len() <= a.heap.active());
        assert(h.valid(name) && h.valid(word));
    }
    let (same, Ghost(steps)) = binary::ordinary_lookup_compare_read(
        h, word, Ghost((fs, compiler@, files, row, lookup, child)));
    let bit = crate::control::literal(same as u64);
    proof {
        assert(crate::front_guard::ordinary_lookup_compare_measured(a, steps, same));
    }
    let (seal, written) = segment.expand(expansion::Expansion::Condition(bit))?;
    let written = written.unwrap();
    let ghost decided_segment = *segment;
    let ghost next = crate::front_guard::ordinary_lookup_compare_path(
        fs, compiler@, row, lookup, w, o, path, steps, same, decided_segment,
        (seal, written));
    proof {
        let j = w.len()-1;
        assert(ordinary_line_extends(trace, next));
        assert(expansion::sourced(old(segment), a.slots[5]));
        assert(next.2.v[j+2].active.vm.stack[0] == bit);
        assert(exists |r: expansion::Receipt| #[trigger] expansion::transition(
            &next.2.seg[j+2], &next.2.seg[j+3], expansion::Expansion::Condition(bit), r)
            && r.is_ok() && r.unwrap().1.is_some()) by {
            assert(expansion::transition(&next.2.seg[j+2], &next.2.seg[j+3],
                expansion::Expansion::Condition(bit), Ok((seal, Some(written)))));
        }
    }
    Ok((same, Ghost(next)))
}

// The return uses the original candidate on a hit and the original
// literal zero on a comparison miss. Only the local load charges H.
#[verifier::spinoff_prover]
fn ordinary_lookup_compare_return_model(
    h: &mut H, segment: &crate::scalar_closure::ReplaySegment, compiler: &[u8],
    matched: bool, hit: u64,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(child): Ghost<render::Positions>,
    Ghost(row): Ghost<usize>, Ghost(lookup): Ghost<usize>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Ghost<OrdinaryLineTrace>)
    requires lookup < row < fs.len(), crate::front_guard::lookup_body(fs, row),
        crate::front_guard::operation_site(fs[row as int].code@),
        18 < fs[row as int].code@.len() <= usize::MAX,
        fs[row as int].code@[17].kind == Kind::Call(lookup),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        p.located(fs, compiler@, row, files) && p.at[17].live,
        child.located(fs, compiler@, lookup, files) && child.at[if matched { 44 } else { 48 }].live, ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& crate::front_guard::ordinary_lookup_compare_return_start(w, row, lookup, matched)
            &&& a.slots[5].value == hit
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.vm.fuel == old(h).fuel && a.segment == *segment
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).fuel > 0,
    ensures old(h).env(final(h)) && final(h).heap == old(h).heap && final(h).fault == 0,
        final(h).stack@ == seq![if matched { hit } else { 0u64 }] && final(h).fuel+1 == old(h).fuel, ({
            let (turns, answers, path) = out@;
            let j = trace.0.len()-1;
            let call = j-(if matched { 42int } else { 43int });
            let a = trace.0.last();
            let caller = trace.0[call];
            let back = turns.last();
            let word = if matched { a.slots[5] } else { expansion::lit(0) };
            &&& ordinary_line_extends(trace, out@)
            &&& turns.len() == trace.0.len()+2 && answers.len() == trace.1.len()+2
            &&& path.v.len() == turns.len() && path.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, path)
            &&& turns[j+1].id == lookup && turns[j+1].vm.frame.pc == (if matched { 45usize } else { 49usize })
            &&& child.at[if matched { 45 } else { 49 }].live
            &&& back == (ModeMachine { id: row, vm: back.vm, slots: caller.slots, callers: caller.callers, ..a })
            &&& back.vm.frame == (crate::control::ReplayFrame { pc: 18, ..caller.vm.frame }) && p.at[18].live
            &&& back.vm.stack == seq![word] && back.vm.fuel == final(h).fuel
            &&& expansion::sourced(segment, word)
            &&& back.vm.fuel+89 == caller.vm.fuel
            &&& path.v[call].call(fs, path.v[call+1]) && path.v[j+1].resume(fs, path.v[j+2])
            &&& path.v[j+1].callers == path.v[call].callers.push(path.v[call].active)
            &&& crate::front_guard::RowTrace::ordinary_shallower(path.v, call+1).index_of_first(true)
                == Some(if matched { 43int } else { 44int })
            &&& path.v.last().heaps == trace.2.v.last().heaps && path.seg.last() == *segment
        }),
{
    let ghost site = (fs, compiler@, files, row, lookup, p, child);
    if matched {
        binary::ordinary_lookup_match_return_read(h, hit, Ghost(site));
    } else {
        binary::ordinary_lookup_zero_return_read(h, Ghost(site));
    }
    let ghost (w, o, path) = trace;
    let ghost next = crate::front_guard::ordinary_lookup_compare_return_path(
        fs, compiler@, row, lookup, w, o, path, matched, h.fuel as usize);
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, w, path);
        assert(path.seg.len() == w.len());
        assert(ordinary_line_extends(trace, next));
    }
    Ghost(next)
}

// An empty field table follows the original Len/If branch and Add/End backedge.
#[verifier::spinoff_prover]
fn ordinary_parse_advance_from_gate_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, stop: ReplayWord,
    cursor: &mut u64, compiler: &[u8], Ghost(fs): Ghost<Seq<procedure::Function>>,
    Ghost(files): Ghost<render::Output>, Ghost(p): Ghost<render::Positions>,
    Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(ReplayWord, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@), fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.parse, files) && p.at[38].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == sites.parse && a.vm.frame.pc == 38 && a.vm.frame.base == 0
            &&& a.vm.stack.len() == 0 && a.slots.len() == 8
            &&& a.slots[5] == stop && stop.value < u64::MAX
            &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@
            &&& a.segment == *old(segment) && a.segment.shaped() && expansion::sourced(old(segment), stop)
        }),
        old(h).fault == 0 && old(h).stack@.len() == 0 && old(h).fuel >= 7,
    ensures final(h).fault == 0 && old(h).env(final(h)) && old(h).heap@ == final(h).heap@,
        final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (current, view) = out.unwrap();
            let (turns, answers, extended) = view@;
            let j = trace.0.len()-1;
            let a = trace.0.last();
            let b = turns.last();
            &&& ordinary_line_extends(trace, view@)
            &&& turns.len() == trace.0.len()+5 && answers.len()+1 == turns.len()
            &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& turns[j+4].vm.frame.pc == 42 && turns[j+4].vm.fuel == b.vm.fuel && p.at[4].live
            &&& b == (ModeMachine { slots: a.slots.update(3, current), vm: b.vm, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 4, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel && extended.seg.last() == *final(segment)
            &&& extended.v.last().heaps == trace.2.v.last().heaps
            &&& current.value == *final(cursor) && current.value as int == stop.value as int+1
            &&& current == expansion::tagged(final(segment).number(), final(segment).nodes().len()-1, *final(cursor))
            &&& expansion::sourced(final(segment), current)
            &&& final(h).stack@.len() == 0 && final(h).fuel + 7 == old(h).fuel
        }),
{
    proof { crate::front_guard::ordinary_parse_advance_code(fs, sites.parse, sites.line, sites.fields, sites.row); }
    let Ghost(states) = binary::ordinary_parse_advance_read(h, stop.value, cursor,
        Ghost((fs, compiler@, files, sites.parse, p)));
    let step = expansion::Expansion::Numeric(0, stop, crate::control::literal(1));
    let (seal, written) = segment.expand(step)?;
    let written = written.unwrap();
    let ghost steps = Seq::new(states.len(), |i: int| (states[i].stack@, states[i].fuel));
    let ghost result = crate::front_guard::ordinary_parse_advance_path(
        fs, compiler@, sites.parse, sites.line, sites.fields, sites.row, trace.0, trace.1, trace.2,
        steps, *segment, (seal, written));
    Ok((written.0, Ghost(result)))
}

#[verifier::spinoff_prover]
fn ordinary_empty_backedge_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, table: u64, stop: ReplayWord,
    cursor: &mut u64, compiler: &[u8], Ghost(fs): Ghost<Seq<procedure::Function>>,
    Ghost(files): Ghost<render::Output>, Ghost(p): Ghost<render::Positions>,
    Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(ReplayWord, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.parse, files) && p.at[26].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == sites.parse && a.vm.frame == (crate::control::ReplayFrame { pc: 26, base: 0, depth: 3 })
            &&& a.vm.stack == seq![expansion::lit(table)] && a.slots.len() == 8
            &&& a.slots[5] == stop && a.slots[3].value == *old(cursor) && stop.value < u64::MAX
            &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.segment == *old(segment) && a.segment.shaped() && expansion::sourced(old(segment), stop)
            &&& a.heap.valid() && a.heap.handle(table as int) && !crate::buffer_rules::is_stream_spec(0, table)
            &&& a.heap.words()[table as int]@.len() == 0
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@ == seq![table] && old(h).fuel >= 13,
    ensures final(h).fault == 0 && old(h).env(final(h)) && old(h).heap@ == final(h).heap@,
        final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (current, view) = out.unwrap();
            let (turns, answers, extended) = view@;
            let j = trace.0.len()-1;
            let a = trace.0.last();
            let b = turns.last();
            &&& ordinary_line_extends(trace, (turns, answers, extended))
            &&& turns.len() == trace.0.len()+9 && answers.len()+1 == turns.len()
            &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& turns[j+4].vm.frame.pc == 38 && turns[j+8].vm.frame.pc == 42
            &&& turns[j+8].vm.fuel == b.vm.fuel && p.at[4].live
            &&& b == (ModeMachine { slots: a.slots.update(6, expansion::lit(table)).update(3, current),
                vm: b.vm, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 4, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel && extended.seg.last() == *final(segment)
            &&& current.value == *final(cursor) && current.value as int == stop.value as int+1
            &&& current == expansion::tagged(final(segment).number(), final(segment).nodes().len()-1, *final(cursor))
            &&& expansion::sourced(final(segment), current)
            &&& final(h).stack@.len() == 0 && final(h).fuel + 13 == old(h).fuel
        }),
{
    let (_, Ghost(skipped)) = ordinary_parse_fields_gate_model(h, segment, table, compiler, Ghost(expansion::lit(table)),
        Ghost(fs), Ghost(files), Ghost(p), Ghost(sites), Ghost(trace))?;
    let ghost after_skip = *segment;
    let ghost before_advance = *h;
    proof { assert(skipped.0.last().slots[5] == stop); }
    let advanced = ordinary_parse_advance_from_gate_model(h, segment, stop, cursor, compiler,
        Ghost(fs), Ghost(files), Ghost(p), Ghost(sites), Ghost(skipped));
    proof {
        assert(old(h).env(&before_advance) && before_advance.env(h));
        assert forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            implies expansion::sourced(segment, word) by {
            assert(expansion::sourced(&after_skip, word));
        }
    }
    let (current, Ghost(result)) = advanced?;
    proof {
        ordinary_line_chain(trace, skipped, result);
        let j = trace.0.len()-1;
        assert(result.0[j+4] == skipped.0.last());
        assert(current.value == *cursor);
    }
    Ok((current, Ghost(result)))
}

// The first scan has already run the gate when it returns the empty branch.
#[verifier::spinoff_prover]
fn ordinary_first_empty_scan_guard_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, scan: OrdinaryRowScan, cursor: &mut u64,
    compiler: &[u8], Ghost(input): Ghost<Seq<u8>>, Ghost(fs): Ghost<Seq<procedure::Function>>,
    Ghost(files): Ghost<render::Output>, Ghost(parse_at): Ghost<render::Positions>,
    Ghost(row_at): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(trace): Ghost<OrdinaryLineTrace>, Ghost(before): Ghost<H>, Ghost(locals): Ghost<Seq<u64>>,
) -> (out: Result<(bool, ReplayWord, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX && render::indexed(fs, compiler@, files),
        parse_at.located(fs, compiler@, sites.parse, files),
        121 <= trace.0.len() && *old(cursor) == 0 && old(segment).shaped(),
        0 < crate::front_guard::line_limit(input, 0) <= input.len() <= 524288,
        scan.1 == 0 && before.fuel == 499999768,
        ordinary_nonempty_line_scan_result(fs, compiler@, parse_at, row_at, sites, input, trace,
            expansion::lit(1), expansion::lit(0), locals, &before, old(h), old(segment), scan),
    ensures final(segment).shaped() && old(h).env(final(h)) && old(h).heap@ == final(h).heap@ && final(h).fault == 0,
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (at_end, current, view) = out.unwrap();
            let (turns, answers, path) = view@;
            let gated = scan.3@.0.0;
            let a = gated.0.last();
            let b = turns.last();
            &&& ordinary_line_extends(gated, view@)
            &&& turns.len() == gated.0.len()+5+(if at_end { 12int } else { 11int })
            &&& turns.len() == answers.len()+1 && path.v.len() == turns.len() && path.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, path)
            &&& at_end == (current.value >= input.len())
            &&& b == (ModeMachine { slots: a.slots.update(3, current), vm: b.vm, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: if at_end { 43 } else { 13 }, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel && path.seg.last() == *final(segment)
            &&& current.value == *final(cursor) && current.value as int == scan.4.value as int+1
            &&& expansion::sourced(final(segment), current)
            &&& final(h).stack@.len() == 0 && final(h).fuel + 25 == old(h).fuel
            &&& if at_end { parse_at.at[43].live } else { parse_at.at[13].live }
        }),
{
    let stop = scan.4;
    let ghost gated = scan.3@.0.0;
    proof {
        reveal(ordinary_nonempty_line_scan_result);
        reveal(ordinary_empty_scan_words);
        let lf = crate::front_guard::line_limit(input, 0);
        crate::front_guard::FieldTrace::ordinary_remaining_nonnegative(input, 0, lf, 0);
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, gated.0, gated.2);
        assert(h.fuel >= 25);
        assert(gated.0.last().slots[5] == stop && expansion::sourced(segment, stop));
        assert(gated.0.last().heap.words()[1]@.len() == input.len());
        assert(h.heap@[1]@.len() == input.len());
    }
    let (current, Ghost(advanced)) = ordinary_parse_advance_from_gate_model(h, segment, stop, cursor, compiler,
        Ghost(fs), Ghost(files), Ghost(parse_at), Ghost(sites), Ghost(gated))?;
    let ghost after_advance = *segment;
    proof {
        let a = advanced.0.last();
        crate::buffer_rules::replay_limits();
        assert(a.vm.frame == (crate::control::ReplayFrame { pc: 4, base: 0, depth: 3 }));
        assert(a.heap.kind() == 0 && a.heap.valid() && a.heap.handle(1));
        assert(a.heap.words() == h.heap@ && a.heap.free() == h.memory);
        assert(1 < h.heap@.len() <= usize::MAX && h.heap@[1]@.len() == input.len());
    }
    let guard = ordinary_repeat_guard_model(h, segment, current, compiler,
        Ghost(fs), Ghost(files), Ghost(parse_at), Ghost(sites), Ghost(advanced.0), Ghost(advanced.1), Ghost(advanced.2));
    proof {
        assert forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            implies expansion::sourced(segment, word) by {
                assert(expansion::sourced(&after_advance, word));
            }
    }
    let (at_end, Ghost(finished)) = guard?;
    proof {
        ordinary_line_chain(gated, advanced, finished);
        assert(expansion::sourced(segment, current));
    }
    Ok((at_end, current, Ghost(finished)))
}

// An empty field table rejoins the original parser loop after Len and If.
#[verifier::spinoff_prover]
fn ordinary_empty_table_guard_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    table: u64, stop: ReplayWord, cursor: &mut u64, compiler: &[u8],
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(bool, ReplayWord, Ghost<OrdinaryLineTrace>), crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX && render::indexed(fs, compiler@, files),
        p.located(fs, compiler@, sites.parse, files) && p.at[26].live,
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == sites.parse && a.vm.frame == (crate::control::ReplayFrame { pc: 26, base: 0, depth: 3 })
            &&& a.vm.stack == seq![expansion::lit(table)] && a.slots.len() == 8
            &&& a.slots[0].value == 1 && a.slots[3].value == *old(cursor) && a.slots[5] == stop
            &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.segment == *old(segment) && a.segment.shaped() && expansion::sourced(old(segment), stop)
            &&& a.heap.valid() && a.heap.kind() == 0 && a.heap.handle(1) && a.heap.handle(table as int)
            &&& !crate::buffer_rules::is_stream_spec(0, table) && a.heap.words()[table as int]@.len() == 0
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@ == seq![table] && old(h).fuel >= 31 && stop.value < u64::MAX,
        1 < old(h).heap@.len() <= usize::MAX && old(h).heap@[1]@.len() <= 524288,
    ensures old(h).env(final(h)) && old(h).heap@ == final(h).heap@ && final(h).fault == 0,
        final(segment).shaped(),
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (at_end, current, view) = out.unwrap();
            let (turns, answers, path) = view@;
            let a = trace.0.last();
            let b = turns.last();
            &&& ordinary_line_extends(trace, view@)
            &&& turns.len() == trace.0.len()+9+(if at_end { 12int } else { 11int })
            &&& turns.len() == answers.len()+1 && path.v.len() == turns.len() && path.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, path)
            &&& at_end == (current.value >= old(h).heap@[1]@.len())
            &&& b == (ModeMachine { slots: a.slots.update(6, expansion::lit(table)).update(3, current),
                vm: b.vm, segment: *final(segment), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: if at_end { 43 } else { 13 }, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.vm.fuel == final(h).fuel && path.seg.last() == *final(segment)
            &&& current.value == *final(cursor) && current.value as int == stop.value as int+1
            &&& expansion::sourced(final(segment), current)
            &&& final(h).stack@.len() == 0 && final(h).fuel + 31 == old(h).fuel
            &&& if at_end { p.at[43].live } else { p.at[13].live }
        }),
{
    let (current, Ghost(advanced)) = ordinary_empty_backedge_model(h, segment, table, stop, cursor, compiler,
        Ghost(fs), Ghost(files), Ghost(p), Ghost(sites), Ghost(trace))?;
    let ghost after_advance = *segment;
    let guard = ordinary_repeat_guard_model(h, segment, current, compiler,
        Ghost(fs), Ghost(files), Ghost(p), Ghost(sites), Ghost(advanced.0), Ghost(advanced.1), Ghost(advanced.2));
    proof {
        assert forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            implies expansion::sourced(segment, word) by {
            assert(expansion::sourced(&after_advance, word));
        }
    }
    let (at_end, Ghost(finished)) = guard?;
    proof {
        ordinary_line_chain(trace, advanced, finished);
        assert(expansion::sourced(segment, current));
        assert(finished.0.last().slots == trace.0.last().slots.update(6, expansion::lit(table)).update(3, current));
    }
    Ok((at_end, current, Ghost(finished)))
}

// Consume a full-hash comment on the current parser frame and resume the loop.
#[verifier::spinoff_prover]
fn ordinary_line_comment_guard_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    start: ReplayWord, cursor: &mut u64, compiler: &[u8], Ghost(input): Ghost<Seq<u8>>,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(fields_at): Ghost<render::Positions>, Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(bool, ReplayWord, Ghost<(OrdinaryLineTrace, crate::front_guard::LineScan)>),
    crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX && render::indexed(fs, compiler@, files),
        p.located(fs, compiler@, sites.parse, files) && p.at[19].live
            && q.located(fs, compiler@, sites.line, files) && fields_at.located(fs, compiler@, sites.fields, files),
        ordinary_line_fields_input(old(h), old(segment), fs, compiler@, sites.parse, trace, 1, start, input),
        trace.0.last().heap.balanced() && trace.0.last().heap.size() <= crate::buffer_rules::HANDLE_LIMIT,
        *old(cursor) == start.value && start.value < input.len() && input[start.value as int] == 35,
        old(h).fuel >= ordinary_line_fields_cost(input, start) + 66,
    ensures final(segment).shaped() && old(h).env(final(h)),
        out.is_ok() ==> ({
            let (at_end, current, view) = out.unwrap();
            let ((turns, answers, path), scan) = view@;
            let a = trace.0.last();
            let b = turns.last();
            let table = expansion::lit(old(h).heap@.len() as u64);
            let stop = scan.end.slots[1];
            let end = crate::front_guard::line_limit(input, start.value as int);
            &&& ordinary_line_extends(trace, (turns, answers, path))
            &&& turns.len() == answers.len()+1 && path.v.len() == turns.len() && path.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, path)
            &&& stop.value == end && scan.passes.len() == end-start.value+1
            &&& at_end == (current.value >= input.len())
            &&& current.value == *final(cursor) && current.value as int == end+1
            &&& b.id == sites.parse && b.vm.frame == (crate::control::ReplayFrame { pc: if at_end { 43 } else { 13 }, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.callers == a.callers
            &&& b.slots == a.slots.update(5, stop).update(6, table).update(3, current)
            &&& b.heap.valid() && b.heap.kind() == 0 && b.heap.balanced()
            &&& b.heap.words() == final(h).heap@ && b.heap.free() == final(h).memory
            &&& b.segment == *final(segment) && path.seg.last() == *final(segment) && expansion::sourced(final(segment), current)
            &&& final(h).stack@.len() == 0 && final(h).fault == 0 && old(h).empty_added(final(h))
            &&& b.vm.fuel == final(h).fuel && final(h).fuel + ordinary_line_fields_cost(input, start) + 66 == old(h).fuel
            &&& if at_end { p.at[43].live } else { p.at[13].live }
        }),
{
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, trace.0, trace.2);
        crate::front_guard::ordinary_line_limit_step(input, start.value as int);
        assert(old(h).heap@[1]@.len() == input.len());
    }
    let (table, _, returned, stop, Ghost(view)) = ordinary_line_nonempty_fields_model(
        h, segment, 1, start, compiler, Ghost(input), Ghost(fs), Ghost(files), Ghost(p), Ghost(q),
        Ghost(sites), Ghost(fields_at), Ghost(trace))?;
    let ghost (ready, scan) = view;
    let ghost after_fields = *h;
    let handles = h.heap.len();
    proof {
        let a = ready.0.last();
        assert(returned);
        assert(a.heap.words()[table as int]@.len() == 0);
        assert(h.heap@[1]@ == old(h).heap@[1]@ && h.heap@[1]@.len() == input.len());
        assert(a.heap.handle(1) && a.heap.handle(table as int));
        assert(a.heap.size() == h.heap@.len());
        assert(handles as int == h.heap@.len());
        assert(h.heap@[1]@.len() <= 524288);
    }
    let (at_end, current, Ghost(finished)) = ordinary_empty_table_guard_model(h, segment,
        table, stop, cursor, compiler, Ghost(fs), Ghost(files), Ghost(p), Ghost(sites), Ghost(ready))?;
    proof {
        ordinary_line_chain(trace, ready, finished);
        assert(after_fields.heap@ == h.heap@);
        assert(old(h).empty_added(h));
    }
    Ok((at_end, current, Ghost((finished, scan))))
}

#[verifier::spinoff_prover]
fn ordinary_empty_line_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, source: u64, start: ReplayWord,
    cursor: &mut u64, compiler: &[u8], Ghost(input): Ghost<Seq<u8>>,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(fields_at): Ghost<render::Positions>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(ReplayWord, Ghost<(OrdinaryLineTrace, crate::front_guard::LineScan)>),
    crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.parse, files) && p.at[19].live
            && q.located(fs, compiler@, sites.line, files) && fields_at.located(fs, compiler@, sites.fields, files),
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == sites.parse && a.vm.frame == (crate::control::ReplayFrame { pc: 19, base: 0, depth: 3 })
            &&& a.vm.stack.len() == 2 && a.vm.stack[1] == start && values(a.vm.stack) == old(h).stack@
            &&& a.slots.len() == 8 && a.slots[0] == a.vm.stack[0] && a.slots[0].value == source && a.slots[3] == start
            &&& a.segment == *old(segment) && a.segment.shaped() && a.heap.valid() && a.heap.kind() == 0
            &&& a.heap.balanced() && a.heap.size() <= crate::buffer_rules::HANDLE_LIMIT
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory && a.vm.fuel == old(h).fuel
            &&& path.v.last().heaps.len() > 0
            &&& crate::front_guard::token_bytes(&path.v.last().heaps.last(), source, input)
            &&& !crate::buffer_rules::is_stream_spec(0, source) && start.value <= input.len() <= 524288
            &&& start.value < input.len() && input[start.value as int] == 10 && old(h).fuel >= 60
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        *old(cursor) == start.value && expansion::sourced(old(segment), start),
    ensures final(segment).shaped() && old(h).env(final(h)) && final(h).fault == 0,
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (current, view) = out.unwrap();
            let ((turns, answers, extended), scan) = view@;
            let a = trace.0.last();
            let b = turns.last();
            let table = old(h).heap@.len() as u64;
            &&& ordinary_line_extends(trace, (turns, answers, extended))
            &&& turns.len() >= trace.0.len()+9
            &&& turns.len() == answers.len()+1 && extended.v.len() == turns.len() && extended.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& scan.passes.len() == 1 && scan.end.slots[1].value == start.value
            &&& b.id == sites.parse && b.vm.frame == (crate::control::ReplayFrame { pc: 4, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.callers == a.callers && b.files == a.files
            &&& b.slots == a.slots.update(5, scan.end.slots[1]).update(6, expansion::lit(table)).update(3, current)
            &&& b.segment == *final(segment) && extended.seg.last() == *final(segment)
            &&& a.heap.text_effect(&b.heap, Seq::empty(), Ok(table as usize))
            &&& b.heap.balanced() && b.heap.valid() && b.heap.kind() == 0
            &&& b.heap.words() == final(h).heap@ && b.heap.free() == final(h).memory
            &&& current.value == *final(cursor) && current.value as int == start.value as int+1
            &&& current == expansion::tagged(final(segment).number(), final(segment).nodes().len()-1, *final(cursor))
            &&& expansion::sourced(final(segment), current)
            &&& p.at[4].live && b.vm.fuel == final(h).fuel && final(h).fuel + 60 == old(h).fuel
            &&& final(h).stack@.len() == 0 && old(h).empty_added(final(h))
        }),
{
    let (table, stop, Ghost(view)) = ordinary_line_zero_fields_model(h, segment, source, start,
        compiler, Ghost(input), Ghost(fs), Ghost(files), Ghost(p), Ghost(q), Ghost(sites),
        Ghost(fields_at), Ghost(trace))?;
    let ghost (fields_done, scan) = view;
    let ghost field_segment = *segment;
    let ghost field_receiver = *h;
    proof {
        assert(table == old(h).heap@.len());
        assert(0 < table < h.heap@.len() && table >= 6);
        assert(h.heap@[table as int]@.len() == 0);
        assert(fields_done.0.last().slots[5] == stop);
        assert(expansion::sourced(segment, stop));
    }
    let result = ordinary_empty_backedge_model(h, segment, table, stop, cursor, compiler,
        Ghost(fs), Ghost(files), Ghost(p), Ghost(sites), Ghost(fields_done));
    proof {
        assert(old(h).env(&field_receiver) && field_receiver.env(h));
        assert forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            implies expansion::sourced(segment, word) by {
            assert(expansion::sourced(&field_segment, word));
        }
    }
    let (current, Ghost(finished)) = result?;
    proof {
        ordinary_line_chain(trace, fields_done, finished);
        assert(h.fuel + 60 == old(h).fuel);
        assert(old(h).empty_added(h));
    }
    Ok((current, Ghost((finished, scan))))
}

// Consume the next parse decision immediately after the empty-line backedge.
#[verifier::spinoff_prover]
fn ordinary_empty_line_guard_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, source: u64, start: ReplayWord,
    cursor: &mut u64, compiler: &[u8], Ghost(input): Ghost<Seq<u8>>,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(fields_at): Ghost<render::Positions>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(bool, ReplayWord, Ghost<(OrdinaryLineTrace, crate::front_guard::LineScan)>),
    crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX && render::indexed(fs, compiler@, files),
        p.located(fs, compiler@, sites.parse, files) && p.at[19].live
            && q.located(fs, compiler@, sites.line, files) && fields_at.located(fs, compiler@, sites.fields, files),
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == sites.parse && a.vm.frame == (crate::control::ReplayFrame { pc: 19, base: 0, depth: 3 })
            &&& a.vm.stack.len() == 2 && a.vm.stack[1] == start && values(a.vm.stack) == old(h).stack@
            &&& a.slots.len() == 8 && a.slots[0] == a.vm.stack[0] && a.slots[0].value == source && a.slots[3] == start
            &&& a.segment == *old(segment) && a.segment.shaped() && a.heap.valid() && a.heap.kind() == 0
            &&& a.heap.balanced() && a.heap.size() <= crate::buffer_rules::HANDLE_LIMIT
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory && a.vm.fuel == old(h).fuel
            &&& path.v.last().heaps.len() > 0
            &&& crate::front_guard::token_bytes(&path.v.last().heaps.last(), source, input)
            &&& !crate::buffer_rules::is_stream_spec(0, source) && start.value <= input.len() <= 524288
            &&& start.value < input.len() && input[start.value as int] == 10 && old(h).fuel >= 78
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        source == 1 && *old(cursor) == start.value && expansion::sourced(old(segment), start),
    ensures final(segment).shaped() && old(h).env(final(h)) && final(h).fault == 0,
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (at_end, current, view) = out.unwrap();
            let ((turns, answers, extended), scan) = view@;
            let a = trace.0.last();
            let b = turns.last();
            let table = old(h).heap@.len() as u64;
            &&& ordinary_line_extends(trace, (turns, answers, extended))
            &&& turns.len() == answers.len()+1 && extended.v.len() == turns.len() && extended.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& scan.passes.len() == 1 && scan.end.slots[1].value == start.value
            &&& at_end == (current.value == input.len())
            &&& b.id == sites.parse && b.vm.frame == (crate::control::ReplayFrame { pc: if at_end { 43 } else { 13 }, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.callers == a.callers && b.files == a.files
            &&& b.slots == a.slots.update(5, scan.end.slots[1]).update(6, expansion::lit(table)).update(3, current)
            &&& b.segment == *final(segment) && extended.seg.last() == *final(segment)
            &&& a.heap.text_effect(&b.heap, Seq::empty(), Ok(table as usize))
            &&& b.heap.balanced() && b.heap.valid() && b.heap.kind() == 0
            &&& b.heap.words() == final(h).heap@ && b.heap.free() == final(h).memory
            &&& current.value == *final(cursor) && current.value as int == start.value as int+1
            &&& expansion::sourced(final(segment), current)
            &&& b.vm.fuel == final(h).fuel && final(h).fuel + 78 == old(h).fuel
            &&& final(h).stack@.len() == 0 && old(h).empty_added(final(h))
            &&& if at_end { p.at[43].live } else { p.at[13].live }
        }),
{
    let (current, Ghost(view)) = ordinary_empty_line_model(h, segment, source, start, cursor, compiler,
        Ghost(input), Ghost(fs), Ghost(files), Ghost(p), Ghost(q), Ghost(sites), Ghost(fields_at), Ghost(trace))?;
    let ghost (ready, scan) = view;
    let ghost previous = *segment;
    let ghost after_empty = *h;
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, trace.0, trace.2);
        crate::buffer_rules::byte_units();
        assert(trace.2.v.last().heaps.last().words() == old(h).heap@);
        assert(old(h).heap@[1]@ =~= Seq::new(input.len(), |i: int| input[i] as u64));
        assert(h.heap@[1]@ == old(h).heap@[1]@ && h.heap@[1]@.len() == input.len());
        assert(ready.0.last().slots[0] == trace.0.last().slots[0]);
    }
    let guard = ordinary_repeat_guard_model(h, segment, current, compiler,
        Ghost(fs), Ghost(files), Ghost(p), Ghost(sites), Ghost(ready.0), Ghost(ready.1), Ghost(ready.2));
    proof {
        assert(old(h).env(&after_empty) && after_empty.env(h));
        assert forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            implies expansion::sourced(segment, word) by {
            assert(expansion::sourced(&previous, word));
        }
    }
    let (at_end, Ghost(finished)) = guard?;
    proof {
        ordinary_line_chain(trace, ready, finished);
        assert(current.value <= input.len());
        assert(expansion::sourced(segment, current));
        assert(h.fuel + 78 == old(h).fuel && old(h).empty_added(h));
    }
    Ok((at_end, current, Ghost((finished, scan))))
}

// Count and consume one empty line on the original parse activation.
#[verifier::spinoff_prover]
fn ordinary_counted_empty_visit_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    count: &mut u64, previous: ReplayWord, cursor: &mut u64, start: ReplayWord,
    compiler: &[u8], Ghost(input): Ghost<Seq<u8>>,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>,
    Ghost(fields_at): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(bool, ReplayWord, ReplayWord, Ghost<(OrdinaryLineTrace, crate::front_guard::LineScan)>),
    crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX && render::indexed(fs, compiler@, files),
        p.located(fs, compiler@, sites.parse, files) && p.at[13].live,
        q.located(fs, compiler@, sites.line, files) && fields_at.located(fs, compiler@, sites.fields, files),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0 && old(h).fuel >= 87,
        old(h).stack@.len() == 0 && previous.value == *old(count) && previous.value < u64::MAX,
        *old(cursor) == start.value && start.value < input.len() <= 524288 && input[start.value as int] == 10,
        expansion::sourced(old(segment), previous) && expansion::sourced(old(segment), start),
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 137 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == sites.parse && a.vm.frame == (crate::control::ReplayFrame { pc: 13, base: 0, depth: 3 })
            &&& a.vm.stack.len() == 0 && a.vm.fuel == old(h).fuel && a.slots.len() == 8
            &&& a.slots[0].value == 1 && a.slots[3] == start && a.slots[4] == previous
            &&& a.heap.kind() == 0 && a.heap.valid() && a.heap.balanced()
            &&& a.heap.size() <= crate::buffer_rules::HANDLE_LIMIT
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.segment == *old(segment) && a.segment.shaped()
            &&& path.v.last().heaps.len() > 0 && crate::front_guard::token_bytes(&path.v.last().heaps.last(), 1, input)
        }),
    ensures final(segment).shaped() && old(h).env(final(h)) && final(h).fault == 0,
        *final(count) as int == previous.value as int+1,
        forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            ==> expansion::sourced(final(segment), word),
        out.is_ok() ==> ({
            let (at_end, current, counted, view) = out.unwrap();
            let ((turns, answers, extended), scan) = view@;
            let a = trace.0.last();
            let b = turns.last();
            let table = old(h).heap@.len() as u64;
            &&& ordinary_line_extends(trace, (turns, answers, extended))
            &&& turns.len() == answers.len()+1 && extended.v.len() == turns.len() && extended.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
            &&& scan.passes.len() == 1 && scan.end.slots[1].value == start.value
            &&& at_end == (current.value == input.len())
            &&& b.id == sites.parse && b.vm.frame == (crate::control::ReplayFrame { pc: if at_end { 43 } else { 13 }, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.callers == a.callers && b.files == a.files
            &&& b.slots == a.slots.update(4, counted).update(5, scan.end.slots[1]).update(6, expansion::lit(table)).update(3, current)
            &&& b.segment == *final(segment) && extended.seg.last() == *final(segment)
            &&& a.heap.text_effect(&b.heap, Seq::empty(), Ok(table as usize))
            &&& b.heap.balanced() && b.heap.valid() && b.heap.kind() == 0
            &&& b.heap.words() == final(h).heap@ && b.heap.free() == final(h).memory
            &&& current.value == *final(cursor) && current.value as int == start.value as int+1
            &&& counted.value == *final(count) && counted.value as int == previous.value as int+1
            &&& expansion::sourced(final(segment), current) && expansion::sourced(final(segment), counted)
            &&& b.vm.fuel == final(h).fuel && final(h).fuel + 87 == old(h).fuel
            &&& final(h).stack@.len() == 0 && old(h).empty_added(final(h))
            &&& if at_end { p.at[43].live } else { p.at[13].live }
        }),
{
    let (counted, Ghost(ready)) = ordinary_parse_count_model(
        h, segment, count, previous, 1, *cursor, compiler,
        Ghost(fs), Ghost(files), Ghost(p), Ghost(sites), Ghost(trace.0), Ghost(trace.1), Ghost(trace.2))?;
    let ghost intermediate = *segment;
    let ghost after_count = *h;
    proof {
        assert(expansion::sourced(&intermediate, start));
        assert(ordinary_line_extends(trace, ready));
    }
    let guarded = ordinary_empty_line_guard_model(h, segment, 1, start, cursor, compiler,
        Ghost(input), Ghost(fs), Ghost(files), Ghost(p), Ghost(q), Ghost(sites), Ghost(fields_at), Ghost(ready));
    proof {
        assert(old(h).env(&after_count) && after_count.env(h));
        assert forall |word: ReplayWord| #[trigger] expansion::sourced(old(segment), word)
            implies expansion::sourced(segment, word) by {
            assert(expansion::sourced(&intermediate, word));
        }
    }
    let (at_end, current, Ghost(finished)) = guarded?;
    proof {
        ordinary_line_chain(trace, ready, finished.0);
        assert(expansion::sourced(segment, counted));
        assert(old(h).empty_added(h));
    }
    Ok((at_end, current, counted, Ghost(finished)))
}

// Count the admitted comment line on the same parser activation.
#[verifier::spinoff_prover]
fn ordinary_counted_comment_visit_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment,
    count: &mut u64, previous: ReplayWord, cursor: &mut u64, start: ReplayWord,
    compiler: &[u8], Ghost(input): Ghost<Seq<u8>>,
    Ghost(fs): Ghost<Seq<procedure::Function>>, Ghost(files): Ghost<render::Output>,
    Ghost(p): Ghost<render::Positions>, Ghost(q): Ghost<render::Positions>,
    Ghost(fields_at): Ghost<render::Positions>, Ghost(sites): Ghost<OrdinaryParseSites>,
    Ghost(trace): Ghost<OrdinaryLineTrace>,
) -> (out: Result<(bool, ReplayWord, ReplayWord, Ghost<(OrdinaryLineTrace, crate::front_guard::LineScan)>),
    crate::scalar_closure::SealFault>)
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX && render::indexed(fs, compiler@, files),
        p.located(fs, compiler@, sites.parse, files) && p.at[13].live,
        q.located(fs, compiler@, sites.line, files) && fields_at.located(fs, compiler@, sites.fields, files),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).fuel >= ordinary_line_fields_cost(input, start) + 75,
        old(h).stack@.len() == 0 && previous.value == *old(count) && previous.value < u64::MAX,
        *old(cursor) == start.value && start.value < input.len() <= 524288 && input[start.value as int] == 35,
        expansion::sourced(old(segment), previous) && expansion::sourced(old(segment), start),
        ({
            let (w, o, path) = trace;
            let a = w.last();
            &&& 137 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, o.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path)
            &&& a.id == sites.parse && a.vm.frame == (crate::control::ReplayFrame { pc: 13, base: 0, depth: 3 })
            &&& a.vm.stack.len() == 0 && a.vm.fuel == old(h).fuel && a.slots.len() == 8
            &&& a.slots[0].value == 1 && a.slots[3] == start && a.slots[4] == previous
            &&& a.heap.kind() == 0 && a.heap.valid() && a.heap.balanced()
            &&& a.heap.size() <= crate::buffer_rules::HANDLE_LIMIT
            &&& a.heap.words() == old(h).heap@ && a.heap.free() == old(h).memory
            &&& a.segment == *old(segment) && a.segment.shaped()
            &&& path.v.last().heaps.len() > 0 && crate::front_guard::token_bytes(&path.v.last().heaps.last(), 1, input)
        }),
    ensures final(segment).shaped() && old(h).env(final(h)),
        *final(count) as int == previous.value as int+1,
        out.is_ok() ==> ({
            let (at_end, current, counted, view) = out.unwrap();
            let ((turns, answers, path), scan) = view@;
            let a = trace.0.last();
            let b = turns.last();
            let table = expansion::lit(old(h).heap@.len() as u64);
            let stop = scan.end.slots[1];
            let end = crate::front_guard::line_limit(input, start.value as int);
            &&& ordinary_line_extends(trace, (turns, answers, path))
            &&& turns.len() == answers.len()+1 && path.v.len() == turns.len() && path.seg.len() == turns.len()
            &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, answers.len() as int)
            &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, path)
            &&& stop.value == end && scan.passes.len() == end-start.value+1
            &&& at_end == (current.value >= input.len())
            &&& current.value == *final(cursor) && current.value as int == end+1
            &&& counted.value == *final(count) && counted.value as int == previous.value as int+1
            &&& expansion::sourced(final(segment), counted) && expansion::sourced(final(segment), current)
            &&& b.id == sites.parse && b.vm.frame == (crate::control::ReplayFrame { pc: if at_end { 43 } else { 13 }, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.callers == a.callers
            &&& b.slots == a.slots.update(4, counted).update(5, stop).update(6, table).update(3, current)
            &&& b.heap.valid() && b.heap.kind() == 0 && b.heap.balanced()
            &&& b.heap.words() == final(h).heap@ && b.heap.free() == final(h).memory
            &&& b.segment == *final(segment) && path.seg.last() == *final(segment)
            &&& final(h).stack@.len() == 0 && final(h).fault == 0 && old(h).empty_added(final(h))
            &&& b.vm.fuel == final(h).fuel && final(h).fuel + ordinary_line_fields_cost(input, start) + 75 == old(h).fuel
            &&& if at_end { p.at[43].live } else { p.at[13].live }
        }),
{
    proof { crate::front_guard::ordinary_line_limit_step(input, start.value as int); }
    let (counted, Ghost(ready)) = ordinary_parse_count_model(
        h, segment, count, previous, 1, *cursor, compiler,
        Ghost(fs), Ghost(files), Ghost(p), Ghost(sites), Ghost(trace.0), Ghost(trace.1), Ghost(trace.2))?;
    let ghost count_segment = *segment;
    let ghost count_index = ready.0.len()-1;
    let ghost after_count = *h;
    proof {
        crate::front_guard::ordinary_parse_path_heap(fs, compiler@, ready.0, ready.2);
        assert(ordinary_line_extends(trace, ready));
        assert(ready.2.seg[count_index] == count_segment);
        assert(expansion::sourced(&count_segment, counted));
        assert(expansion::sourced(&count_segment, start));
        assert(ordinary_line_fields_input(h, segment, fs, compiler@, sites.parse, ready, 1, start, input));
    }
    let (at_end, current, Ghost(finished)) = ordinary_line_comment_guard_model(
        h, segment, start, cursor, compiler, Ghost(input),
        Ghost(fs), Ghost(files), Ghost(p), Ghost(q), Ghost(sites), Ghost(fields_at), Ghost(ready))?;
    proof {
        ordinary_line_chain(trace, ready, finished.0);
        let (turns, _, path) = finished.0;
        assert(path.seg[count_index] == count_segment);
        crate::front_guard::ordinary_parse_keeps_word(fs, compiler@, turns, path, count_index, counted);
        assert(path.seg.last() == *segment && expansion::sourced(segment, counted));
        assert(after_count.empty_added(h) && old(h).empty_added(h));
    }
    Ok((at_end, current, counted, Ghost(finished)))
}

// Continue after the empty-table branch with its receiver, segment and locals.
#[verifier::spinoff_prover]
fn ordinary_parse_advance_model(
    h: &mut H, segment: &mut crate::scalar_closure::ReplaySegment, stop: ReplayWord,
    cursor: &mut u64, compiler: &[u8], Ghost(fs): Ghost<Seq<procedure::Function>>,
    Ghost(files): Ghost<render::Output>, Ghost(p): Ghost<render::Positions>,
    Ghost(sites): Ghost<OrdinaryParseSites>, Ghost(w): Ghost<Seq<ModeMachine>>,
    Ghost(o): Ghost<Seq<crate::front_guard::ModeAnswer>>, Ghost(path): Ghost<crate::front_guard::DrivePath>,
) -> (out: (ReplayWord, Ghost<(Seq<ModeMachine>, Seq<crate::front_guard::ModeAnswer>,
    crate::front_guard::DrivePath)>))
    requires crate::front_guard::field_sites(fs, sites.parse, sites.line, sites.fields, sites.row),
        procedure::valid_program(fs, procedure::PRIMITIVES@),
        fs[sites.parse as int].code@.len() <= usize::MAX,
        p.located(fs, compiler@, sites.parse, files) && p.at[38].live,
        w.len() == 179 && o.len() == 178 && path.v.len() == 179,
        crate::front_guard::ordinary_after_second_mode(fs, compiler@, w, o, 5, 178),
        crate::front_guard::mode_zero_parse_prefix(fs, compiler@, w, path),
        ({
            let a = w[178];
            &&& a.id == sites.parse && a.vm.frame.pc == 38 && a.vm.frame.base == 0
            &&& a.vm.stack.len() == 0 && a.slots.len() == 8
            &&& a.slots[5] == stop && a.slots[3].value == *old(cursor) && stop.value < u64::MAX
            &&& a.vm.fuel == old(h).fuel && a.heap.words() == old(h).heap@
            &&& *old(segment) == a.segment && expansion::sourced(old(segment), stop)
        }),
        old(h).mode == 0 && old(h).table == 0 && old(h).fault == 0,
        old(h).stack@.len() == 0 && old(h).fuel >= 7,
        old(segment).shaped() && old(segment).nodes().len() + 1 <= crate::audit_rules::K5_ROWS,
    ensures ({
        let (current, view) = out;
        let (turns, answers, extended) = view@;
        let a = w[178];
        let b = turns[182];
        let c = turns[183];
        &&& turns.len() == 184 && answers.len() == 183 && turns.take(179) == w && answers.take(178) == o
        &&& extended.v.len() == 184 && extended.seg.len() == 184
        &&& extended.v.take(179) == path.v && extended.seg.take(179) == path.seg
        &&& extended.start == path.start && extended.budget == path.budget
        &&& crate::front_guard::ordinary_after_second_mode(fs, compiler@, turns, answers, 5, 183)
        &&& crate::front_guard::mode_zero_parse_prefix(fs, compiler@, turns, extended)
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 42, ..a.vm.frame })
        &&& c.vm.frame == (crate::control::ReplayFrame { pc: 4, ..a.vm.frame })
        &&& b.slots == a.slots.update(3, current) && c.slots == b.slots
        &&& b.vm.stack.len() == 0 && c.vm.stack == b.vm.stack
        &&& b.heap == a.heap && c.heap == b.heap && c.files == a.files && c.callers == a.callers
        &&& c.id == a.id && c.vm.fuel == b.vm.fuel && c.vm.fuel == final(h).fuel
        &&& extended.v[182].heaps == path.v.last().heaps && extended.v[183].heaps == path.v.last().heaps
        &&& extended.seg[182] == *final(segment) && extended.seg[183] == *final(segment)
        &&& c.segment == *final(segment) && final(segment).shaped()
        &&& final(segment).nodes().len() == old(segment).nodes().len() + 1
        &&& forall |w: ReplayWord| #[trigger] expansion::sourced(old(segment), w)
            ==> expansion::sourced(final(segment), w)
        &&& current == c.slots[3] && expansion::sourced(final(segment), current)
        &&& current == expansion::tagged(final(segment).number(), final(segment).nodes().len() - 1, *final(cursor))
        &&& current.value == *final(cursor) && current.value as int == stop.value as int + 1
        &&& final(h).fuel + 7 == old(h).fuel && final(h).stack@.len() == 0 && final(h).fault == 0
        &&& old(h).env(final(h)) && old(h).heap@ == final(h).heap@
    }),
{
    proof {
        crate::front_guard::ordinary_parse_advance_code(fs, sites.parse, sites.line, sites.fields, sites.row);
    }
    let Ghost(states) = binary::ordinary_parse_advance_read(h, stop.value, cursor,
        Ghost((fs, compiler@, files, sites.parse, p)));
    let ghost initial = *segment;
    let add = expansion::Expansion::Numeric(0, stop, ReplayWord { value: 1, origin: None });
    let receipt = segment.expand(add);
    proof { ordinary_guard_unsealed_rows(&initial, segment, add, receipt); }
    let word = receipt.unwrap().1.unwrap();
    let ghost steps = Seq::new(states.len(), |i: int| (states[i].stack@, states[i].fuel));
    let ghost (turns, answers, extended) = crate::front_guard::ordinary_parse_advance_path(
        fs, compiler@, sites.parse, sites.line, sites.fields, sites.row, w, o, path, steps, *segment, (None, word));
    proof { assert(expansion::sourced(segment, word.0)); }
    (word.0, Ghost((turns, answers, extended)))
}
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
