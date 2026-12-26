//! Actual scalar writes to the replay segment. The stack carries their final row identity.
use super::{ReplaySegment, Seal, SealFault};
use crate::audit_rules::{nonzero, segment_fits, word_binary};
#[cfg(verus_keep_ghost)]
use crate::audit_rules::K5_ROWS;
use crate::control::{literal, ReplayWord};
#[cfg(verus_keep_ghost)]
use super::{prior_word, raw_premises, raw_row, trace_operand};
#[cfg(verus_keep_ghost)]
use crate::business_graph::{self as graph, Observation, RawNode};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Clone, Copy, Debug)]
pub enum Expansion {
    Condition(ReplayWord),
    Numeric(usize, ReplayWord, ReplayWord),
}

pub type Written = (ReplayWord, u64);
pub type Receipt = Result<(Option<Seal>, Option<Written>), SealFault>;

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn lit(v: u64) -> ReplayWord {
    ReplayWord { value: v, origin: None }
}

pub open spec fn tagged(segment: usize, index: int, v: u64) -> ReplayWord {
    ReplayWord { value: v, origin: Some((segment, index as u64)) }
}

pub open spec fn cost(e: Expansion) -> nat {
    match e {
        Expansion::Condition(_) => 3,
        Expansion::Numeric(op, _, y) =>
            if (op == 5 || op == 6) && y.value >= 64 { 2 }
            else if op == 10 { 5 } else if op == 11 { 8 } else { 1 },
    }
}

pub open spec fn answer(e: Expansion, value: u64) -> bool {
    match e {
        Expansion::Condition(x) => value == (if x.value == 0 { 0u64 } else { 1u64 }),
        Expansion::Numeric(op, x, y) => crate::audit_rules::word_result(op, x.value, y.value, value),
    }
}

pub open spec fn defined(e: Expansion) -> bool {
    match e {
        Expansion::Condition(_) => true,
        Expansion::Numeric(op, _, y) => op <= 11 && ((op != 3 && op != 4) || y.value != 0),
    }
}

pub open spec fn ready(s: &ReplaySegment, next: &ReplaySegment, n: nat,
    result: Result<Option<Seal>, SealFault>) -> bool {
    if s.nodes().len() + n <= K5_ROWS {
        *next == *s && result == Ok(None)
    } else {
        match result {
            Ok(Some(receipt)) => s.sealed(next, Ok(receipt)),
            Err(f) => s.sealed(next, Err(f)),
            _ => false,
        }
    }
}

// Exact writes, including the original row indices even for equal values.
pub open spec fn line(segment: usize, nodes: Seq<RawNode>, goals: Seq<Observation>,
    i: int, op: u64, x: ReplayWord, y: ReplayWord, v: u64) -> bool {
    &&& 0 <= i < nodes.len() && i < goals.len()
    &&& raw_row(segment, op, x, y, lit(0), nodes[i], goals[i])
    &&& goals[i].out == v
}

pub open spec fn extends(s: &ReplaySegment, t: &ReplaySegment, size: int) -> bool {
    let n = s.nodes().len();
    &&& t.number() == s.number() && t.is_mixed() == s.is_mixed()
    &&& t.nodes().len() == n + size
    &&& forall |i:int| 0 <= i < n ==> #[trigger] t.nodes()[i] == s.nodes()[i]
    &&& forall |i:int| 0 <= i < n ==> #[trigger] t.goals()[i] == s.goals()[i]
    &&& t.nodes().take(n as int) == s.nodes()
    &&& t.goals().take(n as int) == s.goals()
}

pub open spec fn sound(s: &ReplaySegment) -> bool {
    s.nodes().len() == 0 || graph::closed(s.nodes(),s.goals())
}

pub open spec fn available(s: &ReplaySegment, x: ReplayWord) -> bool {
    prior_word(s.number(),s.goals(),x)
}

proof fn preserve(s: &ReplaySegment, t: &ReplaySegment, op: u64, x: ReplayWord, y: ReplayWord, v: u64)
    requires s.shaped(), t.shaped(), extends(s,t,1),
        line(s.number(),t.nodes(),t.goals(),s.nodes().len() as int,op,x,y,v),
        sound(s), available(s,x), available(s,y),
    ensures sound(t),
{
    crate::audit_rules::k5_row_limit();
    let i = s.nodes().len() as int;
    raw_premises(s.number(),op,x,y,lit(0),t.nodes(),t.goals(),i);
    assert(graph::closed_row(t.nodes(),t.goals(),i));
    assert forall |j:int| 0 <= j < t.nodes().len()
        implies #[trigger] graph::closed_row(t.nodes(),t.goals(),j) by {
        if j < i {
            assert(graph::closed_row(s.nodes(),s.goals(),j));
            let n = s.nodes()[j];
            assert(t.nodes()[j] == n);
            assert(t.goals()[j] == s.goals()[j]);
            if n.x < j { assert(t.goals()[n.x as int] == s.goals()[n.x as int]); }
            if n.y < j { assert(t.goals()[n.y as int] == s.goals()[n.y as int]); }
            if n.z < j { assert(t.goals()[n.z as int] == s.goals()[n.z as int]); }
        }
    }
}

proof fn certify_line(segment: usize, op: u64, x: ReplayWord, y: ReplayWord, v: u64,
    n: RawNode, g: Observation)
    requires 21 <= op <= 32, op == 32 ==> y == lit(0),
        graph::replay_accepts(op,x.value,y.value,0,v),
        n.op == op, g == graph::io(op,x.value,y.value,0,v),
        n.refs == trace_operand(segment,x.value,x.origin).0 + 2 * trace_operand(segment,y.value,y.origin).0,
        n.x == trace_operand(segment,x.value,x.origin).1,
        n.y == trace_operand(segment,y.value,y.origin).1, n.z == 0,
    ensures raw_row(segment,op,x,y,lit(0),n,g),
{
    assert forall |u:u64| #[trigger] graph::replay_accepts(op,x.value,y.value,0,u)
        <==> u == v by {
        if graph::replay_accepts(op,x.value,y.value,0,u) {
            graph::result_unique(graph::io(op,x.value,y.value,0,u),g);
        }
    }
}

pub open spec fn edges(segment: usize, x: ReplayWord, y: ReplayWord) -> int {
    trace_operand(segment,x.value,x.origin).0 + trace_operand(segment,y.value,y.origin).0
}
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(n => ensures n == cost(e), 1 <= n <= 8,))]
fn width(e: Expansion) -> usize {
    match e {
        Expansion::Condition(_) => 3,
        Expansion::Numeric(op, _, y) if (op == 5 || op == 6) && y.value >= 64 => 2,
        Expansion::Numeric(10, _, _) => 5,
        Expansion::Numeric(11, _, _) => 8,
        _ => 1,
    }
}

impl ReplaySegment {
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).shaped(), 1 <= n <= 8,
        ensures final(self).shaped(), ready(old(self),final(self),n as nat,r),
            r.is_ok() ==> final(self).nodes().len() + n <= K5_ROWS,
            r.is_err() ==> *final(self) == *old(self),
    ))]
    fn reserve(&mut self, n: usize) -> Result<Option<Seal>, SealFault> {
        if segment_fits(self.rows(),n) { return Ok(None); }
        #[cfg(verus_keep_ghost)]
        proof! { crate::audit_rules::k5_row_limit(); }
        Ok(Some(self.seal()?))
    }

    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).shaped(), old(self).nodes().len() < K5_ROWS,
            21 <= op <= 32, op == 32 ==> y == lit(0),
            graph::replay_accepts(op,x.value,y.value,0,v),
        ensures final(self).shaped(), extends(old(self),final(self),1),
            line(old(self).number(),final(self).nodes(),final(self).goals(),
                old(self).nodes().len() as int,op,x,y,v),
            r.0 == tagged(old(self).number(),old(self).nodes().len() as int,v),
            sound(old(self)) && available(old(self),x) && available(old(self),y) ==> sound(final(self)),
            available(final(self),r.0),
            r.1 == edges(old(self).number(),x,y), r.1 <= 2,
    ))]
    fn write(&mut self, op: u64, x: ReplayWord, y: ReplayWord, v: u64) -> Written {
        let (word, refs) = self.record(op,[x,y,literal(0)],v).unwrap();
        #[cfg(verus_keep_ghost)]
        proof! {
            let i = old(self).nodes().len() as int;
            assert(ext_equal(self.nodes().take(i),old(self).nodes()));
            assert(ext_equal(self.goals().take(i),old(self).goals()));
            certify_line(self.number(),op,x,y,v,self.nodes()[i],self.goals()[i]);
            if sound(old(self)) && available(old(self),x) && available(old(self),y) {
                preserve(old(self),self,op,x,y,v);
            }
            let a = trace_operand(self.number(),x.value,x.origin).0;
            let b = trace_operand(self.number(),y.value,y.origin).0;
            assert((refs & 1) == a && (refs >> 1u32) == b) by(bit_vector)
                requires a <= 1, b <= 1, refs == a + 2 * b;
        }
        (word,(refs & 1) + (refs >> 1u32))
    }
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn nz(x: u64) -> u64 { if x == 0 { 0 } else { 1 } }

pub open spec fn condition_rows(t: &ReplaySegment, i: int, x: ReplayWord) -> bool {
    let k = t.number();
    let neg = 0u64.wrapping_sub(x.value);
    let bits = x.value | neg;
    &&& line(k,t.nodes(),t.goals(),i,32,x,lit(0),neg)
    &&& line(k,t.nodes(),t.goals(),i+1,26,x,tagged(k,i,neg),bits)
    &&& line(k,t.nodes(),t.goals(),i+2,29,tagged(k,i+1,bits),lit(63),nz(x.value))
}

proof fn bit_rule(op:u64,x:u64,y:u64,v:u64)
    requires match op {
        21 | 25 => v == x & y,
        26 => v == x | y,
        27 => v == x ^ y,
        29 => y < 64 && v == x >> y,
        24 => v == x.wrapping_sub(y),
        32 => y == 0 && v == 0u64.wrapping_sub(x),
        _ => false,
    },
    ensures graph::replay_accepts(op,x,y,0,v),
{
    reveal(crate::native_k5::meaning);
}

proof fn nz_rules(x:u64)
    ensures
        graph::replay_accepts(32,x,0,0,0u64.wrapping_sub(x)),
        graph::replay_accepts(26,x,0u64.wrapping_sub(x),0,x | 0u64.wrapping_sub(x)),
        graph::replay_accepts(29,x | 0u64.wrapping_sub(x),63,0,nz(x)),
{
    let neg = 0u64.wrapping_sub(x);
    assert(((x | neg) >> 63u64) == (if x == 0 {0u64} else {1u64})) by(bit_vector)
        requires neg == 0u64.wrapping_sub(x);
    bit_rule(32,x,0,neg);
    bit_rule(26,x,neg,x | neg);
    bit_rule(29,x | neg,63,nz(x));
}

pub open spec fn produced(s: &ReplaySegment,t: &ReplaySegment,n:int,v:u64,w:Written) -> bool {
    &&& t.shaped() && extends(s,t,n)
    &&& w.0 == tagged(t.number(),t.nodes().len()-1,v)
    &&& available(t,w.0) && t.goals().last().out == v
}

pub open spec fn equal_rows(t:&ReplaySegment,i:int,x:ReplayWord,y:ReplayWord,v:u64) -> bool {
    let k = t.number();
    let diff = x.value ^ y.value;
    &&& line(k,t.nodes(),t.goals(),i,27,x,y,diff)
    &&& condition_rows(t,i+1,tagged(k,i,diff))
    &&& line(k,t.nodes(),t.goals(),i+4,27,tagged(k,i+3,nz(diff)),lit(1),v)
}
}

impl ReplaySegment {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).shaped(), old(self).nodes().len() + 3 <= K5_ROWS,
        ensures produced(old(self),final(self),3,nz(x.value),r),
            condition_rows(final(self),old(self).nodes().len() as int,x),
            r.1 == 2 + 2 * edges(old(self).number(),x,lit(0)), r.1 <= 4,
            sound(old(self)) && available(old(self),x) ==> sound(final(self)),
    ))]
    fn test_word(&mut self,x:ReplayWord) -> Written {
        let a = x.value;
        #[cfg(verus_keep_ghost)]
        proof! { nz_rules(a); }
        let (neg,e1) = self.write(32,x,literal(0),0u64.wrapping_sub(a));
        let (bits,e2) = self.write(26,x,neg,a | neg.value);
        let (out,e3) = self.write(29,bits,literal(63),nonzero(a));
        #[cfg(verus_keep_ghost)]
        proof! {
            let i = old(self).nodes().len() as int;
            assert(ext_equal(self.nodes().take(i),old(self).nodes()));
            assert(ext_equal(self.goals().take(i),old(self).goals()));
        }
        (out,e1+e2+e3)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).shaped(), old(self).nodes().len() + 5 <= K5_ROWS,
            v == (if x.value == y.value {1u64} else {0u64}),
        ensures produced(old(self),final(self),5,v,r),
            equal_rows(final(self),old(self).nodes().len() as int,x,y,v),
            r.1 == 5 + edges(old(self).number(),x,y),
            sound(old(self)) && available(old(self),x) && available(old(self),y) ==> sound(final(self)),
    ))]
    fn equality(&mut self,x:ReplayWord,y:ReplayWord,v:u64) -> Written {
        let a = x.value;
        let b = y.value;
        #[cfg(verus_keep_ghost)]
        proof! {
            bit_rule(27,a,b,a^b);
            assert((a ^ b == 0) == (a == b)) by(bit_vector);
            let n = nz(a^b);
            assert(v == n ^ 1u64) by(bit_vector)
                requires v == (if a==b {1u64} else {0u64}), n == (if a==b {0u64} else {1u64});
            bit_rule(27,n,1,v);
        }
        let (diff,e1) = self.write(27,x,y,a^b);
        let (any,e2) = self.test_word(diff);
        let (out,e3) = self.write(27,any,literal(1),v);
        #[cfg(verus_keep_ghost)]
        proof! {
            let i = old(self).nodes().len() as int;
            assert(ext_equal(self.nodes().take(i),old(self).nodes()));
            assert(ext_equal(self.goals().take(i),old(self).goals()));
        }
        (out,e1+e2+e3)
    }
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn less_rows(t:&ReplaySegment,i:int,x:ReplayWord,y:ReplayWord,v:u64) -> bool {
    let k = t.number();
    let n = t.nodes();
    let g = t.goals();
    let a = x.value;
    let b = y.value;
    let gen = !a & b;
    let diff = a.wrapping_sub(b);
    let prop = !(a^b) & diff;
    &&& line(k,n,g,i,27,x,lit(u64::MAX),!a)
    &&& line(k,n,g,i+1,25,tagged(k,i,!a),y,gen)
    &&& line(k,n,g,i+2,27,x,y,a^b)
    &&& line(k,n,g,i+3,27,tagged(k,i+2,a^b),lit(u64::MAX),!(a^b))
    &&& line(k,n,g,i+4,24,x,y,diff)
    &&& line(k,n,g,i+5,25,tagged(k,i+3,!(a^b)),tagged(k,i+4,diff),prop)
    &&& line(k,n,g,i+6,26,tagged(k,i+1,gen),tagged(k,i+5,prop),gen | prop)
    &&& line(k,n,g,i+7,29,tagged(k,i+6,gen | prop),lit(63),v)
}

proof fn borrow_rules(a:u64,b:u64,v:u64)
    requires v == (if a < b {1u64} else {0u64}),
    ensures
        graph::replay_accepts(27,a,u64::MAX,0,!a),
        graph::replay_accepts(25,!a,b,0,!a & b),
        graph::replay_accepts(27,a,b,0,a^b),
        graph::replay_accepts(27,a^b,u64::MAX,0,!(a^b)),
        graph::replay_accepts(24,a,b,0,a.wrapping_sub(b)),
        graph::replay_accepts(25,!(a^b),a.wrapping_sub(b),0,!(a^b) & a.wrapping_sub(b)),
        graph::replay_accepts(26,!a & b,!(a^b) & a.wrapping_sub(b),0,(!a & b) | (!(a^b) & a.wrapping_sub(b))),
        graph::replay_accepts(29,(!a & b) | (!(a^b) & a.wrapping_sub(b)),63,0,v),
{
    let diff = a.wrapping_sub(b);
    let gen = !a & b;
    let prop = !(a^b) & diff;
    assert(!a == a ^ u64::MAX && !(a^b) == (a^b) ^ u64::MAX) by(bit_vector);
    assert((((!a & b) | (!(a^b) & a.wrapping_sub(b))) >> 63u64)
        == (if a < b {1u64} else {0u64})) by(bit_vector);
    bit_rule(27,a,u64::MAX,!a);
    bit_rule(25,!a,b,gen);
    bit_rule(27,a,b,a^b);
    bit_rule(27,a^b,u64::MAX,!(a^b));
    bit_rule(24,a,b,diff);
    bit_rule(25,!(a^b),diff,prop);
    bit_rule(26,gen,prop,gen | prop);
    bit_rule(29,gen | prop,63,v);
}
}

impl ReplaySegment {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).shaped(), old(self).nodes().len() + 8 <= K5_ROWS,
            v == (if x.value < y.value {1u64} else {0u64}),
        ensures produced(old(self),final(self),8,v,r),
            less_rows(final(self),old(self).nodes().len() as int,x,y,v),
            r.1 == 7 + 3 * edges(old(self).number(),x,y),
            sound(old(self)) && available(old(self),x) && available(old(self),y) ==> sound(final(self)),
    ))]
    fn less(&mut self,x:ReplayWord,y:ReplayWord,v:u64) -> Written {
        let a = x.value;
        let b = y.value;
        #[cfg(verus_keep_ghost)]
        proof! { borrow_rules(a,b,v); }
        let (inv,e1) = self.write(27,x,literal(u64::MAX),!a);
        let (generate,e2) = self.write(25,inv,y,!a & b);
        let (unequal,e3) = self.write(27,x,y,a^b);
        let (equal,e4) = self.write(27,unequal,literal(u64::MAX),!(a^b));
        let (diff,e5) = self.write(24,x,y,a.wrapping_sub(b));
        let (propagate,e6) = self.write(25,equal,diff,equal.value & diff.value);
        let (borrows,e7) = self.write(26,generate,propagate,generate.value | propagate.value);
        let (out,e8) = self.write(29,borrows,literal(63),v);
        #[cfg(verus_keep_ghost)]
        proof! {
            let i = old(self).nodes().len() as int;
            assert(ext_equal(self.nodes().take(i),old(self).nodes()));
            assert(ext_equal(self.goals().take(i),old(self).goals()));
        }
        (out,e1+e2+e3+e4+e5+e6+e7+e8)
    }
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn wide(op:usize,b:u64) -> bool { (op == 5 || op == 6) && b >= 64 }

pub open spec fn direct(op:usize) -> u64 {
    match op {
        0 => 22, 1 => 24, 2 => 23, 3 => 30, 4 => 31,
        5 => 28, 6 => 29, 7 => 21, 8 => 26, 9 => 27, _ => 0,
    }
}

pub open spec fn wiring(t:&ReplaySegment,i:int,e:Expansion,v:u64) -> bool {
    let k = t.number();
    let n = t.nodes();
    let g = t.goals();
    match e {
        Expansion::Condition(x) => condition_rows(t,i,x),
        Expansion::Numeric(op,x,y) =>
            if op == 10 { equal_rows(t,i,x,y,v) }
            else if op == 11 { less_rows(t,i,x,y,v) }
            else if wide(op,y.value) {
                line(k,n,g,i,29,y,lit(6),y.value >> 6u64)
                && line(k,n,g,i+1,27,x,x,0)
            } else { line(k,n,g,i,direct(op),x,y,v) },
    }
}

pub open spec fn edge_count(k:usize,e:Expansion) -> int {
    match e {
        Expansion::Condition(x) => 2 + 2 * edges(k,x,lit(0)),
        Expansion::Numeric(op,x,y) =>
            if op == 10 { 5 + edges(k,x,y) }
            else if op == 11 { 7 + 3 * edges(k,x,y) }
            else if wide(op,y.value) { edges(k,y,lit(6)) + edges(k,x,x) }
            else { edges(k,x,y) },
    }
}

pub open spec fn inputs(s:&ReplaySegment,e:Expansion) -> bool {
    match e {
        Expansion::Condition(x) => available(s,x),
        Expansion::Numeric(_,x,y) => available(s,x) && available(s,y),
    }
}

pub open spec fn emitted(s:&ReplaySegment,t:&ReplaySegment,e:Expansion,w:Written) -> bool {
    &&& produced(s,t,cost(e) as int,w.0.value,w)
    &&& answer(e,w.0.value)
    &&& wiring(t,s.nodes().len() as int,e,w.0.value)
    &&& w.1 == edge_count(t.number(),e)
    &&& sound(s) && inputs(s,e) ==> sound(t)
}

proof fn direct_rule(op:usize,a:u64,b:u64,v:u64)
    requires op < 10, !wide(op,b), crate::audit_rules::word_result(op,a,b,v),
    ensures 21 <= direct(op) <= 31, graph::replay_accepts(direct(op),a,b,0,v),
{
    if op == 3 || op == 4 {
        graph::division_meaning(graph::io(direct(op),a,b,0,v));
    } else {
        reveal(crate::native_k5::meaning);
    }
}
}

impl ReplaySegment {
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).shaped(), old(self).nodes().len() + 2 <= K5_ROWS, y.value >= 64,
        ensures produced(old(self),final(self),2,0,r),
            line(old(self).number(),final(self).nodes(),final(self).goals(),
                old(self).nodes().len() as int,29,y,lit(6),y.value >> 6u64),
            line(old(self).number(),final(self).nodes(),final(self).goals(),
                old(self).nodes().len() as int + 1,27,x,x,0),
            r.1 == edges(old(self).number(),y,lit(6)) + edges(old(self).number(),x,x),
            sound(old(self)) && available(old(self),x) && available(old(self),y) ==> sound(final(self)),
    ))]
    fn wide_shift(&mut self,x:ReplayWord,y:ReplayWord) -> Written {
        let b = y.value;
        #[cfg(verus_keep_ghost)]
        proof! {
            let a = x.value;
            assert(a ^ a == 0) by(bit_vector);
            bit_rule(29,b,6,b >> 6u64);
            bit_rule(27,a,a,0);
        }
        let (_,e1) = self.write(29,y,literal(6),b >> 6u64);
        let (out,e2) = self.write(27,x,x,0);
        #[cfg(verus_keep_ghost)]
        proof! {
            let i = old(self).nodes().len() as int;
            assert(ext_equal(self.nodes().take(i),old(self).nodes()));
            assert(ext_equal(self.goals().take(i),old(self).goals()));
        }
        (out,e1+e2)
    }

    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).shaped(), old(self).nodes().len() + cost(e) <= K5_ROWS,
        ensures final(self).shaped(), r.is_some() == defined(e),
            r.is_none() ==> *final(self) == *old(self),
            r.is_some() ==> emitted(old(self),final(self),e,r.unwrap()),
    ))]
    fn emit(&mut self,e:Expansion) -> Option<Written> {
        let (op,x,y) = match e {
            Expansion::Condition(x) => return Some(self.test_word(x)),
            Expansion::Numeric(op,x,y) => (op,x,y),
        };
        let v = word_binary(op,x.value,y.value)?;
        if op == 10 { return Some(self.equality(x,y,v)); }
        if op == 11 { return Some(self.less(x,y,v)); }
        if (op == 5 || op == 6) && y.value >= 64 { return Some(self.wide_shift(x,y)); }
        let code = match op {
            0 => 22, 1 => 24, 2 => 23, 3 => 30, 4 => 31,
            5 => 28, 6 => 29, 7 => 21, 8 => 26, _ => 27,
        };
        #[cfg(verus_keep_ghost)]
        proof! { direct_rule(op,x.value,y.value,v); }
        Some(self.write(code,x,y,v))
    }
}

#[cfg(verus_keep_ghost)]
verus! {
/// A word from a previous segment has no edge here. A future segment
/// cannot be the source of a word produced before this instruction.
pub open spec fn sourced(s:&ReplaySegment,w:ReplayWord) -> bool {
    available(s,w) && (w.origin.is_some() ==> w.origin.unwrap().0 <= s.number())
}

pub open spec fn supplied(s:&ReplaySegment,e:Expansion) -> bool {
    match e {
        Expansion::Condition(x) => sourced(s,x),
        Expansion::Numeric(_,x,y) => sourced(s,x) && sourced(s,y),
    }
}

pub open spec fn transition(s:&ReplaySegment,t:&ReplaySegment,e:Expansion,r:Receipt) -> bool {
    match r {
        Err(f) => ready(s,t,cost(e),Err(f)) && *t == *s,
        Ok((seal,None)) => ready(s,t,cost(e),Ok(seal)) && !defined(e),
        Ok((seal,Some(w))) => {
            &&& defined(e) && answer(e,w.0.value)
            &&& exists |start:ReplaySegment| #[trigger] ready(s,&start,cost(e),Ok(seal))
                && start.shaped() && emitted(&start,t,e,w)
        },
    }
}

pub(crate) proof fn after_reserve(s:&ReplaySegment,start:&ReplaySegment,e:Expansion,seal:Option<Seal>)
    requires s.shaped(), start.shaped(), ready(s,start,cost(e),Ok(seal)),
    ensures s.number() <= start.number(),
        sound(s) ==> sound(start),
        supplied(s,e) ==> inputs(start,e),
        forall |w:ReplayWord| #[trigger] sourced(s,w) ==> sourced(start,w),
{
    if s.nodes().len() + cost(e) > K5_ROWS {
        assert(start.number() > s.number());
        assert forall |w:ReplayWord| #[trigger] sourced(s,w) implies sourced(start,w) by {
            if w.origin.is_some() { assert(w.origin.unwrap().0 < start.number()); }
        }
    }
}
}

impl ReplaySegment {
    /// Seal before checking an arithmetic error. In that case the successful
    /// seal must still be accounted for, even though no new row exists.
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).shaped(),
        ensures final(self).shaped(), transition(old(self),final(self),e,r),
            r.is_ok() ==> r.unwrap().1.is_some() == defined(e),
            r.is_ok() ==> r.unwrap().0.is_some() ==
                (old(self).nodes().len() + cost(e) > K5_ROWS),
            r.is_ok() && defined(e) ==> ({
                let w = r.unwrap().1.unwrap();
                let i = if r.unwrap().0.is_some() { 0int } else { old(self).nodes().len() as int };
                &&& final(self).nodes().len() == i + cost(e)
                &&& wiring(final(self),i,e,w.0.value)
                &&& w.1 == edge_count(final(self).number(),e)
                &&& sourced(final(self),w.0)
                &&& w.0 == tagged(final(self).number(),i + cost(e) - 1,w.0.value)
            }),
            sound(old(self)) && supplied(old(self),e) ==> sound(final(self)),
            forall |w:ReplayWord| #[trigger] sourced(old(self),w) ==> sourced(final(self),w),
    ))]
    pub fn expand(&mut self,e:Expansion) -> Receipt {
        let sealed = self.reserve(width(e))?;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost start = *self; }
        #[cfg(verus_keep_ghost)]
        proof! { after_reserve(old(self),self,e,sealed); }
        let written = self.emit(e);
        #[cfg(verus_keep_ghost)]
        proof! {
            if written.is_some() {
                assert(exists |s:ReplaySegment| #[trigger] ready(old(self),&s,cost(e),Ok(sealed))
                    && s.shaped() && emitted(&s,self,e,written.unwrap())) by {
                    assert(ready(old(self),&start,cost(e),Ok(sealed)));
                }
            }
            assert forall |w:ReplayWord| #[trigger] sourced(old(self),w)
                implies sourced(self,w) by {
                assert(sourced(&start,w));
                if w.origin.is_some() && w.origin.unwrap().0 == start.number() {
                    let j = w.origin.unwrap().1 as int;
                    assert(self.goals()[j] == start.goals()[j]);
                }
            }
        }
        Ok((sealed,written))
    }
}
