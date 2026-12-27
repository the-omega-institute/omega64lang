//! Independent model of the generated numeric dispatch (operation IDs 0..11).
//! The auditor compares tick through take, then binary through the first
//! return arm of op. Fault returns model the diagnostic followed by exit.
#![allow(unused_mut, unused_variables, unused_assignments, dead_code)]
use super::physical_binary;
use crate::audit_rules::word_result;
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
struct H { stack:Vec<u64>,fuel:u64,fault:u8 }
impl H {
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).fault==0, ensures final(self).fault==(if old(self).fuel==0 {1u8}else{0u8}),final(self).fuel as int==if old(self).fuel==0 {0int}else{old(self).fuel-1},final(self).stack@==old(self).stack@,out==0,))]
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
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).fault==0,old(self).stack@.len()<=16384, ensures final(self).fault==(if old(self).fuel==0 {1u8} else if old(self).stack@.len()==16384 {2u8}else{0u8}),final(self).fuel as int==if old(self).fuel==0 {0int}else{old(self).fuel-1},final(self).stack@==(if final(self).fault==0 {old(self).stack@.push(r0)}else{old(self).stack@}),out==0,))]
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
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).fault==0, ensures final(self).fault==(if old(self).fuel==0 {1u8} else if old(self).stack@.len()==0 {3u8}else{0u8}),final(self).fuel as int==if old(self).fuel==0 {0int}else{old(self).fuel-1},final(self).fault==0 ==> out==old(self).stack@.last(),final(self).stack@==(if final(self).fault==0 {old(self).stack@.drop_last()}else{old(self).stack@}),))]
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
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires r0<12, old(self).fault==0, ensures final(self).fault==(if (r0==3 || r0==4) && r2==0 {4u8}else{0u8}),final(self).fault==0 ==> word_result(r0 as usize,r1,r2,out),final(self).stack@==old(self).stack@,final(self).fuel==old(self).fuel,))]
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
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires r0<12,old(self).fault==0,old(self).stack@.len()<=16384,ensures effect(r0,old(self).stack@,old(self).fuel,final(self).stack@,final(self).fuel,final(self).fault),old(self).stack@.len()>=2 ==> physical_binary(r0 as usize,old(self).stack@,old(self).fuel,final(self).stack@,final(self).fuel,final(self).fault),final(self).fault==0 ==> out==0,))]
fn op(&mut self,mut r0:u64,)->u64{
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
{proof!{assert(false);}0u64}
}
}
