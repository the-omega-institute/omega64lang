//! Independent model of the generated H::binary. The bootstrap audit uses
//! this method's source, erasing the proof and mapping the stopped branch
//! to the fixed diagnostic and process exit. Keep the generated layout.
#![allow(unused_mut, dead_code)]
use crate::audit_rules::word_result;
use vstd::prelude::*;

struct H { stopped:bool }
impl H {
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires r0 < 12, !old(self).stopped, ensures final(self).stopped == ((r0 == 3 || r0 == 4) && r2 == 0), !final(self).stopped ==> word_result(r0 as usize,r1,r2,out),))]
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
{self.stopped=true;return 0;}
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
}
