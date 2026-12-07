//! Masked Unicode pair composition, including both algorithmic Hangul cases.
use super::{word, COMPOSITIONS};
#[cfg(verus_keep_ghost)]
use super::{pair_search, word_value, compose_value};
use vstd::prelude::*;

verus! {
pub(super) const NONE:u64 = 0x1_0000_0000;

#[inline(always)]
pub(super) fn masked(test:bool, yes:u64, no:u64) -> (out:u64)
    ensures out==if test {yes} else {no},
{
    let mask=core::hint::black_box(0u64.wrapping_sub(test as u64));
    assert(mask==if test {u64::MAX} else {0u64});
    let out=no ^ ((yes ^ no) & mask);
    assert(out==if test {yes} else {no}) by(bit_vector)
        requires out==no ^ ((yes ^ no) & mask), mask==if test {u64::MAX} else {0u64};
    out
}

#[inline(never)]
fn lookup(table:&[u8;11280], left:u32, right:u32, low:usize, high:usize) -> (out:u64)
    requires low<=high<=940,
    ensures out==match pair_search(table@,3,left,right,low as int,high as int) {
        Some(at)=>word_value(table@,at+2) as u64, None=>NONE,
    },
    decreases high-low,
{
    proof { reveal(pair_search); }
    if low==high {return NONE;}
    let mid=low+(high-low)/2;
    let a=word(table,3*mid);
    let b=word(table,3*mid+1);
    let value=word(table,3*mid+2);
    let lower=lookup(table,left,right,low,mid);
    let upper=lookup(table,left,right,mid+1,high);
    masked((a==left)&(b==right),value as u64,
           masked((left<a)|((left==a)&(right<b)),lower,upper))
}

#[inline(never)]
pub(super) fn pair(left:u32,right:u32) -> (out:u64)
    ensures out==match compose_value(left,right) { Some(cp)=>cp as u64, None=>NONE },
{
    let table=lookup(COMPOSITIONS,left,right,0,940);
    let l=left.wrapping_sub(0x1100);
    let v=right.wrapping_sub(0x1161);
    let s=left.wrapping_sub(0xac00);
    let t=right.wrapping_sub(0x11a7);
    let lv=(0x1100<=left)&(left<0x1113)&(0x1161<=right)&(right<0x1176);
    let lvt=(0xac00<=left)&(left<0xac00+11172)&(s%28==0)&(0x11a8<=right)&(right<0x11c3);
    let joined=0xac00u64+(l as u64)*588+(v as u64)*28;
    masked(lv,joined,masked(lvt,left as u64+t as u64,table))
}
}
