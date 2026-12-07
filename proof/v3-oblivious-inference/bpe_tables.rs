//! Public traversals of the byte alphabet and the BPE merge search tree.
use crate::tokenizer::verified_core::word;
use crate::tokenizer::verified_tables::BYTE_TOKENS;
use super::super::super::category_cache::fixed_piece::pick;
#[cfg(verus_keep_ghost)]
use crate::tokenizer::verified_core::{word_value,pair_search};
use vstd::prelude::*;

verus! {
#[inline(never)]
pub(super) fn byte_token(byte:u8)->(token:u32)
    ensures token==word_value(BYTE_TOKENS@,byte as int),
{
    let mut token=0u32;
    let mut i=0usize;
    while i<256
        invariant i<=256, i>byte ==> token==word_value(BYTE_TOKENS@,byte as int),
        decreases 256-i,
    {
        token=pick(i==byte as usize,word(BYTE_TOKENS,i) as usize,token as usize) as u32;
        i+=1;
    }
    token
}

#[inline(never)]
pub(super) fn pair(table:&[u8;2422192],left:u32,right:u32,lo:usize,hi:usize)->(v:(u32,u32))
    requires lo<=hi<=151387,
    ensures v==match pair_search(table@,4,left,right,lo as int,hi as int) {
        None=>(u32::MAX,0u32),
        Some(k)=>(word_value(table@,k+2),word_value(table@,k+3)),
    },
    decreases hi-lo,
{
    proof {reveal(pair_search);}
    if lo==hi {return (u32::MAX,0);}
    let mid=lo+(hi-lo)/2;
    let at=4*mid;
    let a=word(table,at);
    let b=word(table,at+1);
    let rank=word(table,at+2);
    let token=word(table,at+3);
    let lower=pair(table,left,right,lo,mid);
    let upper=pair(table,left,right,mid+1,hi);
    let less=(left<a) | ((left==a) & (right<b));
    let equal=(left==a) & (right==b);
    let r=pick(less,lower.0 as usize,upper.0 as usize);
    let t=pick(less,lower.1 as usize,upper.1 as usize);
    (pick(equal,rank as usize,r) as u32,pick(equal,token as usize,t) as u32)
}
}
