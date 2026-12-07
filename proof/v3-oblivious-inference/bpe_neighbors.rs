//! Reuse merge-table results for adjacent tokens unaffected by a merge.
use crate::tokenizer::verified_tables::MERGES;
use super::{bpe_tables,pick};
#[cfg(verus_keep_ghost)]
use crate::tokenizer::{verified_bpe::{merged,best},verified_core::{pair_search,word_value}};
use vstd::prelude::*;

verus! {
pub(super) type Cache=[(u32,u32);261];
pub(super) open spec fn answer(a:u32,b:u32)->(u32,u32) {
    match pair_search(MERGES@,4,a,b,0,151387) {
        None=>(u32::MAX,0u32), Some(k)=>(word_value(MERGES@,k+2),word_value(MERGES@,k+3))
    }
}

pub(super) open spec fn valid(cache:&Cache,t:Seq<u32>)->bool {
    forall|i:int| 0<=i<t.len()-1 ==> #[trigger] cache@[i]==answer(t[i],t[i+1])
}

#[inline(never)]
pub(super) fn init(cache:&mut Cache,t:&[u32],len:usize)
    requires len<=261,len<=t.len(),
    ensures valid(final(cache),t@.take(len as int)),
{
    let mut i=0usize;
    while i+1<len
        invariant len<=261,len<=t.len(),i<=len,
            forall|j:int| 0<=j<i ==> #[trigger] cache@[j]==answer(t@[j],t@[j+1]),
        decreases len-i,
    {
        cache[i]=bpe_tables::pair(MERGES,t[i],t[i+1],0,151387);
        i+=1;
    }
}

#[inline(never)]
pub(super) fn choose(cache:&Cache,len:usize,Ghost(t):Ghost<Seq<u32>>)->(v:(u32,usize,u32))
    requires 1<=len<=261,len==t.len(),valid(cache,t),
    ensures match best(t,(len-1) as nat) {
        None=>v.0==u32::MAX,Some(m)=>v.0==m.rank && v.1==m.at && v.2==m.token &&
            v.0<u32::MAX && v.1+1<len,
    },
{
    let mut rank=u32::MAX;
    let mut at=0usize;
    let mut token=0u32;
    let mut i=0usize;
    proof {reveal(best);}
    while i<260
        invariant i<=260,1<=len<=261,len==t.len(),valid(cache,t),
            match best(t,if i<len {i as nat} else {(len-1) as nat}) {
                None=>rank==u32::MAX,Some(m)=>rank==m.rank && at==m.at && token==m.token &&
                    rank<u32::MAX && at+1<len,
            },
        decreases 260-i,
    {
        let row=cache[i];
        let improve=(i+1<len) & (row.0<rank);
        rank=pick(improve,row.0 as usize,rank as usize) as u32;
        at=pick(improve,i,at);
        token=pick(improve,row.1 as usize,token as usize) as u32;
        proof {reveal(best);}
        i+=1;
    }
    (rank,at,token)
}

#[inline(never)]
fn neighbors(t:&[u32],l:usize,r:usize)->(v:(u32,u32))
    requires l<t.len(),r<t.len(),l<261,r<261,
    ensures v==(t@[l as int],t@[r as int]),
{
    let n=t.len().min(261);
    let mut i=0usize;
    let mut a=0u32;
    let mut b=0u32;
    while i<n
        invariant i<=n<=t.len(),l<n,r<n,i>l ==> a==t@[l as int],i>r ==> b==t@[r as int],
        decreases n-i,
    {
        let x=t[i];
        a=pick(i==l,x as usize,a as usize) as u32;
        b=pick(i==r,x as usize,b as usize) as u32;
        i+=1;
    }
    (a,b)
}

#[inline(never)]
pub(super) fn compact(t:&mut[u32],len:usize,at:usize,token:u32,apply:bool)
    requires at<len<=261,len<=old(t).len(),apply ==> at+1<len,
    ensures final(t).len()==old(t).len(),
        if apply {final(t)@.take(len-1)==merged(old(t)@.take(len as int),at as int,token)} else {final(t)@==old(t)@},
{
    let ghost next=merged(t@.take(len as int),at as int,token);
    let limit=t.len().min(261)-1;
    let mut i=0usize;
    while i<limit
        invariant i<=limit<t.len(),len<=limit+1,at<len<=261,apply ==> at+1<len,t.len()==old(t).len(),
            next==merged(old(t)@.take(len as int),at as int,token),
            !apply ==> t@==old(t)@,
            apply ==> forall|j:int| 0<=j<i && j<len-1 ==> #[trigger] t@[j]==next[j],
            forall|j:int| i<=j<t.len() ==> #[trigger] t@[j]==old(t)@[j],
        decreases limit-i,
    {
        let value=pick(apply & (i>at) & (i+1<len),t[i+1] as usize,t[i] as usize);
        t[i]=pick(apply & (i==at),token as usize,value) as u32;
        i+=1;
    }
    if apply {assert(t@.take(len-1) =~= next);}
}

#[inline(never)]
pub(super) fn update(cache:&mut Cache,t:&[u32],len:usize,at:usize,token:u32,apply:bool)
    requires at<len<=261,apply ==> at+1<len,len<=t.len(),valid(old(cache),t@.take(len as int)),
    ensures if apply {valid(final(cache),merged(t@.take(len as int),at as int,token))} else {final(cache)@==old(cache)@},
{
    let ghost before=cache@;
    let ghost old_tokens=t@.take(len as int);
    let ghost next=merged(old_tokens,at as int,token);
    let l=at.saturating_sub(1);
    let r=pick(at+2<len,at+2,at);
    let (a,b)=neighbors(t,l,r);
    let left=bpe_tables::pair(MERGES,a,token,0,151387);
    let right=bpe_tables::pair(MERGES,token,b,0,151387);
    let mut i=0usize;
    while i<260
        invariant i<=260,at<len<=261,apply ==> at+1<len,len<=t.len(),old_tokens==t@.take(len as int),
            next==merged(old_tokens,at as int,token),apply ==> next.len()==len-1,
            !apply ==> cache@==before,
            forall|j:int| 0<=j<len-1 ==> #[trigger] before[j]==answer(old_tokens[j],old_tokens[j+1]),
            at>0 ==> left==answer(old_tokens[at-1],token),
            at+2<len ==> right==answer(token,old_tokens[at+2]),
            forall|j:int| i<=j<261 ==> #[trigger] cache@[j]==before[j],
            apply ==> forall|j:int| 0<=j<i && j<next.len()-1 ==> #[trigger] cache@[j]==answer(next[j],next[j+1]),
        decreases 260-i,
    {
        let here=cache[i];
        let shifted=cache[i+1];
        let mut rank=pick(apply & (i>at),shifted.0 as usize,here.0 as usize);
        let mut value=pick(apply & (i>at),shifted.1 as usize,here.1 as usize);
        rank=pick(apply & (i+1==at),left.0 as usize,rank);
        value=pick(apply & (i+1==at),left.1 as usize,value);
        rank=pick(apply & (i==at),right.0 as usize,rank);
        value=pick(apply & (i==at),right.1 as usize,value);
        cache[i]=(rank as u32,value as u32);
        i+=1;
    }
}

#[inline(never)]
pub(super) fn write_result(t:&[u32],len:usize,out:&mut[u32])
    requires len<=261,len<=t.len(),
    ensures final(out).len()==old(out).len(),if len<=final(out).len() {
        final(out)@.take(len as int)==t@.take(len as int) &&
        final(out)@.skip(len as int)==old(out)@.skip(len as int)
    } else {final(out)@==old(out)@},
{
    let limit=t.len().min(261).min(out.len());
    let fits=len<=out.len();
    let mut i=0usize;
    while i<limit
        invariant i<=limit<=t.len(),limit<=out.len(),out.len()==old(out).len(),
            fits==(len<=out.len()), fits ==> len<=limit,
            forall|j:int| 0<=j<out.len() ==> #[trigger] out@[j]==
                if fits && j<i && j<len {t@[j]} else {old(out)@[j]},
        decreases limit-i,
    {
        out[i]=pick(core::hint::black_box(fits) & (i<len),t[i] as usize,out[i] as usize) as u32;
        i+=1;
    }
    proof {
        if fits {
            assert(out@.take(len as int) =~= t@.take(len as int));
            assert(out@.skip(len as int) =~= old(out)@.skip(len as int));
        } else {assert(out@ =~= old(out)@);}
    }
}

pub(super) fn clear(cache:&mut Cache)
    ensures forall|i:int| 0<=i<261 ==> #[trigger] final(cache)@[i]==(0u32,0u32),
{
    let mut i=0usize;
    while i<261 invariant i<=261,forall|j:int| 0<=j<i ==> #[trigger] cache@[j]==(0u32,0u32), decreases 261-i,
    {cache[i]=(0,0);i+=1;}
    core::hint::black_box(&*cache);
}
}
