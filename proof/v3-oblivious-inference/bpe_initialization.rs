//! Initialize a real or padding byte on a common workspace schedule.
use super::{gather, pick, Cache, Rows};
use vstd::prelude::*;

verus! {
#[inline(never)]
pub(super) fn initialize(rows:&Rows, source:usize, dest:usize, scratch:&mut[u32],
    cache:&mut Cache, budget:&mut usize)
    requires source<261, *old(budget)>0,
    ensures *final(budget)+1==*old(budget), final(scratch).len()==old(scratch).len(),
        forall|j:int| 0<=j<final(scratch).len() ==> #[trigger] final(scratch)@[j]==
            if j==dest && j<261 {rows@[source as int].byte_token} else {old(scratch)@[j]},
        forall|j:int| 0<=j<261 ==> #[trigger] final(cache)@[j]==
            if j==dest {(rows@[source as int].rank, rows@[source as int].token)} else {old(cache)@[j]},
{
    let row=gather(rows,source);
    let count=scratch.len().min(261);
    let mut i=0usize;
    while i<count
        invariant i<=count<=261, count==(if scratch.len()<261 {scratch.len()} else {261usize}), scratch.len()==old(scratch).len(),
            forall|j:int| 0<=j<scratch.len() ==> #[trigger] scratch@[j]==
                if j<i && j==dest {row.byte_token} else {old(scratch)@[j]},
        decreases count-i,
    {
        scratch[i]=pick(i==dest,row.byte_token as usize,scratch[i] as usize) as u32;
        i+=1;
    }
    i=0;
    while i<261
        invariant i<=261, forall|j:int| 0<=j<261 ==> #[trigger] cache@[j]==
            if j<i && j==dest {(row.rank,row.token)} else {old(cache)@[j]},
        decreases 261-i,
    {
        let prior=cache[i];
        cache[i]=(pick(i==dest,row.rank as usize,prior.0 as usize) as u32,
                  pick(i==dest,row.token as usize,prior.1 as usize) as u32);
        i+=1;
    }
    *budget-=1;
}

#[inline(never)]
pub(crate) fn drain(rows:&Rows,scratch:&mut[u32],cache:&mut Cache,budget:&mut usize)
    ensures *final(budget)==0, final(scratch)@==old(scratch)@, final(cache)@==old(cache)@,
{
    while *budget>0
        invariant scratch@==old(scratch)@,cache@==old(cache)@,
        decreases *budget,
    {
        initialize(rows,0,261,scratch,cache,budget);
        assert(scratch@ =~= old(scratch)@);
        assert(cache@ =~= old(cache)@);
    }
}
}
