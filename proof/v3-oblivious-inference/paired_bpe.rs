//! One compiled initialization/merge pair for every charged operation.
use super::{initialization::initialize, step, Cache, Rows};
#[cfg(verus_keep_ghost)]
use super::bpe_neighbors::valid;
#[cfg(verus_keep_ghost)]
use crate::tokenizer::verified_bpe::{best,merged};
use vstd::prelude::*;

verus! {
#[inline(never)]
pub(super) fn cycle(rows:&Rows,source:usize,dest:usize,scratch:&mut[u32],cache:&mut Cache,len:usize)
    ->(n:usize)
    requires source<261,1<=len<=261,len<=old(scratch).len(),
        dest<261 ==> len==1,
        dest>=261 ==> valid(old(cache),old(scratch)@.take(len as int)),
    ensures final(scratch).len()==old(scratch).len(),1<=n<=len,
        len==1 ==> (forall|j:int| 0<=j<final(scratch).len() ==> #[trigger] final(scratch)@[j]==
            if j==dest && j<261 {rows@[source as int].byte_token} else {old(scratch)@[j]}),
        len==1 ==> (forall|j:int| 0<=j<261 ==> #[trigger] final(cache)@[j]==
            if j==dest {(rows@[source as int].rank,rows@[source as int].token)} else {old(cache)@[j]}),
        dest>=261 ==> valid(final(cache),final(scratch)@.take(n as int)),
        dest>=261 ==> ({let t=old(scratch)@.take(len as int);
            match best(t,(len-1) as nat) {
                None=>n==len && final(scratch)@==old(scratch)@ && final(cache)@==old(cache)@,
                Some(m)=>n+1==len && final(scratch)@.take(n as int)==merged(t,m.at,m.token)
                    && 0<=m.at && m.at+1<len,
            }}),
{
    let mut init_unit=1usize;
    initialize(rows,source,dest,scratch,cache,&mut init_unit);
    proof {
        if dest>=261 {
            assert(scratch@ =~= old(scratch)@);
            assert(cache@ =~= old(cache)@);
        }
        if len==1 { reveal(best); }
    }
    let mut merge_unit=1usize;
    step(scratch,cache,len,&mut merge_unit)
}
}
