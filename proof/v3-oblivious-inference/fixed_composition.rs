//! Compose the ordered prefix without indexing by the starter or output length.
use super::{combining,composition_scan::{masked,pair,NONE}};
#[cfg(verus_keep_ghost)]
use super::{compose_from,compose_model,compose_step,compose_value,combining_value};
use vstd::prelude::*;

verus! {
#[inline(never)]
fn store(chars:&mut [u32],merge:bool,start:usize,value:u32,append:bool,written:usize,cp:u32)
    requires old(chars).len()>=165,
    ensures final(chars).len()==old(chars).len(), forall|k:int| 0<=k<old(chars).len() ==> #[trigger] final(chars)@[k]==
        if k<165 && append && k==written {cp}
        else if k<165 && merge && k==start {value}
        else {old(chars)@[k]},
{
    let mut j=0usize;
    while j<165
        invariant j<=165, chars.len()==old(chars).len(), chars.len()>=165,
            forall|k:int| 0<=k<chars.len() ==> #[trigger] chars@[k]==
                if k<j && append && k==written {cp}
                else if k<j && merge && k==start {value}
                else {old(chars)@[k]},
        decreases 165-j,
    {
        let v=masked(merge & (j==start),value as u64,chars[j] as u64);
        chars[j]=masked(append & (j==written),cp as u64,v) as u32;
        j+=1;
    }
}

#[inline(never)]
pub(super) fn bounded(chars:&mut [u32], used:usize) -> (count:usize)
    requires used<=165<=old(chars).len(),
    ensures count<=used, final(chars).len()==old(chars).len(),
        final(chars)@.take(count as int)==compose_model(old(chars)@.take(used as int)),
{
    let ghost input=chars@.take(used as int);
    let mut written=0usize;
    let mut start=165usize;
    let mut starter=0u32;
    let mut previous=0u32;
    let mut i=0usize;
    assert(chars@.take(0) =~= Seq::<u32>::empty());
    while i<165
        invariant input.len()==used, i<=165, used<=165<=chars.len(), chars.len()==old(chars).len(),
            written<=i, written<=used,
            start==165 || (start<written && starter==chars@[start as int]),
            forall|j:int| i<=j<used ==> #[trigger] chars@[j]==input[j],
            compose_model(input)==compose_from(input, if i<used {i as int} else {used as int},
                chars@.take(written as int), if start==165 {None} else {Some(start as int)},previous),
        decreases 165-i,
    {
        let cp=chars[i];
        let cc=combining(cp);
        let candidate=pair(starter,cp);
        let live=i<used;
        let merge=live & (start!=165) & ((previous==0)|(previous<cc)) & (candidate!=NONE);
        let append=live & !merge;
        let reset=append & (cc==0);
        let ghost before=chars@.take(written as int);
        let ghost prior=if start==165 {None} else {Some(start as int)};
        let ghost next=compose_step(before,cp,prior,previous);
        if live {
            assert(cp==input[i as int]);
            proof { reveal(compose_from); }
            assert(compose_model(input)==compose_from(input,i as int+1,next.0,next.1,next.2));
        }
        store(chars,merge,start,candidate as u32,append,written,cp);
        proof {
            if merge {
                assert(starter==before[start as int]);
                assert(chars@.take(written as int) =~= before.update(start as int,candidate as u32));
                assert(next.0==chars@.take(written as int) && next.1==prior && next.2==previous);
            } else if append {
                assert(chars@.take(written as int+1) =~= before.push(cp));
                if start!=165 { assert(starter==before[start as int]); }
                assert(next.0==before.push(cp));
            } else { assert(chars@.take(written as int) =~= before); }
        }
        starter=masked(reset,cp as u64,masked(merge,candidate,starter as u64)) as u32;
        start=masked(reset,written as u64,start as u64) as usize;
        previous=masked(append,cc as u64,previous as u64) as u32;
        written+=append as usize;
        i+=1;
    }
    proof { reveal(compose_from); }
    written
}
}
