//! Check the complete send argument against the archive available before the send.
use vstd::prelude::*;
verus! {
pub open spec fn valid(past:Seq<u8>,positions:Seq<usize>,offered:Seq<u8>,accepted:usize)->bool {
    &&& accepted<=offered.len() && positions.len()==offered.len()
    &&& forall|i:int|0<=i<offered.len() ==> (#[trigger] positions[i])<past.len()
        && past[positions[i] as int]==offered[i]
}
pub fn check(past:&[u8],positions:&[usize],offered:&[u8],accepted:usize)->(ok:bool)
    ensures ok==valid(past@,positions@,offered@,accepted),
{
    if offered.len()!=positions.len() || accepted>offered.len(){return false;}
    for i in 0..positions.len()
        invariant positions.len()==offered.len(),accepted<=offered.len(),
            forall|j:int|0<=j<i ==> (#[trigger] positions@[j])<past.len() && past@[positions@[j] as int]==offered@[j],
    {
        let p=positions[i];if p>=past.len() || past[p]!=offered[i]{return false;}
    }
    true
}
}
