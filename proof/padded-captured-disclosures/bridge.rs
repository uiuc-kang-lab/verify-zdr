//! A checked relay-side submission supplies the public-policy selection component.
use vstd::prelude::*;
use crate::{capture,fragments as f,public_fragments as b,raw_driver as r};
verus! {
pub open spec fn choice(positions:Seq<usize>)->Seq<f::Part>{positions.map(|_,p:usize|f::Part::Earlier(p as int))}
pub proof fn selected(past:Seq<u8>,positions:Seq<usize>,sent:Seq<u8>,count:usize)
    requires capture::valid(past,positions,sent,count),
    ensures f::defined(past,choice(positions)),f::selected(past,choice(positions))==sent,
        f::selected(past,choice(positions)).take(count as int)==sent.take(count as int),
{
    let parts=choice(positions);
    assert forall|i:int|0<=i<parts.len() implies ((#[trigger] parts[i]) matches f::Part::Earlier(j) ==> 0<=j<past.len()) by{
        assert(positions[i]<past.len());
    }
    assert(f::selected(past,parts) =~= sent);
}
// Enrollment, the registered route, physical read geometry and application history
// are quantified. The send capture does not choose any of those values.
pub proof fn submitted(hist:r::Public,l:b::Lane,c:b::Claim,past:Seq<u8>,positions:Seq<usize>,sent:Seq<u8>,count:usize)
    requires b::archive(hist)==past,capture::valid(past,positions,sent,count),
        c.offered==choice(positions),c.accepted==count,c.route==l.route,c.demand>0,
    ensures b::offered(hist,l,c),b::fill(hist,l,c)==l.queued+sent.take(count as int),
{selected(past,positions,sent,count);}
}
