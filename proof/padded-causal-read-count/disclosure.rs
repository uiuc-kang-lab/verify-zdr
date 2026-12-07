//! The return innovation furnished by a reached, addressed byte-free disclosure.
use vstd::prelude::*;
use confined_boundary::stream::{Raw,Step};
use crate::{demand as d,raw_driver as driver,wire_port::Read};
verus! {
pub open spec fn decode(k:Read,at:usize,n:usize,notice:d::ReadNotice)->Option<driver::Geometry>{
    match notice {
        d::ReadNotice::Return(j,cut,demand,step) if j==k && cut==at && demand==n && n>0=>match step{
            Step::Progress(0)=>Some(driver::Geometry::Eof),
            Step::Progress(m) if m<=n=>Some(driver::Geometry::Bytes(m)),
            Step::Interrupted=>Some(driver::Geometry::Interrupted),
            Step::Failed=>Some(driver::Geometry::Failed),
            _=>None,
        },
        _=>None,
    }
}
pub proof fn reached<S:Raw>(before:&d::Lane<S>,after:&d::Lane<S>,k:Read,at:usize,n:usize,r:d::RawRow)
    requires d::effect(before,after,d::Action::Receive,d::Observation::Raw(k,at,n,r)),
    ensures ({
        let obs=d::Observation::Raw(k,at,n,r);let notices=d::notice_suffix(obs);
        let g=decode(k,at,n,notices.last());let result=driver::classify(k,at,n,before.frame(),g.unwrap(),obs);
        &&& notices.len()==2 && decode(k,at,n,notices[0]).is_none() && g.is_some()
        &&& result==(if r is Bytes && after.failed(){Some(driver::Difference::Payload)}else{None})
    })
{
    match r {d::RawRow::Bytes(b)=>{driver::source(before,after,k,at,n,b,b.len());},_=>{}}
}
// With an in-flight call, an earlier return must not be reused for its new issue.
pub open spec fn current(k:Read,at:usize,n:usize,prefix:Seq<d::ReadNotice>)->Option<driver::Geometry>{
    if prefix.len()==0 {None}else{decode(k,at,n,prefix.last())}
}
pub proof fn pending(k:Read,at:usize,n:usize,prior:Seq<d::ReadNotice>)
    ensures current(k,at,n,prior.push(d::ReadNotice::Issue(k,at,n))).is_none(),
{}
}
