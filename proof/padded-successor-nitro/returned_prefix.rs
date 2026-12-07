//! Project a returned relay call at its observed offset into the V2 public frame.
use vstd::prelude::*;
use crate::projection;
#[cfg(verus_keep_ghost)]
use confined_boundary::{effects::{self,Hash},packet_game::{self,Export}};
verus! {
pub struct Delta {pub header:usize,pub payload:usize}
pub open spec fn header(n:int)->int {if n<4{n}else{4}}
// Check the actual fragment against the already verified executable packet projector.
// The end cut is the returned count plus the starting offset, regardless of the demand.
pub fn check(body:&[u8],start:usize,demand:usize,observed:&[u8])->(out:Option<Delta>)
    requires body.len()<=u32::MAX,body.len()+4<=usize::MAX,
    ensures ({
        let end=start as int+observed.len();
        let wire=effects::frame(body@);
        &&& out.is_some()==(observed.len()<=demand && end<=wire.len() && observed@==wire.subrange(start as int,end))
        &&& out matches Some(d) ==> d.header as int==header(end)-header(start as int)
            && d.payload as int==observed.len()-d.header && d.header as int+d.payload==observed.len()
    }),
{
    let size=body.len()+4;
    if start>size || observed.len()>size-start || observed.len()>demand{return None;}
    let end=start+observed.len();
    let prefix=projection::project(body,end);
    let part=&prefix.bytes[start..];
    proof {assert(part@ =~= effects::frame(body@).subrange(start as int,end as int));}
    if !confined_boundary::policy::same_bytes(part,observed){return None;}
    proof {assert(observed@==effects::frame(body@).subrange(start as int,end as int));}
    let header_before=if start<4{start}else{4};
    let h=prefix.header-header_before;
    proof {assert(h as int==header(end as int)-header(start as int));}
    Some(Delta{header:h,payload:observed.len()-h})
}
// Roles 0..6 follow the protocol order. The receipt is the model hash of
// the previous response ciphertext, not an independently supplied frame.
pub open spec fn event(phase:nat,b:Seq<u8>,response:Seq<u8>)->Export{
    if phase==0{Export::Challenge(b)}else if phase==1{Export::Offer(b)}
    else if phase==2 || phase==3{Export::Handshake{public:b.take(32),tag:b.skip(32)}}
    else if phase==4 || phase==5{Export::Record{ciphertext:b}}else{Export::Receipt{received:response}}
}
pub open spec fn previous(prior:Seq<Export>)->Seq<u8>{
    if prior.len()>0{match prior.last(){Export::Record{ciphertext}=>ciphertext,_=>seq![]}}else{seq![]}
}
pub proof fn at_return<D:Hash>(prior:Seq<Export>,phase:nat,body:Seq<u8>,start:int,fragment:Seq<u8>)
    requires phase<7,prior.len()==phase,phase==2 || phase==3 ==> body.len()==48,
        phase==6 ==> prior.last() is Record && body==packet_game::receipt_digest::<D>(previous(prior)),
        0<=start,start+fragment.len()<=effects::frame(body).len(),
        fragment==effects::frame(body).subrange(start,start+fragment.len()),
    ensures ({
        let e=event(phase,body,previous(prior));let base=packet_game::frames::<D>(prior);
        let full=packet_game::frames::<D>(prior.push(e));let offset=base.len()+start;
        &&& e.observed::<D>()==effects::frame(body)
        &&& full.take(offset+fragment.len())==base+e.observed::<D>().take(start)+fragment
        &&& full.subrange(offset,offset+fragment.len())==fragment
    }),
{
    let e=event(phase,body,previous(prior));
    if phase==2 || phase==3{assert(body.take(32)+body.skip(32) =~= body);}
    assert(e.observed::<D>()==effects::frame(body));
    assert(prior.push(e).drop_last() =~= prior);
    let base=packet_game::frames::<D>(prior);let full=packet_game::frames::<D>(prior.push(e));
    assert(full==base+e.observed::<D>());
    assert(full.take(base.len()+start+fragment.len()) =~= base+e.observed::<D>().take(start)+fragment);
    assert(full.subrange(base.len()+start,base.len()+start+fragment.len()) =~= fragment);
}
}
