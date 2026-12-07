use crate::{bridge::Opened,provider::Provider,noise::Noise,bridge::SharedHash,noise_nk::Primitives,
            issuer::Issuer,nitro_client::{Authority,Initiator},composition::{Handler,Transport},effects::Io,
            bridge::Closed,responder_book::Cap,transparent_driver::{self as service,End,Stage,Witness}};
use vstd::prelude::*;

verus! {
pub type Device<P,J,A,N> = Provider<Noise<P,SharedHash<N>>,J,A,N>;

// Preserve the actual issuer history and provider configuration from enrollment,
// including fields absent from the earlier generic matched-offer postcondition.
pub open spec fn from_mount<P:Primitives,J:Issuer,A:Authority,N:Initiator>(
    offer:Opened<P>,device:Device<P,J,A,N>)->bool
{
    let r=offer.returned();let c=r.issue.offered.claim;let config=device.configuration;
    &&& offer.valid::<J,A,N>()
    &&& r.before==device.issuer.activity() && r.issue.measurement==device.measurement@
    &&& c.context==config.context && c.deployment==config.fields
    &&& c.request==config.req && c.response==config.rsp && c.challenge==offer.draw()
}

pub open spec fn terminal<P:Primitives,J:Issuer,A:Authority,N:Initiator,I:Io,H:Handler>(
    entry:Cap<P,J,A,N,I,H>,end:End,c:Closed<I,H>,w:Option<Witness<P,H,N>>)->bool
{
    &&& c.owner()==entry.owner()
    &&& entry.handler().calls().len()<=c.handler().calls().len()<=entry.handler().calls().len()+1
    &&& (end==End::Stopped(Stage::Challenge) || end==End::Refused(Stage::Challenge) || end==End::Stopped(Stage::First) || end==End::Refused(Stage::First) || end==End::Stopped(Stage::Request)) ==> c.handler()==entry.handler()
    &&& end==End::Stopped(Stage::Challenge) ==> c.handler()==entry.handler() && c.input()==entry.input() && c.output()==entry.output()
    &&& (end==End::Stopped(Stage::First) || end==End::Refused(Stage::First)) ==>
        exists|o:Opened<P>| #[trigger] from_mount(o,entry.state().provider()) && o.id()==entry.owner()
    &&& (end==End::Matched || end==End::Stopped(Stage::Receipt)) ==> (w matches Some(v) &&
        from_mount(v.offer,entry.state().provider()) &&
        service::complete::<P,H,J,A,N>(v,entry.owner(),entry.handler(),c.handler(),c.input().skip(entry.input().len() as int),
                                        c.output().skip(entry.output().len() as int),end==End::Matched))
    &&& end==End::Refused(Stage::Receipt) ==> (w matches Some(v) && from_mount(v.offer,entry.state().provider())
        && v.call.live.returned()==v.offer.returned() && v.call.authentic()
        && v.call.before==entry.handler() && v.call.after==c.handler()
        && c.output()==((entry.output()+crate::effects::frame(v.offer.bytes()))
                +crate::effects::frame(v.call.live.channel().transcript()[1]))+crate::effects::frame(v.call.response)
        && c.input()!=(((entry.input()+crate::effects::frame(v.offer.draw()@))
                +crate::effects::frame(v.call.live.channel().transcript()[0]))+crate::effects::frame(v.call.request))
                +crate::effects::frame(N::digest(v.call.response)@))
}
}
