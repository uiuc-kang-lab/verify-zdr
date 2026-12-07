//! Reconstruct the request, receive grant and current responder call from one fresh trace.
use crate::{fresh_publication::Trace,source_publication as raw};
use confined_boundary::client::Primitives;
use issued_outputs::{issued_public,RawPort,Reply};
use owned_application::Order;
use query_driver::{Address,Input};
use run_custody::{ApplicationRoute,Exchange};
use vstd::prelude::*;

verus! {

/// The parked state is immediately after the request receive, and only the
/// current responder submission can extend its raw history at this read.
pub open spec fn consecutive<'p,'a,'b,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool>(
    e:Trace<'p,'a,'b,C,G,R,X,F>,o:Order)->bool {
    let before=e.key.0.0;let after=e.result.0.0;
    let w=before.seats()[0].account()->Active_0;
    let ctx=o.ep().context;let msg=before.pending(0).unwrap().bytes();
    &&& before.valid() && after.valid() && w.grant()==Some(before.log()) && o==w.order()
    &&& o.valid() && owned_application::certified_grant(o,before.log())
    &&& before.log().len()==o.cut().len()+1 && before.log().is_prefix_of(after.log())
    &&& after.log().len()<=before.log().len()+1
    &&& after.log().len()>before.log().len() ==> ({
        let row=after.log().last();
        &&& row.0==query_driver::Call{channel:Input::ResponderSend,context:ctx,session:0}
        &&& row.1 matches wire_origin::Payload::Response(v,false) && v@==msg
    })
}

pub open spec fn request(row:Exchange,o:Order)->bool {
    &&& row.0.port==Input::InitiatorSend
    &&& row.0.address==Address::Message((o.ep().context+1) as u128,(o.ep().attempt+1) as u128,1)
    &&& row.0.value==issued_inputs::Value::Send(o.request(),false,0)
    &&& row.1 matches Some(Reply::Request(_,c,_)) && c@==o.ciphertext()
}

pub open spec fn receive(row:Exchange,o:Order)->bool {
    &&& row.0.port==Input::ResponderReceive
    &&& row.0.address==Address::Message((o.ep().context+1) as u128,1,1)
    &&& row.0.value==issued_inputs::Value::Receive(0,o.ciphertext())
    &&& row.1.is_none()
}

pub proof fn chain<'p,'a,'b,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool>(
    e:Trace<'p,'a,'b,C,G,R,X,F>,o:Order)
    requires consecutive(e,o),
    ensures ({
        let before=e.key.0.0;let after=e.result.0.0;let xs=after.raw();
        let i=o.cut().len()-1;let msg=before.pending(0).unwrap().bytes();
        &&& 0<=i && i+2==before.log().len() && i+2<=xs.len()<=i+3
        &&& request(xs[i],o) && receive(xs[i+1],o)
        &&& xs[o.first()].1 matches Some(Reply::First(p)) && o.cut()[o.first()].2 matches wire_origin::Answer::First(f) && issued_outputs::flight(p)==f@
        &&& xs[o.finish()].1 matches Some(Reply::Finish(issued_outputs::Status::Ok))
        &&& xs[o.finish()].0.value==issued_inputs::Value::Peer(o.ep().second@.take(32),o.ep().second@.skip(32))
        &&& xs.len()==i+3 ==> raw::addressed(xs[i+2],o.ep().context,msg)
    }),
{
    let before=e.key.0.0;let after=e.result.0.0;let l=after.log();let xs=after.raw();
    let cut=o.cut();let grant=before.log();let i=cut.len()-1;
    let relay=after.hub().clients().run().relay();
    relay.resources();
    issued_public::history(&relay);
    assert(l[i]==grant[i] && grant[i]==cut.last());
    assert(l[i+1]==grant.last());
    assert(wire_origin::charged(l)[i+1]==l[i+1].0);
    assert(query_driver::fits(l[i+1].0,relay.limits().0,relay.limits().1));
    assert(l[i+1].0.session==0);
    assert(xs[i].0.port==Input::InitiatorSend);
    match xs[i].1 {Some(Reply::Request(..))=>{},_=>{}}
    match xs[i+1].1 {Some(_)=>{},None=>{}}
    assert(l[o.first()]==grant[o.first()] && grant[o.first()]==cut[o.first()]);
    assert(l[o.finish()]==grant[o.finish()] && grant[o.finish()]==cut[o.finish()]);
    assert(xs[o.first()].0.port==Input::InitiatorFirst && xs[o.finish()].0.port==Input::InitiatorFinish);
    match xs[o.first()].1 {Some(Reply::First(_))=>{},_=>{}}
    match xs[o.finish()].1 {Some(Reply::Finish(_))=>{},_=>{}}
    if xs.len()==i+3 {assert(l[i+2]==l.last());}
}

}
