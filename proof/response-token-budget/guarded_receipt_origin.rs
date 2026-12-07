//! Identify a receipt-gated private result with a prior issued responder publication by its one-use lane.
use confined_boundary::{client::Primitives,effects};
use issued_outputs::RawPort;
use owned_application::{self as real,Checkpoint,Order,Sessions,borrowed_ideal_receipt::late_private_port::Deferred};
use query_driver::{Call,Input};
use run_custody::ApplicationRoute;
use vstd::prelude::*;
use wire_origin::{Answer,Log,Payload};

verus! {
type App<'p,'b,C,G,R,H>=Sessions<'p,C,G,R,H,Deferred<'b>>;

pub open spec fn sent(log:Log,o:Order,msg:Seq<u8>,ct:Seq<u8>)->bool {
    &&& o.valid() && o.ep().context==0 && o.ep().attempt==0 && o.cut().is_prefix_of(log) && log.len()>0
    &&& log.last().0==Call{channel:Input::ResponderSend,context:0,session:0}
    &&& log.last().1 matches Payload::Response(v,false) && v@==msg
    &&& log.last().2 matches Answer::Cipher(v) && v@==ct
}

/// A completed value contains authenticated cuts at its request, response, and receipt.
/// Two cuts ending in the same one-use issued lane must end at the same event.
pub proof fn same_cut(a:Log,b:Log,log:Log)
    requires a.len()>0,b.len()>0,a.is_prefix_of(log),b.is_prefix_of(log),
        query_driver::unique_lanes(wire_origin::charged(log)),a.last().0==b.last().0,
    ensures a==b,
{
    let i=a.len()-1;let j=b.len()-1;let q=wire_origin::charged(log);
    assert(q[i]==a.last().0 && q[j]==b.last().0);
    assert(q.len()==log.len() && 0<=i<q.len() && 0<=j<q.len());
    assert(query_driver::unique_lanes(q));
    if i<j {
        assert(q[i].channel!=q[j].channel || query_driver::lane(q[i])!=query_driver::lane(q[j]));
    } else if j<i {
        assert(q[j].channel!=q[i].channel || query_driver::lane(q[j])!=query_driver::lane(q[i]));
    }
    assert(a =~= b);
}

proof fn bind<C:Primitives,H:Checkpoint>(v:real::PrivateResult<H>,past:Log,log:Log,o:Order,msg:Seq<u8>,ct:Seq<u8>)
    requires sent(past,o,msg,ct),past.is_prefix_of(log),query_driver::unique_lanes(wire_origin::charged(log)),
        v.valid::<C>(),v.receipt().cut().is_prefix_of(log),v.order().ep().attempt==0,v.order().ep().context==0,
    ensures v.order().cut()==o.cut(),v.order().request()==o.request(),v.order().ciphertext()==o.ciphertext(),
        v.response().cut()==past,v.response().produced().bytes()==msg,v.response().ciphertext()==ct,
        v.receipt().digest()==C::digest(ct),v.flush().wire()==effects::frame(C::digest(ct)@),
{
    let order=v.order();let reply=v.response();let ack=v.receipt();
    assert(reply.cut().is_prefix_of(log));assert(order.cut().is_prefix_of(log));
    assert(o.cut().is_prefix_of(log));
    same_cut(reply.cut(),past,log);same_cut(order.cut(),o.cut(),log);
    match (reply.cut().last().1,reply.cut().last().2) {(Payload::Response(..),Answer::Cipher(..))=>{},_=>{}}
}

/// Recover the addressed raw receipt, including the exact frame, at the private
/// completion's own acknowledgement cut. The application can issue later calls.
pub open spec fn receipt_row(row:run_custody::Exchange,o:Order,ct:Seq<u8>,receipt:Seq<u8>)->bool {
    &&& row.0.port==Input::InitiatorReceive
    &&& row.0.address==issued_inputs::replica(Call{channel:Input::InitiatorReceive,context:o.ep().context,session:o.ep().attempt})
    &&& row.0.value==issued_inputs::Value::Receive(0,ct)
    &&& row.1 matches Some(issued_outputs::Reply::Receipt(w)) && w@==receipt
}

proof fn receipt_event<C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:&App<'_,'_,C,G,R,H>,v:real::PrivateResult<H>)
    requires app.valid(),v.valid::<C>(),v.receipt().cut().is_prefix_of(app.log()),
    ensures ({
        let i=v.receipt().cut().len()-1;
        &&& 0<=i<app.raw().len() && receipt_row(app.raw()[i],v.order(),v.response().ciphertext(),v.flush().wire())
    }),
{
    let relay=app.hub().clients().run().relay();
    issued_outputs::issued_public::history(&relay);
    let a=v.receipt();let i=a.cut().len()-1;let row=app.raw()[i];
    assert(app.log()[i]==a.cut().last());
    assert(issued_outputs::view(app.log()[i].2)==issued_outputs::interpret(row.0,row.1).0);
    match row.1 {Some(issued_outputs::Reply::Receipt(_))=>{},_=>{}}
}

/// The caller supplies the completed result, its later receipt cut and the saved publication.
/// The scheduler itself proves uniqueness of the request and response in the merged log.
pub proof fn completed<C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:&App<'_,'_,C,G,R,H>,v:real::PrivateResult<H>,saved:Log,o:Order,msg:Seq<u8>,ct:Seq<u8>)
    requires app.valid(),sent(saved,o,msg,ct),saved.is_prefix_of(app.log()),v.valid::<C>(),
        v.receipt().cut().is_prefix_of(app.log()),v.order().ep().context==0,v.order().ep().attempt==0,
    ensures v.order().cut()==o.cut(),v.order().request()==o.request(),v.order().ciphertext()==o.ciphertext(),
        v.response().cut()==saved,v.response().produced().bytes()==msg,v.response().ciphertext()==ct,
        v.receipt().digest()==C::digest(ct),v.flush().wire()==effects::frame(C::digest(ct)@),
        0<=v.receipt().cut().len()-1<app.raw().len(),
        receipt_row(app.raw()[v.receipt().cut().len()-1],v.order(),ct,v.flush().wire()),
{
    app.hub().clients().run().relay().resources();
    bind::<C,H>(v,saved,app.log(),o,msg,ct);
    receipt_event(app,v);
}
}
