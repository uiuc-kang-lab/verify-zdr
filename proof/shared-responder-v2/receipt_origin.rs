//! Bind both receipt writers to the response each client actually opened.
//! All evidence about the protected receive port is erased.
use application_scheduler::{
    SecondReply, application_lane::Digest,
    flight_sessions::{TrafficOracle,first_read_pool::flight_stream::flight_history::PublicProjection},
    private_ports::ideal_port_events::Ledger,
};
use ideal_port_boundary::{composition::Handler,noise_nk::Primitives};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use {
    application_scheduler::{Position,application_frame::{self,Phase},application_lane::{Side,Stage},
        flight_sessions::{In,Out,first_read_pool::flight_stream::flight_history::query_driver::Input}},
    confined_boundary::{client,effects},
    issued_outputs::RawPort,
    owned_application::{Account,Checkpoint,Output,PrivatePort,Sessions},
    run_custody::ApplicationRoute,
};

verus! {

pub struct ReceiptOrigin {
    seat:usize, attempt:usize, context:usize, port_context:usize,
    ciphertext:Seq<u8>, digest:[u8;32], wire:Seq<u8>,
}
impl ReceiptOrigin {
    pub closed spec fn seat(&self)->usize {self.seat}
    pub closed spec fn endpoint(&self)->(usize,usize) {(self.attempt,self.context)}
    pub closed spec fn query_context(&self)->usize {self.port_context}
    pub closed spec fn ciphertext(&self)->Seq<u8> {self.ciphertext}
    pub closed spec fn digest(&self)->[u8;32] {self.digest}
    pub closed spec fn wire(&self)->Seq<u8> {self.wire}
    pub open spec fn framed(&self)->bool {self.wire()==application_frame::frame(self.digest()@)}
}

pub open spec fn installs<'b,G:TrafficOracle,P:PublicProjection,D:Digest,X:Primitives,A:Handler>(
    before:Ledger<'b,G,P,D,X,A>,after:Ledger<'b,G,P,D,X,A>,seat:usize,
)->bool where G::Reply:SecondReply {
    let b=before.base().view(); let a=after.base().view();
    let writing=Position::Application(Stage::Writing(Phase::Receipt));
    b.active(seat) && a.active(seat) && b.at(seat).position(Side::Client)!=writing && a.at(seat).position(Side::Client)==writing
}

/// Run the original ledger's ordinary finish operation at the supplied seat.
pub fn finish<'b,G:TrafficOracle,P:PublicProjection,D:Digest,X:Primitives,A:Handler>(
    ledger:&mut Ledger<'b,G,P,D,X,A>, seat:usize,
)->(origin:Ghost<Option<ReceiptOrigin>>) where G::Reply:SecondReply
    requires old(ledger).valid(),
    ensures final(ledger).valid(),final(ledger).log()==old(ledger).log(),
        origin@.is_some()==installs(*old(ledger),*final(ledger),seat),
        origin@ matches Some(o) ==> ({
            let prior=old(ledger).base().view().at(seat);let next=final(ledger).base().view().at(seat);
            let event=next.applications().last();
            &&& o.seat()==seat && o.endpoint()==(prior.attempt_id(),prior.endpoint().id()) && o.framed()
            &&& o.wire()==next.receipt_wire() && o.ciphertext()==prior.prefix(Side::Client).skip(4)
            &&& next.applications()==prior.applications().push(event)
            &&& event.0.channel==Input::InitiatorReceive && event.0.session==o.endpoint().0 && event.0.context==o.query_context()
            &&& event.1 matches In::ReceiveResponse(v) && v@==o.ciphertext()
            &&& event.2==Out::Receipt(o.digest())
        }),
{
    let before=Ghost(*ledger);
    ledger.public(seat).finish_returned();
    let ghost captured=if installs(before@,*ledger,seat) {
        let prior=before@.base().view().at(seat);let next=ledger.base().view().at(seat);
        let event=next.applications().last();
        Some(ReceiptOrigin{seat,attempt:prior.attempt_id(),context:prior.endpoint().id(),port_context:event.0.context,
            ciphertext:prior.prefix(Side::Client).skip(4),digest:event.2->Receipt_0,wire:next.receipt_wire()})
    }else{None};
    Ghost(captured)
}

/// For a matched response and addressed receive query, the old port's actual reply
/// is the only remaining source of a different pre-transfer receipt body.
pub proof fn joined_digest<'p,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>>(
    app:Sessions<'p,C,N,R,H,P>, socket:usize, origin:ReceiptOrigin,
)
    requires app.valid(),socket<app.seats().len(),origin.framed(),
        app.seats()[socket as int].account() is Active,
        ({let w=app.seats()[socket as int].account()->Active_0; w.receipt_write().is_some() && w.response().is_some()
            && origin.endpoint()==(w.order().ep().attempt,w.order().ep().context) && origin.query_context()==origin.endpoint().1
            && origin.ciphertext()==w.response().unwrap().ciphertext()}),
    ensures ({
        let w=app.seats()[socket as int].account()->Active_0;
        let wire=app.seats()[socket as int].writer(Output::Receipt).unwrap().wire();
        let expected=C::digest(origin.ciphertext());
        &&& w.ack().is_some() && w.ack().unwrap().digest()==expected
        &&& wire==seq![0u8,0,0,32]+expected@ && origin.wire()==seq![0u8,0,0,32]+origin.digest()@
        &&& wire.len()==36 && origin.wire().len()==36
        &&& (wire==origin.wire())==(origin.digest()==expected)
        &&& wire.take(4)==origin.wire().take(4)
    }),
{
    let seat=app.seats()[socket as int];let w=seat.account()->Active_0;
    assert(seat.valid::<C>(app.log()));assert(w.valid::<C>());
    let expected=C::digest(origin.ciphertext());
    let wire=w.receipt_write().unwrap().wire();let other=origin.wire();
    assert(wire==effects::frame(expected@));
    assert(w.ack().unwrap().digest()==expected);
    assert(expected@.len()==32 && origin.digest()@.len()==32);
    let header=confined_boundary::offer::word_bytes(32);
    assert(confined_boundary::offer::word_bytes(32)==seq![0u8,0,0,32]) by(compute);
    assert(wire==header+expected@);
    assert(wire.take(4) =~= other.take(4));
    assert(wire.skip(4) =~= expected@);
    assert(other.skip(4) =~= origin.digest()@);
    assert(other =~= header+origin.digest()@);
    if wire==other {assert(origin.digest() =~= expected);}
}
}
