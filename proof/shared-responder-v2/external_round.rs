//! Pair a returned handshake write with the two separately held service continuations.
#[cfg(verus_keep_ghost)] use super::bound;
use super::external_write_return;
use confined_boundary::{composition::Handler,effects::{self,Io,measured_prelude::owned},noise_nk as nk,server};
use issued_outputs::{issuer_mailbox::issuer_replies::classified_reply::deferred_delivery::{ExternalWrite,Recorded},
    opaque_challenger::RecordSlot,opaque_record_service::RawPacket,opaque_service_comparison as records,
    public_second_writer::Phase};
use vstd::prelude::*;

verus! {
pub struct Exchange<'r,K:nk::Primitives,H:Handler,J:Handler,I:Recorded>{
    pub io:I, pub handshake:Vec<u8>,
    pub application:Option<(owned::RecordStreamReport<'static,RawPacket<K>,J>,owned::ServiceStreamReport<'r,K,H>)>,
}

/// The comparison harness shares host returns, while each application reader consumes its own stream.
pub fn exchange<'r,S:server::Primitives<Handshake=nk::Handshake<K>>,K:nk::Primitives,H:Handler,J:Handler,
    I:Recorded,A:Io,B:Io>(source:ExternalWrite<'r,S,K,H>,slot:&mut RecordSlot<K,J>,ctx:usize,first:&[u8;48],
    io:I,app_ctx:usize,middle_input:&mut A,measured_input:&mut B)->(out:Exchange<'r,K,H,J,I>)
    requires ({
        let w=source.source();let c=old(slot).slot().cursor();
        &&& source.context()==ctx && ctx==w.address().0 && *first==w.first() && w.flight().len()==48
        &&& owned::source_record::<S,K,H>(w.original(),w.worker(),w.first(),w.flight())
        &&& bound(*old(slot),ctx,*first,w.flight(),w.worker().channel()) && c.phase()==Phase::Header && c.offset()==0
        &&& old(slot).installed().limits()==w.worker().limits()
        &&& w.worker().producer().ready() && old(slot).installed().handler().ready()
    }),
    ensures ({
        let w=source.source();let bytes=out.handshake@;let have=out.application.is_some();
        &&& owned::flight_return(io.log(),out.io.log(),bytes,w.flight(),48,have)
        &&& out.io.observed()==io.observed()+bytes && bytes==effects::frame(w.flight()).take(bytes.len() as int)
        &&& final(slot).slot().cursor().offset()==bytes.len()
        &&& final(slot).slot().cursor().phase()==if have{Phase::Taken}else{Phase::Failed}
        &&& !have ==> *final(middle_input)==*old(middle_input) && *final(measured_input)==*old(measured_input)
        &&& out.application matches Some((a,b)) ==> ({
            let x=records::middle(a);let y=records::measured(b);
            &&& records::comparison(x,y)
            &&& final(middle_input).observed()==old(middle_input).observed()+x.prefix
            &&& final(measured_input).observed()==old(measured_input).observed()+y.prefix
            &&& final(middle_input).received()==old(middle_input).received()+x.input
            &&& final(measured_input).received()==old(measured_input).received()+y.input
        })
    }),
{
    let returned=external_write_return::paired(source,slot,ctx,first,io);
    let application=match (returned.raw,returned.service) {
        (Some(raw),Some(done))=>Some(records::compare(raw,done,app_ctx,middle_input,measured_input)),
        _=>None,
    };
    Exchange{io:returned.io,handshake:returned.bytes,application}
}

}
