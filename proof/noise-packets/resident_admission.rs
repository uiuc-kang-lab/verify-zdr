// The application owner consumes an actual resident pair only after matching
// the original book entries. The caller supplies no endpoint, key or transcript.
use confined_boundary::noise_nk::{Channel as ResidentChannel, Primitives as ResidentPrimitives};
use confined_boundary::source_transport_handoff::pool::{Pool as ResidentPool, Resident};
use confined_boundary::freshness::Nonces;

verus! {
pub fn admit_resident<G:TrafficOracle,B:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>(
    s:Scheduler<G,B,H>, pool:&mut ResidentPool<X>, attempt:usize, context:usize,
    handler:A, id:[u8;8], max_request:usize, max_response:usize,
)->(r:Result<PrivateOwner<G,B,H,ResidentChannel<X>,ResidentChannel<X>,A>,Scheduler<G,B,H>>)
where G::Reply:SecondReply,
    requires s.valid(), old(pool).valid(), handler.ready(),
    ensures final(pool).valid(),
        match r {
            Err(back) => back==s && final(pool).rows()==old(pool).rows(),
            Ok(ticket) => {
                let p=ticket.view();
                let c=p.receiver(); let server=p.endpoint().crypto();
                &&& attempt<old(pool).rows().len()
                &&& old(pool).rows()[attempt as int] matches Resident::Application(pair)
                    && pair.client()==c && pair.server()==server
                &&& final(pool).rows()==old(pool).rows().update(attempt as int,Resident::Closed)
                &&& p.valid() && !p.released() && p.pending().is_none()
                &&& p.id()==id@ && p.attempt_id()==attempt && p.endpoint().id()==context
                &&& p.request_limit()==max_request && p.limit()==max_response
                &&& p.applications()==s.applications()
                &&& s.protected_context(attempt)==context && s.joins(attempt,context,c.transcript())
                &&& confined_boundary::handshake::matching(c,server)
                &&& c.send_key()==server.receive_key() && server.send_key()==c.receive_key()
                &&& c.send_counter()==0 && c.receive_counter()==0
                &&& server.send_counter()==0 && server.receive_counter()==0
            },
        },
{
    let Some(pair)=pool.fresh_ref(attempt) else {return Err(s);};
    let (cc,sc)=pair.borrow_channels();
    if !s.joins_endpoints(attempt,context,cc,sc) { return Err(s); }
    /* SCHEDULER_READINESS */
    let pair=pool.take_ready(attempt).unwrap();
    let (client,service)=pair.into_channels();
    /* VERIFIED_OWNER_CONSTRUCTION */
}
}
