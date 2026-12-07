use alloc::{vec, vec::Vec};
use vstd::prelude::*;
use crate::source_transport_handoff::{Pair,Phase};
use crate::{composition::Transport, handshake::{self, Crypto}, noise_nk as nk, server};

verus! {

/// The service retains its live responder while the host delivers the offer.
pub struct Issued<K:nk::Primitives> {
    started:server::Started<nk::Handshake<K>>,
    offer:Vec<u8>,
}

impl<K:nk::Primitives> Issued<K> {
    pub closed spec fn valid(&self)->bool { self.started.valid() && self.started.encoded(self.offer@) }
    pub closed spec fn session(&self)->handshake::Session { self.started.session() }
    pub closed spec fn body(&self)->Seq<u8> { self.offer@ }

    pub fn bytes(&self)->(bytes:&[u8]) ensures bytes@==self.body(),
    { &self.offer }

    pub fn issue<S:server::Primitives<Handshake=nk::Handshake<K>>>(service:&mut S,nonce:&[u8;32],
        deployment:&[[u8;32];4],request:u32,response:u32)->(out:Option<Self>)
        ensures out matches Some(x) ==> x.valid() && crate::offer::valid(x.body())
            && x.session().key@==x.body().subrange(4,36)
            && S::issued(x.body().skip(176),x.session().binding)
            && x.session().binding==S::digest(crate::preimage::binding_input(nonce,&x.session().key,
                &S::digest(crate::preimage::deployment_input(deployment)))),
    {
        let started=server::start(service,nonce,deployment,request,response)?;
        let mut offer=vec![0u8;started.offer_length()];
        if !started.encode(&mut offer) { return None; }
        proof { server::offered_binding::<S>(started,nonce,deployment,request,response,offer@); }
        Some(Self {started,offer})
    }

    pub fn respond(self,first:&[u8],second:&mut[u8;48])->(out:Option<nk::Channel<K>>)
        requires self.valid(),
        ensures out matches Some(s) ==> nk::issued_split(s) && s.session()==self.session()
            && s.endpoint()==handshake::Endpoint::Server
            && s.transcript()==seq![first@,final(second)@]
            && !s.failed() && !s.send_used() && !s.receive_used(),
    {
        let (s,_,_)=self.started.finish(first,second)?;
        Some(s)
    }
}

/// Consumes the scheduler's pending initiator and the issuer's completed responder.
pub fn finish<K:nk::Primitives>(pending:nk::Handshake<K>,service:nk::Channel<K>,second:&[u8])
    ->(out:Option<(nk::Channel<K>,nk::Channel<K>)>)
    requires nk::dh_agreement::<K>(),pending.endpoint()==handshake::Endpoint::Client,
        pending.stage()==1, pending.session()==service.session(),service.endpoint()==handshake::Endpoint::Server,
        nk::issued_split(service),service.transcript()==pending.transcript().push(second@),
        !service.failed() && !service.send_used() && !service.receive_used(),
    ensures out matches Some((c,s)) ==> s==service && handshake::matching(c,s)
        && !c.failed() && !c.send_used() && !c.receive_used()
        && c.send_key()==s.receive_key() && c.receive_key()==s.send_key(),
{
    let c=handshake::finish_client(pending,second)?;
    proof { nk::matching_keys(c,service); }
    Some((c,service))
}

/// Initialize the existing send/open state machine with the channels returned by this handshake.
pub fn traffic<K:nk::Primitives>(pending:nk::Handshake<K>,service:nk::Channel<K>,second:&[u8])
    ->(out:Option<Pair<K>>)
    requires nk::dh_agreement::<K>(),pending.endpoint()==handshake::Endpoint::Client,
        pending.stage()==1, pending.session()==service.session(),service.endpoint()==handshake::Endpoint::Server,
        nk::issued_split(service),service.transcript()==pending.transcript().push(second@),
        !service.failed() && !service.send_used() && !service.receive_used(),
    ensures out matches Some(pair) ==> pair.valid() && pair.stage()==Phase::Request &&
        pair.server()==service && pair.client().session()==pending.session() &&
        pair.client().transcript()==pending.transcript().push(second@),
{
    let (c,s)=finish(pending,service,second)?;
    Some(Pair::from_issued(c,s))
}

}
