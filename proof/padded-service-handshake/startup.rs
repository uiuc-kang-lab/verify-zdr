//! Qualified core of the padded service startup from its first framed read to its second flight.
use vstd::prelude::*;
use confined_boundary::{effects::{self,Io},noise_nk::{Handshake,Primitives}};
#[cfg(verus_keep_ghost)]
use confined_boundary::{composition::Transport,handshake::Endpoint};
use crate::{issued,server};
#[cfg(verus_keep_ghost)]
use crate::{preimage,offer};

verus! {
pub open spec fn origin<P:Primitives,S:server::Primitives<Handshake=Handshake<P>>>(
    state:issued::Ready<P>,fields:&[[u8;32];4],q:u32,r:u32,
    nonce:[u8;32],bytes:Seq<u8>,
    prior_in:Seq<u8>,after_in:Seq<u8>,prior_out:Seq<u8>,after_out:Seq<u8>)->bool {
    let channel=state.transport();
    let transcript=channel.transcript();
    &&& transcript.len()==2 && transcript[0].len()==48 && transcript[1].len()==48
    &&& after_in==(prior_in+effects::frame(nonce@))+effects::frame(transcript[0])
    &&& after_out==(prior_out+effects::frame(bytes))+effects::frame(transcript[1])
    &&& offer::valid(bytes) && channel.endpoint()==Endpoint::Server
    &&& channel.sent().len()==0 && channel.received().len()==0
    &&& state.request_limit()==q && state.response_limit()==r
    &&& bytes.subrange(4,36)==channel.session().key@
    &&& bytes.subrange(36,68)==fields@[0]@ && bytes.subrange(68,100)==fields@[1]@
    &&& bytes.subrange(100,132)==fields@[2]@ && bytes.subrange(132,164)==fields@[3]@
    &&& offer::word(bytes,164)==q && offer::word(bytes,168)==r
    &&& fields@[3]==S::digest(preimage::configuration_input(q,r))
    &&& channel.session().binding==S::digest(preimage::binding_input(&nonce,&channel.session().key,
            &S::digest(preimage::deployment_input(fields))))
    &&& S::issued(bytes.subrange(176,bytes.len() as int),channel.session().binding)
}

pub fn startup<P:Primitives,S:server::Primitives<Handshake=Handshake<P>>,I:Io>(
    io:&mut I,primitives:&mut S,deployment:&[[u8;32];4],q:u32,r:u32,max_offer:usize)
    ->(ready:Option<issued::Ready<P>>)
    ensures ready matches Some(state) ==> exists|nonce:[u8;32],bytes:Seq<u8>|
        #[trigger] origin::<P,S>(state,deployment,q,r,nonce,bytes,
            old(io).received(),final(io).received(),old(io).observed(),final(io).observed()),
{
    // CHECKED_SERVICE_STARTUP
    proof {
        assert(origin::<P,S>(ready,deployment,q,r,nonce,offer@,old(io).received(),io.received(),
            old(io).observed(),io.observed()));
    }
    Some(ready)
}
}
