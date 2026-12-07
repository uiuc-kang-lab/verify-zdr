//! Checked deployment → fresh key → exact binding → responder → evidence/offer.
use alloc::vec::Vec;
use vstd::prelude::*;
use crate::{handshake,offer,preimage,same_digest};
use crate::handshake::Crypto;
#[cfg(verus_keep_ghost)]
use crate::composition::Transport;
verus! {
pub trait Primitives {
    type Private;
    type Handshake:Crypto;
    spec fn keypair(private:Self::Private, public:[u8;32])->bool;
    spec fn digest(input:Seq<u8>)->[u8;32];
    spec fn issued(evidence:Seq<u8>,binding:[u8;32])->bool;
    fn generate(&mut self)->(pair:Option<(Self::Private,[u8;32])>)
        ensures match pair { Some((k,p))=>Self::keypair(k,p),None=>true },
    ;
    fn sha256(input:&[u8])->(digest:[u8;32])
        ensures digest==Self::digest(input@),
    ;
    fn build_responder(&mut self,private:Self::Private,key:&[u8;32],binding:&[u8;32])
        ->(state:Option<Self::Handshake>)
        requires Self::keypair(private,*key),
        ensures match state { Some(s)=>s.session()==(handshake::Session {key:*key,binding:*binding})
            && s.endpoint()==handshake::Endpoint::Server && s.stage()==0 && s.transcript()==Seq::<Seq<u8>>::empty(),None=>true },
    ;
    fn evidence(&mut self,binding:&[u8;32])->(evidence:Option<Vec<u8>>)
        ensures match evidence { Some(e)=>Self::issued(e@,*binding),None=>true },
    ;
}

// The binding is public metadata retained for verification projections.
#[allow(dead_code)]
pub struct Started<H:Crypto> {
    state:H,
    key:[u8;32],
    binding:[u8;32],
    deployment:[[u8;32];4],
    request:u32,
    response:u32,
    evidence:Vec<u8>,
}
impl<H:Crypto> Started<H> {
    pub closed spec fn valid(&self)->bool {
        self.state.session()==self.session() && self.state.endpoint()==handshake::Endpoint::Server
            && self.state.stage()==0 && self.state.transcript()==Seq::<Seq<u8>>::empty() && 0<self.evidence@.len()<=offer::MAX_EVIDENCE
    }
    pub closed spec fn session(&self)->handshake::Session { handshake::Session {key:self.key,binding:self.binding} }
    pub closed spec fn request_limit(&self)->u32 { self.request }
    pub closed spec fn response_limit(&self)->u32 { self.response }
    pub closed spec fn length(&self)->nat { 176+self.evidence@.len() }
    pub closed spec fn encoded(&self,bytes:Seq<u8>)->bool {
        &&& offer::valid(bytes)
        &&& self.key@==bytes.subrange(4,36)
        &&& self.deployment@[0]@==bytes.subrange(36,68)
        &&& self.deployment@[1]@==bytes.subrange(68,100)
        &&& self.deployment@[2]@==bytes.subrange(100,132)
        &&& self.deployment@[3]@==bytes.subrange(132,164)
        &&& self.request==offer::word(bytes,164)
        &&& self.response==offer::word(bytes,168)
        &&& self.evidence@==bytes.subrange(176,bytes.len() as int)
    }
    pub fn offer_length(&self)->(n:usize)
        requires self.valid(),
        ensures n==self.length(),176<n<=176+offer::MAX_EVIDENCE,
    { 176+self.evidence.len() }
    pub fn encode(&self,bytes:&mut[u8])->(ok:bool)
        requires self.valid(),
        ensures final(bytes)@.len()==old(bytes)@.len(),
            ok<==>(old(bytes)@.len()==self.length()),ok ==> self.encoded(final(bytes)@),
            ok ==> offer::valid(final(bytes)@),
    {
        offer::encode(bytes,offer::Offer {key:self.key,deployment:self.deployment,
            max_request:self.request,max_response:self.response,evidence:self.evidence.as_slice()})
    }
    pub fn finish(self,first:&[u8],second:&mut[u8;48])->(result:Option<(H::Transport,u32,u32)>)
        requires self.valid(),
        ensures match result { Some((t,q,r))=>t.session()==self.session()
            && t.endpoint()==handshake::Endpoint::Server && q==self.request_limit()
            && r==self.response_limit() && t.transcript()==seq![first@,final(second)@]
            && t.sent()==Seq::<Seq<u8>>::empty() && t.received()==Seq::<Seq<u8>>::empty(),None=>true },
    {
        match handshake::finish_server(self.state,first,second) {
            Some(t)=>Some((t,self.request,self.response)),None=>None,
        }
    }
}

pub closed spec fn bound<P:Primitives>(started:Started<P::Handshake>,challenge:&[u8;32],
    deployment:&[[u8;32];4],request:u32,response:u32)->bool {
    &&& started.valid()
    &&& started.deployment==*deployment && started.request==request && started.response==response
    &&& deployment@[3]==P::digest(preimage::configuration_input(request,response))
    &&& started.binding==P::digest(preimage::binding_input(challenge,&started.key,
        &P::digest(preimage::deployment_input(deployment))))
    &&& P::issued(started.evidence@,started.binding)
}

/// Public projection linking the exact encoded offer to the responder session.
pub proof fn offered_binding<P:Primitives>(started:Started<P::Handshake>,challenge:&[u8;32],
    deployment:&[[u8;32];4],request:u32,response:u32,encoded:Seq<u8>)
    requires bound::<P>(started,challenge,deployment,request,response),started.encoded(encoded),
    ensures started.session().key@==encoded.subrange(4,36),
        P::issued(encoded.subrange(176,encoded.len() as int),started.session().binding),
        started.session().binding==P::digest(preimage::binding_input(challenge,&started.session().key,
            &P::digest(preimage::deployment_input(deployment)))),
{}

pub fn start<P:Primitives>(primitives:&mut P,challenge:&[u8;32],deployment:&[[u8;32];4],
    request:u32,response:u32)->(result:Option<Started<P::Handshake>>)
    ensures match result { Some(s)=>s.valid() && bound::<P>(s,challenge,deployment,request,response)
        && s.request_limit()==request && s.response_limit()==response,None=>true },
{
    if !offer::valid_limits(request,response) { return None; }
    let config=P::sha256(&preimage::configuration(request,response));
    if !same_digest(&config,&deployment[3]) { return None; }
    let (private,key)=match primitives.generate() { Some(p)=>p,None=>return None };
    let identity=P::sha256(&preimage::deployment(deployment));
    let binding=P::sha256(&preimage::binding(challenge,&key,&identity));
    let state=match primitives.build_responder(private,&key,&binding) { Some(s)=>s,None=>return None };
    let evidence=match primitives.evidence(&binding) { Some(e)=>e,None=>return None };
    if evidence.len()==0 || evidence.len()>offer::MAX_EVIDENCE { return None; }
    proof {
        assert(deployment@[3]==P::digest(preimage::configuration_input(request,response)));
        assert(binding==P::digest(preimage::binding_input(challenge,&key,
            &P::digest(preimage::deployment_input(deployment)))));
    }
    Some(Started {state,key,binding,deployment:*deployment,request,response,evidence})
}
}

verus! {
/// The encoded model field belongs to the deployment used for this issued offer.
pub proof fn offered_model_digest<P:Primitives>(started:Started<P::Handshake>,challenge:&[u8;32],
    deployment:&[[u8;32];4],request:u32,response:u32,encoded:Seq<u8>)
    requires bound::<P>(started,challenge,deployment,request,response), started.encoded(encoded),
    ensures encoded.subrange(68,100)==deployment@[1]@,
{}
}
