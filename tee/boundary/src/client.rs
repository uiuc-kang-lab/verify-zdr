//! Checked offer → authenticated claims → exact policy → bound Noise initiation.
//! Only PKI verification, SHA-256 and Noise initiation are primitive contracts.
use alloc::vec::Vec;
use vstd::prelude::*;
use crate::{offer, policy, preimage, same_digest, handshake, composition};
#[cfg(verus_keep_ghost)]
use crate::records;
use crate::handshake::Crypto;
use crate::composition::{Transport,Failure};

verus! {
pub struct Claims {
    pub platform: Vec<u8>,
    pub measurement: Vec<u8>,
    pub debug: bool,
    pub application_enclave: bool,
    pub tcb: policy::Tcb,
    pub binding: [u8; 32],
}

/// Proof snapshot of the actual checked offer and authenticated claims. It is
/// preserved through completed transport and request release, without storing
/// application secrets or retaining a live verifier in the executable client.
pub struct Approval {
    pub key:[u8;32], pub binding:[u8;32], pub deployment:[[u8;32];4],
    pub max_request:u32, pub max_response:u32, pub claims:Claims,
}

pub trait Primitives {
    type Handshake: Crypto;
    spec fn authenticated(evidence: Seq<u8>, claims: Claims) -> bool;
    spec fn digest(input: Seq<u8>) -> [u8; 32];

    fn verify_evidence(&mut self, evidence: &[u8]) -> (claims: Option<Claims>)
        ensures match claims { Some(c) => Self::authenticated(evidence@, c), None => true },
    ;
    fn sha256(input: &[u8]) -> (digest: [u8; 32])
        ensures digest == Self::digest(input@),
    ;
    fn build_initiator(&mut self, key: &[u8; 32], binding: &[u8; 32])
        -> (state: Option<Self::Handshake>)
        ensures match state { Some(s) => s.session() == (handshake::Session { key:*key,binding:*binding })
            && s.endpoint() == handshake::Endpoint::Client && s.stage() == 0 && s.transcript()==Seq::<Seq<u8>>::empty(), None => true },
    ;
}

// Public evidence metadata retained for the verification projections.
#[allow(dead_code)]
pub struct Accepted<H:Crypto> {
    state: H,
    key: [u8; 32],
    binding: [u8; 32],
    deployment: [[u8; 32]; 4],
    max_request: u32,
    max_response: u32,
    claims: Claims,
}
impl<H:Crypto> Accepted<H> {
    pub closed spec fn approval(&self)->Approval {
        Approval { key:self.key,binding:self.binding,deployment:self.deployment,
            max_request:self.max_request,max_response:self.max_response,claims:self.claims }
    }
    pub closed spec fn state(&self) -> H { self.state }
    pub closed spec fn request_limit(&self) -> u32 { self.max_request }
    pub closed spec fn response_limit(&self) -> u32 { self.max_response }
    pub closed spec fn valid(&self) -> bool {
        self.state.session() == (handshake::Session {key:self.key,binding:self.binding})
            && self.state.endpoint() == handshake::Endpoint::Client && self.state.stage() == 1
            && self.state.transcript().len()==1
            && 0<self.max_request<=offer::MAX_APPLICATION && 0<self.max_response<=offer::MAX_APPLICATION
    }
    pub closed spec fn first(&self) -> Seq<u8> { self.state.transcript()[0] }
    pub closed spec fn session(&self) -> handshake::Session { handshake::Session {key:self.key,binding:self.binding} }
    /// Consumes a checked offer and completes Noise before exposing transport.
    pub fn finish(self, second:&[u8]) -> (result:Option<Established<H::Transport>>)
        requires self.valid(),
        ensures match result { Some(c) => c.valid() && c.approval()==self.approval()
            && c.transport().session() == self.session()
            && c.transport().transcript()==seq![self.first(),second@], None => true },
    {
        let ghost approval=self.approval();
        match handshake::finish_client(self.state,second) {
            Some(t) => Some(Established { state:t,max_request:self.max_request,
                max_response:self.max_response,approval:Ghost(approval) }), None => None,
        }
    }
}

/// No public constructor, extraction of the transport, Clone or reset. Only a
/// checked approved handshake can create this one-request application capability.
pub struct Established<T:Transport> {
    state:T, max_request:u32, max_response:u32, approval:Ghost<Approval>,
}
pub struct Awaiting<T:Transport> {
    state:T, max_request:u32, max_response:u32, id:[u8;8], approval:Ghost<Approval>,
}
impl<T:Transport> Established<T> {
    pub closed spec fn approval(&self)->Approval { self.approval@ }
    pub closed spec fn transport(&self)->T { self.state }
    pub closed spec fn valid(&self)->bool {
        self.state.session()==(handshake::Session { key:self.approval@.key,binding:self.approval@.binding })
            && self.state.endpoint()==handshake::Endpoint::Client && self.state.transcript().len()==2
            && self.state.sent().len()==0 && self.state.received().len()==0
            && self.max_request==self.approval@.max_request && self.max_response==self.approval@.max_response
            && 0<self.max_request<=offer::MAX_APPLICATION && 0<self.max_response<=offer::MAX_APPLICATION
    }
    pub proof fn endpoint_binding(&self)
        requires self.valid(),
        ensures self.transport().session()==(handshake::Session {key:self.approval().key,binding:self.approval().binding}),
            self.transport().endpoint()==handshake::Endpoint::Client,
    {}
    pub fn limits(&self)->(result:(u32,u32))
        requires self.valid(),
        ensures result==(self.approval().max_request,self.approval().max_response),
            0<result.0<=offer::MAX_APPLICATION,0<result.1<=offer::MAX_APPLICATION,
    { (self.max_request,self.max_response) }

    pub fn request(mut self,id:&[u8;8],body:&[u8],record:&mut[u8],ciphertext:&mut[u8])
        ->(result:Result<(Awaiting<T>,usize),Failure>)
        requires self.valid(),
        ensures final(record).len()==old(record).len(),final(ciphertext).len()==old(ciphertext).len(),
            match result { Ok((a,n))=>a.valid() && a.approval()==self.approval() && a.request_id()==id@
                && a.transport().session()==self.transport().session()
                && a.transport().transcript()==self.transport().transcript()
                && n==25+body.len() && n<=final(ciphertext).len()
                && records::request_valid(final(record)@,self.approval().max_request as usize)
                && final(record)@.subrange(1,9)==id@
                && final(record)@.subrange(9,final(record).len() as int)==body@
                && self.transport().outgoing(final(ciphertext)@.take(n as int),final(record)@),Err(_)=>true },
    {
        let n=match composition::send_request(&mut self.state,id,body,record,ciphertext,self.max_request as usize) {
            Ok(n)=>n,Err(e)=>return Err(e),
        };
        Ok((Awaiting { state:self.state,max_request:self.max_request,max_response:self.max_response,
            id:*id,approval:self.approval },n))
    }
}
impl<T:Transport> Awaiting<T> {
    pub closed spec fn approval(&self)->Approval { self.approval@ }
    pub closed spec fn transport(&self)->T { self.state }
    pub closed spec fn request_id(&self)->Seq<u8> { self.id@ }
    pub closed spec fn valid(&self)->bool {
        self.state.session()==(handshake::Session { key:self.approval@.key,binding:self.approval@.binding })
            && self.state.endpoint()==handshake::Endpoint::Client && self.state.transcript().len()==2
            && self.state.sent().len()==1 && self.state.received().len()==0
            && self.max_request==self.approval@.max_request && self.max_response==self.approval@.max_response
            && 0<self.max_request<=offer::MAX_APPLICATION && 0<self.max_response<=offer::MAX_APPLICATION
    }
    pub fn limits(&self)->(result:(u32,u32))
        requires self.valid(),
        ensures result==(self.approval().max_request,self.approval().max_response),
            0<result.0<=offer::MAX_APPLICATION,0<result.1<=offer::MAX_APPLICATION,
    { (self.max_request,self.max_response) }
    pub fn finish(mut self,ciphertext:&[u8],plaintext:&mut[u8])->(result:Result<u8,Failure>)
        requires self.valid(),
        ensures final(plaintext).len()==old(plaintext).len(),
            match result { Ok(code)=>self.transport().incoming(ciphertext@)==Some(final(plaintext)@)
                && records::response_valid(final(plaintext)@,self.request_id(),self.approval().max_response as usize)
                && code==final(plaintext)@[9] && (code!=0 ==> final(plaintext).len()==10),Err(_)=>true },
    {
        composition::receive_response(&mut self.state,ciphertext,&self.id,plaintext,self.max_response as usize)
    }
}

pub open spec fn approved_claims(expected: policy::Policy, deployment: &[[u8;32];4],
    claims: Claims, binding: &[u8;32]) -> bool {
    &&& expected.platform@.len() > 0 && expected.measurement@.len() > 0
    &&& claims.platform@.len() > 0 && claims.measurement@.len() > 0
    &&& expected.platform@ == claims.platform@
    &&& expected.measurement@ == claims.measurement@
    &&& !claims.debug
    &&& if expected.platform@ == b"aws-nitro-enclaves-v1"@ { claims.tcb is AwsManaged }
        else { claims.application_enclave && claims.tcb is UpToDate }
    &&& (forall|i: int| 0 <= i < 4 ==> #[trigger] deployment@[i] == expected.deployment@[i])
    &&& claims.binding@ == binding@
}

pub open spec fn approval_matches<P:Primitives>(expected:policy::Policy,encoded:Seq<u8>,
    nonce:&[u8;32],approval:Approval)->bool {
    &&& offer::valid(encoded)
    &&& approval.key@ == encoded.subrange(4, 36)
    &&& approval.deployment@[0]@ == encoded.subrange(36, 68)
    &&& approval.deployment@[1]@ == encoded.subrange(68, 100)
    &&& approval.deployment@[2]@ == encoded.subrange(100, 132)
    &&& approval.deployment@[3]@ == encoded.subrange(132, 164)
    &&& approval.max_request == offer::word(encoded, 164)
    &&& approval.max_response == offer::word(encoded, 168)
    &&& 0 < approval.max_request <= offer::MAX_APPLICATION
    &&& 0 < approval.max_response <= offer::MAX_APPLICATION
    &&& approval.deployment@[3] == P::digest(preimage::configuration_input(approval.max_request, approval.max_response))
    &&& approval.binding == P::digest(preimage::binding_input(nonce, &approval.key,
        &P::digest(preimage::deployment_input(&approval.deployment))))
    &&& P::authenticated(encoded.subrange(176, encoded.len() as int), approval.claims)
    &&& approved_claims(expected, &approval.deployment, approval.claims, &approval.binding)
}

pub closed spec fn accepted<P: Primitives>(expected: policy::Policy, encoded: Seq<u8>,
    nonce: &[u8;32], result: Accepted<P::Handshake>, first: Seq<u8>) -> bool {
    approval_matches::<P>(expected,encoded,nonce,result.approval()) && result.valid() && result.first()==first
}

/// Public projection of the checked approval theorem for composition.
pub proof fn accepted_binding<P:Primitives>(expected:policy::Policy,encoded:Seq<u8>,nonce:&[u8;32],
    result:Accepted<P::Handshake>,first:Seq<u8>)
    requires accepted::<P>(expected,encoded,nonce,result,first),
    ensures approval_matches::<P>(expected,encoded,nonce,result.approval()),
        result.session().key@==encoded.subrange(4,36),
        result.session().binding==P::digest(preimage::binding_input(nonce,&result.session().key,
            &P::digest(preimage::deployment_input(expected.deployment)))),
{
    assert(result.deployment@ =~= expected.deployment@);
}

pub fn approve<P: Primitives>(primitives: &mut P, expected: policy::Policy,
    nonce: &[u8;32], encoded: &[u8], first: &mut [u8;48]) -> (result: Option<Accepted<P::Handshake>>)
    ensures match result { Some(r) => r.valid() && accepted::<P>(expected, encoded@, nonce, r, final(first)@), None => true },
{
    let offer = match offer::decode(encoded) { Some(o) => o, None => return None };
    if !offer::valid_limits(offer.max_request, offer.max_response) { return None; }
    let config_input = preimage::configuration(offer.max_request, offer.max_response);
    let configuration = P::sha256(&config_input);
    if !same_digest(&configuration, &offer.deployment[3]) { return None; }
    let deployment_input = preimage::deployment(&offer.deployment);
    let deployment = P::sha256(&deployment_input);
    let binding_input = preimage::binding(nonce, &offer.key, &deployment);
    let binding = P::sha256(&binding_input);
    let claims = match primitives.verify_evidence(offer.evidence) { Some(c) => c, None => return None };
    let result = policy::check(expected, &offer.deployment, policy::Evidence {
        platform: claims.platform.as_slice(), measurement: claims.measurement.as_slice(),
        debug: claims.debug, application_enclave: claims.application_enclave,
        tcb: claims.tcb, binding: &claims.binding,
    }, &binding);
    if result.is_err() { return None; }
    proof { assert(approved_claims(expected, &offer.deployment, claims, &binding)); }
    let state = match primitives.build_initiator(&offer.key, &binding) {
        Some(s) => s, None => return None,
    };
    let state = match handshake::initiate(state, first) { Some(s) => s, None => return None };
    proof {
        assert(offer.deployment@[3] == P::digest(preimage::configuration_input(offer.max_request, offer.max_response)));
        assert(binding == P::digest(preimage::binding_input(nonce, &offer.key,
            &P::digest(preimage::deployment_input(&offer.deployment)))));
        assert(P::authenticated(encoded@.subrange(176, encoded@.len() as int), claims));

    }
    Some(Accepted { state, key: offer.key, binding, deployment: offer.deployment,
        max_request: offer.max_request, max_response: offer.max_response, claims })
}
}
