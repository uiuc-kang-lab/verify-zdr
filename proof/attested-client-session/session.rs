use vstd::prelude::*;
use vstd::slice::slice_subrange;
use crate::{attestation_acceptance as att,attestation_document as doc,attestation_parser as cose,
    attestation_path as path,client,composition::Transport,effects::{self,Hash,Io},handshake,
    nitro_client::{self,Attested,Authority,Initiator},offer_policy_fields::Decoded,
    offer_qualification::AWS,packaged_offer as packed,policy,preimage,records,stdout};
use crate::client::Primitives;
verus! {
pub const ID:[u8;8]=[0u8,0,0,0,0,0,0,0];
pub type Channel<A,N> = effects::ClientTransport<Attested<A,N>>;

// All fields of this history are erased. The native executable keeps its existing
// Claims, Established and Awaiting representations.
pub struct Origin<A:Authority> {
    pub authority:A,pub approved:client::Approval,pub decoded:Decoded,pub offer:Seq<u8>,
}
pub struct History<A:Authority,T:Transport> {
    pub origin:Origin<A>,pub send:T,pub receive:T,
    pub request:Seq<u8>,pub encrypted_request:Seq<u8>,
    pub encrypted_response:Seq<u8>,pub response:Seq<u8>,pub receipt:Seq<u8>,
}

#[verifier::opaque]
pub open spec fn signed<A:Authority,N:Initiator>(h:Origin<A>,nonce:&[u8;32])->bool {
    let a=h.approved;
    let t=a.claims.verification_second@;
    &&& h.authority.clock_result(t)
    &&& exists|e:cose::Envelope,v:doc::ParsedClaims,key:Seq<u8>|
        cose::original_fields(h.offer.skip(176),e) && att::parsed(e.payload@,v) && att::fresh(v.timestamp,t)
        && v.cabundle@.len()>0 && v.cabundle@[0]@==AWS@
        && path::certified(&h.authority,AWS@,v.certificate@,v.cabundle@.map(|i:int,b:&[u8]|b@),t,key)
        && crate::p384_signature::point_encoding(key) && crate::p384_signature::valid(e.signature@)
        && h.authority.signature_valid(key,A::sha384(doc::signing_bytes(e.protected@,e.payload@)),e.signature@)
        && v.report_data==a.binding && a.binding==N::digest(preimage::binding_input(nonce,&a.key,
                                                            &N::digest(preimage::deployment_input(&h.decoded.deployment))))
        && A::sha256(att::measurement_bytes(v.pcrs))==h.decoded.measurement
        && (v.pcrs==h.decoded.pcrs || att::measurement_bytes(v.pcrs)!=att::measurement_bytes(h.decoded.pcrs))
}

#[verifier::opaque]
pub open spec fn authentic<A:Authority,N:Initiator>(o:Origin<A>,raw:Seq<u8>,nonce:&[u8;32])->bool {
    let a=o.approved;
    &&& packed::selected::<A>(raw,o.decoded)
    &&& a.key@==o.offer.subrange(4,36) && a.deployment==o.decoded.deployment
    &&& client::approval_matches::<Attested<A,N>>(policy::Policy{
        platform:b"aws-nitro-enclaves-v1",measurement:&o.decoded.measurement,deployment:&o.decoded.deployment},o.offer,nonce,a)
    &&& signed::<A,N>(o,nonce)
}

pub open spec fn delivered<A:Authority,N:Initiator,D:Hash>(h:History<A,Channel<A,N>>,
       raw:Seq<u8>,nonce:&[u8;32],body:Seq<u8>,payload:Seq<u8>,
       tx:Seq<u8>,tx_final:Seq<u8>,rx:Seq<u8>,rx_final:Seq<u8>)->bool {
    let a=h.origin.approved;let start=h.send;let next=h.receive;
    &&& authentic::<A,N>(h.origin,raw,nonce)
    &&& start.session()==(handshake::Session{key:a.key,binding:a.binding}) && start.endpoint()==handshake::Endpoint::Client
    &&& start.transcript().len()==2 && start.received().len()==0 && start.sent().len()==0
    &&& next.session()==start.session() && next.transcript()==start.transcript() && next.endpoint()==start.endpoint()
    &&& next.received()==start.received() && next.sent()==start.sent().push(h.request)
    &&& start.outgoing(h.encrypted_request,h.request) && next.incoming(h.encrypted_response)==Some(h.response)
    &&& records::request_valid(h.request,a.max_request as usize)
    &&& h.request.subrange(1,9)==ID@ && h.request.skip(9)==body
    &&& records::response_valid(h.response,ID@,a.max_response as usize)
    &&& h.response[9]==0 && payload==h.response.skip(10)
    &&& h.receipt==D::digest(h.encrypted_response)@
    &&& tx_final==(((tx+effects::frame(nonce@))+effects::frame(start.transcript()[0]))+
                        effects::frame(h.encrypted_request))+effects::frame(h.receipt)
    &&& rx_final==((rx+effects::frame(h.origin.offer))+effects::frame(start.transcript()[1]))+effects::frame(h.encrypted_response)
}

proof fn signed_session<A:Authority,N:Initiator>(h:Origin<A>,init:Attested<A,N>,nonce:&[u8;32])
    requires A::trust_root()==AWS@,
        init.authority==h.authority, init.at_call(h.offer.skip(176),h.approved.claims),
        client::approval_matches::<Attested<A,N>>(policy::Policy{platform:b"aws-nitro-enclaves-v1",
            measurement:&h.decoded.measurement,deployment:&h.decoded.deployment},h.offer,nonce,h.approved),
        h.decoded.measurement==A::sha256(att::measurement_bytes(h.decoded.pcrs)),
    ensures signed::<A,N>(h,nonce),
{
    let authority=h.authority;let a=h.approved;let decoded=h.decoded;let wire=h.offer;
        let t=a.claims.verification_second@;
        let out=choose|out:att::Accepted| #[trigger] att::authenticated(&authority,A::trust_root(),wire.skip(176),t,&out)
            && nitro_client::maps(&out,a.claims);
        let (e,v,key)=choose|e:cose::Envelope,v:doc::ParsedClaims,key:Seq<u8>|
            cose::original_fields(wire.skip(176),e) && att::parsed(e.payload@,v) && att::fresh(v.timestamp,t)
            && path::certified(&authority,A::trust_root(),v.certificate@,v.cabundle@.map(|i:int,b:&[u8]|b@),t,key)
            && crate::p384_signature::point_encoding(key) && crate::p384_signature::valid(e.signature@)
            && authority.signature_valid(key,A::sha384(doc::signing_bytes(e.protected@,e.payload@)),e.signature@)
            && out.measurement()==A::sha256(att::measurement_bytes(v.pcrs)) && out.report_data()==v.report_data;
        assert(v.cabundle@.len()>0 && v.cabundle@[0]@==AWS@);
        assert(a.deployment@ =~= decoded.deployment@);
        assert(out.measurement()==decoded.measurement && out.report_data()==a.binding);
        crate::offer_qualification::pcr_injective(v.pcrs,decoded.pcrs);
        reveal(signed);
        assert(signed::<A,N>(h,nonce));
}

struct Connected<A:Authority,N:Initiator>{
    state:client::Established<Channel<A,N>>, source:Ghost<Origin<A>>,
}
fn connect<A:Authority,N:Initiator,I:Io>(authority:A,noise:N,io:&mut I,raw:&[u8],nonce:&[u8;32],offered:&mut[u8])
    ->(r:Option<Connected<A,N>>)
    requires A::trust_root()==AWS@,
    ensures r matches Some(c) ==> {
        let start=c.state.transport();
        &&& c.state.valid() && c.state.approval()==c.source@.approved && c.source@.authority==authority
        &&& authentic::<A,N>(c.source@,raw@,nonce)
        &&& start.transcript().len()==2 && start.session()==(handshake::Session{key:c.source@.approved.key,binding:c.source@.approved.binding})
        &&& start.endpoint()==handshake::Endpoint::Client && start.sent().len()==0 && start.received().len()==0
        &&& final(io).observed()==(old(io).observed()+effects::frame(nonce@))+effects::frame(start.transcript()[0])
        &&& final(io).received()==(old(io).received()+effects::frame(c.source@.offer))+effects::frame(start.transcript()[1])
        &&& final(io).flushed()==old(io).flushed().push(old(io).observed()+effects::frame(nonce@)).push(final(io).observed())
    },
{
    let decoded=packed::unpack(&authority,raw)?;
    let expected=policy::Policy{platform:b"aws-nitro-enclaves-v1",measurement:&decoded.measurement,deployment:&decoded.deployment};
    let mut engines=Attested{authority,noise};
    let ghost init=engines;
    let connected=effects::connect(io,&mut engines,expected,nonce,offered);
    let Ok(session)=connected.result else {return None;};
    let ghost a=session.approval();
    let ghost length=choose|n:int| 176<=n<=offered@.len()
        && client::approval_matches::<Attested<A,N>>(expected,#[trigger] offered@.take(n),nonce,a)
        && init.at_call(offered@.take(n).skip(176),a.claims)
        && io.received()==(old(io).received()+effects::frame(offered@.take(n)))+effects::frame(session.transport().transcript()[1]);
    let ghost wire=offered@.take(length);
    proof { session.endpoint_binding();session.initial_counters(); }
    let ghost send=session.transport();
    assert(send.transcript().len()==2);
    assert(io.observed()==(old(io).observed()+effects::frame(nonce@))+effects::frame(send.transcript()[0]));
    let ghost source=Origin{authority,approved:a,decoded,offer:wire};
    proof {
        signed_session::<A,N>(source,init,nonce);
        assert(a.deployment@ =~= decoded.deployment@);
        assert(a.deployment =~= decoded.deployment);
        assert(a.key@==wire.subrange(4,36));
        assert(packed::selected::<A>(raw@,decoded));
        assert(client::approval_matches::<Attested<A,N>>(expected,wire,nonce,a));
        assert(signed::<A,N>(source,nonce));
        reveal(authentic);
        assert(authentic::<A,N>(source,raw@,nonce));
    }
    Some(Connected{state:session,source:Ghost(source)})
}

// No public constructor for the authority to write these bytes to the sink.
pub struct Authorized<'a,A:Authority,N:Initiator> {
    output:stdout::CompleteBody<'a>, log:Ghost<History<A,Channel<A,N>>>,
}
impl<'a,A:Authority,N:Initiator> Authorized<'a,A,N> {
    pub closed spec fn history(&self)->History<A,Channel<A,N>> {self.log@}
    pub closed spec fn payload(&self)->Seq<u8> {self.output.payload()}
    pub fn into_body(self)->(output:stdout::CompleteBody<'a>)
        ensures output.payload()==self.payload(),
    { self.output }
}

#[verifier::spinoff_prover]
pub fn authorize<'a,A:Authority,N:Initiator,I:Io,D:Hash>(authority:A,noise:N,io:&mut I,raw:&[u8],
    nonce:&[u8;32],body:&[u8],offered:&mut[u8],record:&mut[u8],encrypted:&mut[u8],
    incoming:&mut[u8],plain:&'a mut[u8])->(r:Option<Authorized<'a,A,N>>)
    requires A::trust_root()==AWS@,
    ensures r matches Some(v) ==> delivered::<A,N,D>(v.history(),raw@,nonce,body@,v.payload(),
                            old(io).observed(),final(io).observed(),old(io).received(),final(io).received())
        && v.history().origin.authority==authority
        && final(io).flushed()==old(io).flushed()
            .push(old(io).observed()+effects::frame(nonce@))
            .push((old(io).observed()+effects::frame(nonce@))+effects::frame(v.history().send.transcript()[0]))
            .push(((old(io).observed()+effects::frame(nonce@))+effects::frame(v.history().send.transcript()[0]))+effects::frame(v.history().encrypted_request))
            .push(final(io).observed()),
{
    let c=connect(authority,noise,io,raw,nonce,offered)?;
    let ghost origin=c.source@;
    let session=c.state;
    let ghost a=origin.approved;
    let ghost send=session.transport();
    let ghost tx=io.observed();let ghost rx=io.received();
    let (limit,_)=session.limits();
    if body.len()>limit as usize {return None;}
    let answer=effects::request::<_,_,D>(io,session,&ID,body,record,encrypted,incoming,plain);
    let Ok((code,n))=answer.result else {return None;};
    let slice=slice_subrange(plain,10,n);
    let output=stdout::authorize(code==0,slice)?;
    let ghost request=answer.events@[0]->Encrypted_plaintext;
    let ghost encrypted_request=answer.events@[0].bytes();
    let ghost encrypted_response=incoming@.take(n+16);
    let ghost response=plain@.take(n as int);
    let ghost receive=choose|t:Channel<A,N>| t.session()==send.session() && t.transcript()==send.transcript()
        && t.endpoint()==send.endpoint() && t.sent()==send.sent().push(request) && t.received()==send.received()
        && #[trigger] t.incoming(encrypted_response)==Some(response);
    let ghost h=History{origin,send,receive,request,encrypted_request,
                        encrypted_response,response,receipt:answer.events@[1].bytes()};
    proof {
        assert(request.skip(9) =~= body@);
        assert(response.skip(10) =~= slice@);
        assert(answer.events@[0].permitted());
        assert(send.session()==(handshake::Session{key:a.key,binding:a.binding}));
        assert(send.outgoing(encrypted_request,request));
        assert(request.subrange(1,9)==ID@);
        assert(records::response_valid(response,ID@,a.max_response as usize));
        assert(response[9]==0);
        assert(output.payload()==response.skip(10));
        assert(io.observed()==(tx+effects::frame(encrypted_request))+effects::frame(h.receipt));
        assert(io.received()==rx+effects::frame(h.encrypted_response));
        assert(delivered::<A,N,D>(h,raw@,nonce,body@,output.payload(),
                    old(io).observed(),io.observed(),old(io).received(),io.received()));
    }
    Some(Authorized{output,log:Ghost(h)})
}
}
