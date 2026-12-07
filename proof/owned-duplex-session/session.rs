use vstd::prelude::*;
use core::marker::PhantomData;
use crate::{attested_client_session as session, client, composition::{Handler,Transport}, duplex_response as duplex,
    effects::{self,Emission,Hash,Io,ServerTransport},handshake,monitored_client_session as monitored,
    monitored_session_owner as identified,monitored_signing_callback as audit,nitro_client::{Authority,Initiator},
    offer_qualification::AWS,offer_verifier_queries::Query, online_signing_adapter::{self as online,RawOracle},
    owned_decision::{self as decision,Cut}, policy, preimage, receipt_gate as gate,receipt_owner_signing as owner,
    receipt_registry_law as law,server,signing_key_identity::{self as key,Keys}, signing_registry as registry,Completion};

verus! {
// This projection of a live oracle state is the external issuer-history
// boundary. The application never gets to supply or search a history cut.
pub trait IssuerHistory:RawOracle { spec fn issuer_rows(&self)->Seq<identified::Row>; }

pub struct Streams {pub tx:Seq<u8>,pub sent:Seq<u8>,pub rx:Seq<u8>,pub received:Seq<u8>}
pub open spec fn streams<I:Io>(before:&I,after:&I)->Streams {
    Streams{tx:before.observed(),sent:after.observed(),rx:before.received(),received:after.received()}
}
pub struct Request<O:IssuerHistory> {
    pub policy:Seq<u8>, pub nonce:[u8;32], pub body:Seq<u8>, pub bytes:Streams, pub cut:Cut<O>,
}
pub struct ClientSuccess<'a,'p,A:Authority,N:Initiator,D:Hash,O:IssuerHistory> {
    capability:monitored::Authorized<'a,A,N>, data:Ghost<Request<O>>, port:Ghost<audit::Port<'p,Keys,O>>, digest:PhantomData<D>,
}
pub struct ServiceData<P:server::Primitives,H:Handler> {
    pub e:duplex::Exchange<ServerTransport<P>>, pub before:H, pub after:H, pub bytes:Streams,
    pub maximum:u32, pub deployment:[[u8;32];4],
}
pub struct ServiceSuccess<P:server::Primitives,H:Handler> {
    report:effects::Report<Result<(),effects::Error>,ServerTransport<P>>, data:Ghost<ServiceData<P,H>>,
}

pub open spec fn supported<A:Authority,O:IssuerHistory>(a:&A,c:Cut<O>)->bool {
    let t=identified::observed(a,c.oracle.issuer_rows());
    let pos=identified::positions(t,c.start,c.log.len());
    &&& audit::verifications(t)==audit::verifications(c.trace)
    &&& registry::enrolled(owner::events(c.oracle.issuer_rows()),pos[0],key::identity(c.log[0].check.key))
}

// All five alternatives use the issuer snapshot taken on this successful
// approval. In particular the monitor alternative has an earlier concrete row.
pub open spec fn exception<A:Authority,N:Initiator,O:IssuerHistory>(a:&A,c:Cut<O>,nonce:[u8;32],approval:client::Approval)->bool {
    let rows=c.oracle.issuer_rows();let es=owner::events(rows);let epochs=owner::epochs(rows,rows.len() as int);
    let t=identified::observed(a,rows);let pos=identified::positions(t,c.start,c.log.len());
    let calls=owner::checks(c.log);let report=calls.last();let checked=pos.last();
    ||| gate::bad_binding(|b| N::digest(b),epochs,nonce,approval)
    ||| gate::reused_key(epochs,nonce,approval)
    ||| (t[checked]==audit::event(online::project::<Keys>(c.log.last())) &&
         registry::issued(es,checked,identified::id()(report.key),report.message) &&
         !(exists|j:int| j<checked && #[trigger] owner::explains::<Seq<u8>,A,N>(rows,identified::id(),report,j)))
    ||| exists|i:int| #[trigger] registry::enrollment_gap(identified::id(),es,pos,calls,i)
    ||| exists|j:int| #[trigger] registry::missing_at(a,identified::id(),es,j)
}

impl<'a,'p,A:Authority,N:Initiator,D:Hash,O:IssuerHistory> ClientSuccess<'a,'p,A,N,D,O> {
    pub closed spec fn at_port(&self)->audit::Port<'p,Keys,O> {self.port@}
    pub closed spec fn request(&self)->Request<O> {self.data@}
    pub closed spec fn history(&self)->session::History<A,session::Channel<A,N>> {self.capability.history()}
    pub closed spec fn output(&self)->Seq<u8> {self.capability.payload()}
    pub open spec fn valid(&self)->bool {
        let r=self.request();let h=self.history();let c=r.cut;let b=r.bytes;
        &&& session::delivered::<A,N,D>(h,r.policy,&r.nonce,r.body,self.output(),b.tx,b.sent,b.rx,b.received)
        &&& monitored::session_approval::<A,N>(h.origin,&r.nonce,c.now,c.log)
        &&& self.at_port().joined(c.log) && c==decision::at(&self.at_port(),c.log,c.now)
    }
    pub fn into_output(self)->(output:crate::stdout::CompleteBody<'a>)
        ensures output.payload()==self.output(),
    {self.capability.into_body()}
}

pub fn authorize<'a,'p,A:Authority,N:Initiator,I:Io,D:Hash,O:IssuerHistory>(
    authority:A,noise:N,io:&mut I,raw:&[u8],nonce:&[u8;32],body:&[u8],offered:&mut[u8],record:&mut[u8],
    encrypted:&mut[u8],incoming:&mut[u8],plain:&'a mut[u8],port:&mut audit::Port<'p,Keys,O>)
    ->(r:Option<ClientSuccess<'a,'p,A,N,D,O>>)
    requires A::trust_root()==AWS@,old(port).joined(Seq::empty()),online::aligned::<A,Keys,O>(&authority),
    ensures r matches Some(c) ==> c.valid() && c.history().origin.authority==authority &&
        c.request().body==body@ && c.request().nonce==*nonce && c.request().policy==raw@ &&
        c.request().bytes==streams(old(io),final(io)) && c.at_port()==*final(port) && c.request().cut.oracle==final(port).oracle,
{
    let mut log=Ghost(Seq::<Query>::empty());let mut time=Ghost(0u64);
    let mut mark=Ghost(None::<Cut<O>>);
    let capability=monitored::authorize_at_decision::<A,N,I,D,Keys,O>(authority,noise,io,raw,nonce,body,
        offered,record,encrypted,incoming,plain,&mut log,&mut time,port,&mut mark)?;
    let ghost c=mark@->Some_0;
    let data=Ghost(Request{policy:raw@,nonce:*nonce,body:body@,bytes:streams(old(io),io),cut:c});
    Some(ClientSuccess{capability,data,port:Ghost(*port),digest:PhantomData})
}

impl<P:server::Primitives,H:Handler> ServiceSuccess<P,H> {
    pub closed spec fn data(&self)->ServiceData<P,H> {self.data@}
    pub closed spec fn succeeded(&self)->bool {self.report.result is Ok}
    pub closed spec fn events(&self)->Seq<Emission<ServerTransport<P>>> {self.report.events@}
    pub open spec fn valid(&self)->bool {
        let s=self.data();let e=s.e;let b=s.bytes;let ev=self.events();
        &&& self.succeeded()
        &&& duplex::observed::<P,H>(e,&s.before,&s.after,s.maximum,b.tx,b.sent,b.rx,b.received)
        &&& e.deployment==s.deployment && ev.len()==3 && ev[2] is Encrypted &&
            e.transport==ev[2]->Encrypted_before && e.response==ev[2]->Encrypted_plaintext &&
            e.offer==ev[0].bytes() && e.response_cipher==ev[2].bytes()
    }
}
pub fn serve<I:Io,P:server::Primitives,H:Handler>(io:&mut I,p:&mut P,handler:&mut H,deployment:&[[u8;32];4],
    request_limit:u32,response_limit:u32,offer:&mut[u8],incoming:&mut[u8],request:&mut[u8],response:&mut[u8],encrypted:&mut[u8])
    ->(r:Option<ServiceSuccess<P,H>>)
    requires old(handler).ready(),
    ensures r matches Some(s) ==> s.valid() && s.data().before==*old(handler) && s.data().after==*final(handler) &&
        s.data().bytes==streams(old(io),final(io)) && s.data().deployment==*deployment && s.data().maximum==response_limit,
{
    let report=effects::serve(io,p,handler,deployment,request_limit,response_limit,offer,incoming,request,response,encrypted);
    if report.result.is_err() {return None;}
    let ghost ev=report.events@;
    let ghost e=choose|e:duplex::Exchange<ServerTransport<P>>|
        e.deployment==*deployment && ev.len()==3 && ev[2] is Encrypted && e.transport==ev[2]->Encrypted_before &&
        e.response==ev[2]->Encrypted_plaintext && e.offer==ev[0].bytes() && e.response_cipher==ev[2].bytes() &&
        #[trigger] duplex::observed::<P,H>(e,old(handler),handler,response_limit,old(io).observed(),io.observed(),old(io).received(),io.received());
    let data=Ghost(ServiceData{e,before:*old(handler),after:*handler,bytes:streams(old(io),io),maximum:response_limit,deployment:*deployment});
    Some(ServiceSuccess{report,data})
}

pub open spec fn relayed(c:Streams,s:Streams)->bool {
    c.sent.skip(c.tx.len() as int)==s.received.skip(s.rx.len() as int) &&
    c.received.skip(c.rx.len() as int)==s.sent.skip(s.tx.len() as int)
}
pub open spec fn owns_transport<T:Transport>(epochs:Seq<gate::Epoch>,i:int,e:duplex::Exchange<T>,measurement:Seq<u8>)->bool {
    &&& 0<=i<epochs.len() && epochs[i].key@==e.transport.session().key@
    &&& epochs[i].challenge@==e.challenge@ && epochs[i].measurement==measurement
    &&& forall|j:int| 0<=j<4 ==> #[trigger] epochs[i].deployment@[j]@==e.deployment@[j]@
    &&& forall|k:int| 0<=k<epochs.len() && #[trigger] epochs[k].key@==e.transport.session().key@ ==> k==i
}

pub proof fn transfer_epoch<T:Transport>(epochs:Seq<gate::Epoch>,nonce:[u8;32],
        approval:client::Approval,e:duplex::Exchange<T>)
    requires gate::good_owner(epochs,nonce,approval),e.challenge==nonce,
        e.transport.session().key==approval.key,e.deployment==approval.deployment,
    ensures exists|i:int| #[trigger] owns_transport(epochs,i,e,approval.claims.measurement@),
{
    let i=choose|i:int| 0<=i<epochs.len() && #[trigger] gate::owner(epochs[i],nonce,approval) &&
        forall|j:int| 0<=j<epochs.len() && #[trigger] epochs[j].key@==approval.key@ ==> j==i;
    assert(owns_transport(epochs,i,e,approval.claims.measurement@));
}

// The only inputs are the returned endpoint capabilities. The relay and
// directional primitive conditions below refer to their exact byte segments
// and first traffic records, without selecting another approval or service call.
pub proof fn completed<'a,'p,A:Authority,N:Initiator,D:Hash,O:IssuerHistory,P:server::Primitives,H:Handler>(
    c:&ClientSuccess<'a,'p,A,N,D,O>,s:&ServiceSuccess<P,H>)
    requires c.valid(),s.valid(),relayed(c.request().bytes,s.data().bytes),
        N::digest(preimage::deployment_input(&s.data().e.deployment))==P::digest(preimage::deployment_input(&s.data().e.deployment)),
        N::digest(preimage::binding_input(&c.request().nonce,&c.history().origin.approved.key,
                &P::digest(preimage::deployment_input(&s.data().e.deployment))))==
            P::digest(preimage::binding_input(&c.request().nonce,&c.history().origin.approved.key,
                &P::digest(preimage::deployment_input(&s.data().e.deployment)))),
        handshake::matching(c.history().send,s.data().e.transport) ==>
            duplex::compatible(c.history().send,s.data().e.transport,s.data().e.request_cipher),
        handshake::matching(c.history().receive,s.data().e.transport) ==>
            duplex::compatible(s.data().e.transport,c.history().receive,s.data().e.response_cipher),
    ensures ({
        let h=c.history();let r=c.request();let d=s.data();let e=d.e;
        let rows=r.cut.oracle.issuer_rows();let epochs=owner::epochs(rows,rows.len() as int);
        &&& handshake::matching(h.send,e.transport) && handshake::matching(h.receive,e.transport)
        &&& e.challenge==r.nonce && e.offer==h.origin.offer && e.deployment==h.origin.approved.deployment
        &&& e.transport.session().key==h.origin.approved.key && e.transport.session().binding==h.origin.approved.binding
        &&& P::issued(e.offer.skip(176),e.transport.session().binding)
        &&& e.request_cipher==h.encrypted_request && e.request==h.request && e.request.skip(9)==r.body
        &&& e.response_cipher==h.encrypted_response && e.response==h.response
        &&& e.response_cipher==s.events()[2].bytes() && e.response==s.events()[2]->Encrypted_plaintext
        &&& e.receipt==h.receipt && e.receipt==D::digest(e.response_cipher)@ && e.receipt==P::digest(e.response_cipher)@
        &&& d.after.calls()==d.before.calls().push((r.body,e.produced,e.completion)) && d.before.allowed(r.body,e.produced,e.completion)
        &&& e.completion is Complete && e.completion->Complete_0==c.output().len() && c.output()==e.produced.take(c.output().len() as int)
        &&& monitored::session_approval::<A,N>(h.origin,&r.nonce,r.cut.now,r.cut.log)
        &&& supported(&h.origin.authority,r.cut) ==> (
            (exists|i:int| #[trigger] owns_transport(epochs,i,e,h.origin.approved.claims.measurement@)) ||
            exception::<A,N,O>(&h.origin.authority,r.cut,r.nonce,h.origin.approved))
    }),
{
    let h=c.history();let r=c.request();let d=s.data();let e=d.e;let a=h.origin.approved;
    let rows=r.cut.oracle.issuer_rows();let epochs=owner::epochs(rows,rows.len() as int);
    duplex::completed::<A,N,D,P,H>(h,e,r.policy,&r.nonce,r.body,c.output(),&d.before,&d.after,d.maximum,
        r.bytes.tx,r.bytes.sent,r.bytes.rx,r.bytes.received,d.bytes.tx,d.bytes.sent,d.bytes.rx,d.bytes.received);
    if supported(&h.origin.authority,r.cut) {
        let p=c.at_port();
        let expected=policy::Policy{platform:b"aws-nitro-enclaves-v1",
            measurement:&h.origin.decoded.measurement,deployment:&h.origin.decoded.deployment};
        assert(identified::faithful(&h.origin.authority,&p,rows));
        assert(identified::root_seen(&h.origin.authority,&p,rows,r.cut.log));
        identified::issuer_owner::<A,N,O>(&h.origin.authority,&p,expected,h.origin.offer,&r.nonce,
            a,r.cut.now,r.cut.log,rows);
        law::monitor_projection(&h.origin.authority,identified::id(),owner::events(rows));
        registry::table_correspondence(&h.origin.authority,identified::id(),owner::events(rows));
        assert(gate::good_owner(epochs,r.nonce,a) || exception::<A,N,O>(&h.origin.authority,r.cut,r.nonce,a));
        if gate::good_owner(epochs,r.nonce,a) {
            transfer_epoch(epochs,r.nonce,a,e);
        }
    }
}
}
