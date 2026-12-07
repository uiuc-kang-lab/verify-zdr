use vstd::prelude::*;
use crate::{active_record_exchange::{self as active,Record}, composition::{Handler,Transport}, effects::Hash,
    interrupted_service_response::ServiceReturn, nitro_client::{Authority,Initiator},noise_nk::{self as nk,Channel,Primitives},
    owned_duplex_session::{ClientSuccess,IssuerHistory},packet_events::{self as cv,Event,Fields,Query,Site},server,
    source_transport_handoff::Pair};

verus! {

pub enum Step {ClientSend,ClientOpen,ServiceOpen,ServiceSend,Other(Event)}
pub struct Observation {
    pub steps:Seq<Step>, pub client_send:int, pub client_open:int, pub service_open:int, pub service_send:int,
}
pub open spec fn scheduled(o:Observation,reached:bool)->bool {
    &&& 0<=o.client_send<o.client_open<o.steps.len()
    &&& reached ==> 0<=o.service_open<o.service_send<o.steps.len()
    &&& forall|i:int| 0<=i<o.steps.len() ==> {
        let step=#[trigger] o.steps[i];
        &&& (step is ClientSend)==(i==o.client_send)
        &&& (step is ClientOpen)==(i==o.client_open)
        &&& (step is ServiceOpen)==(reached && i==o.service_open)
        &&& (step is ServiceSend)==(reached && i==o.service_send)
    }
}

// The selected ARM protocol sends empty handshake payloads. Each first flight
// carries the 32-byte public value followed by the encrypted empty payload.
pub open spec fn fields<P:Primitives>(ch:Channel<P>,r:Record,client_side:bool)->Fields {
    let first=ch.transcript()[0];let second=ch.transcript()[1];
    Fields{static_key:ch.session().key@,prologue:ch.session().binding@,
        ei:first.take(32),payload1:Seq::empty(),payload1_enc:first.skip(32),
        er:second.take(32),payload2:Seq::empty(),payload2_enc:second.skip(32),
        t1:if client_side {ch.send_key()} else {ch.receive_key()},
        t2:if client_side {ch.receive_key()} else {ch.send_key()},
        counter:0,ciphertext:r.ciphertext,plaintext:r.plaintext}
}

pub struct Packets {pub request:Fields,pub answer:Fields,pub opened:Fields,pub sent:Fields}

pub open spec fn packets<C:Primitives,S:Primitives,A:Authority,N:Initiator<Handshake=nk::Handshake<C>>,
    D:Hash,O:IssuerHistory,P:server::Primitives<Handshake=nk::Handshake<S>>,H:Handler>(
    c:&ClientSuccess<A,N,D,O>,s:&ServiceReturn<P,H>)->Packets {
    let h=c.history();let e=active::attempt(s).exchange;
    let cl=active::client_records(c);let sr=active::service_records(e);
    Packets{request:fields(h.send,cl.outbound,true),answer:fields(h.send,cl.inbound,true),
        opened:fields(e.transport,sr.inbound,false),sent:fields(e.transport,sr.outbound,false)}
}

pub open spec fn project(p:Packets,step:Step)->Event {
    match step {
        Step::ClientSend=>Event{site:Site::SendI,fields:p.request,receipt:None},
        Step::ClientOpen=>Event{site:Site::ReceiveI,fields:p.answer,receipt:None},
        Step::ServiceOpen=>Event{site:Site::ReceiveR,fields:p.opened,receipt:None},
        Step::ServiceSend=>Event{site:Site::SendR,fields:p.sent,receipt:None},
        Step::Other(e)=>e,
    }
}
pub open spec fn history(p:Packets,o:Observation)->Seq<Event> {
    Seq::new(o.steps.len(),|i:int| project(p,o.steps[i]))
}

pub open spec fn other_send(o:Observation,q:Query,reception:Fields,j:int)->bool {
    &&& 0<=j<o.steps.len() && o.steps[j] is Other
    &&& cv::sender(q,o.steps[j]->Other_0) && o.steps[j]->Other_0.fields==reception
}

pub open spec fn different(p:Packets,reached:bool)->bool {
    !reached || p.answer.ciphertext!=p.sent.ciphertext || p.opened.ciphertext!=p.request.ciphertext
}

pub open spec fn other(p:Packets,o:Observation,reached:bool)->bool {
    ||| ((!reached || p.answer.ciphertext!=p.sent.ciphertext)
        && exists|j:int| #[trigger] other_send(o,Query::InitiatorReceives,p.answer,j))
    ||| (reached && p.opened.ciphertext!=p.request.ciphertext
        && exists|j:int| #[trigger] other_send(o,Query::ResponderReceives,p.opened,j))
}

pub proof fn origin(p:Packets,o:Observation,reached:bool,q:Query,fd:spec_fn(Seq<u8>)->Seq<u8>)
    requires scheduled(o,reached), cv::counts(q,history(p,o),fd), q!=Query::Receipt,
        q==Query::InitiatorReceives ==> !reached || p.answer.ciphertext!=p.sent.ciphertext,
        q==Query::ResponderReceives ==> reached && p.opened.ciphertext!=p.request.ciphertext,
    ensures other(p,o,reached),
{
    let es=history(p,o);
    let i=if q==Query::InitiatorReceives {o.client_open} else {o.service_open};
    assert(es[i]==project(p,o.steps[i]));
    let j=cv::whole(q,es,i,fd);
    assert(es[j]==project(p,o.steps[j]));
    let f=if q==Query::InitiatorReceives {p.answer} else {p.opened};
    match o.steps[j] { Step::Other(_)=>{}, _=>{} }
    assert(other_send(o,q,f,j));
}

// No FIFO or equality of the delivered application messages is required.
// The condition is deliberately on whole-run event counts; an occurrence
// elsewhere in the run can explain a count without being a causal origin.
pub proof fn application<C:Primitives,S:Primitives,K:Primitives,A:Authority,N:Initiator<Handshake=nk::Handshake<C>>,
    D:Hash,O:IssuerHistory,P:server::Primitives<Handshake=nk::Handshake<S>>,H:Handler>(
    c:&ClientSuccess<A,N,D,O>,s:&ServiceReturn<P,H>,pair:&Pair<K>,o:Observation,
    game:Seq<Event>,fd:spec_fn(Seq<u8>)->Seq<u8>,
)
    requires c.valid(),s.valid(),s.represents_report(),pair.valid(),active::paired(c,s,pair),active::providers(c,s),
        scheduled(o,s.data().events.len()==3),
    ensures (s.data().events.len()==3 && active::handler(c,s,active::attempt(s))) ==
            !different(packets(c,s),s.data().events.len()==3),
        ({
        let a=active::attempt(s);let p=packets(c,s);let reached=s.data().events.len()==3;
        ||| (reached && active::handler(c,s,a))
        ||| history(p,o)!=game
        ||| other(p,o,reached)
        ||| !cv::counts(Query::InitiatorReceives,game,fd)
        ||| !cv::counts(Query::ResponderReceives,game,fd)
    }),
{
    active::authorized(c,s,pair);
    let p=packets(c,s);let reached=s.data().events.len()==3;let a=active::attempt(s);
    if !(reached && active::handler(c,s,a)) && history(p,o)==game
        && cv::counts(Query::InitiatorReceives,game,fd) && cv::counts(Query::ResponderReceives,game,fd) {
        if !reached || p.answer.ciphertext!=p.sent.ciphertext {
            origin(p,o,reached,Query::InitiatorReceives,fd);
        } else {
            origin(p,o,reached,Query::ResponderReceives,fd);
        }
    }
}

}
