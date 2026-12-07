use vstd::prelude::*;
use crate::{composition::{Handler,Transport}, effects::{self,Error,Io,ServerTransport}, server,
    interrupted_service_response as service};
#[cfg(verus_keep_ghost)]
use crate::{effects::{Emission,PublicKind}, records, handshake,
    noise_nk::{self as nk,Primitives}, traffic, interrupted_client_frames as frames, duplex_response as duplex,
    active_record_exchange as active,
    source_transport_handoff::Pair};

verus! {

/// The open's plaintext is exactly the prefix returned by Transport::open,
/// even when it is shorter than the scratch buffer or fails record parsing.
pub struct Opening<T:Transport> {
    pub transport:T,
    pub ciphertext:Seq<u8>,
    pub plaintext:Seq<u8>,
    pub challenge:[u8;32],
    pub end:Seq<u8>,
}

/// Both channel values are sampled around the single composition call. They
/// let downstream callers tell a successful open from a missing observation,
/// including when the plaintext was invalid and no handler ran.
pub struct Observation<T:Transport> {
    pub channels:Option<(T,T)>,
    pub opening:Option<Opening<T>>,
}

pub open spec fn coherent<T:Transport>(seen:Observation<T>) -> bool {
    match seen.channels {
        None => seen.opening is None,
        Some((before,after)) => {
            &&& seen.opening.is_some() == (before.received()!=after.received())
            &&& seen.opening matches Some(o) ==> (o.transport==before
                && after.received()==before.received().push(o.plaintext))
        }
    }
}

/// Capture depends only on the two sampled transport states, independent of
/// subsequent record parsing, handler admission and response sealing.
pub proof fn sample<T:Transport>(before:T,after:T,cipher:Seq<u8>,challenge:[u8;32],end:Seq<u8>)
    -> (out:Observation<T>)
    requires before.received()!=after.received() ==>
        after.received()==before.received().push(after.received().last()),
    ensures coherent(out),out.channels==Some((before,after)),
        out.opening matches Some(o) ==> (o.transport==before && o.plaintext==after.received().last()
            && o.challenge==challenge && o.end==end && o.ciphertext==cipher),
{
    let opening=if before.received()!=after.received() {
        Some(Opening{transport:before,ciphertext:cipher,plaintext:after.received().last(),challenge,end})
    } else { None };
    Observation{channels:Some((before,after)),opening}
}

pub open spec fn transition<T:Transport,H:Handler>(before:&T,after:&T,old_h:&H,new_h:&H,
    packet:Seq<u8>,capacity:nat,maximum:usize,result:Result<usize,crate::composition::Failure>) -> bool {
    let changed = before.received()!=after.received();
    let plain = after.received().last();
    let called = old_h.calls()!=new_h.calls();
    &&& !changed ==> !called && result is Err
    &&& called ==> (exists|p:Seq<u8>,k:crate::Completion|
        new_h.calls()==old_h.calls().push((plain.skip(9),p,k))
        && #[trigger] old_h.allowed(plain.skip(9),p,k))
    &&& changed ==> (
        before.incoming(packet)==Some(plain) && plain.len()<=capacity
        && after.received()==before.received().push(plain)
        && (called == (plain.len()==capacity && records::request_valid(plain,maximum)))
    )
}

pub open spec fn cut<T:Transport>(o:Opening<T>,base:Seq<u8>) -> Seq<u8> {
    ((base+effects::frame(o.challenge@))+effects::frame(o.transport.transcript()[0]))+effects::frame(o.ciphertext)
}

/// Facts established immediately after the single request-processing call.
/// They survive later response writes and receipt reads.
pub open spec fn origin<P:server::Primitives,H:Handler>(o:Opening<ServerTransport<P>>,
    offer:Seq<u8>,second:Seq<u8>,before:&H,after:&H,base:Seq<u8>,input:Seq<u8>,
    deployment:&[[u8;32];4],maximum:u32,response_limit:u32) -> bool {
    let t=o.transport;
    let n=o.ciphertext.len();
    let called=before.calls()!=after.calls();
    &&& effects::server_handshake_origin::<P>(offer,second,t,deployment,maximum,response_limit)
    &&& t.endpoint()==handshake::Endpoint::Server && t.received().len()==0 && t.sent().len()==0
    &&& t.transcript()[0].len()<=48
    &&& 25<=n<=maximum+25 && n<=input.len() && o.ciphertext==input.take(n as int)
    &&& t.incoming(o.ciphertext)==Some(o.plaintext) && o.plaintext.len()+16<=n
    &&& o.end==cut(o,base)
    &&& called == (o.plaintext.len()+16==n && records::request_valid(o.plaintext,maximum as usize))
    &&& called ==> (exists|p:Seq<u8>,k:crate::Completion|
        after.calls()==before.calls().push((o.plaintext.skip(9),p,k))
        && #[trigger] before.allowed(o.plaintext.skip(9),p,k))
}

pub open spec fn captured<P:server::Primitives,H:Handler>(mark:Option<Opening<ServerTransport<P>>>,
    events:Seq<Emission<ServerTransport<P>>>,result:Result<(),Error>,before:&H,after:&H,base:Seq<u8>,
    received:Seq<u8>,input:Seq<u8>,deployment:&[[u8;32];4],maximum:u32,response_limit:u32) -> bool {
    let called=before.calls()!=after.calls();
    match mark {
        None => !called && events.len()<3,
        Some(o) => {
            &&& 2<=events.len()<=3 && events[0] is Public && events[1] is Public
            &&& events[0]->Public_kind==PublicKind::Offer && events[1]->Public_kind==PublicKind::Handshake
            &&& origin::<P,H>(o,events[0].bytes(),events[1].bytes(),before,after,base,input,deployment,maximum,response_limit)
            &&& effects::prefix(o.end,received)
            &&& events.len()==2 ==> o.end==received && result is Err && result->Err_0 is Channel
            &&& events.len()==3 ==> events[2] is Encrypted && o.transport==events[2]->Encrypted_before && called
        }
    }
}

pub proof fn numerical<K:Primitives>(o:Opening<nk::Channel<K>>)
    requires o.transport.incoming(o.ciphertext)==Some(o.plaintext),
        traffic::receiving(o.transport,o.ciphertext),
    ensures traffic::open(o.transport.receive_key(),o.ciphertext)==Some(o.plaintext),
        o.ciphertext.len()==o.plaintext.len()+16,
{
    o.transport.packet_operations(o.ciphertext,o.plaintext);
    let encrypted=o.ciphertext.take(o.ciphertext.len()-16);
    assert(o.plaintext==traffic::stream(o.transport.receive_key(),encrypted));
}

pub open spec fn record<S:Primitives>(o:Opening<nk::Channel<S>>) -> active::Record {
    active::Record{key:o.transport.receive_key(),ciphertext:o.ciphertext,plaintext:o.plaintext}
}

/// The same numerical first-request record is available before and after a
/// response emission. Only the receiver's actual reached interpretation and
/// its independently established association with the chosen pair are needed.
pub proof fn paired_record<S:Primitives,K:Primitives,P:server::Primitives<Handshake=nk::Handshake<S>>,H:Handler>(
    s:&service::ServiceReturn<P,H>,seen:Observation<nk::Channel<S>>,input:Seq<u8>,maximum:u32,pair:&Pair<K>,
)
    requires s.valid(),coherent(seen),seen.opening is Some,
        captured::<P,H>(seen.opening,s.data().events,s.data().result,&s.data().before,&s.data().after,
            s.data().rx,s.data().rx_after,input,&s.data().deployment,maximum,s.data().maximum),
        pair.valid(),seen.opening->Some_0.transport.receive_key()==pair.server().receive_key(),
        traffic::receiving(seen.opening->Some_0.transport,seen.opening->Some_0.ciphertext),
    ensures active::opened(record(seen.opening->Some_0)),record(seen.opening->Some_0).key==pair.client().send_key(),
        25<=record(seen.opening->Some_0).ciphertext.len()<=maximum+25,
        (s.data().before.calls()!=s.data().after.calls())==
            records::request_valid(record(seen.opening->Some_0).plaintext,maximum as usize),
{
    pair.keys();
    numerical(seen.opening.unwrap());
}

pub proof fn extend_prefix(a:Seq<u8>,b:Seq<u8>,tail:Seq<u8>)
    requires b==a+tail,
    ensures effects::prefix(a,b),
{ assert(b.take(a.len() as int) =~= a); }


/// On a sealed response the optional recording and the previously checked
/// response attempt describe the same request, regardless of receipt outcome.
pub proof fn same_response<P:server::Primitives,H:Handler>(s:&service::ServiceReturn<P,H>,
    mark:Option<Opening<ServerTransport<P>>>,input:Seq<u8>,maximum:u32,a:service::Attempt<ServerTransport<P>>)
    requires s.valid(), service::linked::<P,H>(a,s.data()),
        captured::<P,H>(mark,s.data().events,s.data().result,&s.data().before,&s.data().after,
            s.data().rx,s.data().rx_after,input,&s.data().deployment,maximum,s.data().maximum),
    ensures mark is Some, mark->Some_0.transport==a.exchange.transport,
        mark->Some_0.ciphertext==a.exchange.request_cipher,
        mark->Some_0.plaintext==a.exchange.request, mark->Some_0.challenge==a.exchange.challenge,
{
    let o=mark.unwrap();
    let e=a.exchange;
    let d=s.data();
    let x=seq![o.challenge@,o.transport.transcript()[0],o.ciphertext];
    let y=seq![e.challenge@,e.transport.transcript()[0],e.request_cipher];
    frames::three_layout(x); frames::three_layout(y);
    let xx=duplex::pack(x); let yy=duplex::pack(y);
    let actual=d.rx_after.skip(d.rx.len() as int);
    assert(o.end =~= d.rx+xx);
    assert(actual =~= yy+a.receipt_wire);
    assert(o.end.skip(d.rx.len() as int) =~= xx);
    assert(xx =~= actual.take(xx.len() as int));
    assert(yy =~= actual.take(yy.len() as int));
    if xx.len()<=yy.len() {
        assert(actual.take(yy.len() as int).take(xx.len() as int) =~= actual.take(xx.len() as int));
        frames::frame_prefix(x,y); assert(y.take(3) =~= y);
    } else {
        assert(actual.take(xx.len() as int).take(yy.len() as int) =~= actual.take(yy.len() as int));
        frames::frame_prefix(y,x); assert(x.take(3) =~= x);
    }
    assert(x==y);
    assert(o.challenge =~= e.challenge);
}


/// The source return and the observation from its own composition call are
/// held together. Ordinary callers cannot supply an opening to this constructor.
pub struct Retained<P:server::Primitives,H:Handler> {
    service:service::ServiceReturn<P,H>,
    observed:Ghost<Observation<ServerTransport<P>>>,
    scratch:Ghost<Seq<u8>>,
    limit:Ghost<u32>,
}

impl<P:server::Primitives,H:Handler> Retained<P,H> {
    pub closed spec fn ordinary(&self)->service::ServiceReturn<P,H> {self.service}
    pub closed spec fn observation(&self)->Observation<ServerTransport<P>> {self.observed@}
    pub closed spec fn input(&self)->Seq<u8> {self.scratch@}
    pub closed spec fn request_limit(&self)->u32 {self.limit@}
    pub open spec fn valid(&self)->bool {
        let s=self.ordinary();let d=s.data();let seen=self.observation();
        &&& s.valid() && s.represents_report() && coherent(seen)
        &&& captured::<P,H>(seen.opening,d.events,d.result,&d.before,&d.after,d.rx,d.rx_after,
            self.input(),&d.deployment,self.request_limit(),d.maximum)
    }
    pub fn into_report(self)->(out:effects::Report<Result<(),Error>,ServerTransport<P>>)
        requires self.valid(),
        ensures out.result==self.ordinary().data().result,out.events@==self.ordinary().data().events,
    { self.service.into_report() }
}

pub fn serve<I:Io,P:server::Primitives,H:Handler>(io:&mut I,p:&mut P,handler:&mut H,
    deployment:&[[u8;32];4],maximum_request:u32,maximum_response:u32,
    offer:&mut[u8],incoming:&mut[u8],request:&mut[u8],response:&mut[u8],encrypted:&mut[u8])
    ->(out:Retained<P,H>)
    requires old(handler).ready(),
    ensures out.valid(),final(handler).ready(),out.input()==final(incoming)@,out.request_limit()==maximum_request,
        ({let d=out.ordinary().data();
            &&& d.before==*old(handler) && d.after==*final(handler)
            &&& d.deployment==*deployment && d.maximum==maximum_response
            &&& d.rx==old(io).received() && d.rx_after==final(io).received()
            &&& d.tx==old(io).observed() && d.tx_after==final(io).observed()
            &&& d.flushes==old(io).flushed() && d.flushes_after==final(io).flushed()
        }),
{
    let mut observed=Ghost(Observation{channels:None,opening:None});
    let service=service::serve_retaining(io,p,handler,deployment,maximum_request,maximum_response,
        offer,incoming,request,response,encrypted,&mut observed);
    Retained{service,observed,scratch:Ghost(incoming@),limit:Ghost(maximum_request)}
}
}
