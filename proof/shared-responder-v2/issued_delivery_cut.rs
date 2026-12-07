//! Synchronous private game returns and independently scheduled delivery of the second public flight.
use confined_boundary::{effects::{self, Call, Calls, measured_prelude::owned}, noise_nk as nk, offer};
use issued_inputs::Event;
use issued_outputs::{AnswerView, PrivateView, Reply, issued_public, interpret};
use issued_outputs::issuer_mailbox::issuer_replies::classified_reply::Unpublished;
use issued_outputs::prior_membership::PublicProjection;
use vstd::prelude::*;

verus! {

pub type Keys=([u8;32],[u8;32]);

pub open spec fn keys(e:Event,r:Option<Reply>)->Option<Keys> {
    match interpret(e,r).1 {Some(PrivateView::External(_,_,_,rx,tx))=>Some((rx,tx)),_=>None}
}

// Use the actual registered return, before either socket has supplied its first physical write.
pub fn registered_return<'run,K:nk::Primitives,P:PublicProjection>(
    request:Unpublished<'run,P>,peer:owned::ExternalInitiator<'run,K>)
    ->(out:Option<(Reply,[u8;32],owned::ExternalClient<'run,K>)>)
    requires request.valid(),peer.start().generated(),
    ensures out.is_some()==peer.will_complete(request.flight().id(),request.flight().key(),
            request.flight().first(),request.flight().second()),
        out matches Some((r,send,c)) ==> ({
            let f=request.flight();let e=f.event();let d=interpret(e,Some(r));
            &&& c.ready() && c.originated() && c.address()==peer.address()
            &&& d.0==AnswerView::External(f.second()@)
            &&& d.1 matches Some(PrivateView::External(a,first,second,rx,tx))
                && a==f.id() as int+1 && first==f.first()@ && second==f.second()@
                && rx@==c.local().send_key() && tx==send && tx@==c.local().receive_key()
            &&& keys(e,Some(r)).is_some()
            &&& issued_public::returned_frame(Some(r))==Some(effects::frame(f.second()@))
        }),
{
    let ghost event=request.flight().event();
    let out=request.registered(peer);
    proof {if out.is_some() {issued_public::wire(event,Some(out.unwrap().0));}}
    out
}

// A legal relay may withhold any suffix. This models only ordered forwarding on one addressed connection.
pub struct Cut {
    pub input:Event, pub raw:Option<Reply>, pub calls:Calls, pub sent:Seq<u8>,
    pub service_ok:bool, pub received:Seq<u8>,
}
// This mathematical sender view even includes the private raw return; ordinary host writes expose only their own arguments and returns.
pub type ServiceView=(Event,Option<Reply>,Calls,Seq<u8>,bool);
pub open spec fn service(c:Cut)->ServiceView {(c.input,c.raw,c.calls,c.sent,c.service_ok)}
pub open spec fn route(c:Cut,second:Seq<u8>)->bool {
    &&& second.len()==48 && interpret(c.input,c.raw).0==AnswerView::External(second)
    &&& owned::flight_return(Seq::empty(),c.calls,c.sent,second,48,c.service_ok)
    &&& owned::legal_transfers(c.calls) && owned::physical_bytes(c.calls)==c.sent
    &&& c.sent.is_prefix_of(effects::frame(second)) && c.received.is_prefix_of(c.sent)
}
pub open spec fn ready<'run,K:nk::Primitives>(c:Cut,peer:owned::ExternalInitiator<'run,K>,ctx:usize,
    key:[u8;32],first:[u8;48],second:[u8;48])->bool {
    c.received==effects::frame(second@) && peer.will_complete(ctx,key,first,second)
}
pub open spec fn routed(input:Event,raw:Option<Reply>,second:Seq<u8>,n:int,ok:bool)->Cut {
    let h=offer::word_bytes(48);let w=effects::frame(second);
    Cut{input,raw,calls:seq![Call::Write(h,h,true),Call::Write(second,second,true),Call::Flush(ok)],
        sent:w,service_ok:ok,received:w.take(n)}
}

pub proof fn current_effect(prior:Seq<(Event,Option<Reply>)>,event:Event,raw:Option<Reply>,
    ctx:u128,first:Seq<u8>,second:Seq<u8>,rx:[u8;32],tx:[u8;32])
    requires interpret(event,raw)==(AnswerView::External(second),Some(PrivateView::External(ctx,first,second,rx,tx))),
    ensures issued_outputs::effects(prior.push((event,raw)))==issued_outputs::effects(prior).push(PrivateView::External(ctx,first,second,rx,tx)),
        keys(event,raw)==Some((rx,tx)),issued_public::returned_frame(raw)==Some(effects::frame(second)),
        issued_public::body(interpret(event,raw).0)==Some(second),
{
    assert(prior.push((event,raw)).drop_last() =~= prior);
    issued_public::wire(event,raw);
}

pub open spec fn write_all_then_flush(ok:bool)->owned::FlightHost {
    |cs:Calls,q:Option<Seq<u8>>| match q {Some(b)=>(b.len(),true),None=>(0nat,ok)}
}

pub proof fn forward_cut(event:Event,raw:Option<Reply>,second:Seq<u8>,n:int,ok:bool)
    requires second.len()==48,interpret(event,raw).0==AnswerView::External(second),0<=n<=52,
    ensures route(routed(event,raw,second,n,ok),second),
        routed(event,raw,second,n,ok).received.len()==n,
        owned::follows_flight_host(routed(event,raw,second,n,ok).calls,write_all_then_flush(ok)),
        routed(event,raw,second,n,ok).sent==effects::frame(second),
        routed(event,raw,second,n,ok).calls==effects::committed(second) <==> ok,
{
    let cut=routed(event,raw,second,n,ok);
    assert(cut.calls.skip(0) =~= cut.calls);
    assert(cut.calls.take(0) =~= Seq::<Call>::empty());
    assert(cut.sent.take(n).is_prefix_of(cut.sent));
    reveal_with_fuel(owned::physical_bytes,4);
    assert forall|i:int| 0<=i<cut.calls.len() implies owned::legal_transfer(#[trigger] cut.calls[i]) by {}
    let host=write_all_then_flush(ok);
    assert forall|i:int| 0<=i<cut.calls.len() implies #[trigger] owned::write_reply(cut.calls[i])==host(cut.calls.take(i),owned::write_query(cut.calls[i])) by {}

}

// Every stopped service write can send a proper prefix or, if the final body write fails after
// transferring its whole argument, the complete frame. Receipt remains independently schedulable.
pub proof fn failed_write_cut(event:Event,raw:Option<Reply>,second:Seq<u8>,sent:int,received:int)
    requires second.len()==48,interpret(event,raw).0==AnswerView::External(second),0<=received<=sent<=52,
    ensures ({
        let header=offer::word_bytes(48);let wire=effects::frame(second);let prefix=wire.take(sent);
        let calls=if sent<=4 {seq![Call::Write(header,prefix,false)]} else {
            seq![Call::Write(header,header,true),Call::Write(second,prefix.skip(4),false)]};
        let c=Cut{input:event,raw,calls,sent:prefix,service_ok:false,received:prefix.take(received)};
        &&& route(c,second) && c.received.len()==received && c.sent.len()==sent
        &&& c.calls!=effects::committed(second) && c.calls.len()<=2
    }),
{
    let header=offer::word_bytes(48);let wire=effects::frame(second);let prefix=wire.take(sent);
    let calls=if sent<=4 {seq![Call::Write(header,prefix,false)]} else {
        seq![Call::Write(header,header,true),Call::Write(second,prefix.skip(4),false)]};
    assert(calls.skip(0) =~= calls);
    assert(calls.take(0) =~= Seq::<Call>::empty());
    assert(prefix.is_prefix_of(wire));assert(prefix.take(received).is_prefix_of(prefix));
    if sent<=4 {assert(prefix =~= header.take(sent));} else {
        assert(prefix.take(4) =~= header);
        assert(prefix.skip(4) =~= second.take(sent-4));
        assert(header+prefix.skip(4) =~= prefix);
    }
    reveal_with_fuel(owned::physical_bytes,3);
    assert forall|i:int| 0<=i<calls.len() implies owned::legal_transfer(#[trigger] calls[i]) by {}

}

// This is an identity of the raw decoder. Reachability of any two different keys for the same
// authentic packet would have to come from the experiments, not from the decoder.
pub proof fn wire_projection(event:Event,p:issued_outputs::Packet,a:[u8;32],b:[u8;32],x:[u8;32],y:[u8;32])
    requires event.port==query_driver::Input::ResponderFlight,event.address matches query_driver::Address::Session(_,1),
        event.value matches issued_inputs::Value::Peer(g,t) && g.len()==32 && t.len()==16,
        issued_outputs::authentic_frame(p),
    ensures ({
        let r=Some(Reply::Second(p,issued_outputs::Status::Leak(a,b)));
        let s=Some(Reply::Second(p,issued_outputs::Status::Leak(x,y)));
        let protected=Some(Reply::Second(p,issued_outputs::Status::Ok));
        &&& keys(event,r)==Some((a,b)) && keys(event,s)==Some((x,y)) && keys(event,protected).is_none()
        &&& interpret(event,r).0==interpret(event,s).0
        &&& issued_public::body(interpret(event,r).0)==issued_public::body(interpret(event,protected).0)
        &&& issued_public::returned_frame(r)==issued_public::returned_frame(s)
        &&& issued_public::returned_frame(r)==issued_public::returned_frame(protected)
    }),
{}

// For every proper peer prefix there is a full delivery with the same actual raw return and every
// identical sender operation. Both physical histories also exist when the final flush returned false.
pub proof fn receiver_distinction<'run,K:nk::Primitives>(event:Event,raw:Option<Reply>,peer:owned::ExternalInitiator<'run,K>,
    ctx:usize,key:[u8;32],first:[u8;48],second:[u8;48],n:int,ok:bool,strategy:spec_fn(ServiceView)->bool)
    requires interpret(event,raw).0==AnswerView::External(second@),
        interpret(event,raw).1 matches Some(PrivateView::External(address,f,s,_,_)) && address==ctx as int+1 && f==first@ && s==second@,
        peer.will_complete(ctx,key,first,second),0<=n<52,
    ensures ({
        let early=routed(event,raw,second@,n,ok);let full=routed(event,raw,second@,52,ok);
        &&& route(early,second@) && route(full,second@) && service(early)==service(full)
        &&& !ready(early,peer,ctx,key,first,second) && ready(full,peer,ctx,key,first,second)
        &&& (strategy(service(early))!=ready(early,peer,ctx,key,first,second)
            || strategy(service(full))!=ready(full,peer,ctx,key,first,second))
    }),
{
    forward_cut(event,raw,second@,n,ok);forward_cut(event,raw,second@,52,ok);
    assert(effects::frame(second@).take(52) =~= effects::frame(second@));
}

// Two external replies can be coupled on this interval if the same public service host governs
// their writes and the same downstream rule selects the received prefix. Later private actions
// and arbitrary alternate peer behavior are outside this interval.
pub proof fn same_host_and_route(a:Cut,b:Cut,second:Seq<u8>,host:owned::FlightHost,forward:spec_fn(Calls)->nat)
    requires route(a,second),route(b,second),owned::follows_flight_host(a.calls,host),owned::follows_flight_host(b.calls,host),
        forward(a.calls)<=a.sent.len(),forward(b.calls)<=b.sent.len(),
        a.received==a.sent.take(forward(a.calls) as int),b.received==b.sent.take(forward(b.calls) as int),
    ensures a.calls==b.calls,a.sent==b.sent,a.service_ok==b.service_ok,a.received==b.received,
        issued_public::returned_frame(a.raw)==issued_public::returned_frame(b.raw),
{
    owned::paired_flight_returns(second,host,a.calls,b.calls,a.sent,b.sent,a.service_ok,b.service_ok);
    issued_public::wire(a.input,a.raw);issued_public::wire(b.input,b.raw);
}

// The authorized side includes that party's lawful local state and any fixed random tape.
// Existence here is set-theoretic; it supplies neither an efficient interpreter nor new access.
pub open spec fn uniform<V>(legal:spec_fn(Cut)->bool,side:spec_fn(Cut)->V)->bool {
    forall|a:Cut,b:Cut| legal(a) && legal(b) && side(a)==side(b)
        ==> keys(a.input,a.raw)==keys(b.input,b.raw)
}
pub open spec fn realizes<V>(legal:spec_fn(Cut)->bool,side:spec_fn(Cut)->V,f:spec_fn(V)->Option<Keys>)->bool {
    forall|c:Cut| legal(c) ==> f(side(c))==keys(c.input,c.raw)
}
pub proof fn synchronous_factorization<V>(legal:spec_fn(Cut)->bool,side:spec_fn(Cut)->V)
    ensures uniform(legal,side) <==> exists|f:spec_fn(V)->Option<Keys>| realizes(legal,side,f),
{
    if uniform(legal,side) {
        let f=|v:V| {
            let c=choose|c:Cut| #[trigger] legal(c) && side(c)==v;
            keys(c.input,c.raw)
        };
        assert forall|c:Cut| legal(c) implies f(side(c))==keys(c.input,c.raw) by {
            let v=side(c);
            assert(exists|other:Cut| #[trigger] legal(other) && side(other)==v);
            let other=choose|other:Cut| #[trigger] legal(other) && side(other)==v;
            assert(legal(other) && side(other)==v);
        }
        assert(realizes(legal,side,f));
    } else if exists|f:spec_fn(V)->Option<Keys>| realizes(legal,side,f) {
        let f=choose|f:spec_fn(V)->Option<Keys>| realizes(legal,side,f);
        assert forall|a:Cut,b:Cut| legal(a) && legal(b) && side(a)==side(b)
            implies keys(a.input,a.raw)==keys(b.input,b.raw) by {
            assert(f(side(a))==keys(a.input,a.raw));assert(f(side(b))==keys(b.input,b.raw));
        }
    }
}
// A disagreement only excludes an exact synchronous decision from this chosen view on this
// family of legal records. The parties' later visible behaviors may still coincide.
pub proof fn ambiguous_key_cut<V>(allowed:spec_fn(Cut)->bool,side:spec_fn(Cut)->V,a:Cut,b:Cut)
    requires allowed(a),allowed(b),side(a)==side(b),keys(a.input,a.raw)!=keys(b.input,b.raw),
    ensures !(exists|f:spec_fn(V)->Option<Keys>| realizes(allowed,side,f)),
{
    assert(!uniform(allowed,side));
    synchronous_factorization(allowed,side);
}

}
