use vstd::prelude::*;
use crate::{
    active_record_exchange as endpoint,
    causal_record_authentication::{self as game, Event, Meter, OtherDomain},
    composition::Handler, effects::Hash, interrupted_service_response::ServiceReturn,
    nitro_client::{Authority, Initiator}, noise_nk::{self as nk, Primitives},
    owned_duplex_session::{ClientSuccess,IssuerHistory}, server, source_transport_handoff::Pair,
    source_record_ledger::{self as ledger, Order, Slot, Source},
};

verus! {

pub open spec fn sources<C:Primitives,S:Primitives,A:Authority,N:Initiator<Handshake=nk::Handshake<C>>,
    D:Hash,O:IssuerHistory,P:server::Primitives<Handshake=nk::Handshake<S>>,H:Handler>(
    c:&ClientSuccess<A,N,D,O>,s:&ServiceReturn<P,H>,session:nat,
) -> Source {
    Source{session,client:endpoint::client_records(c),service:if s.data().events.len()==3 {
        Some(endpoint::service_records(endpoint::attempt(s).exchange))
    } else {None}}
}

pub open spec fn actual(src:Source) -> bool {
    &&& endpoint::sealed(src.client.outbound) && endpoint::opened(src.client.inbound)
    &&& src.service.is_some() ==> endpoint::sealed(src.service.unwrap().outbound)
        && endpoint::opened(src.service.unwrap().inbound)
}

/// The response selects the accepted client open. The request selects the
/// service's accepted open where that call is known to have been reached.
pub open spec fn cut(o:Order,response:bool) -> int {
    if response {o.client_open} else {o.service.unwrap().0}
}

pub open spec fn has_prior_peer(src:Source,o:Order,response:bool) -> bool {
    if response {
        src.service.is_some() && o.service.unwrap().1 < o.client_open
            && src.service.unwrap().outbound.ciphertext == src.client.inbound.ciphertext
    } else {
        src.service.is_some() && o.client_seal < o.service.unwrap().0
            && src.client.outbound.ciphertext == src.service.unwrap().inbound.ciphertext
    }
}

pub open spec fn external_inputs<M:OtherDomain>(plan:Seq<Slot>,stop:int) -> bool {
    forall|i:int| 0<=i<stop && (#[trigger] plan[i]) is Other ==>
        game::genuine::<M>(plan[i]->Other_0)
}

proof fn actual_prefix<M:OtherDomain>(src:Source,plan:Seq<Slot>,o:Order,stop:int)
    requires actual(src),ledger::scheduled(plan,o,src.service.is_some()),
        0<=stop<=plan.len(),external_inputs::<M>(plan,stop),
    ensures game::valid::<M>(ledger::ledger(src,plan).take(stop)),
{
    let trace=ledger::ledger(src,plan).take(stop);
    assert forall|i:int| 0<=i<trace.len() implies #[trigger] game::genuine::<M>(trace[i]) by {
        assert(trace[i]==ledger::event(src,plan[i]));
        match plan[i] {
            Slot::ServiceOpen|Slot::ServiceSeal=>{assert(src.service.is_some());}
            Slot::Other(e)=>{assert(game::genuine::<M>(e));}
            _=>{}
        }
    }
}

pub open spec fn different(plan:Seq<Slot>,at:int,response:bool) -> bool {
    (plan[at] is Other) || (if response {plan[at] is ClientSeal} else {plan[at] is ServiceSeal})
}

pub open spec fn origin(prior:Seq<Event>,e:Event,plan:Seq<Slot>,response:bool,i:int) -> bool {
    &&& game::prior_seal(prior,e,i)
    &&& different(plan,i,response)
    &&& e.action->Open_answer == Some(prior[i].action->Seal_plain)
}

pub open spec fn bounded<M:OtherDomain>(prior:Seq<Event>,e:Event,cap:Meter) -> bool {
    let key=e.ctx.key;
    let qs=game::through(prior,e);
    let verdict=game::capped::<M>(key,qs,cap);
    &&& verdict.is_some() && qs==game::project(prior.push(e),key)
    &&& qs.last()==game::ask(prior.len() as int,e)
    &&& game::cost(qs)==game::increment(game::source_cost(prior,key),qs.last().request)
    &&& verdict.unwrap().last==Some(e.action->Open_answer)
    &&& verdict.unwrap().table==game::emitted(prior,key)
    &&& verdict.unwrap().exposed==game::disclosed(prior,key)
    &&& verdict.unwrap().repeated_nonce==game::reused_nonce(prior,key)
    &&& game::disclosed(prior,key) || game::reused_nonce(prior,key)
        || (verdict.unwrap().last_win && !verdict.unwrap().exposed && !verdict.unwrap().repeated_nonce)
    &&& verdict.unwrap().last_win==!game::disclosed(prior,key)
    &&& verdict.unwrap().last_win ==> verdict.unwrap().first_win.is_some()
}

pub open spec fn exception<M:OtherDomain>(src:Source,plan:Seq<Slot>,o:Order,response:bool) -> bool {
    let j=cut(o,response);
    let trace=ledger::ledger(src,plan);
    let prior=trace.take(j);
    let e=trace[j];
    let charge=game::cost(game::through(prior,e));
    &&& 0<=j<plan.len() && (response || src.service.is_some()) && !has_prior_peer(src,o,response)
    &&& game::accepted_first(e)
    &&& (exists|i:int| #[trigger] origin(prior,e,plan,response,i))
        || (game::fresh(prior,e) && bounded::<M>(prior,e,charge))
}

/// Only prior external answers enter this proof. In the fresh case the
/// numerical key's projected game recomputes its answer from the query input.
pub proof fn classify<M:OtherDomain>(src:Source,plan:Seq<Slot>,o:Order,response:bool)
    requires actual(src),ledger::scheduled(plan,o,src.service.is_some()),
        response || src.service.is_some(),!has_prior_peer(src,o,response),
        external_inputs::<M>(plan,cut(o,response)),
    ensures exception::<M>(src,plan,o,response),
{
    ledger::positions(src,plan,o);
    let j=cut(o,response);
    let trace=ledger::ledger(src,plan);
    let prior=trace.take(j);
    let e=trace[j];
    assert(game::accepted_first(e));
    actual_prefix::<M>(src,plan,o,j);
    game::source_or_fresh::<M>(prior,e);
    if game::fresh(prior,e) {
        let cap=game::cost(game::through(prior,e));
        game::reduce_fresh::<M>(prior,e,cap);
    } else {
        let i=choose|i:int| #[trigger] game::prior_seal(prior,e,i)
            && e.action->Open_answer==Some(prior[i].action->Seal_plain);
        assert(prior[i]==ledger::event(src,plan[i]));
        match plan[i] {
            Slot::ServiceSeal=>{ assert(src.service.is_some()); assert(o.service.unwrap().1==i); }
            Slot::ClientSeal=>{ assert(o.client_seal==i); }
            _=>{}
        }
        assert(origin(prior,e,plan,response,i));
    }
}

/// A caller using a tighter fixed resource envelope can discharge that guard
/// from the concrete counted prefix; no future query is charged or inspected.
pub proof fn fixed_budget<M:OtherDomain>(src:Source,plan:Seq<Slot>,o:Order,response:bool,cap:Meter)
    requires actual(src), ledger::scheduled(plan,o,src.service.is_some()),
        response || src.service.is_some(),external_inputs::<M>(plan,cut(o,response)),
        ({let h=ledger::ledger(src,plan);let j=cut(o,response);
          game::fresh(h.take(j),h[j]) && game::within(game::cost(game::through(h.take(j),h[j])),cap)}),
    ensures ({let h=ledger::ledger(src,plan);let j=cut(o,response);bounded::<M>(h.take(j),h[j],cap)}),
{
    let j=cut(o,response);let h=ledger::ledger(src,plan);
    ledger::positions(src,plan,o);
    actual_prefix::<M>(src,plan,o,j);
    assert(game::accepted_first(h[j]));
    game::reduce_fresh::<M>(h.take(j),h[j],cap);
}

pub proof fn attribute<M:OtherDomain,C:Primitives,S:Primitives,K:Primitives,A:Authority,
    N:Initiator<Handshake=nk::Handshake<C>>,D:Hash,O:IssuerHistory,
    P:server::Primitives<Handshake=nk::Handshake<S>>,H:Handler>(
    c:&ClientSuccess<A,N,D,O>,s:&ServiceReturn<P,H>,pair:&Pair<K>,session:nat,plan:Seq<Slot>,o:Order,
)
    requires c.valid(),s.valid(),pair.valid(),endpoint::paired(c,s,pair),endpoint::providers(c,s),
        ledger::scheduled(plan,o,s.data().events.len()==3),
        external_inputs::<M>(plan,o.client_open),
        o.service.is_some() ==> external_inputs::<M>(plan,o.service.unwrap().0),
    ensures ({
        let src=sources(c,s,session);
        (endpoint::handler(c,s,endpoint::attempt(s))
            && has_prior_peer(src,o,true) && has_prior_peer(src,o,false))
        || exception::<M>(src,plan,o,true) || exception::<M>(src,plan,o,false)
    }),
{
    endpoint::authorized(c,s,pair);
    let src=sources(c,s,session);
    if !has_prior_peer(src,o,true) {
        classify::<M>(src,plan,o,true);
    } else if !has_prior_peer(src,o,false) {
        classify::<M>(src,plan,o,false);
    } else {
        assert(endpoint::response(s)==Some(src.client.inbound.ciphertext));
        assert(endpoint::handler(c,s,endpoint::attempt(s)));
    }
}

/// Synthetic equality example: the client-side seal can be the origin of the
/// accepted input when both roles select the same numerical key and bytes.
pub proof fn equal_key_cross_direction(session:nat, key:Seq<u8>, plain:Seq<u8>)
    requires key.len()==32,
    ensures ({
        let r=endpoint::Record{key,ciphertext:crate::traffic::seal(key,plain),plaintext:plain};
        let src=Source{session,client:endpoint::Records{outbound:r,inbound:r},service:None};
        let plan=seq![Slot::ClientSeal,Slot::ClientOpen];
        let h=ledger::ledger(src,plan);
        &&& game::accepted_first(h[1]) && !game::fresh(h.take(1),h[1])
        &&& h[0].label!=h[1].label && origin(h.take(1),h[1],plan,true,0)
    }),
{
    crate::traffic::first_packet(key,plain);
    let r=endpoint::Record{key,ciphertext:crate::traffic::seal(key,plain),plaintext:plain};
    let src=Source{session,client:endpoint::Records{outbound:r,inbound:r},service:None};
    let plan=seq![Slot::ClientSeal,Slot::ClientOpen];
    let h=ledger::ledger(src,plan);
    assert(game::prior_seal(h.take(1),h[1],0));
}

/// A matching seal in a suffix cannot enter the earlier accept's prior table.
pub proof fn equal_future_seal(src:Source)
    requires src.service.is_some(),src.client.outbound.key!=src.client.inbound.key,
        src.service.unwrap().outbound.key==src.client.inbound.key,
        src.service.unwrap().outbound.ciphertext==src.client.inbound.ciphertext,
    ensures ({
        let plan=seq![Slot::ClientSeal,Slot::ClientOpen,Slot::ServiceOpen,Slot::ServiceSeal];
        let h=ledger::ledger(src,plan);
        &&& game::fresh(h.take(1),h[1]) && game::prior_seal(h,h[1],3)
    }),
{
    let plan=seq![Slot::ClientSeal,Slot::ClientOpen,Slot::ServiceOpen,Slot::ServiceSeal];
    let h=ledger::ledger(src,plan);
    assert forall|i:int| !#[trigger] game::prior_seal(h.take(1),h[1],i) by {
        if 0<=i<1 {assert(i==0);}
    }
}

}
