use vstd::prelude::*;
use crate::{active_record_exchange as active,application_authentication as app,composition::Handler,
    effects::Hash,interrupted_service_response::ServiceReturn,nitro_client::{Authority,Initiator},
    noise_nk::{self as nk,Primitives},owned_duplex_session::{ClientSuccess,IssuerHistory},
    packet_math::{self as math,Assignment},cv_tickets::auth_tickets,application_query_terms as terms,
    packet_events::{self as cv,Event,Query},server,source_transport_handoff::Pair};

verus! {

/// These objects come from the monitored source calls. One trial can include
/// any finite number of released answers sharing the same game execution.
pub struct Call<'r,'a,'p,A:Authority,N:Initiator,D:Hash,O:IssuerHistory,P:server::Primitives,H:Handler,K:Primitives> {
    pub client:&'r ClientSuccess<'a,'p,A,N,D,O>,pub service:&'r ServiceReturn<P,H>,
    pub pair:&'r Pair<K>,pub obs:app::Observation,
}
pub struct Trial<'r,'a,'p,A:Authority,N:Initiator,D:Hash,O:IssuerHistory,P:server::Primitives,H:Handler,K:Primitives> {
    pub selected:bool,pub calls:Seq<Call<'r,'a,'p,A,N,D,O,P,H,K>>,pub game:Seq<Event>,pub unresolved:bool,pub weight:nat,
}

pub open spec fn ready<C:Primitives,S:Primitives,A:Authority,N:Initiator<Handshake=nk::Handshake<C>>,D:Hash,O:IssuerHistory,
    P:server::Primitives<Handshake=nk::Handshake<S>>,H:Handler,K:Primitives>(r:Call<A,N,D,O,P,H,K>)->bool {
    &&& r.client.valid() && r.service.valid() && r.service.represents_report() && r.pair.valid()
    &&& active::paired(r.client,r.service,r.pair) && active::providers(r.client,r.service)
    &&& app::scheduled(r.obs,r.service.data().events.len()==3)
}
pub open spec fn wrong<C:Primitives,S:Primitives,A:Authority,N:Initiator<Handshake=nk::Handshake<C>>,D:Hash,O:IssuerHistory,
    P:server::Primitives<Handshake=nk::Handshake<S>>,H:Handler,K:Primitives>(r:Call<A,N,D,O,P,H,K>)->bool {
    r.service.data().events.len()!=3 || !active::handler(r.client,r.service,active::attempt(r.service))
}
pub open spec fn differs<C:Primitives,S:Primitives,A:Authority,N:Initiator<Handshake=nk::Handshake<C>>,D:Hash,O:IssuerHistory,
    P:server::Primitives<Handshake=nk::Handshake<S>>,H:Handler,K:Primitives>(r:Call<A,N,D,O,P,H,K>,g:Seq<Event>)->bool {
    app::history(app::packets(r.client,r.service),r.obs)!=g
}
pub open spec fn elsewhere<C:Primitives,S:Primitives,A:Authority,N:Initiator<Handshake=nk::Handshake<C>>,D:Hash,O:IssuerHistory,
    P:server::Primitives<Handshake=nk::Handshake<S>>,H:Handler,K:Primitives>(r:Call<A,N,D,O,P,H,K>)->bool {
    app::other(app::packets(r.client,r.service),r.obs,r.service.data().events.len()==3)
}
pub open spec fn qualified<C:Primitives,S:Primitives,A:Authority,N:Initiator<Handshake=nk::Handshake<C>>,D:Hash,O:IssuerHistory,
    P:server::Primitives<Handshake=nk::Handshake<S>>,H:Handler,K:Primitives>(t:Trial<A,N,D,O,P,H,K>)->bool {
    forall|i:int| 0<=i<t.calls.len() ==> ready(#[trigger] t.calls[i])
}

pub struct Mass {pub total:nat,pub selected:nat,pub incorrect:nat,pub unresolved:nat,pub divergence:nat,pub other:nat,pub response:nat,pub request:nat}
impl Mass {
    pub open spec fn zero()->Self {Mass{total:0,selected:0,incorrect:0,unresolved:0,divergence:0,other:0,response:0,request:0}}
    pub open spec fn plus(self,b:Self)->Self {
        Mass{total:self.total+b.total,selected:self.selected+b.selected,incorrect:self.incorrect+b.incorrect,unresolved:self.unresolved+b.unresolved,
            divergence:self.divergence+b.divergence,other:self.other+b.other,response:self.response+b.response,
            request:self.request+b.request}
    }
    pub open spec fn local(self)->nat {self.unresolved+self.divergence+self.other}
    pub open spec fn bounded(self)->bool {self.incorrect<=self.selected<=self.total && self.response<=self.total && self.request<=self.total
        && self.incorrect<=self.local()+self.response+self.request}
}
pub open spec fn weight<C:Primitives,S:Primitives,A:Authority,N:Initiator<Handshake=nk::Handshake<C>>,D:Hash,O:IssuerHistory,
    P:server::Primitives<Handshake=nk::Handshake<S>>,H:Handler,K:Primitives>(
    t:Trial<A,N,D,O,P,H,K>,fd:spec_fn(Seq<u8>)->Seq<u8>)->Mass {
    let w=t.weight;
    let bad=exists|i:int| 0<=i<t.calls.len() && wrong(#[trigger] t.calls[i]);
    let mismatch=exists|i:int| 0<=i<t.calls.len() && differs(#[trigger] t.calls[i],t.game);
    let alias=exists|i:int| 0<=i<t.calls.len() && elsewhere(#[trigger] t.calls[i]);
    Mass{total:w,selected:if t.selected {w} else {0nat},incorrect:if t.selected && (t.unresolved || bad) {w} else {0nat},unresolved:if t.selected && t.unresolved {w} else {0nat},
        divergence:if t.selected && !t.unresolved && mismatch {w} else {0nat},
        other:if t.selected && !t.unresolved && !mismatch && alias {w} else {0nat},
        response:if cv::counts(Query::InitiatorReceives,t.game,fd) {0nat} else {w},
        request:if cv::counts(Query::ResponderReceives,t.game,fd) {0nat} else {w}}
}

pub proof fn one<C:Primitives,S:Primitives,A:Authority,N:Initiator<Handshake=nk::Handshake<C>>,D:Hash,O:IssuerHistory,
    P:server::Primitives<Handshake=nk::Handshake<S>>,H:Handler,K:Primitives>(
    t:Trial<A,N,D,O,P,H,K>,fd:spec_fn(Seq<u8>)->Seq<u8>)
    requires t.selected ==> qualified(t),
    ensures weight(t,fd).bounded(),
{
    if t.selected && (exists|i:int| 0<=i<t.calls.len() && wrong(#[trigger] t.calls[i])) {
        let i=choose|i:int| 0<=i<t.calls.len() && wrong(#[trigger] t.calls[i]);
        let r=t.calls[i];
        app::application(r.client,r.service,r.pair,r.obs,t.game,fd);
    }
}

pub open spec fn tally<C:Primitives,S:Primitives,A:Authority,N:Initiator<Handshake=nk::Handshake<C>>,D:Hash,O:IssuerHistory,
    P:server::Primitives<Handshake=nk::Handshake<S>>,H:Handler,K:Primitives>(
    ts:Seq<Trial<A,N,D,O,P,H,K>>,fd:spec_fn(Seq<u8>)->Seq<u8>)->Mass decreases ts.len(),
{
    if ts.len()==0 {Mass::zero()} else {tally(ts.drop_last(),fd).plus(weight(ts.last(),fd))}
}

pub proof fn population<C:Primitives,S:Primitives,A:Authority,N:Initiator<Handshake=nk::Handshake<C>>,D:Hash,O:IssuerHistory,
    P:server::Primitives<Handshake=nk::Handshake<S>>,H:Handler,K:Primitives>(
    ts:Seq<Trial<A,N,D,O,P,H,K>>,fd:spec_fn(Seq<u8>)->Seq<u8>)
    requires forall|i:int| 0<=i<ts.len() && ts[i].weight>0 && ts[i].selected ==> qualified(#[trigger] ts[i]),
    ensures tally(ts,fd).bounded(),
    decreases ts.len(),
{
    if ts.len()>0 {
        let tail=ts.drop_last();
        assert forall|i:int| 0<=i<tail.len() && tail[i].weight>0 && tail[i].selected implies qualified(#[trigger] tail[i]) by {
            assert(tail[i]==ts[i]);
        }
        population(tail,fd);
        if ts.last().weight>0 {one(ts.last(),fd);}
    }
}

pub open spec fn priced_mass(w:nat,selected:nat,local:nat,response:Assignment,request:Assignment)->nat {
    let charge=local + math::epsilon(w,response.numerator(terms::response()),response.den)
        + math::epsilon(w,request.numerator(terms::request()),request.den);
    if charge<selected {charge} else {selected}
}

pub proof fn priced<C:Primitives,S:Primitives,A:Authority,N:Initiator<Handshake=nk::Handshake<C>>,D:Hash,O:IssuerHistory,
    P:server::Primitives<Handshake=nk::Handshake<S>>,H:Handler,K:Primitives>(
    ts:Seq<Trial<A,N,D,O,P,H,K>>,fd:spec_fn(Seq<u8>)->Seq<u8>,
    response:Assignment,response_cap:Assignment,request:Assignment,request_cap:Assignment)
    requires forall|i:int| 0<=i<ts.len() && ts[i].weight>0 && ts[i].selected ==> qualified(#[trigger] ts[i]),
        response.covered_by(response_cap),request.covered_by(request_cap),
        response.counts.len()>=10, request.counts.len()>=10,
        response.nums.len()>=35,request.nums.len()>=35,
        ({
            let m=tally(ts,fd);
            &&& m.total>0
            &&& m.response*response.den<=m.total*response.numerator(terms::response())
            &&& m.request*request.den<=m.total*request.numerator(terms::request())
        }),
    ensures ({
        let m=tally(ts,fd);
        m.incorrect<=priced_mass(m.total,m.selected,m.local(),response_cap,request_cap)<=m.selected
    }),
{
    population(ts,fd);
    let m=tally(ts,fd);
    terms::response_wf(response.counts.len(),response.nums.len());
    terms::request_wf(request.counts.len(),request.nums.len());
    auth_tickets::failure_mass(terms::response(),response,response_cap,m.response,m.total);
    auth_tickets::failure_mass(terms::request(),request,request_cap,m.request,m.total);
}

}
