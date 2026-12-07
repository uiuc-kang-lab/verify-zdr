// Each source sample contains monitored calls independently of all game rows.
use vstd::prelude::*;
use crate::{application_authentication as app, application_authentication_bound as parent,
    application_query_terms as terms, coverage_transport as transport, cv_tickets::auth_tickets,
    composition::Handler,effects::Hash,nitro_client::{Authority,Initiator},
    noise_nk::{self as nk,Primitives},owned_duplex_session::IssuerHistory,
    packet_events::Query,packet_math::{self as math,Assignment},server};

verus! {
pub struct Sample<R> {pub weight:nat,pub selected:bool,pub censored:bool,pub calls:Seq<R>}
pub open spec fn release<C:Primitives,S:Primitives,A:Authority,N:Initiator<Handshake=nk::Handshake<C>>,D:Hash,O:IssuerHistory,
    P:server::Primitives<Handshake=nk::Handshake<S>>,H:Handler,K:Primitives>(c:parent::Call<A,N,D,O,P,H,K>)->transport::Release {
    transport::Release{events:app::history(app::packets(c.client,c.service),c.obs),
        wrong:parent::wrong(c),elsewhere:parent::elsewhere(c)}
}
pub open spec fn view<C:Primitives,S:Primitives,A:Authority,N:Initiator<Handshake=nk::Handshake<C>>,D:Hash,O:IssuerHistory,
    P:server::Primitives<Handshake=nk::Handshake<S>>,H:Handler,K:Primitives>(s:Sample<parent::Call<A,N,D,O,P,H,K>>)->transport::Native {
    transport::Native{weight:s.weight,selected:s.selected,censored:s.censored,
        calls:s.calls.map(|_:int,c:parent::Call<A,N,D,O,P,H,K>|release(c))}
}
pub open spec fn views<C:Primitives,S:Primitives,A:Authority,N:Initiator<Handshake=nk::Handshake<C>>,D:Hash,O:IssuerHistory,
    P:server::Primitives<Handshake=nk::Handshake<S>>,H:Handler,K:Primitives>(ss:Seq<Sample<parent::Call<A,N,D,O,P,H,K>>>)->Seq<transport::Native> {
    ss.map(|_:int,s:Sample<parent::Call<A,N,D,O,P,H,K>>|view(s))
}
pub open spec fn ready<C:Primitives,S:Primitives,A:Authority,N:Initiator<Handshake=nk::Handshake<C>>,D:Hash,O:IssuerHistory,
    P:server::Primitives<Handshake=nk::Handshake<S>>,H:Handler,K:Primitives>(s:Sample<parent::Call<A,N,D,O,P,H,K>>)->bool {
    forall|k:int| 0<=k<s.calls.len() ==> parent::ready(#[trigger] s.calls[k])
}
pub proof fn release_sound<C:Primitives,S:Primitives,A:Authority,N:Initiator<Handshake=nk::Handshake<C>>,D:Hash,O:IssuerHistory,
    P:server::Primitives<Handshake=nk::Handshake<S>>,H:Handler,K:Primitives>(
    c:parent::Call<A,N,D,O,P,H,K>,fd:transport::Digest)
    requires parent::ready(c), ensures transport::sound(release(c),fd),
{
    app::application(c.client,c.service,c.pair,c.obs,release(c).events,fd);
}

// Source readiness uses the actual monitored return objects. An association
// matches their ordered whole-run projections to independently supplied game rows.
pub proof fn partial_application<C:Primitives,S:Primitives,A:Authority,N:Initiator<Handshake=nk::Handshake<C>>,D:Hash,O:IssuerHistory,
    P:server::Primitives<Handshake=nk::Handshake<S>>,H:Handler,K:Primitives>(
    ss:Seq<Sample<parent::Call<A,N,D,O,P,H,K>>>,gs:Seq<transport::Game>,f:transport::Flow,fd:transport::Digest,
    response:Assignment,rc:Assignment,request:Assignment,qc:Assignment)
    requires
        forall|i:int|0<=i<ss.len() && ss[i].selected && !ss[i].censored && ss[i].weight>0 ==> ready(#[trigger] ss[i]),
        transport::admissible(views(ss),gs,f),
        response.covered_by(rc),request.covered_by(qc),response.counts.len()>=10,request.counts.len()>=10,
        response.nums.len()>=35,request.nums.len()>=35,
        ({let b=transport::game_total(gs);
            &&& b>0
            &&& transport::failures(gs,Query::InitiatorReceives,fd)*response.den<=b*response.numerator(terms::response())
            &&& transport::failures(gs,Query::ResponderReceives,fd)*request.den<=b*request.numerator(terms::request())}),
    ensures ({
        let ns=views(ss);let a=transport::native_total(ns);let b=transport::game_total(gs);
        let ci=math::epsilon(b,rc.numerator(terms::response()),rc.den);
        let cr=math::epsilon(b,qc.numerator(terms::request()),qc.den);
        let v=transport::sum(ns.len(),|i:int|transport::selected(ns[i]));
        let cap=transport::limited(v,transport::residual(ns,gs,f)+transport::game_cap(b,ci,cr,transport::intersection(gs,fd))*a,b);
        &&& transport::sum(ns.len(),|i:int|transport::erroneous(ns[i]))<=cap<=v
    }),
{
    let ns=views(ss);let b=transport::game_total(gs);
    assert forall|i:int|0<=i<ns.len() && ns[i].selected && !ns[i].censored && ns[i].weight>0
        implies transport::sound_native(#[trigger] ns[i],fd) by {
        let s=ss[i];assert(ns[i]==view(s));assert(ready(s));
        assert forall|j:int|0<=j<ns[i].calls.len() implies transport::sound(#[trigger] ns[i].calls[j],fd) by {
            let c=s.calls[j];assert(parent::ready(c));release_sound(c,fd);
        }
    }
    transport::game_masses(gs,fd);
    terms::response_wf(response.counts.len(),response.nums.len());
    terms::request_wf(request.counts.len(),request.nums.len());
    auth_tickets::failure_mass(terms::response(),response,rc,transport::failures(gs,Query::InitiatorReceives,fd),b);
    auth_tickets::failure_mass(terms::request(),request,qc,transport::failures(gs,Query::ResponderReceives,fd),b);
    transport::finish(ns,gs,f,fd,math::epsilon(b,rc.numerator(terms::response()),rc.den),math::epsilon(b,qc.numerator(terms::request()),qc.den));
}
}
