//! Price a finite execution of the unchanged reserved serial controller.
use crate::{causal_request as request, common, emission, host_consult as consult, ordinary,
    prompt_gate as gate, public_history as public, raw_history as journal,
    reserved_serial_controller as integrated, serial_controller as controller,
    serial_dispatch as dispatch, serial_work as work};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub open spec fn routed<P:Primitives,G>(p:common::Source<P,G>,s:common::State<G>) -> nat {
    work::bit(ordinary::choice(p,s.app) matches Some((_,_,journal::Choice::Original(_))))
}

pub struct Point<G> {
    pub state:common::State<G>,
    pub prior:request::Journal,
    pub fuel:nat,
    pub capacity:nat,
    pub noticed:bool,
    pub host_calls:nat,
    pub router_calls:nat,
}

pub enum Operation {
    Turn(Option<work::CutWork>),
    Notice(gate::Notice,bool),
}

pub struct Edge<G> {
    pub before:Point<G>,
    pub after:Point<G>,
    pub operation:Operation,
}

pub open spec fn funded<G>(x:Point<G>) -> bool {
    x.state.app.history.len()+x.fuel<=x.capacity
}

pub open spec fn actual_edge<P:Primitives,D:Hash,G>(
    fixed:controller::Installed<G>, p:common::Source<P,G>, epochs:emission::Epochs, edge:Edge<G>,
) -> bool {
    let a=edge.before;
    let b=edge.after;
    &&& funded(a) && funded(b) && a.capacity==b.capacity
    &&& match edge.operation {
        Operation::Notice(n,kept) => {
            &&& kept==(!a.noticed && n.session==0)
            &&& b.noticed==(a.noticed || kept)
            &&& b.prior==if kept { work::append_notice(a.prior,n) } else { a.prior }
            &&& b.state==a.state && a.fuel==b.fuel
            &&& b.host_calls==a.host_calls && b.router_calls==a.router_calls
        },
        Operation::Turn(result) => {
            &&& a.fuel>0
            &&& b.noticed==a.noticed
            &&& b.host_calls==a.host_calls+consult::fresh(p,a.state)
            &&& b.router_calls==a.router_calls+routed(p,a.state)
            &&& result.is_some()==ordinary::choice(p,a.state.app).is_some()
            &&& if let Some(c)=result {
                let program=controller::lower(fixed,a.prior);
                &&& b.state==common::step::<_,D,_,_>(program,fixed.word,epochs,p,a.state)
                &&& b.fuel+1==a.fuel
                &&& !(c.request && c.response)
                &&& c.own==(routed(p,a.state)==1)
                &&& (c.request || c.response || c.attempt ==> c.own)
                &&& b.prior.len()==a.prior.len()+work::bit(c.request)+work::bit(c.appended)
                &&& b.state.app.history.len()==a.state.app.history.len()+work::bit(c.appended)
                &&& b.state.own.len()==a.state.own.len()+work::bit(c.own)
                &&& b.state.attempts.len()==a.state.attempts.len()+work::bit(c.attempt)
            } else {
                &&& b.state==a.state && b.prior==a.prior && b.fuel==a.fuel
            }
        },
    }
}

pub open spec fn point<'a,T:public::ApplicationRow,A:integrated::RuntimeAction,
    H:consult::FixedHost<'a,T,A>,R:integrated::Router<'a,T,A,G>,G>(
    c:&integrated::Integrated<'a,T>, host:&H, route:&R, prior:request::Journal, state:common::State<G>,
) -> Point<G> {
    Point {state,prior,fuel:c.fuel(),capacity:c.capacity(),noticed:c.seen(),
        host_calls:host.calls(),router_calls:route.calls()}
}

// This wrapper returns the original result plus an erased work witness.
// No runtime call is added between the source's select and advance.
pub fn certified_turn<'a,'s,T:public::ApplicationRow,A:integrated::RuntimeAction,
    H:consult::FixedHost<'a,T,A>,R:integrated::Router<'a,T,A,G>,D:Hash,P:Primitives,G>(
    c:&mut integrated::Integrated<'a,T>, host:&mut H, router:&mut R, mode:consult::Mode<'s,A>,
    signal:&[u8], observation:Option<public::Row<'a,T>>, Ghost(fixed):Ghost<controller::Installed<G>>,
    Ghost(prior):Ghost<request::Journal>, Ghost(p):Ghost<common::Source<P,G>>, Ghost(s):Ghost<common::State<G>>,
    Ghost(epochs):Ghost<emission::Epochs>,
) -> (out:(Option<(dispatch::Decision<'a>,work::CutWork,Ghost<request::Journal>)>,Ghost<Edge<G>>))
    requires ({
        let selected=ordinary::choice(p,s.app);
        let n=common::step::<_,D,_,_>(controller::lower(fixed,prior),fixed.word,epochs,p,s);
        &&& old(c).at(fixed,prior,s) && old(c).fuel()>0
        &&& consult::matches_cut(mode,p,s)
        &&& forall|h:crate::raw_driver::Public,sig:crate::joint::Bytes|
            #[trigger] (old(host).program())(h,sig)==(p.observer.host)(h,sig).0
        &&& selected.is_some() ==> signal@==selected.unwrap().1
        &&& integrated::allowed_launch(old(c).own_cache(),selected)
        &&& observation.is_some()==(s.app.history!=n.app.history)
        &&& observation matches Some(r) ==> r.model()==public::row(n.app.history.last())
    }),
    ensures ({
        let (answer,witness)=out;
        let edge=witness@;
        let program=controller::lower(fixed,prior);
        let n=common::step::<_,D,_,_>(program,fixed.word,epochs,p,s);
        &&& actual_edge::<P,D,G>(fixed,p,epochs,edge)
        &&& paid(p,edge.before,edge.after,at_edge(p,edge))
        &&& edge.before==point::<T,A,H,R,G>(old(c),old(host),old(router),prior,s)
        &&& final(host).program()==old(host).program()
        &&& answer.is_some()==ordinary::choice(p,s.app).is_some()
        &&& match answer {
            Some((d,charge,j)) => {
                &&& edge.after==point::<T,A,H,R,G>(final(c),final(host),final(router),j@,n)
                &&& edge.operation==Operation::Turn(Some(charge))
                &&& final(c).at(fixed,j@,n)
                &&& dispatch::move_of(d)==dispatch::original_move(program,fixed.word,
                    request::projected(prior),s.own,ordinary::choice(p,s.app))
            },
            None => edge.after==point::<T,A,H,R,G>(final(c),final(host),final(router),prior,s)
                && edge.operation==Operation::Turn(None) && final(c).at(fixed,prior,s),
        }
    }),
{
    hide(common::step);
    hide(controller::lower);
    let ghost before=point::<T,A,H,R,G>(c,host,router,prior,s);
    proof { c.storage_bound(); }
    let answer=c.turn::<A,H,R,D,P,G>(host,router,mode,signal,observation,
        Ghost(fixed),Ghost(prior),Ghost(p),Ghost(s),Ghost(epochs));
    let ghost program=controller::lower(fixed,prior);
    let ghost n=common::step::<_,D,_,_>(program,fixed.word,epochs,p,s);
    proof { c.storage_bound(); }
    let ghost edge=match answer {
        Some((_,charge,j)) => Edge {
            before, after:point::<T,A,H,R,G>(c,host,router,j@,n), operation:Operation::Turn(Some(charge)),
        },
        None => Edge { before, after:point::<T,A,H,R,G>(c,host,router,prior,s), operation:Operation::Turn(None) },
    };
    proof { actual_cost::<P,D,G>(fixed,p,epochs,edge); }
    (answer,Ghost(edge))
}

pub fn certified_notice<'a,T:public::ApplicationRow,A:integrated::RuntimeAction,
    H:consult::FixedHost<'a,T,A>,R:integrated::Router<'a,T,A,G>,D:Hash,P:Primitives,G>(
    c:&mut integrated::Integrated<'a,T>, host:&H, router:&R, notice:gate::Notice,
    Ghost(fixed):Ghost<controller::Installed<G>>, Ghost(prior):Ghost<request::Journal>,
    Ghost(p):Ghost<common::Source<P,G>>, Ghost(s):Ghost<common::State<G>>, Ghost(epochs):Ghost<emission::Epochs>,
) -> (out:(bool,Ghost<Edge<G>>))
    requires old(c).at(fixed,prior,s),
    ensures ({
        let (kept,proof)=out;
        let after=if kept { work::append_notice(prior,notice) } else { prior };
        &&& actual_edge::<P,D,G>(fixed,p,epochs,proof@)
        &&& paid(p,proof@.before,proof@.after,at_edge(p,proof@))
        &&& proof@.operation==Operation::Notice(notice,kept)
        &&& proof@.before==point::<T,A,H,R,G>(old(c),host,router,prior,s)
        &&& proof@.after==point::<T,A,H,R,G>(final(c),host,router,after,s)
        &&& final(c).at(fixed,after,s)
    }),
{
    let ghost before=point::<T,A,H,R,G>(c,host,router,prior,s);
    proof { c.storage_bound(); }
    let kept=c.notice::<G>(notice,Ghost(fixed),Ghost(prior),Ghost(s));
    let ghost after=if kept { work::append_notice(prior,notice) } else { prior };
    proof { c.storage_bound(); }
    let ghost edge=Edge {before,after:point::<T,A,H,R,G>(c,host,router,after,s),
        operation:Operation::Notice(notice,kept)};
    proof { actual_cost::<P,D,G>(fixed,p,epochs,edge); }
    (kept,Ghost(edge))
}

pub struct Usage {
    pub turns:nat,
    pub cuts:nat,
    pub closed:nat,
    pub host:nat,
    pub router:nat,
    pub requests:nat,
    pub responses:nat,
    pub writes:nat,
    pub own:nat,
    pub attempts:nat,
    pub notices:nat,
    pub retained:nat,
}

pub open spec fn zero() -> Usage {
    Usage { turns:0,cuts:0,closed:0,host:0,router:0,requests:0,responses:0,
        writes:0,own:0,attempts:0,notices:0,retained:0 }
}

pub open spec fn plus(a:Usage,b:Usage) -> Usage {
    Usage {turns:a.turns+b.turns,cuts:a.cuts+b.cuts,closed:a.closed+b.closed,
        host:a.host+b.host,router:a.router+b.router,requests:a.requests+b.requests,
        responses:a.responses+b.responses,writes:a.writes+b.writes,own:a.own+b.own,
        attempts:a.attempts+b.attempts,notices:a.notices+b.notices,retained:a.retained+b.retained}
}

pub open spec fn at_edge<P:Primitives,G>(p:common::Source<P,G>,e:Edge<G>) -> Usage {
    match e.operation {
        Operation::Notice(_,b) => Usage {notices:1, retained:work::bit(b),..zero()},
        Operation::Turn(None) => Usage {turns:1, closed:1,..zero()},
        Operation::Turn(Some(w)) => Usage {
            turns:1,cuts:1,host:consult::fresh(p,e.before.state),router:routed(p,e.before.state),
            requests:work::bit(w.request),responses:work::bit(w.response),writes:work::bit(w.appended),
            own:work::bit(w.own),attempts:work::bit(w.attempt),..zero()
        },
    }
}

pub open spec fn paid<P:Primitives,G>(p:common::Source<P,G>,a:Point<G>,b:Point<G>,u:Usage) -> bool {
    &&& funded(a) && funded(b) && b.capacity==a.capacity
    &&& u.cuts+b.fuel==a.fuel
    &&& u.host+a.host_calls==b.host_calls
    &&& u.router+a.router_calls==b.router_calls
    &&& u.host+consult::available(b.state)<=consult::available(a.state)
    &&& u.turns==u.cuts+u.closed && u.host<=u.cuts && u.router<=u.cuts
    &&& u.requests+u.responses<=u.router && u.writes<=u.cuts
    &&& u.attempts<=u.own && u.own==u.router
    &&& u.retained<=u.notices && u.retained+work::bit(a.noticed)==work::bit(b.noticed)
    &&& a.prior.len()+u.retained+u.requests+u.writes==b.prior.len()
    &&& a.state.app.history.len()+u.writes==b.state.app.history.len()
    &&& a.state.own.len()+u.own==b.state.own.len()
    &&& a.state.attempts.len()+u.attempts==b.state.attempts.len()
}

proof fn actual_cost<P:Primitives,D:Hash,G>(
    fixed:controller::Installed<G>, p:common::Source<P,G>, epochs:emission::Epochs,e:Edge<G>,
)
    requires actual_edge::<P,D,G>(fixed,p,epochs,e),
    ensures paid(p,e.before,e.after,at_edge(p,e)),
{
    match e.operation {
        Operation::Turn(Some(_)) => {
            consult::one_step::<_,_,D,_>(controller::lower(fixed,e.before.prior),fixed.word,epochs,p,e.before.state);
        },
        _ => {},
    }
}

proof fn concatenate<P:Primitives,G>(p:common::Source<P,G>,a:Point<G>,b:Point<G>,c:Point<G>,u:Usage,v:Usage)
    requires paid(p,a,b,u), paid(p,b,c,v),
    ensures paid(p,a,c,plus(u,v)),
{}

#[verifier::reject_recursive_types(G)]
pub ghost enum Trace<G> {
    Begin(Point<G>),
    Append(Box<Trace<G>>,Edge<G>),
}

pub open spec fn first<G>(trace:Trace<G>) -> Point<G>
    decreases trace,
{
    match trace { Trace::Begin(start)=>start, Trace::Append(prev,_)=>first(*prev) }
}

pub open spec fn last<G>(trace:Trace<G>) -> Point<G> {
    match trace { Trace::Begin(start)=>start, Trace::Append(_,e)=>e.after }
}

pub open spec fn using<P:Primitives,G>(p:common::Source<P,G>,trace:Trace<G>) -> Usage
    decreases trace,
{
    match trace { Trace::Begin(_)=>zero(), Trace::Append(prior,e)=>plus(using(p,*prior),at_edge(p,e)) }
}

pub open spec fn linked<P:Primitives,G>(p:common::Source<P,G>,trace:Trace<G>) -> bool
    decreases trace,
{
    match trace {
        Trace::Begin(point)=>funded(point),
        Trace::Append(prior,e)=> linked(p,*prior)
            && last(*prior)==e.before && paid(p,e.before,e.after,at_edge(p,e)),
    }
}

pub proof fn run_bound<P:Primitives,G>(p:common::Source<P,G>,trace:Trace<G>)
    requires linked(p,trace),
    ensures paid(p,first(trace),last(trace),using(p,trace)),
    decreases trace,
{
    hide(at_edge);
    hide(consult::available);
    hide(funded);
    match trace {
        Trace::Begin(_) => {},
        Trace::Append(prev,e) => {
            assert(linked(p,*prev));
            assert(last(*prev)==e.before);
            assert(paid(p,e.before,e.after,at_edge(p,e)));
            run_bound(p,*prev);
            concatenate(p,first(*prev),e.before,e.after,using(p,*prev),at_edge(p,e));
        },
    }
}

pub open spec fn closes_once<P:Primitives,G>(p:common::Source<P,G>,trace:Trace<G>) -> bool
    decreases trace,
{
    match trace {
        Trace::Begin(_)=>true,
        Trace::Append(prev,e)=>closes_once(p,*prev) && (e.operation is Turn ==> using(p,*prev).closed==0),
    }
}

pub proof fn closed_call_bound<P:Primitives,G>(p:common::Source<P,G>,trace:Trace<G>)
    requires closes_once(p,trace),
    ensures using(p,trace).closed<=1,
    decreases trace,
{
    hide(routed);
    hide(consult::fresh);
    if let Trace::Append(prev,e)=trace {
        closed_call_bound(p,*prev);
    }
}

pub struct Prices {
    pub turn:nat,
    pub cut:nat,
    pub host:nat,
    pub router:nat,
    pub request:nat,
    pub response:nat,
    pub write:nat,
    pub own:nat,
    pub attempt:nat,
    pub notice_check:nat,
    pub notice_retain:nat,
}

pub open spec fn cost(u:Usage,p:Prices) -> nat {
    u.turns*p.turn+u.cuts*p.cut+u.host*p.host+u.router*p.router
        +u.requests*p.request+u.responses*p.response+u.writes*p.write
        +u.own*p.own+u.attempts*p.attempt+u.notices*p.notice_check+u.retained*p.notice_retain
}

pub open spec fn per_cut(p:Prices) -> nat {
    p.turn+p.cut+p.router+work::maximum(p.request,p.response)+p.write+p.own+p.attempt
}

pub open spec fn extra<G>(u:Usage,p:Prices,a:Point<G>,b:Point<G>) -> nat {
    u.closed*p.turn+(consult::available(a.state)-consult::available(b.state)) as nat*p.host
        +u.notices*p.notice_check+work::bit(!a.noticed)*p.notice_retain
}

pub proof fn price_run<P:Primitives,G>(p:common::Source<P,G>,a:Point<G>,b:Point<G>,u:Usage,price:Prices)
    requires paid(p,a,b,u),
    ensures cost(u,price)<=a.fuel*per_cut(price)+extra(u,price,a,b),
{
    let f=a.fuel;
    let h=(consult::available(a.state)-consult::available(b.state)) as nat;
    let n=work::bit(!a.noticed);
    let m=work::maximum(price.request,price.response);
    assert(u.requests*price.request+u.responses*price.response<=f*m) by(nonlinear_arith)
        requires u.requests+u.responses<=f, price.request<=m, price.response<=m;
    assert(u.host*price.host<=h*price.host && u.retained*price.notice_retain<=n*price.notice_retain)
        by(nonlinear_arith) requires u.host<=h, u.retained<=n;
    assert(u.turns*price.turn<=f*price.turn+u.closed*price.turn)
        by(nonlinear_arith) requires u.turns==u.cuts+u.closed, u.cuts<=f;
    assert(u.cuts*price.cut+u.router*price.router+u.writes*price.write+u.own*price.own+u.attempts*price.attempt
        <=f*(price.cut+price.router+price.write+price.own+price.attempt)) by(nonlinear_arith)
        requires u.cuts<=f, u.router<=f, u.writes<=f, u.own<=f, u.attempts<=f;
    assert(f*per_cut(price)==f*price.turn+f*m+f*(price.cut+price.router+price.write+price.own+price.attempt))
        by(nonlinear_arith) requires per_cut(price)==price.turn+price.cut+price.router+m+price.write+price.own+price.attempt;
}

} // verus!
