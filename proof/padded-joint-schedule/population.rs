//! Finite weighted product for the actual roster, with the original V2 paired trials.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use roster::{finite,probability::Population,product::rows as r,workers as w};
use crate::{addressed::Address,application as a,joint as g,noise,queue_game as e,schedule as s,two,traffic};
use g::shared_bit as b;
verus! {
pub open spec fn branch(p:Population,u:w::Rows,h:nat,k:nat)->a::Law<w::Rows> decreases k {
    if k==0 {seq![]}else{
        let j=(k-1) as nat;branch(p,u,h,j).push((u.push(j),h*r::weight(p,j)))
    }
}
pub open spec fn expand(previous:a::Law<w::Rows>,p:Population)->a::Law<w::Rows> decreases previous.len() {
    if previous.len()==0 {seq![]}else{
        let (u,h)=previous.last();expand(previous.drop_last(),p)+branch(p,u,h,r::size(p))
    }
}
pub open spec fn rows(ws:w::Workers)->a::Law<w::Rows> decreases ws.len() {
    if ws.len()==0 {seq![(Seq::empty(),1nat)]}else{expand(rows(ws.drop_last()),ws.last().law)}
}
pub open spec fn weighted<X>(l:a::Law<X>,f:spec_fn(X)->nat)->nat decreases l.len() {
    if l.len()==0 {0}else{weighted(l.drop_last(),f)+l.last().1*f(l.last().0)}
}
proof fn append<X>(one:a::Law<X>,two:a::Law<X>,f:spec_fn(X)->nat)
    ensures weighted(one+two,f)==weighted(one,f)+weighted(two,f),decreases two.len(),
{
    if two.len()==0 {assert(one+two =~= one);}else{
        append(one,two.drop_last(),f);
        assert((one+two).drop_last() =~= one+two.drop_last());
    }
}
proof fn children(p:Population,u:w::Rows,h:nat,k:nat,f:w::Values)
    ensures weighted(branch(p,u,h,k),f)==h*finite::sum(k,r::terms(p,|j:nat|f(u.push(j)))),
    decreases k,
{
    let term=r::terms(p,|j:nat|f(u.push(j)));
    if k>0 {
        let j=(k-1) as nat;let earlier=branch(p,u,h,j);
        children(p,u,h,j,f);assert(branch(p,u,h,k).drop_last() =~= earlier);
        let sum=finite::sum(j,term);let weight=r::weight(p,j);let score=f(u.push(j));
        assert(finite::sum(k,term)==sum+weight*score);
        assert(weighted(earlier,f)==h*sum);
        assert(weighted(branch(p,u,h,k),f)==weighted(earlier,f)+(h*weight)*score);
        assert(h*sum+(h*weight)*score==h*(sum+weight*score)) by(nonlinear_arith);
        assert(weighted(branch(p,u,h,k),f)==h*finite::sum(k,term));
    } else {assert(h*0nat==0) by(nonlinear_arith);}
}
proof fn expanded(previous:a::Law<w::Rows>,w:w::Worker,f:w::Values)
    ensures weighted(expand(previous,w.law),f)==weighted(previous,w::fold(w,f)),
    decreases previous.len(),
{
    if previous.len()>0 {
        let pr=previous.drop_last();let (u,h)=previous.last();let p=w.law;
        expanded(pr,w,f);children(p,u,h,r::size(p),f);
        append(expand(pr,p),branch(p,u,h,r::size(p)),f);
    }
}
pub proof fn integrate(ws:w::Workers,f:w::Values)
    ensures weighted(rows(ws),f)==w::integrate(ws,f),decreases ws.len(),
{
    if ws.len()==0 {
        let empty=Seq::<(w::Rows,nat)>::empty();
        assert(rows(ws).drop_last() =~= empty);
        assert(weighted(empty,f)==0);
        assert(rows(ws).last()==(Seq::<nat>::empty(),1nat));
        assert(weighted(rows(ws),f)==0+1*f(Seq::<nat>::empty()));
        assert(w::integrate(ws,f)==f(Seq::<nat>::empty()));
    }else{
        let p=ws.drop_last();let w=ws.last();
        expanded(rows(p),w,f);integrate(p,w::fold(w,f));w::unfold(ws,f);
    }
}
proof fn passes<X,Y>(l:a::Law<X>,map:spec_fn(X)->Y,test:spec_fn(Y)->bool)
    ensures b::passes(g::pushforward(l,map),test)==weighted(l,|x:X|w::value(test(map(x)))),
    decreases l.len(),
{
    if l.len()>0 {
        let previous=l.drop_last();passes(previous,map,test);
        assert(g::pushforward(l,map).drop_last() =~= g::pushforward(previous,map));
    }
}
pub proof fn image<X>(ws:w::Workers,map:spec_fn(w::Rows)->X,test:spec_fn(X)->bool)
    ensures b::passes(g::pushforward(rows(ws),map),test)==w::integrate(ws,|u:w::Rows|w::value(test(map(u)))),
{
    passes(rows(ws),map,test);integrate(ws,|u:w::Rows|w::value(test(map(u))));
}
pub struct External<S,C> {pub state:spec_fn(w::Rows)->S,pub coin:spec_fn(w::Rows,nat)->C}
pub open spec fn pair<S,C>(t:a::Trial,x:External<S,C>,u:w::Rows)->a::Pair<S,C> {
    g::Pair{env:t.env,host:t.host,test:t.test,left:(x.state)(u),right:t.state,
        tape:Seq::new(t.tape.len(),|i:int|((x.coin)(u,i as nat),t.tape[i]))}
}
pub open spec fn make<P:noise::Primitives,S,C>(ws:w::Workers,idx:Seq<Address>,q:e::State<()>,z:s::Schedule,
    n:nat,arm:bool,x:External<S,C>)->spec_fn(w::Rows)->a::Pair<S,C> {
    |u:w::Rows|pair(a::trial(w::views::<P>(ws,u,arm),idx,q,z,n),x,u)
}
pub open spec fn pairs<P:noise::Primitives,S,C>(ws:w::Workers,idx:Seq<Address>,q:e::State<()>,z:s::Schedule,
    n:nat,arm:bool,x:External<S,C>)->a::Law<a::Pair<S,C>> {
    g::pushforward(rows(ws),make::<P,S,C>(ws,idx,q,z,n,arm,x))
}
pub proof fn projection<S,C>(t:a::Trial,x:External<S,C>,u:w::Rows)
    ensures g::rtrial(pair(t,x,u))==t,
        g::ltrial(pair(t,x,u)).state==(x.state)(u),
        g::ltrial(pair(t,x,u)).tape==Seq::new(t.tape.len(),|i:int|(x.coin)(u,i as nat)),
{
    assert(g::rtrial(pair(t,x,u)).tape =~= t.tape);
    assert(g::ltrial(pair(t,x,u)).tape =~= Seq::new(t.tape.len(),|i:int|(x.coin)(u,i as nat)));
}
proof fn compose<X,Y,Z>(l:a::Law<X>,f:spec_fn(X)->Y,g:spec_fn(Y)->Z)
    ensures g::pushforward(g::pushforward(l,f),g)==g::pushforward(l,|x:X|g(f(x))),
    decreases l.len(),
{
    if l.len()>0 {
        let pr=l.drop_last();compose(pr,f,g);
        assert(g::pushforward(l,f).drop_last() =~= g::pushforward(pr,f));
    }
}
pub proof fn right_law<P:noise::Primitives,S,C>(ws:w::Workers,idx:Seq<Address>,q:e::State<()>,z:s::Schedule,
    n:nat,arm:bool,x:External<S,C>)
    ensures a::marginal::<P>(g::pushforward(pairs::<P,S,C>(ws,idx,q,z,n,arm,x),|p|g::rtrial(p)),ws,idx,q,z,n,arm),
{
    let make=make::<P,S,C>(ws,idx,q,z,n,arm,x);let project=|p:a::Pair<S,C>|g::rtrial(p);
    let trial=|u:w::Rows|a::trial(w::views::<P>(ws,u,arm),idx,q,z,n);
    compose(rows(ws),make,project);
    assert((|u:w::Rows|project(make(u))) =~= trial) by {
        assert forall|u:w::Rows|project(make(u))==#[trigger] trial(u) by {projection(trial(u),x,u);}
    }
    let mapped=g::pushforward(pairs::<P,S,C>(ws,idx,q,z,n,arm,x),project);
    assert(mapped==g::pushforward(rows(ws),trial));
    assert forall|f:spec_fn(a::Trial)->bool| #[trigger] b::passes(mapped,f)==a::selection::<P>(ws,idx,q,z,n,arm,f) by {
        image(ws,trial,f);
        let row=|u:w::Rows|w::value(f(a::trial(w::views::<P>(ws,u,arm),idx,q,z,n)));
        assert((|u:w::Rows|w::value(f(trial(u)))) =~= row);
        assert(a::selection::<P>(ws,idx,q,z,n,arm,f)==w::integrate(ws,row));
    }
}

pub type Outside<S,C>=g::Trial<S,C,s::Public,g::Bytes,s::Action>;
pub open spec fn external<S,C>(ws:w::Workers,z:s::Schedule,n:nat,x:External<S,C>)->spec_fn(w::Rows)->Outside<S,C> {
    |u:w::Rows|g::Trial{env:a::env(z,ws.len()),host:z.host,test:z.test,state:(x.state)(u),
        tape:Seq::new(n,|i:int|(x.coin)(u,i as nat))}
}
pub open spec fn source<S,C>(ws:w::Workers,z:s::Schedule,n:nat,x:External<S,C>)->a::Law<Outside<S,C>> {
    g::pushforward(rows(ws),external(ws,z,n,x))
}
proof fn view_count<P:noise::Primitives>(ws:w::Workers,u:w::Rows,arm:bool)
    ensures w::views::<P>(ws,u,arm).len()==ws.len(),decreases ws.len(),
{if ws.len()>0 {view_count::<P>(ws.drop_last(),u.drop_last(),arm);}}
pub proof fn left_law<P:noise::Primitives,S,C>(ws:w::Workers,idx:Seq<Address>,q:e::State<()>,z:s::Schedule,
    n:nat,arm:bool,x:External<S,C>)
    ensures g::pushforward(pairs::<P,S,C>(ws,idx,q,z,n,arm,x),|p|g::ltrial(p))==source(ws,z,n,x),
{
    let make=make::<P,S,C>(ws,idx,q,z,n,arm,x);let project=|p:a::Pair<S,C>|g::ltrial(p);
    let emit=external(ws,z,n,x);
    compose(rows(ws),make,project);
    assert((|u:w::Rows|project(make(u))) =~= emit) by {
        assert forall|u:w::Rows|project(make(u))==#[trigger] emit(u) by {
            let v=w::views::<P>(ws,u,arm);let t=a::trial(v,idx,q,z,n);
            projection(t,x,u);view_count::<P>(ws,u,arm);
            assert(project(make(u)).tape =~= emit(u).tape);
        }
    }
}
pub proof fn application<P:noise::Primitives,D:Hash,S,C,F,M,K,T,Directive,Release>(
    deployed:g::World<S,C,s::Public,g::Bytes,s::Action>,propose:g::Propose<M,s::Action,T,Directive>,
    functionality:g::Functionality<F,g::Bytes,s::Action,Directive,K,Release>,publish:g::Publish<M,s::Action,Directive,Release,T,s::Public>,
    real_trials:a::Law<Outside<S,C>>,ideal_trials:a::Law<Outside<(F,M),(K,T)>>,
    x:External<S,C>,y:External<(F,M),(K,T)>,sources:s::Sources,idx:Seq<Address>,q:e::State<()>,z:s::Schedule,n:nat)
    requires ({
        let ws=s::roster::<D>(sources,idx,q,z,n);
        &&& w::good::<P>(ws) && roster::support::mass(ws)>0
        &&& b::identical_law(real_trials,source(ws,z,n,x))
        &&& b::identical_law(ideal_trials,source(ws,z,n,y))
    }),
    ensures ({
        let ws=s::roster::<D>(sources,idx,q,z,n);let target=g::ideal(propose,functionality,publish);let k=two::scale();
        let left=pairs::<P,S,C>(ws,idx,q,z,n,true,x);let right=pairs::<P,(F,M),(K,T)>(ws,idx,q,z,n,false,y);
        let discrepancy=b::loss(deployed,a::world::<D>(),left)+b::loss(target,a::world::<D>(),right);
        &&& traffic::dist(k*b::accepts(deployed,real_trials),k*b::accepts(target,ideal_trials))<=
            w::cost::<P>(ws,s::tester::<D>(idx,q,z,n))+k*discrepancy
        &&& b::passes(real_trials,|_|true)==roster::support::mass(ws)
        &&& b::passes(ideal_trials,|_|true)==roster::support::mass(ws)
    }),
{
    let ws=s::roster::<D>(sources,idx,q,z,n);
    right_law::<P,S,C>(ws,idx,q,z,n,true,x);left_law::<P,S,C>(ws,idx,q,z,n,true,x);
    right_law::<P,(F,M),(K,T)>(ws,idx,q,z,n,false,y);left_law::<P,(F,M),(K,T)>(ws,idx,q,z,n,false,y);
    a::application::<P,D,S,C,F,M,K,T,Directive,Release>(deployed,propose,functionality,publish,real_trials,ideal_trials,
        pairs::<P,S,C>(ws,idx,q,z,n,true,x),pairs::<P,(F,M),(K,T)>(ws,idx,q,z,n,false,y),sources,idx,q,z,n);
}
}
