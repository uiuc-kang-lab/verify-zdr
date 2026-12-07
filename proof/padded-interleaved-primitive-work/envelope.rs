//! Resource envelope for the unchanged dynamically dispatched stopped experiment.
use vstd::prelude::*;
use confined_boundary::{effects::Hash,noise_nk::Primitives};
use roster::{noise,support,traffic,workers as w};
use crate::{actors,complete as c,designation as des,dispatch_population as pop,dynamic as x,
    dynamic_emission as send,hybrid as h,joint_law as law,outer_meter,prices,public_charge as boot,setup as outer,stops};
verus! {
pub struct Limits {pub workers:nat,pub per_worker:nat,pub first:nat,pub exhausted:nat}
pub open spec fn resources(caps:Seq<nat>,limit:Limits)->bool{
    caps.len()<=limit.workers && forall|i:int|0<=i<caps.len() ==> #[trigger] caps[i]<=limit.per_worker
}
proof fn maximum(caps:Seq<nat>,m:nat)
    requires forall|i:int|0<=i<caps.len() ==> #[trigger] caps[i]<=m,
    ensures prices::total(caps)<=caps.len()*m,decreases caps.len(),
{
    if caps.len()>0{
        assert forall|i:int|0<=i<caps.drop_last().len() implies #[trigger] caps.drop_last()[i]<=m by{assert(caps[i]==caps.drop_last()[i]);}
        maximum(caps.drop_last(),m);assert(caps.last()<=m);
        assert(caps.len()*m==caps.drop_last().len()*m+m) by(nonlinear_arith) requires caps.len()==caps.drop_last().len()+1;
    }
}
pub open spec fn failed_mass(ws:w::Workers,plan:law::Plans)->nat{
    (law::all(ws,plan)-law::scale(ws,plan)*support::mass(ws)) as nat
}
pub open spec fn residuals<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(v:c::Case<S,K,T,L,R,Y>,params:c::Params<P>,
    choice:c::Choice,policy:send::Policy,limit:Limits)->spec_fn(Seq<x::Bytes>)->bool{
    |cs:Seq<x::Bytes>|{let p=c::active(params,choice,cs);let s=v.roster;let ws=h::laws(s);
        &&& (support::mass(ws)<=limit.first || w::integrate(ws,|u:w::Rows|send::gap::<N,D,P>(s,p,v.tape,v.fuel,policy,u))<=limit.first)
        &&& (failed_mass(ws,v.plan)<=limit.exhausted || stops::tally(ws,v.plan,stops::stops(stops::disagree(
            c::left_fail(v,params),pop::raw::<N,D,P>(s,p,v.tape,v.fuel,policy))))<=limit.exhausted)
    }
}
// The unconditional choice requires only aggregate masses, even for empty coin laws.
proof fn all_supported<C>(laws:Seq<des::Law<C>>,pre:Seq<C>,ok:spec_fn(Seq<C>)->bool)
    requires forall|cs:Seq<C>|#[trigger] ok(cs),
    ensures des::supported(laws,pre,ok),decreases laws.len(),
{
    if laws.len()>0{
        assert forall|j:int|0<=j<laws[0].len() && #[trigger] laws[0][j].1>0 implies des::supported(laws.skip(1),pre.push(laws[0][j].0),ok)
            by{all_supported(laws.skip(1),pre.push(laws[0][j].0),ok);}
    }
}
pub proof fn fallback<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(v:c::Case<S,K,T,L,R,Y>,params:c::Params<P>,
    choice:c::Choice,policy:send::Policy,limit:Limits)
    requires support::mass(h::laws(v.roster))<=limit.first,failed_mass(h::laws(v.roster),v.plan)<=limit.exhausted,
    ensures des::supported(params.coins,seq![],residuals::<N,D,_,_,_,_,_,_,_>(v,params,choice,policy,limit)),
{all_supported(params.coins,seq![],residuals::<N,D,_,_,_,_,_,_,_>(v,params,choice,policy,limit));}
pub open spec fn ceiling(ws:w::Workers,plan:law::Plans,d:nat,limit:Limits)->nat{
    let k=law::scale(ws,plan);
    k*support::mass(ws)*(limit.workers*limit.per_worker)+d*(k*limit.first+limit.exhausted)
}
pub proof fn leaf<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(v:c::Case<S,K,T,L,R,Y>,params:c::Params<P>,
    choice:c::Choice,cs:Seq<x::Bytes>,policy:send::Policy,d:nat,limit:Limits)
    requires law::admissible(h::laws(v.roster),v.plan),resources(v.caps,limit),residuals::<N,D,_,_,_,_,_,_,_>(v,params,choice,policy,limit)(cs),
    ensures pop::bounds::<N,D,_,_,_,_,_,_,_>(v,params,choice,cs,policy,d).fee<=ceiling(h::laws(v.roster),v.plan,d,limit),
{
    let s=v.roster;let ws=h::laws(s);let p=c::active(params,choice,cs);
    let gap=|u:w::Rows|send::gap::<N,D,P>(s,p,v.tape,v.fuel,policy,u);
    let one=|_:w::Rows|1nat;let zero=|_:w::Rows|0nat;
    assert forall|u:w::Rows|h::supported(s,u) implies traffic::dist(1*gap(u),1*zero(u))<=#[trigger] one(u) by{}
    h::gather(s,gap,zero,one,1);support::constant(ws,0);support::constant(ws,1);
    let l=c::left_fail(v,params);let r=pop::raw::<N,D,P>(s,p,v.tape,v.fuel,policy);
    stops::failure_bound(ws,v.plan,l,r);law::denominator(ws,v.plan);maximum(v.caps,limit.per_worker);
    let k=law::scale(ws,v.plan);let m=support::mass(ws);let f=stops::tally(ws,v.plan,stops::stops(stops::disagree(l,r)));
    let a=prices::total(v.caps);let g=w::integrate(ws,gap);
    assert(a<=limit.workers*limit.per_worker) by(nonlinear_arith) requires a<=v.caps.len()*limit.per_worker,v.caps.len()<=limit.workers;
    assert(k*m*a+d*(k*g+f)<=ceiling(ws,v.plan,d,limit)) by(nonlinear_arith)
        requires a<=limit.workers*limit.per_worker,g<=limit.first,f<=limit.exhausted,
            ceiling(ws,v.plan,d,limit)==k*m*(limit.workers*limit.per_worker)+d*(k*limit.first+limit.exhausted);
}
pub proof fn active<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(v:c::Case<S,K,T,L,R,Y>,params:c::Params<P>,
    choice:c::Choice,policy:send::Policy,d:nat,limit:Limits)
    requires law::admissible(h::laws(v.roster),v.plan),resources(v.caps,limit),des::supported(params.coins,seq![],residuals::<N,D,_,_,_,_,_,_,_>(v,params,choice,policy,limit)),
    ensures pop::live::<N,D,_,_,_,_,_,_,_>(v,params,choice,policy,d).fee<=des::mass(params.coins)*ceiling(h::laws(v.roster),v.plan,d,limit),
{
    let fee=|cs:Seq<x::Bytes>|pop::bounds::<N,D,_,_,_,_,_,_,_>(v,params,choice,cs,policy,d).fee;
    let z=c::fixed_value::<x::Bytes>(0);let cap=ceiling(h::laws(v.roster),v.plan,d,limit);
    let ok=residuals::<N,D,_,_,_,_,_,_,_>(v,params,choice,policy,limit);
    let goal=|cs:Seq<x::Bytes>|1nat*traffic::dist(fee(cs),z(cs))<=cap;
    assert forall|cs:Seq<x::Bytes>|#[trigger] ok(cs) implies goal(cs) by{leaf::<N,D,_,_,_,_,_,_,_>(v,params,choice,cs,policy,d,limit);}
    des::widen(params.coins,seq![],ok,goal);des::product(params.coins,seq![],fee,z,1,cap);c::constant::<x::Bytes>(params.coins,seq![],0);
    let reports=|cs:Seq<x::Bytes>|pop::bounds::<N,D,_,_,_,_,_,_,_>(v,params,choice,cs,policy,d);
    assert(fee =~= (|cs:Seq<x::Bytes>|reports(cs).fee));
    assert(des::integrate(params.coins,seq![],z)==0);
    assert(des::integrate(params.coins,seq![],fee)<=des::mass(params.coins)*cap);
    assert(pop::live::<N,D,_,_,_,_,_,_,_>(v,params,choice,policy,d).fee==des::integrate(params.coins,seq![],fee));
}
pub open spec fn charge<S,K,T,L,R,Y,P:Primitives>(s:c::Setup<S,K,T,L,R,Y>,params:c::Params<P>,d:nat,limit:Limits)->nat{
    match s{c::Setup::Live(v)=>des::mass(params.coins)*ceiling(h::laws(v.roster),v.plan,d,limit),c::Setup::Stopped(_)=>d}
}
proof fn lift<U>(rows:outer::Law<U>,get:spec_fn(U)->outer::Counts,cap:spec_fn(U)->nat,common:nat)
    requires forall|j:int|0<=j<rows.len() && (#[trigger] rows[j]).1>0 ==> get(rows[j].0).fee<=cap(rows[j].0),
    ensures outer::mix(rows,common,get,|b:outer::Counts|b.fee)<=outer::sum(rows,|u:U,w:nat|outer::copies(w,common,get(u).tapes)*cap(u)),decreases rows.len(),
{
    if rows.len()>0{
        let pre=rows.drop_last();let(u,w)=rows.last();
        assert forall|j:int|0<=j<pre.len() && (#[trigger] pre[j]).1>0 implies get(pre[j].0).fee<=cap(pre[j].0) by{assert(rows[j]==pre[j]);}
        lift(pre,get,cap,common);
        let n=outer::copies(w,common,get(u).tapes);
        assert(n*get(u).fee<=n*cap(u)) by(nonlinear_arith) requires n==0 || get(u).fee<=cap(u);
    }
}
pub proof fn application<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y,U,Seed>(rows:outer::Law<(U,Seed)>,make:spec_fn(U)->(c::Setup<S,K,T,L,R,Y>,c::Params<P>),
    prefix:spec_fn(U)->actors::Full,api:boot::Interface<Seed,Y,L>,choice:c::Choice,policy:send::Policy,d:nat,limit:spec_fn((U,Seed))->Limits)
    requires forall|j:int|0<=j<rows.len() && (#[trigger] rows[j]).1>0 ==> {
        let u=rows[j].0;let(s,p)=make(u.0);match boot::configured(s,prefix(u.0),u.1,api){c::Setup::Live(v)=>
            law::admissible(h::laws(v.roster),v.plan) && resources(v.caps,limit(u)) &&
            des::supported(p.coins,seq![],residuals::<N,D,_,_,_,_,_,_,_>(v,p,choice,policy,limit(u))),_=>true}},
    ensures ({
        let old=c::law_counts::<N,D,_,_,_,_,_,_,_,_,_>(make,prefix,api,choice,d);let common=outer::denominator(rows,old);
        let get=pop::mixture::<N,D,_,_,_,_,_,_,_,_,_>(make,prefix,api,choice,policy,d);
        outer::mix(rows,common,get,|b:outer::Counts|b.fee)<=outer::sum(rows,|u:(U,Seed),w:nat|{
            let(s,p)=make(u.0);outer::copies(w,common,get(u).tapes)*charge(s,p,d,limit(u))})
    }),
{
    let old=c::law_counts::<N,D,_,_,_,_,_,_,_,_,_>(make,prefix,api,choice,d);let common=outer::denominator(rows,old);
    let get=pop::mixture::<N,D,_,_,_,_,_,_,_,_,_>(make,prefix,api,choice,policy,d);
    let cap=|u:(U,Seed)|{let(s,p)=make(u.0);charge(s,p,d,limit(u))};
    assert forall|j:int|0<=j<rows.len() && (#[trigger] rows[j]).1>0 implies get(rows[j].0).fee<=cap(rows[j].0) by{
        let u=rows[j].0;let(s,p)=make(u.0);match s{c::Setup::Stopped(st)=>{c::stopped::<N,D,_,S,K,T,L,R,Y>(st,p,choice,d);
            let b=c::cases::<N,D,_,S,K,T,L,R,Y>(s,p,choice,d);
            assert(traffic::dist(b.real,b.ideal)<=1);
            assert(b.fee<=d) by(nonlinear_arith) requires b.fee==d || b.fee==d*traffic::dist(b.real,b.ideal),traffic::dist(b.real,b.ideal)<=1;
            assert(get(u).fee==b.fee);},
        c::Setup::Live(_)=>{let v=boot::configured(s,prefix(u.0),u.1,api)->Live_0;active::<N,D,_,_,_,_,_,_,_>(v,p,choice,policy,d,limit(u));
            assert(get(u).fee==pop::live::<N,D,_,S,K,T,L,R,Y>(v,p,choice,policy,d).fee);
            assert(cap(u)==des::mass(p.coins)*ceiling(h::laws(v.roster),v.plan,d,limit(u)));}}
    }
    lift(rows,get,cap,common);
    assert((|u:(U,Seed),w:nat|outer::copies(w,common,get(u).tapes)*cap(u)) =~= (|u:(U,Seed),w:nat|{
        let(s,p)=make(u.0);outer::copies(w,common,get(u).tapes)*charge(s,p,d,limit(u))}));
}
}
