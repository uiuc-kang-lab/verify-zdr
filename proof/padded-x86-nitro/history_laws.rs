//! Compare four separate marginal laws on the same bounded observation space.
use vstd::prelude::*;
use roster::{noise,support,traffic,two,workers as w};
use crate::{device_rows as dev,exposure as x,hybrid as h,machine as m,normalized,overlap as z,prices,timed_issuer as t};

verus! {

pub type Mass<T> = spec_fn(T)->nat;
#[verifier::reject_recursive_types(T)]
pub struct Laws<T> {
    pub real:Mass<T>, pub ideal:Mass<T>, pub model_real:Mass<T>, pub model_ideal:Mass<T>,
}
pub open spec fn bins<T>(events:Seq<T>,mass:Mass<T>)->x::Census<T>{
    Seq::new(events.len(),|i:int|x::Bin{observation:events[i],mass:mass(events[i])})
}
pub open spec fn votes<T>(events:Seq<T>,mass:Mass<T>,f:spec_fn(T)->bool)->nat{
    x::tally(bins(events,mass),f)
}
pub open spec fn residual<T>(laws:Laws<T>,v:T)->int {
    (laws.real)(v)+(laws.model_ideal)(v)-(laws.ideal)(v)-(laws.model_real)(v)
}
pub open spec fn positive<T>(laws:Laws<T>)->Mass<T>{
    |v:T| if residual(laws,v)>0 {residual(laws,v) as nat}else{0}
}
pub open spec fn negative<T>(laws:Laws<T>)->Mass<T>{
    |v:T| if residual(laws,v)<0 {(-residual(laws,v)) as nat}else{0}
}
pub open spec fn delta<T>(vs:Seq<T>,laws:Laws<T>,f:spec_fn(T)->bool)->int{
    votes(vs,laws.real,f)+votes(vs,laws.model_ideal,f)-votes(vs,laws.ideal,f)-votes(vs,laws.model_real,f)
}

pub proof fn step<T>(vs:Seq<T>,m:Mass<T>,f:spec_fn(T)->bool) requires vs.len()>0,
    ensures votes(vs,m,f)==votes(vs.drop_last(),m,f)+if f(vs.last()){m(vs.last())}else{0},
{
    assert(bins(vs,m).drop_last() =~= bins(vs.drop_last(),m));
}

proof fn delta_step<T>(vs:Seq<T>,laws:Laws<T>,g:spec_fn(T)->bool) requires vs.len()>0,
    ensures delta(vs,laws,g)==delta(vs.drop_last(),laws,g)+if g(vs.last()){residual(laws,vs.last())}else{0},
{
    step(vs,laws.real,g);step(vs,laws.ideal,g);step(vs,laws.model_real,g);step(vs,laws.model_ideal,g);
}

// The residual is maximized by accepting exactly the surplus observations.
// Timing, bytes, partial transfers and stops can be fields of the same atom.
pub proof fn extremes<T>(vs:Seq<T>,laws:Laws<T>,f:spec_fn(T)->bool)
    ensures ({
        let yes=|_:T|true;let pos= votes(vs,positive(laws),yes);let neg=votes(vs,negative(laws),yes);
        &&& -neg<=delta(vs,laws,f)<=pos
        &&& delta(vs,laws,yes)==pos-neg
        &&& delta(vs,laws,|v:T|residual(laws,v)>0)==pos
    }),decreases vs.len(),
{
    if vs.len()>0{
        let p=vs.drop_last();let v=vs.last();let yes=|_:T|true;
        let surplus=|v:T|residual(laws,v)>0;
        extremes(p,laws,f);
        step(vs,positive(laws),yes);step(vs,negative(laws),yes);
        delta_step(vs,laws,f);delta_step(vs,laws,yes);delta_step(vs,laws,surplus);
        assert(delta(vs,laws,surplus)==delta(p,laws,surplus)+if surplus(v){residual(laws,v)}else{0});
    }
}

pub open spec fn surplus(v:int)->nat {if v>0 {v as nat}else{0}}

// Split one class of histories by any observable predicate, for example
// whether a pending read has returned by the next deadline.
pub proof fn refine<T>(vs:Seq<T>,laws:Laws<T>,selected:spec_fn(T)->bool,cut:spec_fn(T)->bool)
    ensures ({
        let a=delta(vs,laws,|v:T|selected(v)&&cut(v));
        let b=delta(vs,laws,|v:T|selected(v)&&!cut(v));
        let old=delta(vs,laws,selected);
        let up=surplus(a)+surplus(b);let down=surplus(-a)+surplus(-b);
        &&& old==a+b
        &&& up==surplus(old)+if up<down {up}else{down}
    }),decreases vs.len(),
{
    if vs.len()>0 {
        let p=vs.drop_last();
        refine(p,laws,selected,cut);
        delta_step(vs,laws,selected);
        delta_step(vs,laws,|v:T|selected(v)&&cut(v));
        delta_step(vs,laws,|v:T|selected(v)&&!cut(v));
    }
}

proof fn acceptance_gap(actual:nat,ideal:nat,b:nat,c:nat,cost:nat)
    requires -cost<=actual+c-ideal-b<=cost,
    ensures traffic::dist(actual,ideal)<=cost+traffic::dist(b,c),
{}

pub open spec fn reference<P:noise::Primitives,A,S,T>(s:dev::Sources,a:A,p:z::Policy<S>,l:z::Tape<S>,r:z::Tape<S>,
    start:z::Joint<S>,n:nat,proj:x::Projection<S,T>)->x::Fibers<T>{
    |u:w::Rows|seq![x::World{seen:x::model::<P,_,_,_>(s,a,p,l,r,start,n,proj,u),weight:1}]
}

// All four columns are expressed over the same positive denominator. The two
// deployment columns may be enumerated independently of the model's device rows.
pub proof fn release_with_residual<P:noise::Primitives,A,S,T>(s:dev::Sources,a:A,p:z::Policy<S>,l:z::Tape<S>,r:z::Tape<S>,
    start:z::Joint<S>,n:nat,d:nat,caps:Seq<nat>,proj:x::Projection<S,T>,f:spec_fn(T)->bool,
    vs:Seq<T>,laws:Laws<T>,mass:nat,cost:nat)
    requires -cost<=delta(vs,laws,f)<=cost,
        start.issuer.rows.len()==start.issuer.grants.len(),d>0,two::scale()>0,
        forall|v:S| t::supported(#[trigger] l(v)), forall|v:S| t::supported(#[trigger] r(v)),
        forall|v:S,j:t::TimedHistory| (p.vote)(v,j)==f(#[trigger] proj(v,j)),
        h::valid::<P,_>(dev::roster(s),seq![],z::driver(a,true,p,r),start,n),
        normalized::priced::<P,_>(dev::roster(s),seq![],z::driver(a,true,p,r),start,n,d,caps),
        mass>0,
        votes(vs,laws.real,|_:T|true)==mass,votes(vs,laws.ideal,|_:T|true)==mass,
        votes(vs,laws.model_real,|_:T|true)==mass,votes(vs,laws.model_ideal,|_:T|true)==mass,
        ({
            let world=reference::<P,_,_,_>(s,a,p,l,r,start,n,proj);let j=x::joint_mass(s,world);
            &&& j>0
            &&& x::marginal(s,world,true,bins(vs,laws.model_real),j,mass)
            &&& x::marginal(s,world,false,bins(vs,laws.model_ideal),j,mass)
        }),
    ensures ({
        let world=reference::<P,_,_,_>(s,a,p,l,r,start,n,proj);let j=x::joint_mass(s,world);
        let risk=dev::integrate(s,|u:w::Rows|z::risk(a,p,h::channels::<P>(dev::roster(s),u,true)+seq![],start,n,l,r));
        let price=dev::factor(s)*(support::mass(h::laws(dev::roster(s)))*prices::total(caps));
        d*j*traffic::dist(votes(vs,laws.real,f),votes(vs,laws.ideal,f))<=
            d*j*cost+mass*(d*risk+price)
    }),
{
    let u=votes(vs,laws.real,f);let v=votes(vs,laws.ideal,f);
    let b=votes(vs,laws.model_real,f);let c=votes(vs,laws.model_ideal,f);
    acceptance_gap(u,v,b,c,cost);
    let world=reference::<P,_,_,_>(s,a,p,l,r,start,n,proj);
    let j=x::joint_mass(s,world);
    x::marginal_votes(s,world,true,bins(vs,laws.model_real),j,mass,f);
    x::marginal_votes(s,world,false,bins(vs,laws.model_ideal),j,mass,f);
    let cs=|row:w::Rows,bit:bool|h::channels::<P>(dev::roster(s),row,bit)+seq![];
    let vote=|row:w::Rows,bit:bool|h::vote(cs(row,bit),z::driver(a,!bit,p,if bit{l}else{r}),start,n);
    assert forall|row:w::Rows,bit:bool| x::count(#[trigger] world(row),f,bit)==#[trigger] vote(row,bit) by {
        assert(world(row).drop_last() =~= Seq::empty());
        reveal_with_fuel(x::count,2);
        let pair=x::model::<P,_,_,_>(s,a,p,l,r,start,n,proj,row);
        assert(world(row).last()==x::World{seen:pair,weight:1});
        let chosen=z::driver(a,!bit,p,if bit{l}else{r});
        let end=m::run(cs(row,bit),chosen,m::initial(start,cs(row,bit).len()),n);
        if bit {
            assert(pair.left==proj(end.packet,end.issuer.history));
        } else {
            assert(pair.right==proj(end.packet,end.issuer.history));
        }
        assert((p.vote)(end.packet,end.issuer.history)==f(proj(end.packet,end.issuer.history)));
        assert(vote(row,bit)==w::value((p.vote)(end.packet,end.issuer.history)));
    }
    let vx=|row:w::Rows|vote(row,true);let vy=|row:w::Rows|vote(row,false);
    assert(vx =~= (|row:w::Rows|x::count(world(row),f,true)));
    assert(vy =~= (|row:w::Rows|x::count(world(row),f,false)));
    let left=dev::integrate(s,vx);let right=dev::integrate(s,vy);
    assert(j*b==mass*left && j*c==mass*right);
    roster::continuation::scaled(b,c,j);roster::continuation::scaled(left,right,mass);
    dev::application::<P,_,_>(s,a,p,l,r,start,n,d,caps);
    assert(vx =~= (|row:w::Rows|h::vote(cs(row,true),z::driver(a,false,p,l),start,n)));
    assert(vy =~= (|row:w::Rows|h::vote(cs(row,false),z::driver(a,true,p,r),start,n)));
    let risk=dev::integrate(s,|row:w::Rows|z::risk(a,p,cs(row,true),start,n,l,r));
    assert((|row:w::Rows|z::risk(a,p,cs(row,true),start,n,l,r)) =~=
        (|row:w::Rows|z::risk(a,p,h::channels::<P>(dev::roster(s),row,true)+seq![],start,n,l,r)));
    let price=dev::factor(s)*(support::mass(h::laws(dev::roster(s)))*prices::total(caps));
    let gap=traffic::dist(u,v);let model=traffic::dist(b,c);let raw=traffic::dist(left,right);
    assert(d*j*gap<=d*j*cost+mass*(d*risk+price)) by(nonlinear_arith)
        requires gap<=cost+model,j*model==mass*raw,d*raw<=d*risk+price;
}

pub proof fn release<P:noise::Primitives,A,S,T>(s:dev::Sources,a:A,p:z::Policy<S>,l:z::Tape<S>,r:z::Tape<S>,
    start:z::Joint<S>,n:nat,d:nat,caps:Seq<nat>,proj:x::Projection<S,T>,f:spec_fn(T)->bool,
    vs:Seq<T>,laws:Laws<T>,mass:nat)
    requires start.issuer.rows.len()==start.issuer.grants.len(),d>0,two::scale()>0,
        forall|v:S| t::supported(#[trigger] l(v)), forall|v:S| t::supported(#[trigger] r(v)),
        forall|v:S,j:t::TimedHistory| (p.vote)(v,j)==f(#[trigger] proj(v,j)),
        h::valid::<P,_>(dev::roster(s),seq![],z::driver(a,true,p,r),start,n),
        normalized::priced::<P,_>(dev::roster(s),seq![],z::driver(a,true,p,r),start,n,d,caps),
        mass>0,
        votes(vs,laws.real,|_:T|true)==mass,votes(vs,laws.ideal,|_:T|true)==mass,
        votes(vs,laws.model_real,|_:T|true)==mass,votes(vs,laws.model_ideal,|_:T|true)==mass,
        ({
            let world=reference::<P,_,_,_>(s,a,p,l,r,start,n,proj);let j=x::joint_mass(s,world);
            &&& j>0
            &&& x::marginal(s,world,true,bins(vs,laws.model_real),j,mass)
            &&& x::marginal(s,world,false,bins(vs,laws.model_ideal),j,mass)
        }),
    ensures ({
        let world=reference::<P,_,_,_>(s,a,p,l,r,start,n,proj);let j=x::joint_mass(s,world);
        let risk=dev::integrate(s,|u:w::Rows|z::risk(a,p,h::channels::<P>(dev::roster(s),u,true)+seq![],start,n,l,r));
        let price=dev::factor(s)*(support::mass(h::laws(dev::roster(s)))*prices::total(caps));
        d*j*traffic::dist(votes(vs,laws.real,f),votes(vs,laws.ideal,f))<=
            d*j*votes(vs,positive(laws),|_:T|true)+mass*(d*risk+price)
    }),
{
    let yes=|_:T|true;
    extremes(vs,laws,f);
    assert(delta(vs,laws,yes)==0);
    release_with_residual::<P,_,_,_>(s,a,p,l,r,start,n,d,caps,proj,f,vs,laws,mass,votes(vs,positive(laws),yes));
}
}
