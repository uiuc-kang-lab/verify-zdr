//! Mix initial caller/scheduler choices without bias towards a larger roster.
use crate::{continuation as c,noise,routing,support,traffic as t,two,workers as w};
use vstd::prelude::*;
verus! {
pub struct Case {pub roster:w::Workers,pub policy:routing::Policy,pub fuel:nat,pub weight:nat}
pub type Cases=Seq<Case>;
pub open spec fn tester(x:Case)->w::Test {routing::observer(x.policy,x.fuel)}
pub open spec fn supported<P:noise::Primitives>(x:Case)->bool {
    forall|i:int|0<=i<x.roster.len() ==> #[trigger] support::supported::<P>(x.roster[i])
}
pub open spec fn mass(x:Case)->nat {support::mass(x.roster)}
pub open spec fn copies(x:Case,common:nat)->nat {x.weight*(common/mass(x))}
pub open spec fn sum(s:Cases,f:spec_fn(Case)->nat)->nat decreases s.len() {
    if s.len()==0 {0}else{sum(s.drop_last(),f)+f(s.last())}
}
pub open spec fn admissible<P:noise::Primitives>(s:Cases,d:nat)->bool {
    d>0 && forall|i:int|0<=i<s.len() ==> {
        &&& #[trigger] supported::<P>(s[i]) &&& mass(s[i])>0 &&& (d/mass(s[i]))*mass(s[i])==d
    }
}
pub open spec fn count<P:noise::Primitives>(s:Cases,d:nat,bit:bool)->nat {
    sum(s,|x:Case|copies(x,d)*w::endpoint::<P>(x.roster,tester(x),bit))
}
pub open spec fn charge<P:noise::Primitives>(s:Cases,d:nat)->nat {
    sum(s,|x:Case|copies(x,d)*w::cost::<P>(x.roster,tester(x)))
}
pub open spec fn population(s:Cases,d:nat)->nat {
    sum(s,|x:Case|copies(x,d)*w::integrate(x.roster,|_:w::Rows|1nat))
}
pub open spec fn total_weight(s:Cases)->nat {sum(s,|x:Case|x.weight)}
pub proof fn compare<P:noise::Primitives>(s:Cases,d:nat)
    requires admissible::<P>(s,d),
    ensures population(s,d)==d*total_weight(s),
        t::dist(two::scale()*count::<P>(s,d,false),two::scale()*count::<P>(s,d,true))<=charge::<P>(s,d),
    decreases s.len(),
{
    hide(two::scale);hide(w::integrate);hide(w::cost);hide(w::endpoint);hide(support::mass);
    if s.len()>0 {
        let x=s.last();let p=s.drop_last();let m=mass(x);let q=copies(x,d);let k=two::scale();
        assert(supported::<P>(s[s.len()-1]));assert(s[s.len()-1]==x);
        assert(admissible::<P>(p,d)) by {
            assert forall|i:int|0<=i<p.len() implies {
                &&& #[trigger] supported::<P>(p[i]) &&& mass(p[i])>0 &&& (d/mass(p[i]))*mass(p[i])==d
            } by {assert(p[i]==s[i]);}
        }
        compare::<P>(p,d);support::roster::<P>(x.roster);support::normalization(x.roster);
        let test=tester(x);w::comparison::<P>(x.roster,test);
        assert(q*m==d*x.weight) by(nonlinear_arith) requires (d/m)*m==d,q==x.weight*(d/m);
        assert(d*total_weight(s)==d*total_weight(p)+d*x.weight) by(nonlinear_arith)
            requires total_weight(s)==total_weight(p)+x.weight;
        let n=|b:bool|w::endpoint::<P>(x.roster,test,b);let fee=w::cost::<P>(x.roster,test);
        let prior=|b:bool|count::<P>(p,d,b);let all=|b:bool|count::<P>(s,d,b);
        assert forall|b:bool|k*#[trigger] all(b)==k*prior(b)+q*(k*n(b)) by {
            assert(all(b)==prior(b)+q*n(b));
            assert(k*all(b)==k*prior(b)+q*(k*n(b))) by(nonlinear_arith) requires all(b)==prior(b)+q*n(b);
        }
        c::scaled(k*n(false),k*n(true),q);
        assert(q*t::dist(k*n(false),k*n(true))<=q*fee) by(nonlinear_arith) requires t::dist(k*n(false),k*n(true))<=fee;
        assert(w::integrate(x.roster,|_:w::Rows|1nat)==m);
        assert(population(s,d)==population(p,d)+q*m);
        assert(population(s,d)==d*total_weight(s));
        assert(charge::<P>(s,d)==charge::<P>(p,d)+q*fee);
        assert(t::dist(q*(k*n(false)),q*(k*n(true)))<=q*fee);
        assert(t::dist(k*prior(false),k*prior(true))<=charge::<P>(p,d));
        assert(t::dist(k*all(false),k*all(true))<=charge::<P>(s,d));
    }else{
        assert(population(s,d)==0 && total_weight(s)==0 && charge::<P>(s,d)==0);
        assert(d*total_weight(s)==0) by(nonlinear_arith) requires total_weight(s)==0;
        assert(count::<P>(s,d,false)==count::<P>(s,d,true));
    }
}
pub open spec fn denominator(s:Cases)->nat decreases s.len() {
    if s.len()==0 {1nat}else{denominator(s.drop_last())*mass(s.last())}
}
pub proof fn denominator_works<P:noise::Primitives>(s:Cases)
    requires forall|i:int|0<=i<s.len() ==> #[trigger] supported::<P>(s[i]) && mass(s[i])>0,
    ensures admissible::<P>(s,denominator(s)),decreases s.len(),
{
    if s.len()>0 {
        let p=s.drop_last();let m=mass(s.last());let a=denominator(p);let d=denominator(s);
        assert forall|i:int|0<=i<p.len() implies #[trigger] supported::<P>(p[i]) && mass(p[i])>0 by {
            assert(p[i]==s[i]);
        }
        denominator_works::<P>(p);assert(supported::<P>(s[s.len()-1]));assert(s.last()==s[s.len()-1]);assert(m>0);assert(d>0) by(nonlinear_arith)
            requires a>0,m>0,d==a*m;
        assert forall|i:int|0<=i<s.len() implies {
            &&& #[trigger] supported::<P>(s[i]) &&& mass(s[i])>0 &&& (d/mass(s[i]))*mass(s[i])==d
        } by {
            let k=mass(s[i]);let f=if i<p.len() {(a/k)*m} else {a};
            if i<p.len() {
                assert(s[i]==p[i]);assert(supported::<P>(p[i]));assert((a/k)*k==a);
                assert(k*f==d) by(nonlinear_arith) requires (a/k)*k==a,f==(a/k)*m,d==a*m;
            }else{assert(s[i]==s.last());assert(k*f==d) by(nonlinear_arith) requires k==m,f==a,d==a*m;}
            vstd::arithmetic::div_mod::lemma_div_multiples_vanish(f as int,k as int);
            assert((d/k)*k==d) by(nonlinear_arith) requires d/k==f,k*f==d;
        }
    }
}
}
