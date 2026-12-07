//! A shared part of two execution laws may carry infinite or atomless traces.
use crate::joint as j;
use vstd::prelude::*;

verus! {
pub type SetOf<X> = spec_fn(X)->bool;
pub type Mass<X> = spec_fn(SetOf<X>)->real;

pub open spec fn both<X>(a:SetOf<X>,b:SetOf<X>)->SetOf<X> {|x:X|a(x) && b(x)}
pub open spec fn outside<X>(a:SetOf<X>,b:SetOf<X>)->SetOf<X> {|x:X|a(x) && !b(x)}
pub open spec fn observed<X,H>(trace:spec_fn(X)->H,test:SetOf<H>)->SetOf<X> {
    |x:X|test(trace(x))
}

// Only the four event masses used for this particular test are needed.
// A countably additive probability measure satisfies this identity whenever
// the events are measurable. No measure on all subsets of X is required.
pub open spec fn splits<X>(mass:Mass<X>,event:SetOf<X>,good:SetOf<X>)->bool {
    &&& mass(event)==mass(both(event,good))+mass(outside(event,good))
    &&& 0real<=mass(outside(event,good))<=1real-mass(good)
}

// Each arm may have its own unrestricted residual law. The common source
// describes only the certified part of each arm (in unconditional units).
pub proof fn application<X,H>(mass:Mass<X>,good:SetOf<X>,
    left:spec_fn(X)->H,right:spec_fn(X)->H,test:SetOf<H>,p:real,q:real)
    requires
        0real<=mass(good)<=1real,
        forall|x:X| #[trigger] good(x) ==> left(x)==right(x),
        ({
            let a=both(observed(left,test),good);let b=both(observed(right,test),good);
            &&& mass(a)<=p<=mass(a)+1real-mass(good)
            &&& mass(b)<=q<=mass(b)+1real-mass(good)
        }),
    ensures p<=q+1real-mass(good),q<=p+1real-mass(good),
{
    assert(both(observed(left,test),good) =~= both(observed(right,test),good));
}

// A coupling giving each arm its actual marginal law is one construction.
pub proof fn coupled<X,H>(mass:Mass<X>,good:SetOf<X>,
    left:spec_fn(X)->H,right:spec_fn(X)->H,test:SetOf<H>)
    requires 0real<=mass(good)<=1real,
        forall|x:X| #[trigger] good(x) ==> left(x)==right(x),
        splits(mass,observed(left,test),good),splits(mass,observed(right,test),good),
    ensures ({
        let p=mass(observed(left,test));let q=mass(observed(right,test));
        &&& p<=q+1real-mass(good)
        &&& q<=p+1real-mass(good)
    }),
{
    application(mass,good,left,right,test,mass(observed(left,test)),mass(observed(right,test)));
}

// Encoding absence at each index preserves finite stopping and infinite runs.
// Row must include the entire observation of a round.
pub type Trace<Row> = spec_fn(nat)->Option<Row>;
pub proof fn rounds<X,Row>(mass:Mass<X>,good:SetOf<X>,
    left:spec_fn(X)->Trace<Row>,right:spec_fn(X)->Trace<Row>,test:SetOf<Trace<Row>>,p:real,q:real)
    requires 0real<=mass(good)<=1real,
        forall|x:X,i:nat| good(x) ==> #[trigger] left(x)(i)==right(x)(i),
        ({
            let a=both(observed(left,test),good);let b=both(observed(right,test),good);
            &&& mass(a)<=p<=mass(a)+1real-mass(good)
            &&& mass(b)<=q<=mass(b)+1real-mass(good)
        }),
    ensures p<=q+1real-mass(good),q<=p+1real-mass(good),
{
    assert forall|x:X| #[trigger] good(x) implies left(x)==right(x) by {
        assert(left(x) =~= right(x));
    }
    application(mass,good,left,right,test,p,q);
}

#[verifier::reject_recursive_types(X)]
pub struct Source<X,S,C> {
    pub state:spec_fn(X)->S,
    pub length:spec_fn(X)->Option<nat>, // None permits arbitrarily many rounds.
    pub coin:spec_fn(X,nat)->C,
}
pub open spec fn coins<X,S,C>(src:Source<X,S,C>,x:X,n:nat)->Seq<C> {
    let len=match (src.length)(x) {Some(k) if k<n => k,_=>n};
    Seq::new(len,|i:int|(src.coin)(x,i as nat))
}
pub open spec fn history<X,S,C,P,U,A>(w:j::World<S,C,P,U,A>,e:j::Env<P,U>,f:j::Host<P,A>,
    src:Source<X,S,C>,x:X,n:nat)->j::History<P> {
    j::run(w,e,f,(src.state)(x),seq![],coins(src,x,n))
}
pub open spec fn trace<X,S,C,P,U,A>(w:j::World<S,C,P,U,A>,e:j::Env<P,U>,f:j::Host<P,A>,
    src:Source<X,S,C>)->spec_fn(X)->Trace<j::Round<P>> {
    |x:X| |i:nat| {let h=history(w,e,f,src,x,i+1);if i<h.len() {Some(h[i as int])} else {None}}
}
pub proof fn joint_game<X,S,R,C,T,P,U,A>(left:j::World<S,C,P,U,A>,right:j::World<R,T,P,U,A>,
    e:j::Env<P,U>,f:j::Host<P,A>,l:Source<X,S,C>,r:Source<X,R,T>,
    mass:Mass<X>,good:SetOf<X>,test:SetOf<Trace<j::Round<P>>>,p:real,q:real)
    requires 0real<=mass(good)<=1real,
        forall|x:X,n:nat| good(x) ==> ({
            let a=#[trigger] coins(l,x,n);let b=coins(r,x,n);
            // Unequal lengths are harmless when the two observed histories agree.
            if a.len()==b.len() {j::first(left,right,e,f,(l.state)(x),(r.state)(x),seq![],a,b).is_none()}
            else {history(left,e,f,l,x,n)==history(right,e,f,r,x,n)}
        }),
        ({
            let a=both(observed(trace(left,e,f,l),test),good);
            let b=both(observed(trace(right,e,f,r),test),good);
            &&& mass(a)<=p<=mass(a)+1real-mass(good)
            &&& mass(b)<=q<=mass(b)+1real-mass(good)
        }),
    ensures p<=q+1real-mass(good),q<=p+1real-mass(good),
{
    let a=trace(left,e,f,l);let b=trace(right,e,f,r);
    assert forall|x:X,i:nat| good(x) implies #[trigger] a(x)(i)==b(x)(i) by {
        let lc=coins(l,x,i+1);let rc=coins(r,x,i+1);
        if lc.len()==rc.len() {
            j::exact_first(left,right,e,f,(l.state)(x),(r.state)(x),seq![],lc,rc);
        }
    }
    rounds(mass,good,a,b,test,p,q);
}

// Approximate a measurable trace test by a finite-prefix test in both arms.
// The two prefix probabilities can come from independently constructed laws.
pub open spec fn approximates(p:real,q:real,eps:real,tol:real)->bool {
    exists|a:real,b:real| approx_pair(p,q,eps,tol,a,b)
}
pub open spec fn approx_pair(p:real,q:real,eps:real,tol:real,a:real,b:real)->bool {
    p-tol<=a<=p+tol && q-tol<=b<=q+tol && a<=b+eps && b<=a+eps
}
pub proof fn prefix_limit(p:real,q:real,eps:real)
    requires forall|tol:real| tol>0real ==> #[trigger] approximates(p,q,eps,tol),
    ensures p<=q+eps,q<=p+eps,
{
    if p>q+eps || q>p+eps {
        let delta=if p>q+eps {p-q-eps} else {q-p-eps};
        let tol=delta/4real;
        assert(approximates(p,q,eps,tol));
        let (a,b)=choose|a:real,b:real| approx_pair(p,q,eps,tol,a,b);
        assert(false);
    }
}
}
