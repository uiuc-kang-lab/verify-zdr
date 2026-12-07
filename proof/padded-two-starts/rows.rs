//! Independent weighted draws from two original first-extraction populations.
use crate::{continuation as c,finite,first,noise,odh_traffic as o,probability::Population,
    stopped as st,traffic as t};
use vstd::prelude::*;
verus! {
pub open spec fn width(p:Population)->nat {p.samples*p.samples}
pub open spec fn size(p:Population)->nat {p.contexts*width(p)}
pub open spec fn context(p:Population,r:nat)->nat {r/width(p)}
pub open spec fn key(p:Population,r:nat)->nat {r%width(p)}
pub open spec fn weight(p:Population,r:nat)->nat {(p.weight)(context(p,r))}
pub open spec fn terms(p:Population,f:spec_fn(nat)->nat)->spec_fn(nat)->nat {
    |r:nat|weight(p,r)*f(r)
}
pub open spec fn sum(p:Population,f:spec_fn(nat)->nat)->nat {
    finite::sum(size(p),terms(p,f))
}
pub open spec fn run<P:noise::Primitives>(p:Population,x:o::Callers,y:st::Policies,r:nat,bit:bool)->bool {
    let i=context(p,r);let u=key(p,r);
    st::run::<P>(p.group,x(i),y(i),p.setup(u).public().names,first::honest(p,u),bit)
}
pub proof fn ext(n:nat,a:spec_fn(nat)->nat,b:spec_fn(nat)->nat)
    requires forall|i:nat|i<n ==> #[trigger] a(i)==b(i),
    ensures finite::sum(n,a)==finite::sum(n,b),decreases n,
{if n>0 {ext((n-1) as nat,a,b);}}
pub proof fn marginal<P:noise::Primitives>(p:Population,x:o::Callers,y:st::Policies,bit:bool)
    requires p.samples>0,
    ensures sum(p,|r:nat|if run::<P>(p,x,y,r,bit){1nat}else{0nat})==st::count::<P>(p,x,y,bit),
{
    let n=width(p);let test=st::tester::<P>(p.group,x,y,bit);let base=first::experiment(p,test);
    let f=|r:nat|weight(p,r)*(if run::<P>(p,x,y,r,bit){1nat}else{0nat});
    super::split(p.contexts,n,f);
    assert forall|i:nat|finite::sum(n,|j:nat|f(i*n+j))==#[trigger] super::by_key(base,test,i,true) by {
        assert forall|u:nat|u<n implies f(i*n+u)==#[trigger] super::draw(base,test,i,u,true) by {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse((i*n+u) as int,n as int,i as int,u as int);
            if run::<P>(p,x,y,i*n+u,bit) {} else {}
        }
        ext(n,|u:nat|f(i*n+u),|u:nat|super::draw(base,test,i,u,true));
    }
    assert((|i:nat|finite::sum(n,|j:nat|f(i*n+j))) =~= (|i:nat|super::by_key(base,test,i,true)));
    assert(finite::sum(p.contexts*n,f)==finite::sum(p.contexts,|i:nat|super::by_key(base,test,i,true)));
    assert(st::count::<P>(p,x,y,bit)==super::direct(base,test,true));
    assert(super::direct(base,test,true)==finite::sum(p.contexts,|i:nat|super::by_key(base,test,i,true)));
    assert(terms(p,|r:nat|if run::<P>(p,x,y,r,bit){1nat}else{0nat}) =~= f);
    assert(sum(p,|r:nat|if run::<P>(p,x,y,r,bit){1nat}else{0nat})==finite::sum(p.contexts*n,f));
    assert((|r:nat|weight(p,r)*(if run::<P>(p,x,y,r,bit){1nat}else{0nat})) =~= f);
}
pub proof fn swap(a:Population,b:Population,f:spec_fn(nat,nat)->nat)
    ensures sum(a,|i:nat|sum(b,|j:nat|f(i,j)))==sum(b,|j:nat|sum(a,|i:nat|f(i,j))),
{
    let row=|i:nat,j:nat|weight(a,i)*(weight(b,j)*f(i,j));
    c::transpose_rows(size(a),size(b),row);
    let outer=|i:nat|weight(a,i)*sum(b,|j:nat|f(i,j));
    let inner=|j:nat|weight(b,j)*sum(a,|i:nat|f(i,j));
    assert forall|i:nat|#[trigger] outer(i)==finite::sum(size(b),|j:nat|row(i,j)) by {
        let g=|j:nat|weight(b,j)*f(i,j);
        super::factor(size(b),weight(a,i),g);
        assert(terms(b,|j:nat|f(i,j)) =~= g);
        assert(sum(b,|j:nat|f(i,j))==finite::sum(size(b),g));
        assert(outer(i)==weight(a,i)*finite::sum(size(b),g));
        assert(weight(a,i)*finite::sum(size(b),g)==finite::sum(size(b),|j:nat|weight(a,i)*g(j)));
        assert((|j:nat|weight(a,i)*g(j)) =~= (|j:nat|row(i,j)));
    }
    assert forall|j:nat|#[trigger] inner(j)==finite::sum(size(a),|i:nat|row(i,j)) by {
        let g=|i:nat|weight(a,i)*f(i,j);
        super::factor(size(a),weight(b,j),g);
        assert(terms(a,|i:nat|f(i,j)) =~= g);
        assert(sum(a,|i:nat|f(i,j))==finite::sum(size(a),g));
        assert(inner(j)==weight(b,j)*finite::sum(size(a),g));
        assert(weight(b,j)*finite::sum(size(a),g)==finite::sum(size(a),|i:nat|weight(b,j)*g(i)));
        assert((|i:nat|weight(b,j)*g(i)) =~= (|i:nat|row(i,j))) by {
            assert forall|i:nat|#[trigger] row(i,j)==weight(b,j)*g(i) by {
                assert(weight(a,i)*(weight(b,j)*f(i,j))==weight(b,j)*(weight(a,i)*f(i,j))) by(nonlinear_arith);
            }
        }
    }
    assert(terms(a,|i:nat|sum(b,|j:nat|f(i,j))) =~= outer);
    assert(terms(b,|j:nat|sum(a,|i:nat|f(i,j))) =~= inner);
    assert(outer =~= (|i:nat|finite::sum(size(b),|j:nat|row(i,j))));
    assert(inner =~= (|j:nat|finite::sum(size(a),|i:nat|row(i,j))));
}
pub proof fn collect(p:Population,a:spec_fn(nat)->nat,b:spec_fn(nat)->nat,fee:spec_fn(nat)->nat,k:nat)
    requires forall|i:nat|i<size(p) ==> t::dist(k*a(i),k*b(i))<=#[trigger] fee(i),
    ensures t::dist(k*sum(p,a),k*sum(p,b))<=sum(p,fee),
{
    let l=|i:nat|weight(p,i)*a(i);let r=|i:nat|weight(p,i)*b(i);let q=|i:nat|weight(p,i)*fee(i);
    assert forall|i:nat|i<size(p) implies t::dist(k*l(i),k*r(i))<=#[trigger] q(i) by {
        let w=weight(p,i);c::scaled(k*a(i),k*b(i),w);
        assert(k*l(i)==w*(k*a(i)) && k*r(i)==w*(k*b(i))) by(nonlinear_arith) requires l(i)==w*a(i),r(i)==w*b(i);
        assert(w*t::dist(k*a(i),k*b(i))<=w*fee(i)) by(nonlinear_arith) requires t::dist(k*a(i),k*b(i))<=fee(i);
    }
    assert(terms(p,a) =~= l);assert(terms(p,b) =~= r);assert(terms(p,fee) =~= q);
    c::collect(size(p),l,r,q,k);
}
}
