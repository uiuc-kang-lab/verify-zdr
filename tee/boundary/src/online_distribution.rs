//! Finite product expectations preserve a state projection and bounds on reachable outcomes.
use vstd::prelude::*;
use crate::finite_oracle::{self as dist,Choice,Law};
verus! {
pub proof fn expectation_bound<X>(d:Law<X>,f:spec_fn(X)->nat,g:spec_fn(X)->nat,j:spec_fn(X)->nat)
    requires forall|x:X| #[trigger] f(x)<=g(x)+j(x),
    ensures dist::expectation(d,f)<=dist::expectation(d,g)+dist::expectation(d,j),
    decreases d.len(),
{
    if d.len()>0 {
        let b=d.drop_last();let x=d.last().0;let w=d.last().1;expectation_bound(b,f,g,j);
        vstd::arithmetic::mul::lemma_mul_inequality(f(x) as int,(g(x)+j(x)) as int,w as int);
        assert(w*f(x)<=w*g(x)+w*j(x)) by(nonlinear_arith) requires f(x)*w<=(g(x)+j(x))*w;
    }
}
pub proof fn projected<S,T,L,R>(ls:Law<L>,rs:Law<R>,left:spec_fn(S)->Choice<S,L,R>,
    right:spec_fn(T)->Choice<T,L,R>,proj:spec_fn(S)->T,n:nat,test:spec_fn(T)->nat,s:S)
    requires forall|x:S,l:L,r:R| #[trigger] proj(dist::advance(left(x),l,r))==dist::advance(right(proj(x)),l,r),
    ensures dist::run(true,ls,rs,left,n,|x:S| test(proj(x)))(s)==dist::run(true,ls,rs,right,n,test)(proj(s)),
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat;let u=dist::run(true,ls,rs,left,k,|x:S| test(proj(x)));
        let v=dist::run(true,ls,rs,right,k,test);let a=left(s);let b=right(proj(s));
        let x=|l:L| dist::inner(rs,a,l,u);let y=|l:L| dist::inner(rs,b,l,v);
        assert forall|l:L| #[trigger] x(l)==y(l) by {
            let f=|r:R| u(dist::advance(a,l,r));let g=|r:R| v(dist::advance(b,l,r));
            assert forall|r:R| #[trigger] f(r)==g(r) by {
                projected(ls,rs,left,right,proj,k,test,dist::advance(a,l,r));
            }
            dist::agree(rs,f,g);
        }
        dist::agree(ls,x,y);
    }
}
pub proof fn bound<S,L,R>(ls:Law<L>,rs:Law<R>,machine:spec_fn(S)->Choice<S,L,R>,n:nat,s:S,
    valid:spec_fn(S)->bool,p:spec_fn(S)->nat,q:spec_fn(S)->nat,r:spec_fn(S)->nat)
    requires valid(s),forall|x:S,l:L,k:R| valid(x) ==> #[trigger] valid(dist::advance(machine(x),l,k)),
        forall|x:S| valid(x) ==> #[trigger] p(x)<=q(x)+r(x),
    ensures dist::run(true,ls,rs,machine,n,p)(s)<=dist::run(true,ls,rs,machine,n,q)(s)+dist::run(true,ls,rs,machine,n,r)(s),
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat;let a=machine(s);
        let u=dist::run(true,ls,rs,machine,k,p);let v=dist::run(true,ls,rs,machine,k,q);let w=dist::run(true,ls,rs,machine,k,r);
        let x=|l:L| dist::inner(rs,a,l,u);let y=|l:L| dist::inner(rs,a,l,v);let z=|l:L| dist::inner(rs,a,l,w);
        assert forall|l:L| #[trigger] x(l)<=y(l)+z(l) by {
            let f=|r:R| u(dist::advance(a,l,r));let g=|r:R| v(dist::advance(a,l,r));let h=|r:R| w(dist::advance(a,l,r));
            assert forall|rr:R| #[trigger] f(rr)<=g(rr)+h(rr) by {
                bound(ls,rs,machine,k,dist::advance(a,l,rr),valid,p,q,r);
            }
            expectation_bound(rs,f,g,h);
        }
        expectation_bound(ls,x,y,z);
    }
}
}
