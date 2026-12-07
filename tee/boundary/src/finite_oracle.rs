//! Exact finite weighted semantics for eager and on-demand oracle sampling.
use vstd::prelude::*;
verus! {
pub type Law<X> = Seq<(X,nat)>;
pub open spec fn weight<X>(d:Law<X>)->nat decreases d.len() {
    if d.len()==0 {0} else {weight(d.drop_last())+d.last().1}
}
pub open spec fn expectation<X>(d:Law<X>,f:spec_fn(X)->nat)->nat decreases d.len() {
    if d.len()==0 {0} else {expectation(d.drop_last(),f)+d.last().1*f(d.last().0)}
}
pub proof fn agree<X>(d:Law<X>,f:spec_fn(X)->nat,g:spec_fn(X)->nat)
    requires forall|x:X| #[trigger] f(x)==g(x),
    ensures expectation(d,f)==expectation(d,g),
    decreases d.len(),
{if d.len()>0 {agree(d.drop_last(),f,g);}}
pub proof fn constant<X>(d:Law<X>,f:spec_fn(X)->nat,v:nat)
    requires forall|x:X| #[trigger] f(x)==v,
    ensures expectation(d,f)==weight(d)*v,
    decreases d.len(),
{
    if d.len()>0 {let b=d.drop_last();constant(b,f,v);
        assert(weight(d)*v==weight(b)*v+d.last().1*v) by(nonlinear_arith) requires weight(d)==weight(b)+d.last().1;
    }else {assert(weight(d)*v==0) by(nonlinear_arith) requires weight(d)==0;}
}
proof fn scaled<X>(d:Law<X>,f:spec_fn(X)->nat,g:spec_fn(X)->nat,a:nat)
    requires forall|x:X| #[trigger] f(x)==a*g(x),
    ensures expectation(d,f)==a*expectation(d,g),
    decreases d.len(),
{
    if d.len()>0 {let b=d.drop_last();let w=d.last().1;let x=d.last().0;scaled(b,f,g,a);
        assert(a*expectation(d,g)==a*expectation(b,g)+w*f(x)) by(nonlinear_arith)
            requires expectation(d,g)==expectation(b,g)+w*g(x),f(x)==a*g(x);
    }else {assert(a*expectation(d,g)==0) by(nonlinear_arith) requires expectation(d,g)==0;}
}
#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(R)]
pub enum Choice<S,L,R> {Determined(S),Leaf(spec_fn(L)->S),Signature(spec_fn(R)->S)}
pub open spec fn advance<S,L,R>(c:Choice<S,L,R>,l:L,r:R)->S {
    match c {Choice::Determined(s)=>s,Choice::Leaf(f)=>f(l),Choice::Signature(f)=>f(r)}
}
pub open spec fn inner<S,L,R>(rs:Law<R>,c:Choice<S,L,R>,l:L,p:spec_fn(S)->nat)->nat {
    expectation(rs,|r:R| p(advance(c,l,r)))
}
pub open spec fn paired<S,L,R>(ls:Law<L>,rs:Law<R>,c:Choice<S,L,R>,p:spec_fn(S)->nat)->nat {
    expectation(ls,|l:L| inner(rs,c,l,p))
}
pub open spec fn demanded<S,L,R>(ls:Law<L>,rs:Law<R>,c:Choice<S,L,R>,p:spec_fn(S)->nat)->nat {
    match c {
        Choice::Determined(s)=>weight(ls)*weight(rs)*p(s),
        Choice::Leaf(f)=>weight(rs)*expectation(ls,|l:L| p(f(l))),
        Choice::Signature(f)=>weight(ls)*expectation(rs,|r:R| p(f(r))),
    }
}
pub proof fn one_step<S,L,R>(ls:Law<L>,rs:Law<R>,c:Choice<S,L,R>,p:spec_fn(S)->nat)
    ensures paired(ls,rs,c,p)==demanded(ls,rs,c,p),
{
    let v=|l:L| inner(rs,c,l,p);
    match c {
        Choice::Determined(s)=>{
            assert forall|l:L| #[trigger] v(l)==weight(rs)*p(s) by {
                constant(rs,|r:R| p(advance(c,l,r)),p(s));
            }
            constant(ls,v,weight(rs)*p(s));
            assert(weight(ls)*weight(rs)*p(s)==weight(ls)*(weight(rs)*p(s))) by(nonlinear_arith);
        },
        Choice::Leaf(f)=>{
            let g=|l:L| p(f(l));
            assert forall|l:L| #[trigger] v(l)==weight(rs)*g(l) by {
                constant(rs,|r:R| p(advance(c,l,r)),g(l));
            }
            scaled(ls,v,g,weight(rs));
        },
        Choice::Signature(f)=>{
            let g=|r:R| p(f(r));
            assert forall|l:L| #[trigger] v(l)==expectation(rs,g) by {
                agree(rs,|r:R| p(advance(c,l,r)),g);
            }
            constant(ls,v,expectation(rs,g));
        },
    }
}
pub open spec fn run<S,L,R>(pair:bool,ls:Law<L>,rs:Law<R>,select:spec_fn(S)->Choice<S,L,R>,
    n:nat,p:spec_fn(S)->nat)->spec_fn(S)->nat decreases n {
    if n==0 {p} else {
        let rest=run(pair,ls,rs,select,(n-1) as nat,p);
        |s:S| if pair {paired(ls,rs,select(s),rest)} else {demanded(ls,rs,select(s),rest)}
    }
}
/// Independence permits erasing unused samples even when a public history influences which draw comes next.
pub proof fn marginal<S,L,R>(ls:Law<L>,rs:Law<R>,select:spec_fn(S)->Choice<S,L,R>,n:nat,p:spec_fn(S)->nat)
    ensures run(true,ls,rs,select,n,p)==run(false,ls,rs,select,n,p),
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat;marginal(ls,rs,select,k,p);
        let r=run(true,ls,rs,select,k,p);
        assert forall|s:S| #[trigger] run(true,ls,rs,select,n,p)(s)==run(false,ls,rs,select,n,p)(s) by {
            one_step(ls,rs,select(s),r);
        }
        assert(run(true,ls,rs,select,n,p) =~= run(false,ls,rs,select,n,p));
    }
}

pub open spec fn power(a:nat,n:nat)->nat decreases n {if n==0 {1} else {a*power(a,(n-1) as nat)}}
pub open spec fn unit<X>()->spec_fn(X)->nat {|_:X| 1nat}
pub proof fn normal<S,L,R>(ls:Law<L>,rs:Law<R>,select:spec_fn(S)->Choice<S,L,R>,n:nat)
    ensures forall|s:S| #[trigger] run(true,ls,rs,select,n,unit::<S>())(s)==power(weight(ls)*weight(rs),n),
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat;let rest=run(true,ls,rs,select,k,unit::<S>());
        let v=power(weight(ls)*weight(rs),k);normal(ls,rs,select,k);
        assert forall|s:S| #[trigger] run(true,ls,rs,select,n,unit::<S>())(s)==power(weight(ls)*weight(rs),n) by {
            let c=select(s);
            assert forall|l:L| #[trigger] inner(rs,c,l,rest)==weight(rs)*v by {
                constant(rs,|r:R| rest(advance(c,l,r)),v);
            }
            constant(ls,|l:L| inner(rs,c,l,rest),weight(rs)*v);
            assert(weight(ls)*(weight(rs)*v)==weight(ls)*weight(rs)*v) by(nonlinear_arith);
        }
    }
}

/// A finite CryptoVerif sampling alphabet can be represented by listing each
/// encoded value once with unit weight. Adversary tapes may have any weights.
pub open spec fn support<X>(d:Law<X>,x:X)->bool {exists|i:int| 0<=i<d.len() && d[i].0==x}
pub open spec fn units<X>(d:Law<X>)->bool {
    (forall|i:int| 0<=i<d.len() ==> #[trigger] d[i].1==1)
    && (forall|i:int,j:int| 0<=i<j<d.len() ==> d[i].0!=d[j].0)
}
pub open spec fn uniform_on<X>(d:Law<X>,alphabet:Set<X>)->bool {
    d.len()>0 && units(d) && forall|x:X| #[trigger] alphabet.contains(x)==support(d,x)
}
pub open spec fn atom<X>(x:X)->spec_fn(X)->nat {|y:X| if x==y {1nat}else{0nat}}
pub proof fn unit_atoms<X>(d:Law<X>,x:X)
    requires units(d),
    ensures weight(d)==d.len(),expectation(d,atom(x))==if support(d,x) {1nat}else{0nat},
    decreases d.len(),
{
    if d.len()>0 {
        let b=d.drop_last();let i=d.len()-1;
        assert forall|j:int| 0<=j<b.len() implies #[trigger] b[j].1==1 by {assert(b[j]==d[j]);}
        assert forall|k:int,j:int| 0<=k<j<b.len() implies b[k].0!=b[j].0 by {assert(b[k]==d[k] && b[j]==d[j]);}
        unit_atoms(b,x);assert(d[i]==d.last());
        if support(b,x) {
            let j=choose|j:int| 0<=j<b.len() && b[j].0==x;assert(d[j]==b[j]);assert(d[j].0!=d[i].0);
        }
        if support(d,x) {let j=choose|j:int| 0<=j<d.len() && d[j].0==x;if j<i {assert(b[j]==d[j]);}}
    }
}
}
