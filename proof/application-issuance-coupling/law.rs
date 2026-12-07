// Exact cost of refining a finite public observation.
pub mod issuance_law {
use super::*;
use confined_boundary::finite_oracle::{Law, expectation, weight};
use confined_boundary::receipt_public_law::{atom,indicator,restricted,support};
use super::issuer_overlap::project;

verus! {

pub open spec fn count<X>(a:Law<X>,t:spec_fn(X)->bool) -> nat {
    expectation(a,indicator(t))
}
pub open spec fn score<X>(a:Law<X>,b:Law<X>,t:spec_fn(X)->bool) -> int {
    (count(a,t)*weight(b)) as int - (count(b,t)*weight(a)) as int
}
pub open spec fn signed<X>(a:Law<X>,b:Law<X>,x:X) -> int {
    (atom(a,x)*weight(b)) as int - (atom(b,x)*weight(a)) as int
}
pub open spec fn best<X>(a:Law<X>,b:Law<X>) -> spec_fn(X)->bool {
    |x:X|signed(a,b,x)>0
}
pub open spec fn variation<X>(a:Law<X>,b:Law<X>) -> int {
    score(a,b,best(a,b))
}

// The extra distinguishing power at a single fine atom. A change in the
// decision on a tied atom contributes zero.
pub open spec fn penalty<X>(a:Law<X>,b:Law<X>,old:spec_fn(X)->bool,x:X) -> nat {
    let s=signed(a,b,x);
    if s>0 && !old(x) {s as nat}
    else if s<0 && old(x) {(-s) as nat} else {0}
}
pub open spec fn sum_penalties<X>(a:Law<X>,b:Law<X>,old:spec_fn(X)->bool,scan:Law<X>)->nat
    decreases scan.len(),
{
    if scan.len()==0 {0}
    else {
        let prior=scan.drop_last(); let x=scan.last().0;
        sum_penalties(a,b,old,prior) + if support(prior).contains(x) {0nat} else {penalty(a,b,old,x)}
    }
}
proof fn insert<X>(xs:Law<X>,keys:Set<X>,x:X,t:spec_fn(X)->bool)
    requires !keys.contains(x),
    ensures restricted(xs,keys.insert(x),t)==restricted(xs,keys,t)+(if t(x){atom(xs,x)}else{0nat}),
    decreases xs.len(),
{if xs.len()>0 {insert(xs.drop_last(),keys,x,t);}}

proof fn all<X>(xs:Law<X>,keys:Set<X>,t:spec_fn(X)->bool)
    ensures support(xs).subset_of(keys) ==> restricted(xs,keys,t)==count(xs,t),
        keys.is_empty() ==> restricted(xs,keys,t)==0,
    decreases xs.len(),
{
    if xs.len()>0 {
        if support(xs).subset_of(keys) {assert(support(xs.drop_last()).subset_of(keys));}
        all(xs.drop_last(),keys,t);
    }
}

proof fn combined<X>(a:Law<X>,b:Law<X>)
    ensures support(a+b)==support(a).union(support(b)),decreases b.len(),
{
    if b.len()==0 {assert(a+b =~= a);}
    else {
        assert((a+b).drop_last() =~= a+b.drop_last());
        combined(a,b.drop_last());
    }
    assert(support(a+b) =~= support(a).union(support(b)));
}

spec fn subtotal<X>(a:Law<X>,b:Law<X>,t:spec_fn(X)->bool,k:Set<X>)->int {
    (restricted(a,k,t)*weight(b)) as int-(restricted(b,k,t)*weight(a)) as int
}

proof fn grow<X>(a:Law<X>,b:Law<X>,t:spec_fn(X)->bool,k:Set<X>,x:X)
    requires !k.contains(x),
    ensures subtotal(a,b,t,k.insert(x))==subtotal(a,b,t,k)+(if t(x){signed(a,b,x)}else{0int}),
{
    insert(a,k,x,t); insert(b,k,x,t);
    if t(x) {
        assert((restricted(a,k,t)+atom(a,x))*weight(b)==restricted(a,k,t)*weight(b)+atom(a,x)*weight(b)) by(nonlinear_arith);
        assert((restricted(b,k,t)+atom(b,x))*weight(a)==restricted(b,k,t)*weight(a)+atom(b,x)*weight(a)) by(nonlinear_arith);
    }
}

proof fn partition<X>(a:Law<X>,b:Law<X>,t:spec_fn(X)->bool,scan:Law<X>)
    ensures subtotal(a,b,best(a,b),support(scan))-subtotal(a,b,t,support(scan))==sum_penalties(a,b,t,scan),
    decreases scan.len(),
{
    if scan.len()==0 {
        all(a,support(scan),best(a,b)); all(b,support(scan),best(a,b));
        all(a,support(scan),t); all(b,support(scan),t);
    } else {
        let p=scan.drop_last();let x=scan.last().0;let keys=support(p);
        partition(a,b,t,p);
        if keys.contains(x) {assert(support(scan) =~= keys);}
        else {
            grow(a,b,best(a,b),keys,x);grow(a,b,t,keys,x);
        }
    }
}
pub proof fn optimal<X>(a:Law<X>,b:Law<X>,t:spec_fn(X)->bool)
    ensures variation(a,b)==score(a,b,t)+sum_penalties(a,b,t,a+b),score(a,b,t)<=variation(a,b),
{
    let keys=support(a+b);
    combined(a,b);
    all(a,keys,t);all(b,keys,t);all(a,keys,best(a,b));all(b,keys,best(a,b));
    partition(a,b,t,a+b);
}

pub proof fn mapped<X,Y>(a:Law<X>,f:spec_fn(X)->Y,t:spec_fn(Y)->bool)
    ensures weight(project(a,f))==weight(a),count(project(a,f),t)==count(a,|x:X|t(f(x))),
    decreases a.len(),
{
    if a.len()>0 {
        mapped(a.drop_last(),f,t);
        assert(project(a,f).drop_last() =~= project(a.drop_last(),f));
    }
}

// Both partitions are formed from the same original weighted runs. On all
// supported rows the coarser label is a function of the fine label.
pub proof fn equal_scores<X>(a:Law<X>,p:spec_fn(X)->bool,q:spec_fn(X)->bool)
    requires forall|i:int|0<=i<a.len() ==> p((#[trigger] a[i]).0)==q(a[i].0),
    ensures count(a,p)==count(a,q),decreases a.len(),
{
    if a.len()>0 {
        assert forall|i:int|0<=i<a.drop_last().len() implies p((#[trigger]a.drop_last()[i]).0)==q(a.drop_last()[i].0)
            by {assert(a.drop_last()[i]==a[i]);}
        equal_scores(a.drop_last(),p,q);
        assert(p(a.last().0)==q(a.last().0));
    }
}
pub open spec fn refines<X,Y,Z>(a:Law<X>,base:spec_fn(X)->Y,fine:spec_fn(X)->Z,forget:spec_fn(Z)->Y)->bool {
    forall|i:int|0<=i<a.len() ==> base((#[trigger] a[i]).0)==forget(fine(a[i].0))
}
pub open spec fn increment<X,Y,Z>(a:Law<X>,b:Law<X>,base:spec_fn(X)->Y,fine:spec_fn(X)->Z,forget:spec_fn(Z)->Y)->nat {
    let p=best(project(a,base),project(b,base));
    let af=project(a,fine); let bf=project(b,fine);
    sum_penalties(af,bf,|z:Z|p(forget(z)),af+bf)
}
pub proof fn refinement<X,Y,Z>(a:Law<X>,b:Law<X>,base:spec_fn(X)->Y,fine:spec_fn(X)->Z,forget:spec_fn(Z)->Y)
    requires refines(a,base,fine,forget),refines(b,base,fine,forget),
    ensures variation(project(a,fine),project(b,fine))==variation(project(a,base),project(b,base))
        +increment(a,b,base,fine,forget),
{
    let p=best(project(a,base),project(b,base));let pulled=|z:Z|p(forget(z));
    mapped(a,base,p);mapped(b,base,p);mapped(a,fine,pulled);mapped(b,fine,pulled);
    equal_scores(a,|x:X|p(base(x)),|x:X|pulled(fine(x)));
    equal_scores(b,|x:X|p(base(x)),|x:X|pulled(fine(x)));
    optimal(project(a,fine),project(b,fine),pulled);
}

pub proof fn complement<X>(a:Law<X>,t:spec_fn(X)->bool)
    ensures count(a,t)+count(a,|x:X|!t(x))==weight(a),decreases a.len(),
{if a.len()>0 {complement(a.drop_last(),t);}}
pub proof fn both<X>(a:Law<X>,b:Law<X>,t:spec_fn(X)->bool)
    ensures -variation(a,b)<=score(a,b,t)<=variation(a,b),
{
    optimal(a,b,t);let rev=|x:X|!t(x);optimal(a,b,rev);complement(a,t);complement(b,t);
    assert(score(a,b,rev)== -score(a,b,t)) by(nonlinear_arith)
        requires count(a,t)+count(a,rev)==weight(a),count(b,t)+count(b,rev)==weight(b),
        score(a,b,rev)==(count(a,rev)*weight(b)) as int-(count(b,rev)*weight(a)) as int,
        score(a,b,t)==(count(a,t)*weight(b)) as int-(count(b,t)*weight(a)) as int;
}

proof fn zero<X>(a:Law<X>,x:X)
    requires !support(a).contains(x),ensures atom(a,x)==0,decreases a.len(),
{if a.len()>0 {zero(a.drop_last(),x);}}
proof fn positive<X>(a:Law<X>,b:Law<X>,scan:Law<X>)
    ensures sum_penalties(a,b,|_:X|false,scan)==confined_boundary::receipt_public_law::excess_sum(a,b,scan),
    decreases scan.len(),
{if scan.len()>0 {positive(a,b,scan.drop_last());}}
proof fn no_extra<X>(a:Law<X>,b:Law<X>,more:Law<X>)
    ensures confined_boundary::receipt_public_law::excess_sum(a,b,a+more)==
            confined_boundary::receipt_public_law::excess_sum(a,b,a),decreases more.len(),
{
    if more.len()==0 {assert(a+more =~= a);}
    else {
        let p=more.drop_last();let x=more.last().0;
        no_extra(a,b,p);combined(a,p);
        assert((a+more).drop_last() =~= a+p);
        assert((a+more).last()==more.last());
        if !support(a+p).contains(x) {
            assert(!support(a).contains(x));
            zero(a,x);assert(confined_boundary::receipt_public_law::excess(a,b,x)==0);
        }
        assert(confined_boundary::receipt_public_law::excess_sum(a,b,a+more)==
            confined_boundary::receipt_public_law::excess_sum(a,b,a+p));
    }
}
proof fn constant_false<X>(a:Law<X>)
    ensures count(a,|_:X|false)==0,decreases a.len(),
{if a.len()>0 {constant_false(a.drop_last());}}
pub proof fn covered_mass<X>(a:Law<X>,b:Law<X>)
    ensures variation(a,b)==confined_boundary::receipt_public_law::excess_sum(a,b,a),
        variation(a,b)+weight(issuer_overlap::certificate(a,b,weight(a),a))==weight(a)*weight(b),
{
    optimal(a,b,|_:X|false);positive(a,b,a+b);no_extra(a,b,b);
    constant_false(a);constant_false(b);
    issuer_overlap::complete_coverage(a,b);
}
} // verus!
}
