use vstd::prelude::*;
use confined_boundary::{finite_oracle as dist,nitro_client::{Authority,Initiator}};
use crate::{coverage::*,issuer::*,setup};
verus! {

pub open spec fn archive(p:Seq<Issuance>,x:Row)->bool {
    setup::in_archive(epochs(p),x.test.nonce)
}
pub open spec fn historical(p:Seq<Issuance>,x:Row)->nat {
    if x.test.approval is Some && archive(p,x) {1} else {0}
}
pub open spec fn exceptional<A:Authority,N:Initiator>(p:Seq<Issuance>,x:Row)->nat {
    if !archive(p,x) && setup::exception::<A,N>(x.test) {1} else {0}
}
pub open spec fn online<I:Issuer,A:Authority,N:Initiator>(p:Seq<Issuance>,x:Row)->nat {
    if !archive(p,x) && !setup::exception::<A,N>(x.test) && fresh::<I,A>(x) {1} else {0}
}
pub open spec fn archived(g:Group)->nat {
    dist::expectation(g.rows,|x:Row|historical(g.before,x))
}
pub open spec fn exceptions<A:Authority,N:Initiator>(g:Group)->nat {
    dist::expectation(g.rows,|x:Row|exceptional::<A,N>(g.before,x))
}
pub open spec fn credited<I:Issuer,A:Authority,N:Initiator>(g:Group)->nat {
    dist::expectation(g.rows,|x:Row|online::<I,A,N>(g.before,x))
}
pub open spec fn history_sum(gs:Seq<Group>,f:spec_fn(Group)->nat)->nat decreases gs.len() {
    if gs.len()==0 {0} else {history_sum(gs.drop_last(),f)+f(gs.last())}
}
pub open spec fn passed(g:Group)->nat {setup::pass_mass(tests(g.rows))}
pub open spec fn total(g:Group)->nat {dist::weight(tests(g.rows))}
pub open spec fn limit(g:Group)->nat {
    let a=g.before.len()*g.atom_cap; if a<total(g) {a} else {total(g)}
}
proof fn row_identity<I:Issuer,A:Authority,N:Initiator>(p:Seq<Issuance>,x:Row)
    requires admissible::<I,A,N>(p,x)
    ensures setup::accepted(x.test)==historical(p,x)+exceptional::<A,N>(p,x)+online::<I,A,N>(p,x),
{
    if x.test.approval is Some { accepted_origin::<I,A,N>(p,x); }
    else if fresh::<I,A>(x) {
        let j=choose|j:int| 0<=j<x.returned.len() && #[trigger] bound::<I,A>(x.returned[j],x.test);
    }
}
proof fn group_identity<I:Issuer,A:Authority,N:Initiator>(p:Seq<Issuance>,xs:dist::Law<Row>)
    requires forall|i:int| 0<=i<xs.len() ==> #[trigger] admissible::<I,A,N>(p,xs[i].0),
    ensures setup::pass_mass(tests(xs))
        ==dist::expectation(xs,|x:Row|historical(p,x))+dist::expectation(xs,|x:Row|exceptional::<A,N>(p,x))
            +dist::expectation(xs,|x:Row|online::<I,A,N>(p,x)),
        dist::expectation(xs,|x:Row|historical(p,x))<=dist::expectation(tests(xs),|t:setup::Trial|setup::hit(epochs(p),t)),
        dist::expectation(xs,|x:Row|historical(p,x))<=dist::weight(tests(xs)),
    decreases xs.len(),
{
    if xs.len()>0 {
        let b=xs.drop_last();let x=xs.last().0;let w=xs.last().1;
        assert forall|i:int| 0<=i<b.len() implies #[trigger] admissible::<I,A,N>(p,b[i].0) by {assert(b[i]==xs[i]);}
        group_identity::<I,A,N>(p,b);
        assert(tests(xs).drop_last() =~= tests(b));
        assert(tests(xs).last()==(x.test,w));
        assert(admissible::<I,A,N>(p,x)); row_identity::<I,A,N>(p,x);
        let a=historical(p,x);let e=exceptional::<A,N>(p,x);let f=online::<I,A,N>(p,x);
        assert(w*setup::accepted(x.test)==w*a+w*e+w*f) by(nonlinear_arith)
            requires setup::accepted(x.test)==a+e+f;
        if a==1 {assert(setup::hit(epochs(p),x.test)==1);}
    } else {assert(tests(xs).len()==0);}
}

pub proof fn partition<I:Issuer,A:Authority,N:Initiator>(gs:Seq<Group>)
    requires forall|i:int| 0<=i<gs.len() ==> #[trigger] valid_group::<I,A,N>(gs[i]),
    ensures history_sum(gs,|g:Group|passed(g))==history_sum(gs,|g:Group|archived(g))
        +history_sum(gs,|g:Group|exceptions::<A,N>(g))
        +history_sum(gs,|g:Group|credited::<I,A,N>(g)),
        history_sum(gs,|g:Group|archived(g))<=history_sum(gs,|g:Group|limit(g)),
    decreases gs.len(),
{
    if gs.len()>0 {
        let b=gs.drop_last(); let g=gs.last();
        assert forall|i:int| 0<=i<b.len() implies #[trigger] valid_group::<I,A,N>(b[i]) by {assert(b[i]==gs[i]);}
        partition::<I,A,N>(b);
        assert(valid_group::<I,A,N>(g));
        group_identity::<I,A,N>(g.before,g.rows);
        setup::archive_hit_mass(tests(g.rows),epochs(g.before),g.atom_cap);
        assert(epochs(g.before).len()==g.before.len());
        assert(archived(g)<=limit(g));
        assert(passed(g)==archived(g)+exceptions::<A,N>(g)
            +credited::<I,A,N>(g));
        reveal_with_fuel(history_sum,2);
    }
}

pub open spec fn ceiling(n:nat,unit:nat)->nat {
    if n==0 {0} else {1+((n-1) as nat)/unit}
}
pub open spec fn required(r:nat,a:nat,i:nat,num:nat,den:nat,other:nat)->nat {
    let needed=den*a*i;
    let covered=num*r*i+den*r*other;
    ceiling(if needed>covered {(needed-covered) as nat} else {0},den*r)
}
pub proof fn ticket_threshold(r:nat,a:nat,i:nat,num:nat,den:nat,other:nat,actual:nat)
    requires r>0, i>0, den>0,
        den*a*i<=num*r*i+den*r*(other+actual),
    ensures required(r,a,i,num,den,other)<=actual,
        (required(r,a,i,num,den,other)>0)==(den*a*i>num*r*i+den*r*other),
        forall|k:nat| #[trigger] (den*r*k) + (num*r*i+den*r*other)>=den*a*i
            <==> k>=required(r,a,i,num,den,other),
{
    let unit=den*r;let target=den*a*i;let covered=num*r*i+unit*other;
    assert(unit>0) by(nonlinear_arith) requires den>0,r>0,unit==den*r;
    assert(target<=covered+unit*actual) by(nonlinear_arith)
        requires target<=num*r*i+unit*(other+actual),covered==num*r*i+unit*other;
    if target>covered {
        let n=(target-covered-1) as nat;let q=n/unit;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n as int,unit as int);
        vstd::arithmetic::div_mod::lemma_mod_bound(n as int,unit as int);
        assert(q*unit<=n && n<(q+1)*unit) by(nonlinear_arith)
            requires n==unit*q+n%unit, n%unit<unit, n%unit>=0;
        assert forall|k:nat| #[trigger] (den*r*k) + (num*r*i+den*r*other)>=den*a*i
            <==> k>=required(r,a,i,num,den,other) by {
            if k<=q {
                vstd::arithmetic::mul::lemma_mul_inequality(k as int,q as int,unit as int);
            } else {
                vstd::arithmetic::mul::lemma_mul_inequality((q+1) as int,k as int,unit as int);
            }
            assert(unit*k==k*unit) by(nonlinear_arith);
        }
    }
}

// Epsilon is the allowed absolute difference of the actual public bit rates.
// The real_rows and ideal laws retain their separate, positive integer weights.
pub proof fn necessary_fresh_mass<I:Issuer,A:Authority,N:Initiator>(
    real_rows:dist::Law<setup::Trial>,gs:Seq<Group>,num:nat,den:nat)
    requires dist::weight(real_rows)>0,history_sum(gs,|g:Group|total(g))>0,den>0,
        forall|j:int| 0<=j<gs.len() ==> #[trigger] valid_group::<I,A,N>(gs[j]),
        ({let r=dist::weight(real_rows);let i=history_sum(gs,|g:Group|total(g));
            let x=setup::pass_mass(real_rows)*i;let y=history_sum(gs,|g:Group|passed(g))*r;
            (if x>y {x-y} else {y-x})*den<=num*r*i}),
    ensures ({
        let r=dist::weight(real_rows);let a=setup::pass_mass(real_rows);let i=history_sum(gs,|g:Group|total(g));
        let e=history_sum(gs,|g:Group|exceptions::<A,N>(g));
        let h=history_sum(gs,|g:Group|archived(g));
        let f=history_sum(gs,|g:Group|credited::<I,A,N>(g));
        &&& required(r,a,i,num,den,h+e)<=f
        &&& required(r,a,i,num,den,history_sum(gs,|g:Group|limit(g))+e)<=f
        &&& den*a*i>num*r*i+den*r*(history_sum(gs,|g:Group|limit(g))+e) ==> f>0
    }),
{
    partition::<I,A,N>(gs);
    let r=dist::weight(real_rows);let a=setup::pass_mass(real_rows);let i=history_sum(gs,|g:Group|total(g));
    let b=history_sum(gs,|g:Group|passed(g));let h=history_sum(gs,|g:Group|archived(g));
    let e=history_sum(gs,|g:Group|exceptions::<A,N>(g));
    let f=history_sum(gs,|g:Group|credited::<I,A,N>(g));let c=history_sum(gs,|g:Group|limit(g));
    if a*i>b*r {
        assert(den*a*i<=num*r*i+den*r*(h+e+f)) by(nonlinear_arith)
            requires (a*i-b*r)*den<=num*r*i, b==h+e+f;
    } else {
        assert(den*a*i<=num*r*i+den*r*(h+e+f)) by(nonlinear_arith)
            requires a*i<=b*r, b==h+e+f, den>=0, num*r*i>=0;
    }
    ticket_threshold(r,a,i,num,den,h+e,f);
    assert(den*a*i<=num*r*i+den*r*(c+e+f)) by(nonlinear_arith)
        requires den*a*i<=num*r*i+den*r*(h+e+f),h<=c, den*r>=0;
    ticket_threshold(r,a,i,num,den,c+e,f);
}
pub proof fn reference_target(r:nat,a:nat,i:nat,target_num:nat,target_den:nat,num:nat,den:nat,
    other:nat,actual:nat)
    requires r>0,i>0,den>0,target_den>0,target_num*r<=a*target_den,
        required(r,a,i,num,den,other)<=actual,
    ensures required(target_den,target_num,i,num,den,other)<=actual,
        den*target_num*i>num*target_den*i+den*target_den*other ==> actual>0,
{
    // Obtain the exact threshold equivalence without assuming feasibility of
    // 'actual' as a precondition from a different theorem.
    let spare=den*a*i;
    assert(den*a*i<=num*r*i+den*r*(other+spare)) by(nonlinear_arith)
        requires r>=1,den>=1,spare==den*a*i,other>=0,num*r*i>=0;
    ticket_threshold(r,a,i,num,den,other,spare);
    assert(den*r*actual+(num*r*i+den*r*other)>=den*a*i);
    assert(den*target_num*i<=num*target_den*i+den*target_den*(other+actual)) by(nonlinear_arith)
        requires target_num*r<=a*target_den,den*r*actual+(num*r*i+den*r*other)>=den*a*i,
            r>0,i>=0,den>=0,target_den>0;
    ticket_threshold(target_den,target_num,i,num,den,other,actual);
}

}
