// An archive may depend on the prior history of the public test.
#[path = "setup.rs"]
pub mod setup;

use confined_boundary::{challenge_sampling as sample, finite_oracle as dist,
    nitro_client::{Authority, Initiator}, receipt_gate::Epoch};
use setup::Trial;
use vstd::prelude::*;

verus! {

// Each outcome has its mass in the entire experiment. A history's likelihood
// is the sum of its outcome masses, even when histories have different sizes.
pub struct History {
    pub archive: Seq<Epoch>,
    pub outcomes: dist::Law<Trial>,
    pub atom_cap: nat,
}

pub open spec fn admissible<A:Authority,N:Initiator>(h:History)->bool {
    &&& setup::maximum_atom(h.outcomes,h.atom_cap)
    &&& forall|i:int| 0<=i<h.outcomes.len() ==> #[trigger] setup::valid::<A,N>(h.outcomes[i].0)
        && h.outcomes[i].0.epochs==h.archive
}

pub open spec fn trials(histories:Seq<History>)->dist::Law<Trial>
    decreases histories.len(),
{
    if histories.len()==0 { Seq::empty() }
    else { trials(histories.drop_last()) + histories.last().outcomes }
}

pub open spec fn charge(histories:Seq<History>)->nat
    decreases histories.len(),
{
    if histories.len()==0 { 0 }
    else { let h=histories.last(); charge(histories.drop_last()) + h.archive.len()*h.atom_cap }
}

pub open spec fn exposure(histories:Seq<History>)->nat
    decreases histories.len(),
{
    if histories.len()==0 { 0 }
    else { let h=histories.last(); exposure(histories.drop_last()) + h.archive.len()*dist::weight(h.outcomes) }
}

proof fn expectation_append<X>(left:dist::Law<X>,right:dist::Law<X>,f:spec_fn(X)->nat)
    ensures dist::expectation(left+right,f)==dist::expectation(left,f)+dist::expectation(right,f),
    decreases right.len(),
{
    if right.len()==0 { assert(left+right =~= left); }
    else {
        expectation_append(left,right.drop_last(),f);
        assert((left+right).drop_last() =~= left+right.drop_last());
        assert((left+right).last()==right.last());
    }
}

pub open spec fn exceptions<A:Authority,N:Initiator>(xs:dist::Law<Trial>)->nat {
    dist::expectation(xs,|t:Trial| if setup::exception::<A,N>(t) {1nat} else {0nat})
}

pub proof fn adaptive_acceptance<A:Authority,N:Initiator>(histories:Seq<History>)
    requires forall|i:int| 0<=i<histories.len() ==> #[trigger] admissible::<A,N>(histories[i]),
    ensures setup::pass_mass(trials(histories)) <= charge(histories)+exceptions::<A,N>(trials(histories)),
    decreases histories.len(),
{
    if histories.len()>0 {
        let prior=histories.drop_last(); let h=histories.last();
        assert forall|i:int| 0<=i<prior.len() implies #[trigger] admissible::<A,N>(prior[i]) by {
            assert(prior[i]==histories[i]);
        }
        adaptive_acceptance::<A,N>(prior);
        assert(admissible::<A,N>(h));
        setup::fixed_archive_mass::<A,N>(h.outcomes,h.archive,h.atom_cap);
        expectation_append(trials(prior),h.outcomes,|t:Trial| setup::accepted(t));
        expectation_append(trials(prior),h.outcomes,|t:Trial| if setup::exception::<A,N>(t) {1nat} else {0nat});
    }
}

pub open spec fn uniform_cap(h:History)->bool {
    dist::weight(h.outcomes)==sample::space()*h.atom_cap
}

pub proof fn uniform_charge(histories:Seq<History>)
    requires forall|i:int| 0<=i<histories.len() ==> #[trigger] uniform_cap(histories[i]),
    ensures charge(histories)*sample::space()==exposure(histories),
    decreases histories.len(),
{
    if histories.len()>0 {
        let prior=histories.drop_last(); let h=histories.last();
        assert forall|i:int| 0<=i<prior.len() implies #[trigger] uniform_cap(prior[i]) by {
            assert(prior[i]==histories[i]);
        }
        uniform_charge(prior);
        assert(uniform_cap(h));
        let n=sample::space(); let size=h.archive.len(); let w=dist::weight(h.outcomes);
        assert(charge(histories)==charge(prior)+size*h.atom_cap);
        assert(exposure(histories)==exposure(prior)+size*w);
        assert((charge(prior)+size*h.atom_cap)*n==exposure(prior)+size*w) by(nonlinear_arith)
            requires charge(prior)*n==exposure(prior), w==n*h.atom_cap;
    } else {
        assert(charge(histories)==0 && exposure(histories)==0);
        assert(charge(histories)*sample::space()==0) by(nonlinear_arith) requires charge(histories)==0;
    }
}

// Divide by weight(real) * weight(ideal) * 2^256. No independence between
// the real and ideal experiments or across prior histories is used.
pub proof fn adaptive_uniform_gap<A:Authority,N:Initiator>(real_runs:dist::Law<Trial>,histories:Seq<History>)
    requires dist::weight(real_runs)>0, dist::weight(trials(histories))>0,
        forall|i:int| 0<=i<histories.len() ==> #[trigger] admissible::<A,N>(histories[i]),
        forall|i:int| 0<=i<histories.len() ==> #[trigger] uniform_cap(histories[i]),
    ensures setup::pass_mass(real_runs)*dist::weight(trials(histories))*sample::space()
        <= setup::distance(real_runs,trials(histories))*sample::space()
          + (exposure(histories)+exceptions::<A,N>(trials(histories))*sample::space())*dist::weight(real_runs),
{
    let ideal=trials(histories); let n=sample::space();
    let a=setup::pass_mass(real_runs); let b=setup::pass_mass(ideal);
    let r=dist::weight(real_runs); let i=dist::weight(ideal);
    let d=setup::distance(real_runs,ideal);
    let c=charge(histories); let e=exceptions::<A,N>(ideal); let x=exposure(histories);
    adaptive_acceptance::<A,N>(histories);
    uniform_charge(histories);
    assert(a*i<=d+b*r);
    assert(a*i*n<=d*n+(x+e*n)*r) by(nonlinear_arith)
        requires a*i<=d+b*r, b<=c+e, c*n==x, r>=0, n>=0;
}
}
