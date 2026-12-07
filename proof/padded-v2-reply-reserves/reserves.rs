//! Saturating disjoint returned reply classes maximizes every nonnegative reserve.
use crate::transport as t;
use vstd::prelude::*;

verus! {

pub type Labels<R> = spec_fn(int) -> Option<R>;
pub type Values<R> = spec_fn(R) -> nat;

// Allowed certifies the pair of original successor/timing rows in this
// returned reply class. An absent outcome has no returned reply label.
pub open spec fn in_class<R>(labels:Labels<R>, reply:R) -> t::Vertices {
    |i:int| labels(i) == Some(reply)
}

pub open spec fn eligible_pair<R>(left:Labels<R>, right:Labels<R>, allowed:t::Good, reply:R) -> t::Good {
    |i:int,j:int| left(i) == Some(reply) && right(j) == Some(reply) && allowed(i,j)
}

pub open spec fn reply_mass<R>(limits:Seq<nat>, labels:Labels<R>, reply:R) -> nat {
    t::capacity(limits,in_class(labels,reply),limits.len())
}

pub open spec fn paired_mass<R>(edges:Seq<t::Edge>, left:Labels<R>, right:Labels<R>, allowed:t::Good, reply:R) -> nat {
    t::retained(edges,eligible_pair(left,right,allowed,reply))
}

pub open spec fn minimum(a:nat,b:nat) -> nat {
    if a <= b { a } else { b }
}

pub open spec fn class_cap<R>(supply:Seq<nat>, demand:Seq<nat>, left:Labels<R>, right:Labels<R>, reply:R) -> nat {
    minimum(reply_mass(supply,left,reply),reply_mass(demand,right,reply))
}

proof fn empty_capacity(limits:Seq<nat>, end:nat)
    requires end <= limits.len(),
    ensures t::capacity(limits,|_:int| false,end) == 0,
    decreases end,
{
    if end > 0 { empty_capacity(limits,(end-1) as nat); }
}

pub proof fn paired_mass_le_minimum<R>(edges:Seq<t::Edge>, supply:Seq<nat>, demand:Seq<nat>,
    left:Labels<R>, right:Labels<R>, allowed:t::Good, reply:R,
)
    requires t::coupling(edges,supply,demand),
    ensures paired_mass(edges,left,right,allowed,reply) <= class_cap(supply,demand,left,right,reply),
{
    let match_left = in_class(left,reply);
    let match_right = in_class(right,reply);
    let good = eligible_pair(left,right,allowed,reply);
    let outside = |i:int| !match_left(i);
    let none = |_:int| false;
    let every = |_:int| true;

    assert(t::closed_cut(supply,demand,good,outside,none));
    t::full_coupling_le_cut(edges,supply,demand,good,outside,none);
    assert((|i:int| !outside(i)) =~= match_left);
    empty_capacity(demand,demand.len());
    assert(t::cut(supply,demand,outside,none) == reply_mass(supply,left,reply));

    assert(t::closed_cut(supply,demand,good,every,match_right));
    t::full_coupling_le_cut(edges,supply,demand,good,every,match_right);
    assert((|i:int| !every(i)) =~= none);
    empty_capacity(supply,supply.len());
    assert(t::cut(supply,demand,every,match_right) == reply_mass(demand,right,reply));
}

pub open spec fn score<R>(classes:Seq<R>, masses:Values<R>, reserve:Values<R>) -> nat
    decreases classes.len(),
{
    if classes.len() == 0 { 0 } else {
        let reply = classes.last();
        score(classes.drop_last(),masses,reserve) + masses(reply) * reserve(reply)
    }
}

pub open spec fn counts<R>(edges:Seq<t::Edge>, left:Labels<R>, right:Labels<R>, allowed:t::Good) -> Values<R> {
    |reply:R| paired_mass(edges,left,right,allowed,reply)
}

pub open spec fn limits<R>(supply:Seq<nat>, demand:Seq<nat>, left:Labels<R>, right:Labels<R>) -> Values<R> {
    |reply:R| class_cap(supply,demand,left,right,reply)
}

proof fn score_le<R>(classes:Seq<R>, a:Values<R>, b:Values<R>, reserve:Values<R>)
    requires forall|i:int| 0 <= i < classes.len() ==> a(#[trigger] classes[i]) <= b(classes[i]),
    ensures score(classes,a,reserve) <= score(classes,b,reserve),
    decreases classes.len(),
{
    if classes.len() > 0 {
        let prior = classes.drop_last();
        assert forall|i:int| 0 <= i < prior.len() implies a(#[trigger] prior[i]) <= b(prior[i]) by {
            assert(prior[i] == classes[i]);
        }
        score_le(prior,a,b,reserve);
        let reply = classes.last();
        assert(reply == classes[classes.len()-1]);
        assert(a(reply)*reserve(reply) <= b(reply)*reserve(reply)) by(nonlinear_arith)
            requires a(reply) <= b(reply);
    }
}

pub proof fn saturating_coupling_optimal<R>(classes:Seq<R>, witness:Seq<t::Edge>, competitor:Seq<t::Edge>,
    supply:Seq<nat>, demand:Seq<nat>, left:Labels<R>, right:Labels<R>, allowed:t::Good, reserve:Values<R>,
)
    requires classes.no_duplicates(), t::coupling(witness,supply,demand), t::coupling(competitor,supply,demand),
        forall|i:int| 0 <= i < classes.len() ==> {
            let reply = #[trigger] classes[i];
            paired_mass(witness,left,right,allowed,reply) == class_cap(supply,demand,left,right,reply)
        },
    ensures score(classes,counts(competitor,left,right,allowed),reserve)
        <= score(classes,counts(witness,left,right,allowed),reserve),
{
    let chosen = counts(witness,left,right,allowed);
    let rival = counts(competitor,left,right,allowed);
    assert forall|i:int| 0 <= i < classes.len() implies rival(#[trigger] classes[i]) <= chosen(classes[i]) by {
        paired_mass_le_minimum(competitor,supply,demand,left,right,allowed,classes[i]);
    }
    score_le(classes,rival,chosen,reserve);
}

pub open spec fn unit_reserve<R>() -> Values<R> { |_:R| 1nat }

proof fn unit_score_saturates<R>(classes:Seq<R>, a:Values<R>, b:Values<R>)
    requires forall|i:int| 0 <= i < classes.len() ==> a(#[trigger] classes[i]) <= b(classes[i]),
        score(classes,a,unit_reserve()) == score(classes,b,unit_reserve()),
    ensures forall|i:int| 0 <= i < classes.len() ==> a(#[trigger] classes[i]) == b(classes[i]),
    decreases classes.len(),
{
    if classes.len() > 0 {
        let prior = classes.drop_last();
        assert forall|i:int| 0 <= i < prior.len() implies a(#[trigger] prior[i]) <= b(prior[i]) by {
            assert(prior[i] == classes[i]);
        }
        score_le(prior,a,b,unit_reserve());
        let reply = classes.last();
        assert(reply == classes[classes.len()-1]);
        assert(a(reply) == b(reply));
        assert(score(prior,a,unit_reserve()) == score(prior,b,unit_reserve()));
        unit_score_saturates(prior,a,b);
        assert forall|i:int| 0 <= i < classes.len() implies a(#[trigger] classes[i]) == b(classes[i]) by {
            if i < prior.len() {
                assert(prior[i] == classes[i]);
            }
        }
    }
}

pub proof fn all_unit_ceilings_force_saturation<R>(classes:Seq<R>, witness:Seq<t::Edge>,
    supply:Seq<nat>, demand:Seq<nat>, left:Labels<R>, right:Labels<R>, allowed:t::Good,
)
    requires classes.no_duplicates(), t::coupling(witness,supply,demand),
        score(classes,counts(witness,left,right,allowed),unit_reserve())
            == score(classes,limits(supply,demand,left,right),unit_reserve()),
    ensures forall|i:int| 0 <= i < classes.len() ==> {
        let reply = #[trigger] classes[i];
        paired_mass(witness,left,right,allowed,reply) == class_cap(supply,demand,left,right,reply)
    },
{
    let chosen = counts(witness,left,right,allowed);
    let ceiling = limits(supply,demand,left,right);
    assert forall|i:int| 0 <= i < classes.len() implies chosen(#[trigger] classes[i]) <= ceiling(classes[i]) by {
        paired_mass_le_minimum(witness,supply,demand,left,right,allowed,classes[i]);
    }
    unit_score_saturates(classes,chosen,ceiling);
}

}
