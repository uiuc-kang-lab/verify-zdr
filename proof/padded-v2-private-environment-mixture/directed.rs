//! Directed intervals on separately normalized original laws for a common private tape.
use crate::{completed, designation as law, intervals::{self, Directed}, middle_application as weighted, mixture};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, workers};
use vstd::prelude::*;

verus! {

#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(X)]
pub struct Arm<E,X> {
    pub rows:spec_fn(E)->law::Law<X>,
    pub score:spec_fn(E,X)->nat,
}

pub open spec fn bernoulli<E,X>(rows:spec_fn(E)->law::Law<X>,vote:spec_fn(E,X)->bool) -> Arm<E,X> {
    Arm { rows, score:|e,x| workers::value(vote(e,x)) }
}

pub open spec fn played<A,S,E,N:noise::Primitives,D:Hash,P:Primitives,G>(
    fixed:mixture::Fixed<A,S,E,G>, rows:spec_fn(E)->law::Law<mixture::Trial<S,P,G>>, simulated:bool,
) -> Arm<E,mixture::Trial<S,P,G>> {
    Arm { rows, score:|e,x| mixture::score::<_,_,_,N,D,_,_>(fixed,e,x,simulated) }
}

pub open spec fn tally<E,X>(arm:Arm<E,X>,tape:E) -> nat {
    law::sum((arm.rows)(tape),|x:X| (arm.score)(tape,x))
}

pub open spec fn rate<E,X>(arm:Arm<E,X>,tape:E) -> real {
    intervals::share(tally(arm,tape),mixture::mass((arm.rows)(tape)))
}

pub open spec fn valid<E,X>(arm:Arm<E,X>,tape:E) -> bool {
    let m=mixture::mass((arm.rows)(tape));
    m>0 && tally(arm,tape)<=m
}

proof fn rate_probability<E,X>(arm:Arm<E,X>,tape:E)
    requires valid(arm,tape),
    ensures 0real<=rate(arm,tape)<=1real,
{
    let m=mixture::mass((arm.rows)(tape));
    intervals::shares_of_unit(m);
    intervals::share_order(0,tally(arm,tape),m);
    intervals::share_order(tally(arm,tape),m,m);
}

pub open spec fn tapes<E,L,R>(
    original:law::Law<E>, l:Arm<E,L>, r:Arm<E,R>, bound:spec_fn(E)->weighted::Evidence,
) -> Seq<weighted::Tape> {
    original.map_values(|row:(E,nat)| weighted::Tape {
        weight:row.1, real:rate(l,row.0), simulator:rate(r,row.0), evidence:bound(row.0),
    })
}

pub proof fn original_weight<E,L,R>(
    original:law::Law<E>, l:Arm<E,L>, r:Arm<E,R>, bound:spec_fn(E)->weighted::Evidence,
)
    ensures weighted::total(weighted::original(tapes(original,l,r,bound)))==mixture::mass(original) as real,
    decreases original.len(),
{
    let ts=tapes(original,l,r,bound);
    let mix=weighted::original(ts);
    if original.len()>0 {
        let prior=original.drop_last();
        original_weight(prior,l,r,bound);
        assert(ts.drop_last() =~= tapes(prior,l,r,bound));
        assert(mix.drop_last() =~= weighted::original(tapes(prior,l,r,bound)));
        assert(mix.last().weight==original.last().1);
    }
}

pub open spec fn attached<E,L,R>(
    tape:E,l:Arm<E,L>,r:Arm<E,R>,bound:spec_fn(E)->weighted::Evidence,
) -> bool {
    &&& valid(l,tape) && valid(r,tape)
    &&& completed::contains(weighted::endpoints(bound(tape)),rate(l,tape)-rate(r,tape))
}

pub proof fn signed_original<E,L,R>(
    original:law::Law<E>, l:Arm<E,L>, r:Arm<E,R>, bound:spec_fn(E)->weighted::Evidence,
)
    requires mixture::mass(original)>0,
        forall|i:int| 0<=i<original.len() && (#[trigger] original[i]).1>0 ==> attached(original[i].0,l,r,bound),
    ensures ({
        let ts=weighted::original(tapes(original,l,r,bound));
        let actual=weighted::average(ts,|t:completed::Tape| t.real)
            -weighted::average(ts,|t:completed::Tape| t.simulator);
        &&& weighted::total(ts)==mixture::mass(original) as real
        &&& weighted::average(ts,|t:completed::Tape| t.difference.lower)<=actual
        &&& actual<=weighted::average(ts,|t:completed::Tape| t.difference.upper)
    }),
{
    let ts=tapes(original,l,r,bound);
    original_weight(original,l,r,bound);
    assert forall|i:int| 0<=i<ts.len() && (#[trigger] ts[i]).weight>0
        implies weighted::qualified(ts[i]) by {
            let key=original[i].0;
            assert(attached(key,l,r,bound));
            rate_probability(l,key);
            rate_probability(r,key);
            match bound(key) {
                weighted::Evidence::Direction(_) => {},
                weighted::Evidence::Scalar(_) => {},
                weighted::Evidence::Unsupported => {},
            }
        }
    weighted::original_mixture(ts);
}

pub proof fn real_installed<A,S,E,N:noise::Primitives,D:Hash,P:Primitives,G,X>(
    fixed:mixture::Fixed<A,S,E,G>, original:law::Law<E>,
    real_rows:spec_fn(E)->law::Law<X>, real_vote:spec_fn(E,X)->bool,
    simulated:spec_fn(E)->law::Law<mixture::Trial<S,P,G>>,
    bound:spec_fn(E)->weighted::Evidence,
)
    requires mixture::mass(original)>0,
        forall|i:int| 0<=i<original.len() && (#[trigger] original[i]).1>0 ==>
            attached(original[i].0,bernoulli(real_rows,real_vote),played::<_,_,_,N,D,_,_>(fixed,simulated,true),bound),
    ensures ({
        let ts=weighted::original(tapes(original,bernoulli(real_rows,real_vote),
            played::<_,_,_,N,D,_,_>(fixed,simulated,true),bound));
        let actual=weighted::average(ts,|t:completed::Tape| t.real)
            -weighted::average(ts,|t:completed::Tape| t.simulator);
        &&& weighted::total(ts)==mixture::mass(original) as real
        &&& weighted::average(ts,|t:completed::Tape| t.difference.lower)<=actual
        &&& actual<=weighted::average(ts,|t:completed::Tape| t.difference.upper)
    }),
{
    signed_original(original,bernoulli(real_rows,real_vote),played::<_,_,_,N,D,_,_>(fixed,simulated,true),bound);
}

} // verus!
