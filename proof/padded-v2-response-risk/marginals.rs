//! Separate prediction and preparation margins on the same reached responses.
use crate::{response_choice, risk};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::workers;
use vstd::prelude::*;

verus! {

pub open spec fn prediction<P:Primitives,G>(limit:Option<u64>, x:risk::Trial<P,G>, side:bool) -> nat {
    workers::value(x.class is Response && response_choice::below(x.word,limit) == side)
}

pub open spec fn preparation(class:risk::Class, side:bool) -> nat {
    workers::value(class matches risk::Class::Response { actual,.. } && actual == side)
}

// A disagreement needs at least one positive bit and at least one negative
// bit. The reached rows can depend on the word, environment and history.
pub proof fn same_side<N:roster::noise::Primitives,D:Hash,P:Primitives,G>(
    fixed:risk::Fixed<G>, rows:risk::Population<P,G>, side:bool,
)
    requires forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0
        ==> risk::certified::<N,D,_,_>(fixed,rows[i].0),
    ensures ({
        let first = risk::sum(rows,|x:risk::Trial<P,G>| workers::value(risk::first::<N,D,_,_>(fixed,x).is_some()));
        let unknown = risk::sum(rows,|x:risk::Trial<P,G>| risk::unknown(x.class));
        let predicted = risk::sum(rows,|x:risk::Trial<P,G>| prediction(fixed.limit,x,side));
        let prepared = risk::sum(rows,|x:risk::Trial<P,G>| preparation(x.class,side));
        first <= unknown + predicted + prepared
    }),
{
    hide(risk::first);
    hide(risk::certified);
    risk::population_bound::<N,D,_,_>(fixed,rows);
    let fp = |x:risk::Trial<P,G>| risk::false_positive(fixed.limit,x.word,x.class);
    let fn_ = |x:risk::Trial<P,G>| risk::false_negative(fixed.limit,x.word,x.class);
    let pred = |x:risk::Trial<P,G>| prediction(fixed.limit,x,side);
    let prep = |x:risk::Trial<P,G>| preparation(x.class,side);
    assert forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 implies ({
        let x = rows[i].0;
        fp(x) + fn_(x) <= pred(x) + prep(x)
    }) by {
        let x = rows[i].0;
        match x.class {
            risk::Class::Response { actual,.. } => {
                if actual { } else { }
                if side { } else { }
                if response_choice::below(x.word,fixed.limit) { } else { }
            },
            _ => {},
        }
    }
    risk::weighted_bound(rows,|x:risk::Trial<P,G>| fp(x)+fn_(x),|x:risk::Trial<P,G>| pred(x)+prep(x));
    risk::weighted_split(rows,fp,fn_);
    risk::weighted_split(rows,pred,prep);
}

} // verus!
