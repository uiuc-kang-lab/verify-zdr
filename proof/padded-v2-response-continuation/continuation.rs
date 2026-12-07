//! Joint remainder credit on the original paired population.
use crate::{common, dynamic, dynamic_emission as send, ideal_sender as sender, machine as m,
    ordinary, response_choice as response, risk};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::workers;
use vstd::prelude::*;

verus! {

pub type Attached<P,G> = (risk::Trial<P,G>, bool);
pub type Population<P,G> = Seq<(Attached<P,G>,nat)>;

pub open spec fn original<P:Primitives,G>(rows:Population<P,G>) -> risk::Population<P,G> {
    rows.map(|_:int, item:(Attached<P,G>,nat)| (item.0.0,item.1))
}

pub proof fn original_sum<P:Primitives,G>(
    rows:Population<P,G>, f:spec_fn(risk::Trial<P,G>)->nat, attached:spec_fn(Attached<P,G>)->nat,
)
    requires forall|x:Attached<P,G>| #[trigger] attached(x) == f(x.0),
    ensures risk::sum(original(rows),f) == risk::sum(rows,attached),
    decreases rows.len(),
{
    if rows.len() > 0 {
        original_sum(rows.drop_last(),f,attached);
        assert(original(rows).drop_last() =~= original(rows.drop_last()));
        assert(original(rows).last() == (rows.last().0.0,rows.last().1));
        assert(attached(rows.last().0) == f(rows.last().0.0));
    }
}

pub open spec fn matched<G>(fixed:risk::Fixed<G>,word:u64,class:risk::Class) -> bool {
    class matches risk::Class::Response { actual,.. } && response::below(word,fixed.limit) == actual
}

pub open spec fn charged_suffix(eligible:bool, credit:bool) -> nat {
    workers::value(eligible && !credit)
}

pub proof fn charge_eligibility(eligible:bool,credit:bool)
    ensures
        !eligible ==> charged_suffix(eligible,credit) == 0,
        eligible && !credit ==> charged_suffix(eligible,credit) == 1,
        eligible && credit ==> charged_suffix(eligible,credit) == 0,
{}

pub open spec fn at_response<N:roster::noise::Primitives,D:Hash,P:Primitives,G>(
    fixed:risk::Fixed<G>, row:risk::Trial<P,G>, cut:nat,
) -> Option<risk::Cursor<G>> {
    risk::prefix::<D,_,_>(risk::trial_run::<N,_,_>(fixed,row),risk::initial::<N,_,_>(fixed,row),cut)
}

pub open spec fn remaining_after(fuel:nat,cut:nat) -> nat {
    (fuel-cut-1) as nat
}

pub proof fn preserves_budget(fuel:nat,cut:nat)
    requires cut < fuel,
    ensures cut+1+remaining_after(fuel,cut) == fuel,
{}

pub open spec fn later<N:roster::noise::Primitives,D:Hash,P:Primitives,G>(
    fixed:risk::Fixed<G>, row:risk::Trial<P,G>,
) -> Option<common::First> {
    match row.class {
        risk::Class::Response { cut,actual } if cut < row.setup.fuel && response::below(row.word,fixed.limit) == actual => {
            let run = risk::trial_run::<N,_,_>(fixed,row);
            match at_response::<N,D,_,_>(fixed,row,cut) {
                Some(at) => match risk::clean_step::<D,_,_>(run,at) {
                    Some(next) => risk::original_first::<D,_,_>(run,next,remaining_after(row.setup.fuel,cut),cut+1),
                    None => None,
                },
                None => None,
            }
        },
        _ => None,
    }
}

pub open spec fn qualified<N:roster::noise::Primitives,D:Hash,P:Primitives,G>(
    fixed:risk::Fixed<G>, x:Attached<P,G>,
) -> bool {
    let (row,credit) = x;
    let run = risk::trial_run::<N,_,_>(fixed,row);
    &&& (credit ==> matched(fixed,row.word,row.class) && later::<N,D,_,_>(fixed,row).is_none())
    &&& match row.class {
        risk::Class::Unknown => true,
        risk::Class::Clean => risk::first::<N,D,_,_>(fixed,row).is_none(),
        risk::Class::Response { cut,actual } => {
            &&& cut < row.setup.fuel
            &&& at_response::<N,D,_,_>(fixed,row,cut).is_some()
            &&& risk::observation(run,at_response::<N,D,_,_>(fixed,row,cut).unwrap())
                matches Some(o) && o.actual == actual
        },
    }
}

proof fn response_successor<D:Hash,P:Primitives,G>(
    run:risk::Run<P,G>, cursor:risk::Cursor<G>, o:risk::Observation, fuel:nat, cut:nat,
)
    requires fuel > 0, risk::observation(run,cursor) == Some(o),
    ensures ({
        let first = risk::original_first::<D,_,_>(run,cursor,fuel,cut);
        let after = risk::clean_step::<D,_,_>(run,cursor);
        &&& (response::below(run.word,run.limit) != o.actual
            ==> first == Some(common::First { cut,cause:common::Cause::Control }))
        &&& (response::below(run.word,run.limit) == o.actual ==> after.is_some()
            && first == risk::original_first::<D,_,_>(run,after.unwrap(),(fuel-1) as nat,cut+1))
    }),
{
    let p = run.source;
    let s = cursor.candidate;
    let q = o.turn;
    let h = common::record(s,q.signal).history;
    let rule = response::threshold(run.limit);
    response::response_cut::<_,D,_,_>(run.base,run.route,rule,run.word,p,cursor.source,s,q,run.channels,
        o.address,o.presented,fuel,cut);
    if response::below(run.word,run.limit) == o.actual {
        response::original_move(p,s,q,o.address,o.presented);
        response::installed_move(run.base,run.route,rule,run.word,h,q.signal,q.act,s.own,o.address);
        ordinary::reached::<D,_,_,_,_>(run.channels,p,cursor.source,q);
        let after = risk::clean_step::<D,_,_>(run,cursor);
        assert(after.is_some());
        reveal_with_fuel(common::first,2);
    }
}

pub proof fn occurrence<N:roster::noise::Primitives,D:Hash,P:Primitives,G>(
    fixed:risk::Fixed<G>, x:Attached<P,G>,
)
    requires qualified::<N,D,_,_>(fixed,x),
    ensures ({
        let (row,credit) = x;
        let at_first = risk::first::<N,D,_,_>(fixed,row);
        let is_matched = matched(fixed,row.word,row.class);
        let suffix = later::<N,D,_,_>(fixed,row);
        let wrong = risk::false_positive(fixed.limit,row.word,row.class) + risk::false_negative(fixed.limit,row.word,row.class);
        let unresolved = risk::unknown(row.class);
        let seen = workers::value(at_first.is_some());
        let late = workers::value(suffix.is_some());
        let unclassified = workers::value(row.class is Unknown && at_first.is_some());
        &&& seen == wrong+late+unclassified
        &&& unclassified <= unresolved
        &&& wrong+late <= seen <= wrong+late+unresolved
        &&& late <= charged_suffix(is_matched,credit)
        &&& wrong+unresolved+workers::value(is_matched) <= 1
        &&& workers::value(is_matched) == workers::value(credit)+charged_suffix(is_matched,credit)
        &&& (is_matched ==> at_first == suffix)
        &&& match row.class {
            risk::Class::Response {cut,..} => wrong == 1 ==>
                at_first == Some(common::First {cut,cause:common::Cause::Control}),
            _ => true,
        }
    }),
{
    hide(risk::original_first);
    let (row,credit) = x;
    if let risk::Class::Response {cut,actual} = row.class {
        let run = risk::trial_run::<N,_,_>(fixed,row);
        let start = risk::initial::<N,_,_>(fixed,row);
        let at = at_response::<N,D,_,_>(fixed,row,cut).unwrap();
        let o = risk::observation(run,at).unwrap();
        risk::prefix_first::<D,_,_>(run,start,at,row.setup.fuel,cut,0);
        response_successor::<D,_,_>(run,at,o,(row.setup.fuel-cut) as nat,cut);
    }
}

pub struct Weights {
    pub false_positive:nat,
    pub false_negative:nat,
    pub unresolved:nat,
    pub matched:nat,
    pub credited:nat,
    pub charged:nat,
    pub actual_later:nat,
    pub actual_unclassified:nat,
    pub actual_first:nat,
}

pub open spec fn weights<N:roster::noise::Primitives,D:Hash,P:Primitives,G>(
    fixed:risk::Fixed<G>, rows:Population<P,G>,
) -> Weights {
    Weights {
        false_positive:risk::sum(rows,|x:Attached<P,G>| risk::false_positive(fixed.limit,x.0.word,x.0.class)),
        false_negative:risk::sum(rows,|x:Attached<P,G>| risk::false_negative(fixed.limit,x.0.word,x.0.class)),
        unresolved:risk::sum(rows,|x:Attached<P,G>| risk::unknown(x.0.class)),
        matched:risk::sum(rows,|x:Attached<P,G>| workers::value(matched(fixed,x.0.word,x.0.class))),
        credited:risk::sum(rows,|x:Attached<P,G>| workers::value(x.1)),
        charged:risk::sum(rows,|x:Attached<P,G>| charged_suffix(matched(fixed,x.0.word,x.0.class),x.1)),
        actual_later:risk::sum(rows,|x:Attached<P,G>| workers::value(later::<N,D,_,_>(fixed,x.0).is_some())),
        actual_unclassified:risk::sum(rows,|x:Attached<P,G>| workers::value(
            x.0.class is Unknown && risk::first::<N,D,_,_>(fixed,x.0).is_some())),
        actual_first:risk::sum(rows,|x:Attached<P,G>| workers::value(risk::first::<N,D,_,_>(fixed,x.0).is_some())),
    }
}

pub open spec fn allowance(w:Weights) -> nat {
    w.false_positive+w.false_negative+w.unresolved+w.charged
}

pub proof fn population<N:roster::noise::Primitives,D:Hash,P:Primitives,G>(
    fixed:risk::Fixed<G>, rows:Population<P,G>,
)
    requires forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0
        ==> qualified::<N,D,_,_>(fixed,rows[i].0),
    ensures ({
        let w = weights::<N,D,_,_>(fixed,rows);
        let wrong = w.false_positive+w.false_negative;
        &&& w.matched == w.credited+w.charged
        &&& w.actual_later <= w.charged
        &&& w.actual_first == wrong+w.actual_later+w.actual_unclassified
        &&& w.actual_unclassified <= w.unresolved
        &&& wrong+w.actual_later <= w.actual_first <= wrong+w.actual_later+w.unresolved
        &&& w.actual_first <= allowance(w) <= risk::total(original(rows))
        &&& w.actual_first == risk::sum(original(rows),
            |row:risk::Trial<P,G>| workers::value(risk::first::<N,D,_,_>(fixed,row).is_some()))
    }),
{
    hide(risk::first);
    hide(later);
    hide(qualified);
    let fp = |x:Attached<P,G>| risk::false_positive(fixed.limit,x.0.word,x.0.class);
    let fn_ = |x:Attached<P,G>| risk::false_negative(fixed.limit,x.0.word,x.0.class);
    let wrong = |x:Attached<P,G>| fp(x)+fn_(x);
    let u = |x:Attached<P,G>| risk::unknown(x.0.class);
    let good = |x:Attached<P,G>| workers::value(matched(fixed,x.0.word,x.0.class));
    let credit = |x:Attached<P,G>| workers::value(x.1);
    let charge = |x:Attached<P,G>| charged_suffix(matched(fixed,x.0.word,x.0.class),x.1);
    let late = |x:Attached<P,G>| workers::value(later::<N,D,_,_>(fixed,x.0).is_some());
    let first = |x:Attached<P,G>| workers::value(risk::first::<N,D,_,_>(fixed,x.0).is_some());
    let seen_unclear = |x:Attached<P,G>| workers::value(
        x.0.class is Unknown && risk::first::<N,D,_,_>(fixed,x.0).is_some());
    let lower = |x:Attached<P,G>| wrong(x)+late(x);
    let exact = |x:Attached<P,G>| lower(x)+seen_unclear(x);
    let classified = |x:Attached<P,G>| wrong(x)+u(x);
    let capped = |x:Attached<P,G>| classified(x)+good(x);
    let split = |x:Attached<P,G>| credit(x)+charge(x);
    let unit = |_:Attached<P,G>| 1nat;
    assert forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 implies ({
        let x = rows[i].0;
        &&& first(x) == exact(x)
        &&& seen_unclear(x) <= u(x)
        &&& late(x) <= charge(x)
        &&& capped(x) <= unit(x)
        &&& good(x) == split(x)
    }) by {
        occurrence::<N,D,_,_>(fixed,rows[i].0);
    }
    risk::weighted_bound(rows,exact,first);
    risk::weighted_bound(rows,first,exact);
    risk::weighted_bound(rows,seen_unclear,u);
    risk::weighted_bound(rows,late,charge);
    risk::weighted_bound(rows,capped,unit);
    risk::weighted_bound(rows,good,split);
    risk::weighted_bound(rows,split,good);
    risk::weighted_split(rows,fp,fn_);
    risk::weighted_split(rows,wrong,late);
    risk::weighted_split(rows,lower,seen_unclear);
    risk::weighted_split(rows,wrong,u);
    risk::weighted_split(rows,classified,good);
    risk::weighted_split(rows,credit,charge);
    original_sum(rows,|_:risk::Trial<P,G>| 1nat,unit);
    original_sum(rows,|row:risk::Trial<P,G>| workers::value(risk::first::<N,D,_,_>(fixed,row).is_some()),first);
    let w = weights::<N,D,_,_>(fixed,rows);
    assert(w.false_positive+w.false_negative == risk::sum(rows,wrong));
    assert(risk::sum(rows,lower) == risk::sum(rows,wrong)+w.actual_later);
    assert(risk::sum(rows,exact) == risk::sum(rows,lower)+w.actual_unclassified);
    assert(risk::sum(rows,classified) == risk::sum(rows,wrong)+w.unresolved);
    assert(risk::sum(rows,capped) == risk::sum(rows,classified)+w.matched);
    assert(w.matched == w.credited+w.charged);
    assert(allowance(w) <= risk::sum(rows,capped) <= risk::total(original(rows)));
    assert(w.actual_first == risk::sum(original(rows),
        |row:risk::Trial<P,G>| workers::value(risk::first::<N,D,_,_>(fixed,row).is_some())));
}

proof fn original_votes<N:roster::noise::Primitives,D:Hash,P:Primitives,G>(
    fixed:risk::Fixed<G>, row:risk::Trial<P,G>,
)
    ensures ({
        let a = risk::ballot::<N,D,_,_>(fixed,row,false);
        let b = risk::ballot::<N,D,_,_>(fixed,row,true);
        let e = workers::value(risk::first::<N,D,_,_>(fixed,row).is_some());
        &&& a <= b+e && b <= a+e
    }),
{
    hide(common::first);
    hide(common::run);
    hide(m::run);
    let run = risk::trial_run::<N,_,_>(fixed,row);
    let start = risk::initial::<N,_,_>(fixed,row);
    common::coupled::<_,D,_,_>(risk::program(run),run.word,run.channels,run.source,
        start.source,start.candidate,row.setup.fuel,0);
}

pub proof fn stopped_ballots<N:roster::noise::Primitives,D:Hash,P:Primitives,G>(
    fixed:risk::Fixed<G>, rows:Population<P,G>,
)
    requires forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0
        ==> qualified::<N,D,_,_>(fixed,rows[i].0),
    ensures ({
        let prior = original(rows);
        let a = risk::sum(prior,|x:risk::Trial<P,G>| risk::ballot::<N,D,_,_>(fixed,x,false));
        let b = risk::sum(prior,|x:risk::Trial<P,G>| risk::ballot::<N,D,_,_>(fixed,x,true));
        let budget = allowance(weights::<N,D,_,_>(fixed,rows));
        &&& a <= b+budget && b <= a+budget
    }),
{
    hide(risk::ballot);
    hide(risk::first);
    hide(qualified);
    population::<N,D,_,_>(fixed,rows);
    let prior = original(rows);
    let a = |x:risk::Trial<P,G>| risk::ballot::<N,D,_,_>(fixed,x,false);
    let b = |x:risk::Trial<P,G>| risk::ballot::<N,D,_,_>(fixed,x,true);
    let e = |x:risk::Trial<P,G>| workers::value(risk::first::<N,D,_,_>(fixed,x).is_some());
    assert forall|i:int| 0 <= i < prior.len() && (#[trigger] prior[i]).1 > 0 implies ({
        let x = prior[i].0;
        &&& a(x) <= b(x)+e(x) && b(x) <= a(x)+e(x)
    }) by {
        original_votes::<N,D,_,_>(fixed,prior[i].0);
    }
    risk::weighted_bound(prior,a,|x:risk::Trial<P,G>| b(x)+e(x));
    risk::weighted_bound(prior,b,|x:risk::Trial<P,G>| a(x)+e(x));
    risk::weighted_split(prior,a,e);
    risk::weighted_split(prior,b,e);
}

} // verus!
