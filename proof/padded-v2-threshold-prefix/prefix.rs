//! An exact common prefix for every threshold before the first public response route.
use crate::{common, ideal_sender as sender, machine as m, ordinary, raw_history,
    response_choice as response, risk};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub open spec fn change<P:Primitives,G>(run:risk::Run<P,G>, limit:Option<u64>) -> risk::Run<P,G> {
    risk::Run { limit, ..run }
}

pub open spec fn retune<G>(fixed:risk::Fixed<G>, limit:Option<u64>) -> risk::Fixed<G> {
    risk::Fixed { limit, ..fixed }
}

// This is the first public route nomination, even if the reached
// registration or original handler would refuse the subsequent attempt.
pub open spec fn routed<P:Primitives,G>(run:risk::Run<P,G>, at:risk::Cursor<G>) -> Option<usize> {
    let s = at.candidate;
    match ordinary::choice(run.source,s.app) {
        Some((_, signal, raw_history::Choice::Original(action))) =>
            (run.route)(common::record(s,signal).history,signal,action),
        _ => None,
    }
}

pub open spec fn stopped<D:Hash,P:Primitives,G>(run:risk::Run<P,G>, at:risk::Cursor<G>) -> bool {
    (risk::driver::<D,_,_>(run).choose)(at.source.local).is_none()
        && ordinary::choice(run.source,at.candidate.app).is_none()
}

pub open spec fn next<D:Hash,P:Primitives,G>(run:risk::Run<P,G>, at:risk::Cursor<G>) -> risk::Cursor<G> {
    let driver = risk::driver::<D,_,_>(run);
    let source = match (driver.choose)(at.source.local) {
        Some(command) => m::step(run.channels,driver,at.source,command),
        None => at.source,
    };
    let candidate = common::step::<_,D,_,_>(risk::program(run),run.word,
        sender::retained_epochs(run.channels),run.source,at.candidate);
    risk::Cursor { source, candidate }
}

// Includes the state at the frontier. A zero fuel run includes the
// initial state only, even when that state would offer a public route.
pub open spec fn trace<D:Hash,P:Primitives,G>(
    run:risk::Run<P,G>, at:risk::Cursor<G>, fuel:nat,
) -> Seq<risk::Cursor<G>>
    decreases fuel,
{
    if fuel == 0 || routed(run,at).is_some() || stopped::<D,_,_>(run,at) { seq![at] }
    else { seq![at] + trace::<D,_,_>(run,next::<D,_,_>(run,at),(fuel-1) as nat) }
}

pub proof fn original_setup<N:roster::noise::Primitives,P:Primitives,G>(
    fixed:risk::Fixed<G>, row:risk::Trial<P,G>, limit:Option<u64>,
)
    ensures
        risk::trial_run::<N,_,_>(retune(fixed,limit),row) == change(risk::trial_run::<N,_,_>(fixed,row),limit),
        risk::initial::<N,_,_>(retune(fixed,limit),row) == risk::initial::<N,_,_>(fixed,row),
{}

pub proof fn same_selection<D:Hash,P:Primitives,G>(
    run:risk::Run<P,G>, at:risk::Cursor<G>, limit:Option<u64>,
)
    ensures
        risk::driver::<D,_,_>(run) == risk::driver::<D,_,_>(change(run,limit)),
        routed(run,at) == routed(change(run,limit),at),
        stopped::<D,_,_>(run,at) == stopped::<D,_,_>(change(run,limit),at),
        risk::observation(run,at) == risk::observation(change(run,limit),at),
{}

proof fn unchanged_move<P:Primitives,G>(
    run:risk::Run<P,G>, at:risk::Cursor<G>, limit:Option<u64>,
    input:crate::joint::Bytes, signal:crate::joint::Bytes, action:crate::emission::Action,
)
    requires (run.route)(common::record(at.candidate,signal).history,signal,action).is_none()
        || response::below(run.word,run.limit) == response::below(run.word,limit),
    ensures common::at_cut(risk::program(run),run.word,common::record(at.candidate,signal).history,
        input,signal,action,at.candidate.own)
        == common::at_cut(risk::program(change(run,limit)),run.word,common::record(at.candidate,signal).history,
        input,signal,action,at.candidate.own),
{
    let s = at.candidate;
    let h = common::record(s,signal).history;
    if (run.route)(h,signal,action).is_none() {
        response::other_action(run.base,run.route,response::threshold(run.limit),run.word,h,signal,action,s.own);
        response::other_action(run.base,run.route,response::threshold(limit),run.word,h,signal,action,s.own);
    }
}

proof fn same_step<D:Hash,P:Primitives,G>(
    run:risk::Run<P,G>, at:risk::Cursor<G>, limit:Option<u64>,
)
    requires routed(run,at).is_none() || response::below(run.word,run.limit) == response::below(run.word,limit),
    ensures
        next::<D,_,_>(run,at) == next::<D,_,_>(change(run,limit),at),
        risk::clean_step::<D,_,_>(run,at) == risk::clean_step::<D,_,_>(change(run,limit),at),
{
    hide(common::emit);
    hide(ordinary::take);
    hide(m::step);
    let s = at.candidate;
    let p = run.source;
    if let Some((b,t,raw_history::Choice::Original(action))) = ordinary::choice(p,s.app) {
        unchanged_move(run,at,limit,b,t,action);
    }
}

pub proof fn unchanged_cut<D:Hash,P:Primitives,G>(
    run:risk::Run<P,G>, at:risk::Cursor<G>, limit:Option<u64>,
)
    requires routed(run,at).is_none(),
    ensures
        next::<D,_,_>(run,at) == next::<D,_,_>(change(run,limit),at),
        risk::observation(run,at).is_none(),
        risk::clean_step::<D,_,_>(run,at) == risk::clean_step::<D,_,_>(change(run,limit),at),
{
    same_step::<D,_,_>(run,at,limit);
}

pub proof fn same_trace<D:Hash,P:Primitives,G>(
    run:risk::Run<P,G>, at:risk::Cursor<G>, fuel:nat, limit:Option<u64>,
)
    ensures trace::<D,_,_>(run,at,fuel) == trace::<D,_,_>(change(run,limit),at,fuel),
    decreases fuel,
{
    hide(next);
    hide(risk::clean_step);
    same_selection::<D,_,_>(run,at,limit);
    if fuel > 0 && routed(run,at).is_none() && !stopped::<D,_,_>(run,at) {
        unchanged_cut::<D,_,_>(run,at,limit);
        same_trace::<D,_,_>(run,next::<D,_,_>(run,at),(fuel-1) as nat,limit);
    }
}

pub proof fn frontier_shape<D:Hash,P:Primitives,G>(
    run:risk::Run<P,G>, at:risk::Cursor<G>, fuel:nat,
)
    ensures ({
        let seen = trace::<D,_,_>(run,at,fuel);
        &&& 0 < seen.len() <= fuel+1 && seen[0] == at
        &&& forall|i:int| 0 <= i+1 < seen.len() && i >= 0 ==> routed(run,#[trigger] seen[i]).is_none()
        &&& (seen.len() < fuel+1 ==> routed(run,seen.last()).is_some() || stopped::<D,_,_>(run,seen.last()))
    }),
    decreases fuel,
{
    hide(next);
    if fuel > 0 && routed(run,at).is_none() && !stopped::<D,_,_>(run,at) {
        let n = (fuel-1) as nat;
        let succ = next::<D,_,_>(run,at);
        let tail = trace::<D,_,_>(run,succ,n);
        let seen = trace::<D,_,_>(run,at,fuel);
        frontier_shape::<D,_,_>(run,succ,n);
        assert(seen =~= seq![at] + tail);
        assert(seen.last() == tail.last());
        assert forall|i:int| 0 <= i && i+1 < seen.len() implies routed(run,#[trigger] seen[i]).is_none() by {
            if i > 0 {
                assert(seen[i] == tail[i-1]);
            }
        }
    }
}

pub proof fn reached<D:Hash,P:Primitives,G>(
    run:risk::Run<P,G>, at:risk::Cursor<G>, fuel:nat, cut:nat,
)
    requires cut < trace::<D,_,_>(run,at,fuel).len(),
    ensures ({
        let observed = trace::<D,_,_>(run,at,fuel)[cut as int];
        &&& observed.source.local == m::run(run.channels,risk::driver::<D,_,_>(run),at.source,cut)
        &&& observed.candidate == common::run::<_,D,_,_>(risk::program(run),run.word,
            sender::retained_epochs(run.channels),run.source,at.candidate,cut)
    }),
    decreases fuel,
{
    hide(common::step);
    hide(m::step);
    if cut > 0 {
        assert(fuel > 0 && routed(run,at).is_none() && !stopped::<D,_,_>(run,at));
        let a = (fuel-1) as nat;
        let k = (cut-1) as nat;
        let succ = next::<D,_,_>(run,at);
        let left_driver = risk::driver::<D,_,_>(run);
        let observed = trace::<D,_,_>(run,at,fuel)[cut as int];
        assert(observed == trace::<D,_,_>(run,succ,a)[k as int]);
        reached::<D,_,_>(run,succ,a,k);
        if (left_driver.choose)(at.source.local).is_none() {
            assert(succ.source == at.source);
            assert(m::run(run.channels,left_driver,succ.source,k) == at.source.local);
        }
        if ordinary::choice(run.source,at.candidate.app).is_none() {
            assert(succ.candidate == at.candidate) by { reveal(common::step); }
            assert(common::run::<_,D,_,_>(risk::program(run),run.word,
                sender::retained_epochs(run.channels),run.source,succ.candidate,k) == at.candidate);
        }
    }
}

proof fn matches_clean_step<D:Hash,P:Primitives,G>(run:risk::Run<P,G>, at:risk::Cursor<G>)
    ensures risk::clean_step::<D,_,_>(run,at).is_some()
        ==> risk::clean_step::<D,_,_>(run,at).unwrap() == next::<D,_,_>(run,at),
{}

proof fn before_route_first<D:Hash,P:Primitives,G>(
    run:risk::Run<P,G>, at:risk::Cursor<G>, fuel:nat, offset:nat, limit:Option<u64>,
)
    requires fuel > 0, risk::clean_step::<D,_,_>(run,at).is_none(),
        routed(run,at).is_none() || response::below(run.word,run.limit) == response::below(run.word,limit),
    ensures risk::original_first::<D,_,_>(run,at,fuel,offset)
        == risk::original_first::<D,_,_>(change(run,limit),at,fuel,offset),
{
    hide(common::emit);
    hide(ordinary::take);
    hide(m::step);
    let s = at.candidate;
    let p = run.source;
    if let Some((b,t,raw_history::Choice::Original(action))) = ordinary::choice(p,s.app) {
        unchanged_move(run,at,limit,b,t,action);
    }
    same_step::<D,_,_>(run,at,limit);
}

proof fn preserve_one_clean_step<D:Hash,P:Primitives,G>(
    run:risk::Run<P,G>, at:risk::Cursor<G>, succ:risk::Cursor<G>, fuel:nat, offset:nat,
)
    requires fuel > 0, risk::clean_step::<D,_,_>(run,at) == Some(succ),
    ensures risk::original_first::<D,_,_>(run,at,fuel,offset)
        == risk::original_first::<D,_,_>(run,succ,(fuel-1) as nat,offset+1),
{}

pub proof fn no_executed_route_first<D:Hash,P:Primitives,G>(
    run:risk::Run<P,G>, at:risk::Cursor<G>, fuel:nat, offset:nat, limit:Option<u64>,
)
    requires ({
        let seen = trace::<D,_,_>(run,at,fuel);
        seen.len() == fuel+1 || routed(run,seen.last()).is_none()
    }),
    ensures risk::original_first::<D,_,_>(run,at,fuel,offset)
        == risk::original_first::<D,_,_>(change(run,limit),at,fuel,offset),
    decreases fuel,
{
    hide(next);
    hide(risk::observation);
    hide(risk::original_first);
    hide(common::first);
    hide(risk::clean_step);
    hide(risk::prefix);
    if fuel > 0 {
        assert(routed(run,at).is_none());
        let advancing = risk::clean_step::<D,_,_>(run,at);
        if let Some(succ) = advancing {
            assert(!stopped::<D,_,_>(run,at)) by { reveal(risk::clean_step); }
            unchanged_cut::<D,_,_>(run,at,limit);
            matches_clean_step::<D,_,_>(run,at);
            let remaining = (fuel-1) as nat;
            let seen = trace::<D,_,_>(run,at,fuel);
            let tail = trace::<D,_,_>(run,succ,remaining);
            assert(seen =~= seq![at] + tail);
            assert(tail.len()+1 == seen.len() && tail.last() == seen.last());
            no_executed_route_first::<D,_,_>(run,succ,remaining,offset+1,limit);
            same_selection::<D,_,_>(run,at,limit);
            preserve_one_clean_step::<D,_,_>(run,at,succ,fuel,offset);
            preserve_one_clean_step::<D,_,_>(change(run,limit),at,succ,fuel,offset);
        } else {
            before_route_first::<D,_,_>(run,at,fuel,offset,limit);
        }
    } else {
        reveal(risk::original_first);
        reveal(common::first);
    }
}

pub proof fn risk_prefix<D:Hash,P:Primitives,G>(
    run:risk::Run<P,G>, at:risk::Cursor<G>, fuel:nat, cut:nat, limit:Option<u64>,
)
    requires cut < trace::<D,_,_>(run,at,fuel).len(),
    ensures risk::prefix::<D,_,_>(run,at,cut) == risk::prefix::<D,_,_>(change(run,limit),at,cut),
    decreases fuel,
{
    hide(next);
    hide(risk::observation);
    hide(risk::clean_step);
    if cut > 0 {
        let other = change(run,limit);
        assert(fuel > 0 && routed(run,at).is_none() && !stopped::<D,_,_>(run,at));
        unchanged_cut::<D,_,_>(run,at,limit);
        same_selection::<D,_,_>(run,at,limit);
        let advancing = risk::clean_step::<D,_,_>(run,at);
        if let Some(succ) = advancing {
            matches_clean_step::<D,_,_>(run,at);
            let a = (fuel-1) as nat;
            let k = (cut-1) as nat;
            assert(k < trace::<D,_,_>(run,succ,a).len());
            risk_prefix::<D,_,_>(run,succ,a,k,limit);
        }
    }
}

pub proof fn original_frontier<N:roster::noise::Primitives,D:Hash,P:Primitives,G>(
    fixed:risk::Fixed<G>, row:risk::Trial<P,G>, limit:Option<u64>,
)
    ensures ({
        let run = risk::trial_run::<N,_,_>(fixed,row);
        let other = risk::trial_run::<N,_,_>(retune(fixed,limit),row);
        let a = risk::initial::<N,_,_>(fixed,row);
        let b = risk::initial::<N,_,_>(retune(fixed,limit),row);
        let seen = trace::<D,_,_>(run,a,row.setup.fuel);
        let last = seen.last();
        let n = (seen.len()-1) as nat;
        &&& run.source == other.source
        &&& seen == trace::<D,_,_>(other,b,row.setup.fuel)
        &&& routed(run,last) == routed(other,last)
        &&& risk::observation(run,last) == risk::observation(other,last)
        &&& risk::prefix::<D,_,_>(run,a,n) == risk::prefix::<D,_,_>(other,b,n)
    }),
{
    hide(trace);
    hide(risk::observation);
    hide(risk::prefix);
    original_setup::<N,_,_>(fixed,row,limit);
    let run = risk::trial_run::<N,_,_>(fixed,row);
    let a = risk::initial::<N,_,_>(fixed,row);
    let fuel = row.setup.fuel;
    same_trace::<D,_,_>(run,a,fuel,limit);
    frontier_shape::<D,_,_>(run,a,fuel);
    let n = (trace::<D,_,_>(run,a,fuel).len()-1) as nat;
    risk_prefix::<D,_,_>(run,a,fuel,n,limit);
    same_selection::<D,_,_>(run,trace::<D,_,_>(run,a,fuel).last(),limit);
}

pub open spec fn candidate<D:Hash,P:Primitives,G>(run:risk::Run<P,G>, at:risk::Cursor<G>, fuel:nat)
    -> common::State<G> {
    common::run::<_,D,_,_>(risk::program(run),run.word,sender::retained_epochs(run.channels),
        run.source,at.candidate,fuel)
}

pub proof fn equivalent_candidate<D:Hash,P:Primitives,G>(
    run:risk::Run<P,G>, at:risk::Cursor<G>, fuel:nat, limit:Option<u64>,
)
    requires response::below(run.word,run.limit) == response::below(run.word,limit),
    ensures candidate::<D,_,_>(run,at,fuel) == candidate::<D,_,_>(change(run,limit),at,fuel),
    decreases fuel,
{
    hide(next);
    hide(common::step);
    hide(common::emit);
    hide(ordinary::take);
    if fuel > 0 && ordinary::choice(run.source,at.candidate.app).is_some() {
        let succ = next::<D,_,_>(run,at);
        same_step::<D,_,_>(run,at,limit);
        assert(next::<D,_,_>(run,at).candidate == common::step::<_,D,_,_>(risk::program(run),
            run.word,sender::retained_epochs(run.channels),run.source,at.candidate)) by { reveal(next); }
        let other = change(run,limit);
        assert(next::<D,_,_>(other,at).candidate == common::step::<_,D,_,_>(risk::program(other),
            other.word,sender::retained_epochs(other.channels),other.source,at.candidate)) by { reveal(next); }
        equivalent_candidate::<D,_,_>(run,succ,(fuel-1) as nat,limit);
    }
}

pub proof fn equivalent_first<D:Hash,P:Primitives,G>(
    run:risk::Run<P,G>, at:risk::Cursor<G>, fuel:nat, offset:nat, limit:Option<u64>,
)
    requires response::below(run.word,run.limit) == response::below(run.word,limit),
    ensures risk::original_first::<D,_,_>(run,at,fuel,offset)
        == risk::original_first::<D,_,_>(change(run,limit),at,fuel,offset),
    decreases fuel,
{
    hide(risk::clean_step);
    hide(risk::original_first);
    hide(common::first);
    if fuel > 0 {
        same_step::<D,_,_>(run,at,limit);
        if let Some(succ) = risk::clean_step::<D,_,_>(run,at) {
            preserve_one_clean_step::<D,_,_>(run,at,succ,fuel,offset);
            preserve_one_clean_step::<D,_,_>(change(run,limit),at,succ,fuel,offset);
            equivalent_first::<D,_,_>(run,succ,(fuel-1) as nat,offset+1,limit);
        } else {
            before_route_first::<D,_,_>(run,at,fuel,offset,limit);
        }
    } else {
        reveal(risk::original_first);
        reveal(common::first);
    }
}

proof fn equivalent_risk_prefix<D:Hash,P:Primitives,G>(
    run:risk::Run<P,G>, at:risk::Cursor<G>, length:nat, limit:Option<u64>,
)
    requires response::below(run.word,run.limit) == response::below(run.word,limit),
    ensures risk::prefix::<D,_,_>(run,at,length) == risk::prefix::<D,_,_>(change(run,limit),at,length),
    decreases length,
{
    hide(risk::observation);
    hide(risk::clean_step);
    if length > 0 {
        same_selection::<D,_,_>(run,at,limit);
        if risk::observation(run,at).is_none() {
            same_step::<D,_,_>(run,at,limit);
            if let Some(succ) = risk::clean_step::<D,_,_>(run,at) {
                equivalent_risk_prefix::<D,_,_>(run,succ,(length-1) as nat,limit);
            }
        }
    }
}

pub proof fn equivalent_trial<N:roster::noise::Primitives,D:Hash,P:Primitives,G>(
    fixed:risk::Fixed<G>, row:risk::Trial<P,G>, limit:Option<u64>,
)
    requires response::below(row.word,fixed.limit) == response::below(row.word,limit),
    ensures ({
        let other = retune(fixed,limit);
        &&& risk::first::<N,D,_,_>(fixed,row) == risk::first::<N,D,_,_>(other,row)
        &&& risk::certified::<N,D,_,_>(fixed,row) == risk::certified::<N,D,_,_>(other,row)
        &&& risk::ballot::<N,D,_,_>(fixed,row,false) == risk::ballot::<N,D,_,_>(other,row,false)
        &&& risk::ballot::<N,D,_,_>(fixed,row,true) == risk::ballot::<N,D,_,_>(other,row,true)
    }),
{
    hide(risk::original_first);
    hide(risk::observation);
    hide(risk::clean_step);
    hide(risk::prefix);
    hide(common::run);
    hide(m::run);
    original_setup::<N,_,_>(fixed,row,limit);
    let run = risk::trial_run::<N,_,_>(fixed,row);
    let at = risk::initial::<N,_,_>(fixed,row);
    let fuel = row.setup.fuel;
    equivalent_candidate::<D,_,_>(run,at,fuel,limit);
    equivalent_first::<D,_,_>(run,at,fuel,0,limit);
    if let risk::Class::Response {cut,..} = row.class {
        equivalent_risk_prefix::<D,_,_>(run,at,cut,limit);
        if let Some(reached) = risk::prefix::<D,_,_>(run,at,cut) {
            same_selection::<D,_,_>(run,reached,limit);
            same_step::<D,_,_>(run,reached,limit);
            if let Some(after) = risk::clean_step::<D,_,_>(run,reached) {
                equivalent_first::<D,_,_>(run,after,(fuel-cut-1) as nat,cut+1,limit);
            }
        }
    }
}

} // verus!
