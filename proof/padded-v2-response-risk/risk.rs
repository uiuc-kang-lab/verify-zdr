//! Original weighted first response-choice loss under one installed threshold.
use crate::{common, dynamic, dynamic_emission as send, ideal_sender as sender,
    interleaved as app, joint, machine as m, ordinary, raw_history, response_choice as response};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{duplex::Frame, workers};
use vstd::arithmetic::mul::lemma_mul_inequality;
use vstd::prelude::*;

verus! {

pub struct Cursor<G> {
    pub source: m::State<common::App<G>>,
    pub candidate: common::State<G>,
}

pub struct Observation {
    pub address: usize,
    pub turn: ordinary::Turn,
    pub presented: Frame,
    pub actual: bool,
}

#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(G)]
pub struct Run<P:Primitives,G> {
    pub base: common::Program<u64,G>,
    pub route: response::Route,
    pub limit: Option<u64>,
    pub word: u64,
    pub source: common::Source<P,G>,
    pub channels: Seq<m::Channel>,
}

pub open spec fn program<P:Primitives,G>(run:Run<P,G>) -> common::Program<u64,G> {
    response::with_response(run.base,run.route,response::threshold(run.limit))
}

pub open spec fn driver<D:Hash,P:Primitives,G>(run:Run<P,G>) -> m::Driver<common::App<G>> {
    ordinary::driver::<D,_,_,_,_>(run.source)
}

pub open spec fn original_first<D:Hash,P:Primitives,G>(run:Run<P,G>, at:Cursor<G>, fuel:nat, offset:nat)
    -> Option<common::First> {
    common::first::<_,D,_,_>(program(run),run.word,run.channels,run.source,at.source,at.candidate,fuel,offset)
}

pub open spec fn observation<P:Primitives,G>(run:Run<P,G>, at:Cursor<G>) -> Option<Observation> {
    let p = run.source;
    let s = at.candidate;
    let channels = run.channels;
    match ordinary::choice(p,s.app) {
        Some((input,signal,raw_history::Choice::Original(act))) => {
            let turn = ordinary::Turn { input,signal,act };
            let h = common::record(s,signal).history;
            match (run.route)(h,signal,act) {
                Some(address) => {
                    let local = s.app.src;
                    let setup = dynamic::setup(p.src,local);
                    match (setup.route)(app::phases(local.app),joint::host_history(local.app.history),act) {
                        app::Job::Response(_,presented) if
                            response::routed(p,s,turn,address,presented)
                            && response::registered(s.own,address)
                            && at.source.local == s.app
                            && ordinary::admissible(p,s.app,turn)
                            && dynamic::aligned(channels,m::State{local,phases:at.source.phases})
                            && send::keyed(channels,at.source.phases)
                            && channels.len() == p.src.base.idx.len() && channels.len() == p.src.coins.len()
                            && (forall|j:int| 0 <= j < channels.len() ==> !(#[trigger] channels[j]).bit)
                            => Some(Observation { address,turn,presented,actual:response::prepared(p,s,address,presented) }),
                        _ => None,
                    }
                },
                None => None,
            }
        },
        _ => None,
    }
}

pub open spec fn can_advance(control_mismatch:bool, same_successor:bool) -> bool {
    !control_mismatch && same_successor
}

pub proof fn no_advance_on_disagreement(control_mismatch:bool, same_successor:bool)
    ensures can_advance(control_mismatch,same_successor) ==> !control_mismatch && same_successor,
{}

pub open spec fn clean_step<D:Hash,P:Primitives,G>(run:Run<P,G>, at:Cursor<G>) -> Option<Cursor<G>> {
    let a = program(run);
    let p = run.source;
    let s = at.candidate;
    let drv = driver::<D,_,_>(run);
    match ((drv.choose)(at.source.local),ordinary::choice(p,s.app)) {
        (Some(cmd),Some((b,t,choice))) => {
            let bad = match choice {
                raw_history::Choice::Original(act) =>
                    common::at_cut(a,run.word,common::record(s,t).history,b,t,act,s.own)
                    != send::expected(at.source.local.src,dynamic::task(p.src,at.source.local.src,b,t,act)),
                _ => false,
            };
            let l = m::step(run.channels,drv,at.source,cmd);
            let r = common::step::<_,D,_,_>(a,run.word,sender::retained_epochs(run.channels),p,s);
            if can_advance(bad,l.local == r.app) { Some(Cursor { source:l, candidate:r }) } else { None }
        },
        _ => None,
    }
}

// Stop advancing if the original first-response cut already reached,
// the path stopped, or the original comparison encountered a discrepancy.
pub open spec fn prefix<D:Hash,P:Primitives,G>(run:Run<P,G>, at:Cursor<G>, length:nat)
    -> Option<Cursor<G>> decreases length
{
    if length == 0 { Some(at) }
    else if observation(run,at).is_some() { None }
    else {
        match clean_step::<D,_,_>(run,at) {
            Some(next) => prefix::<D,_,_>(run,next,(length-1) as nat),
            None => None,
        }
    }
}

proof fn clean_step_first<D:Hash,P:Primitives,G>(
    run:Run<P,G>, at:Cursor<G>, next:Cursor<G>, fuel:nat, offset:nat,
)
    requires fuel > 0, clean_step::<D,_,_>(run,at) == Some(next),
    ensures original_first::<D,_,_>(run,at,fuel,offset)
        == original_first::<D,_,_>(run,next,(fuel-1) as nat,offset+1),
{}

pub proof fn prefix_first<D:Hash,P:Primitives,G>(
    run:Run<P,G>, at:Cursor<G>, reached:Cursor<G>, fuel:nat, length:nat, offset:nat,
)
    requires length <= fuel, prefix::<D,_,_>(run,at,length) == Some(reached),
    ensures original_first::<D,_,_>(run,at,fuel,offset)
        == original_first::<D,_,_>(run,reached,(fuel-length) as nat,offset+length),
    decreases length,
{
    hide(original_first);
    hide(clean_step);
    hide(observation);
    if length > 0 {
        assert(observation(run,at).is_none());
        let candidate = clean_step::<D,_,_>(run,at);
        assert(candidate.is_some());
        let next = candidate.unwrap();
        let left = (length-1) as nat;
        let remaining = (fuel-1) as nat;
        assert(prefix::<D,_,_>(run,next,left) == Some(reached));
        clean_step_first::<D,_,_>(run,at,next,fuel,offset);
        prefix_first::<D,_,_>(run,next,reached,remaining,left,offset+1);
        assert(remaining-left == fuel-length && offset+1+left == offset+length);
    }
}

proof fn response_first<D:Hash,P:Primitives,G>(
    run:Run<P,G>, at:Cursor<G>, o:Observation, fuel:nat, cut:nat,
)
    requires fuel > 0, observation(run,at) == Some(o),
    ensures ({
        let actual = original_first::<D,_,_>(run,at,fuel,cut);
        &&& (response::below(run.word,run.limit) != o.actual
            ==> actual == Some(common::First { cut,cause:common::Cause::Control }))
        &&& (response::below(run.word,run.limit) == o.actual
            ==> clean_step::<D,_,_>(run,at).is_some())
    }),
{
    hide(common::first);
    let p = run.source;
    let s = at.candidate;
    let q = o.turn;
    let h = common::record(s,q.signal).history;
    let rule = response::threshold(run.limit);
    response::response_cut::<_,D,_,_>(run.base,run.route,rule,run.word,p,at.source,s,q,run.channels,
        o.address,o.presented,fuel,cut);
    if response::below(run.word,run.limit) == o.actual {
        response::original_move(p,s,q,o.address,o.presented);
        response::installed_move(run.base,run.route,rule,run.word,h,q.signal,q.act,s.own,o.address);
        ordinary::reached::<D,_,_,_,_>(run.channels,p,at.source,q);
    }
}

pub enum Class {
    Clean,
    Response { cut:nat, actual:bool },
    Unknown,
}

#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(G)]
pub struct Trial<P:Primitives,G> {
    pub setup: common::Setup<P,G>,
    pub roster: crate::hybrid::Roster,
    pub row: workers::Rows,
    pub word: u64,
    pub class: Class,
}

#[verifier::reject_recursive_types(G)]
pub struct Fixed<G> {
    pub base: common::Program<u64,G>,
    pub route: response::Route,
    pub limit: Option<u64>,
    pub environment: common::Environment,
}

pub open spec fn trial_run<N:roster::noise::Primitives,P:Primitives,G>(fixed:Fixed<G>, row:Trial<P,G>) -> Run<P,G> {
    let picked = response::with_response(fixed.base,fixed.route,response::threshold(fixed.limit));
    Run { base:fixed.base, route:fixed.route, limit:fixed.limit, word:row.word,
        source:common::connect(picked,row.word,fixed.environment,row.setup.service),
        channels:crate::hybrid::channels::<N>(row.roster,row.row,false) }
}

pub open spec fn initial<N:roster::noise::Primitives,P:Primitives,G>(fixed:Fixed<G>,row:Trial<P,G>) -> Cursor<G> {
    let run = trial_run::<N,_,_>(fixed,row);
    let s = common::fresh(run.source,row.setup);
    Cursor { source:m::initial(s.app,run.channels.len()), candidate:s }
}

pub open spec fn certified<N:roster::noise::Primitives,D:Hash,P:Primitives,G>(fixed:Fixed<G>,row:Trial<P,G>) -> bool {
    let run = trial_run::<N,_,_>(fixed,row);
    let start = initial::<N,_,_>(fixed,row);
    let fuel = row.setup.fuel;
    match row.class {
        Class::Unknown => true,
        Class::Clean => original_first::<D,_,_>(run,start,fuel,0).is_none(),
        Class::Response { cut,actual } => {
            &&& cut < fuel
            &&& prefix::<D,_,_>(run,start,cut) matches Some(at)
            &&& observation(run,prefix::<D,_,_>(run,start,cut).unwrap()) matches Some(o) && o.actual == actual
            &&& (response::below(row.word,fixed.limit) == actual ==> {
                let at = prefix::<D,_,_>(run,start,cut).unwrap();
                &&& clean_step::<D,_,_>(run,at) matches Some(next)
                &&& original_first::<D,_,_>(run,clean_step::<D,_,_>(run,at).unwrap(),(fuel-cut-1) as nat,cut+1).is_none()
            })
        },
    }
}

pub open spec fn first<N:roster::noise::Primitives,D:Hash,P:Primitives,G>(fixed:Fixed<G>,row:Trial<P,G>) -> Option<common::First> {
    original_first::<D,_,_>(trial_run::<N,_,_>(fixed,row),initial::<N,_,_>(fixed,row),row.setup.fuel,0)
}

pub open spec fn false_positive(limit:Option<u64>,word:u64,class:Class) -> nat {
    workers::value(class matches Class::Response { actual:false,.. } && response::below(word,limit))
}

pub open spec fn false_negative(limit:Option<u64>,word:u64,class:Class) -> nat {
    workers::value(class matches Class::Response { actual:true,.. } && !response::below(word,limit))
}

pub open spec fn unknown(class:Class) -> nat { workers::value(class is Unknown) }

pub proof fn unknown_keeps_unit()
    ensures unknown(Class::Unknown) == 1,
{}

pub proof fn classified_trial<N:roster::noise::Primitives,D:Hash,P:Primitives,G>(fixed:Fixed<G>,row:Trial<P,G>)
    requires certified::<N,D,_,_>(fixed,row),
    ensures ({
        let first = first::<N,D,_,_>(fixed,row);
        let fp = false_positive(fixed.limit,row.word,row.class);
        let fn_ = false_negative(fixed.limit,row.word,row.class);
        &&& fp+fn_ <= workers::value(first.is_some())
        &&& workers::value(first.is_some()) <= fp+fn_+unknown(row.class)
        &&& match row.class {
            Class::Response {cut,..} => fp+fn_ == 1
                ==> first == Some(common::First {cut,cause:common::Cause::Control}),
            _ => true,
        }
    }),
{
    hide(original_first);
    if let Class::Response {cut,actual} = row.class {
        let run = trial_run::<N,_,_>(fixed,row);
        let start = initial::<N,_,_>(fixed,row);
        let fuel = row.setup.fuel;
        let at = prefix::<D,_,_>(run,start,cut).unwrap();
        let o = observation(run,at).unwrap();
        prefix_first::<D,_,_>(run,start,at,fuel,cut,0);
        response_first::<D,_,_>(run,at,o,(fuel-cut) as nat,cut);
        if response::below(row.word,fixed.limit) == actual {
            let after = clean_step::<D,_,_>(run,at).unwrap();
            clean_step_first::<D,_,_>(run,at,after,(fuel-cut) as nat,cut);
        }
    }
}

pub type Population<P,G> = Seq<(Trial<P,G>,nat)>;

pub open spec fn sum<X>(rows:Seq<(X,nat)>, term:spec_fn(X)->nat) -> nat decreases rows.len() {
    if rows.len() == 0 { 0 }
    else { sum(rows.drop_last(),term)+rows.last().1*term(rows.last().0) }
}

pub open spec fn total<P:Primitives,G>(rows:Population<P,G>) -> nat {
    sum(rows,|_:Trial<P,G>| 1nat)
}

pub proof fn weighted_bound<X>(
    rows:Seq<(X,nat)>, a:spec_fn(X)->nat, b:spec_fn(X)->nat,
)
    requires forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 ==> a(rows[i].0) <= b(rows[i].0),
    ensures sum(rows,a) <= sum(rows,b),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prior = rows.drop_last();
        assert forall|i:int| 0 <= i < prior.len() && (#[trigger] prior[i]).1 > 0 implies a(prior[i].0) <= b(prior[i].0) by {
            assert(prior[i] == rows[i]);
        }
        weighted_bound(prior,a,b);
        let (x,k) = rows.last();
        assert(rows.last() == rows[rows.len()-1]);
        if k > 0 {
            assert(a(x) <= b(x));
            lemma_mul_inequality(a(x) as int,b(x) as int,k as int);
        } else {
            assert(k*a(x) == k*b(x)) by (nonlinear_arith) requires k == 0;
        }
    }
}

pub proof fn weighted_split<X>(rows:Seq<(X,nat)>, a:spec_fn(X)->nat, b:spec_fn(X)->nat)
    ensures sum(rows,|x:X| a(x)+b(x)) == sum(rows,a)+sum(rows,b),
    decreases rows.len(),
{
    if rows.len() > 0 {
        weighted_split(rows.drop_last(),a,b);
        let (x,k) = rows.last();
        assert(k*(a(x)+b(x)) == k*a(x)+k*b(x)) by (nonlinear_arith);
    }
}

pub proof fn population_bound<N:roster::noise::Primitives,D:Hash,P:Primitives,G>(
    fixed:Fixed<G>, rows:Population<P,G>,
)
    requires forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0
        ==> certified::<N,D,_,_>(fixed,rows[i].0),
    ensures ({
        let fp = sum(rows,|x:Trial<P,G>| false_positive(fixed.limit,x.word,x.class));
        let fn_ = sum(rows,|x:Trial<P,G>| false_negative(fixed.limit,x.word,x.class));
        let u = sum(rows,|x:Trial<P,G>| unknown(x.class));
        let actual = sum(rows,|x:Trial<P,G>| workers::value(first::<N,D,_,_>(fixed,x).is_some()));
        &&& fp+fn_ <= actual <= fp+fn_+u
        &&& actual <= total(rows)
    }),
{
    hide(certified);
    hide(first);
    let fp = |x:Trial<P,G>| false_positive(fixed.limit,x.word,x.class);
    let fn_ = |x:Trial<P,G>| false_negative(fixed.limit,x.word,x.class);
    let u = |x:Trial<P,G>| unknown(x.class);
    let known = |x:Trial<P,G>| fp(x)+fn_(x);
    let upper = |x:Trial<P,G>| known(x)+u(x);
    let actual = |x:Trial<P,G>| workers::value(first::<N,D,_,_>(fixed,x).is_some());
    assert forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 implies ({
        let x = rows[i].0;
        known(x) <= actual(x) <= upper(x)
    }) by {
        classified_trial::<N,D,_,_>(fixed,rows[i].0);
    }
    weighted_bound(rows,known,actual);
    weighted_bound(rows,actual,upper);
    weighted_bound(rows,actual,|_:Trial<P,G>| 1nat);
    weighted_split(rows,fp,fn_);
    weighted_split(rows,known,u);
}

pub open spec fn ballot<N:roster::noise::Primitives,D:Hash,P:Primitives,G>(
    fixed:Fixed<G>, row:Trial<P,G>, candidate:bool,
) -> nat {
    let run = trial_run::<N,_,_>(fixed,row);
    let start = initial::<N,_,_>(fixed,row);
    if candidate {
        workers::value(common::vote(run.source,common::run::<_,D,_,_>(
            program(run),run.word,sender::retained_epochs(run.channels),run.source,start.candidate,row.setup.fuel)))
    } else {
        crate::hybrid::vote(run.channels,driver::<D,_,_>(run),start.source.local,row.setup.fuel)
    }
}

proof fn original_ballot_bound<N:roster::noise::Primitives,D:Hash,P:Primitives,G>(fixed:Fixed<G>,row:Trial<P,G>)
    ensures ({
        let a = ballot::<N,D,_,_>(fixed,row,false);
        let b = ballot::<N,D,_,_>(fixed,row,true);
        let error = workers::value(first::<N,D,_,_>(fixed,row).is_some());
        &&& a <= b+error && b <= a+error
    }),
{
    hide(common::first);
    hide(common::run);
    hide(m::run);
    let run = trial_run::<N,_,_>(fixed,row);
    let start = initial::<N,_,_>(fixed,row);
    common::coupled::<_,D,_,_>(program(run),run.word,run.channels,run.source,
        start.source,start.candidate,row.setup.fuel,0);
}

pub proof fn stopped_ballots<N:roster::noise::Primitives,D:Hash,P:Primitives,G>(
    fixed:Fixed<G>, rows:Population<P,G>,
)
    requires forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0
        ==> certified::<N,D,_,_>(fixed,rows[i].0),
    ensures ({
        let a = sum(rows,|x:Trial<P,G>| ballot::<N,D,_,_>(fixed,x,false));
        let b = sum(rows,|x:Trial<P,G>| ballot::<N,D,_,_>(fixed,x,true));
        let bound = sum(rows,|x:Trial<P,G>| false_positive(fixed.limit,x.word,x.class))
            + sum(rows,|x:Trial<P,G>| false_negative(fixed.limit,x.word,x.class))
            + sum(rows,|x:Trial<P,G>| unknown(x.class));
        &&& a <= b+bound && b <= a+bound
    }),
{
    hide(ballot);
    hide(first);
    hide(certified);
    population_bound::<N,D,_,_>(fixed,rows);
    let a = |x:Trial<P,G>| ballot::<N,D,_,_>(fixed,x,false);
    let b = |x:Trial<P,G>| ballot::<N,D,_,_>(fixed,x,true);
    let e = |x:Trial<P,G>| workers::value(first::<N,D,_,_>(fixed,x).is_some());
    assert forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 implies ({
        let x = rows[i].0;
        &&& a(x) <= b(x)+e(x) && b(x) <= a(x)+e(x)
    }) by {
        original_ballot_bound::<N,D,_,_>(fixed,rows[i].0);
    }
    weighted_bound(rows,a,|x:Trial<P,G>| b(x)+e(x));
    weighted_bound(rows,b,|x:Trial<P,G>| a(x)+e(x));
    weighted_split(rows,a,e);
    weighted_split(rows,b,e);
}

} // verus!
