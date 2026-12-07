//! Transfer the original alternate packet driver using only its reached environment queries.
use crate::{bridge, common, completed, designation as law, hybrid, intervals, machine as m, ordinary,
    raw_driver as raw, reached_environment as reached};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, workers};
use vstd::prelude::*;

verus! {

pub type Row<S,P,G> = (reached::Trial<S,P,G>,bool);
pub type Population<S,P,G> = law::Law<Row<S,P,G>>;

pub open spec fn original_trial<S,N:noise::Primitives,P:Primitives,G>(
    seed:S, setup:common::Setup<P,G>, roster:hybrid::Roster, row:workers::Rows,
) -> reached::Trial<S,P,G> {
    reached::Trial { seed,setup,channels:hybrid::channels::<N>(roster,row,false) }
}

pub open spec fn source<S,P:Primitives,G>(
    a:common::Program<S,G>, environment:common::Environment, trial:reached::Trial<S,P,G>,
) -> common::Source<P,G> {
    common::connect(a,trial.seed,environment,trial.setup.service)
}

pub open spec fn start<S,P:Primitives,G>(p:common::Source<P,G>,trial:reached::Trial<S,P,G>)
    -> m::State<common::App<G>> {
    m::initial(common::fresh(p,trial.setup).app,trial.channels.len())
}

pub open spec fn source_keys<S,D:Hash,P:Primitives,G>(
    a:common::Program<S,G>, environment:common::Environment, trial:reached::Trial<S,P,G>,
) -> Seq<reached::Query> {
    let p = source(a,environment,trial);
    reached::source_queries::<D,_,_>(trial.channels,p,start(p,trial),trial.setup.fuel)
}

pub open spec fn covered<S,D:Hash,P:Primitives,G>(
    a:common::Program<S,G>, reference:common::Environment, target:common::Environment, t:reached::Trial<S,P,G>,
) -> bool {
    reached::covers(source(a,reference,t),source(a,target,t),source_keys::<_,D,_,_>(a,reference,t))
}

pub open spec fn stopped<S,D:Hash,P:Primitives,G>(
    a:common::Program<S,G>, environment:common::Environment, t:reached::Trial<S,P,G>,
) -> common::App<G> {
    let p = source(a,environment,t);
    m::run(t.channels,ordinary::driver::<D,_,_,_,_>(p),start(p,t),t.setup.fuel)
}

pub open spec fn ballot<S,D:Hash,P:Primitives,G>(
    a:common::Program<S,G>, environment:common::Environment, row:Row<S,P,G>,
) -> nat {
    let t = row.0;
    let p = source(a,environment,t);
    hybrid::vote(t.channels,ordinary::driver::<D,_,_,_,_>(p),common::fresh(p,t.setup).app,t.setup.fuel)
}

pub open spec fn missed<S,P:Primitives,G>(row:Row<S,P,G>) -> nat { workers::value(!row.1) }

pub proof fn uncredited_trial<S,P:Primitives,G>(trial:reached::Trial<S,P,G>)
    ensures missed((trial,false)) == 1,
{}

pub proof fn exact_trial<S,D:Hash,P:Primitives,G>(
    a:common::Program<S,G>, reference:common::Environment, target:common::Environment, row:Row<S,P,G>,
)
    requires covered::<_,D,_,_>(a,reference,target,row.0),
    ensures ballot::<_,D,_,_>(a,reference,row) == ballot::<_,D,_,_>(a,target,row),
            stopped::<_,D,_,_>(a,reference,row.0) == stopped::<_,D,_,_>(a,target,row.0),
{
    hide(m::run);
    let t = row.0;
    let p = source(a,reference,t);
    let q = source(a,target,t);
    reached::source_run::<D,_,_>(t.channels,p,q,start(p,t),t.setup.fuel);
}

pub open spec fn consults_only<P:Primitives,G>(p:common::Source<P,G>, q:common::Source<P,G>, keys:Seq<reached::Query>) -> bool {
    forall|k:reached::Query| #[trigger] keys.contains(k) && k is Consult ==> reached::agree(p,q,k)
}

proof fn close_consultation<P:Primitives,G>(p:common::Source<P,G>, q:common::Source<P,G>,
    s:common::App<G>, tail:Seq<reached::Query>)
    requires consults_only(p,q,reached::prefix(s)+tail),
    ensures reached::matched(p,q,s), consults_only(p,q,tail),
{
    if reached::consults(s) {
        let k = reached::Query::Consult(raw::full(s.history));
        assert((reached::prefix(s)+tail)[0] == k);
        assert((reached::prefix(s)+tail).contains(k));
    }
    assert forall|k:reached::Query| #[trigger] tail.contains(k) && k is Consult
        implies reached::agree(p,q,k) by {
        let i = tail.index_of(k);
        let n = reached::prefix(s).len();
        assert((reached::prefix(s)+tail)[n+i] == k);
        assert((reached::prefix(s)+tail).contains(k));
    }
}

pub proof fn source_motion<D:Hash,P:Primitives,G>(
    cs:Seq<m::Channel>, p:common::Source<P,G>, q:common::Source<P,G>, st:m::State<common::App<G>>, fuel:nat,
)
    requires reached::shared(p,q), consults_only(p,q,reached::source_queries::<D,_,_>(cs,p,st,fuel)),
    ensures m::run(cs,ordinary::driver::<D,_,_,_,_>(p),st,fuel)
         == m::run(cs,ordinary::driver::<D,_,_,_,_>(q),st,fuel),
    decreases fuel,
{
    hide(m::step);
    hide(ordinary::take);
    hide(reached::prefix);
    if fuel > 0 {
        let d = ordinary::driver::<D,_,_,_,_>(p);
        match (d.choose)(st.local) {
            Some(cmd) => {
                let next = m::step(cs,d,st,cmd);
                let n = (fuel-1) as nat;
                close_consultation(p,q,st.local,reached::source_queries::<D,_,_>(cs,p,next,n));
                reached::consult_equal(p,q,st.local);
                reached::source_step::<D,_,_>(p,q,cs,st,cmd);
                source_motion::<D,_,_>(cs,p,q,next,n);
            },
            None => {
                close_consultation(p,q,st.local,reached::terminal(st.local));
                reached::consult_equal(p,q,st.local);
            },
        }
    }
}

pub proof fn same_stop<S,D:Hash,P:Primitives,G>(
    a:common::Program<S,G>, reference:common::Environment, target:common::Environment, trial:reached::Trial<S,P,G>,
)
    requires consults_only(source(a,reference,trial),source(a,target,trial),source_keys::<_,D,_,_>(a,reference,trial)),
    ensures stopped::<_,D,_,_>(a,reference,trial) == stopped::<_,D,_,_>(a,target,trial),
{
    hide(m::run);
    let p = source(a,reference,trial);
    let q = source(a,target,trial);
    source_motion::<D,_,_>(trial.channels,p,q,start(p,trial),trial.setup.fuel);
}

proof fn weight_bound<X>(rows:law::Law<X>, left:spec_fn(X)->nat, right:spec_fn(X)->nat, lost:spec_fn(X)->nat)
    requires forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0
        ==> left(rows[i].0) <= right(rows[i].0)+lost(rows[i].0) && right(rows[i].0) <= left(rows[i].0)+lost(rows[i].0),
    ensures law::sum(rows,left) <= law::sum(rows,right)+law::sum(rows,lost),
        law::sum(rows,right) <= law::sum(rows,left)+law::sum(rows,lost),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prefix = rows.drop_last();
        assert forall|i:int| 0 <= i < prefix.len() && (#[trigger] prefix[i]).1 > 0 implies
            left(prefix[i].0) <= right(prefix[i].0)+lost(prefix[i].0)
            && right(prefix[i].0) <= left(prefix[i].0)+lost(prefix[i].0) by { assert(prefix[i] == rows[i]); }
        weight_bound(prefix,left,right,lost);
        let (x,w) = rows.last();
        assert(rows.last() == rows[rows.len()-1]);
        let l = left(x);
        let r = right(x);
        let c = lost(x);
        assert(w*l <= w*r+w*c && w*r <= w*l+w*c) by (nonlinear_arith)
            requires w == 0 || (l <= r+c && r <= l+c);
    }
}

pub open spec fn score<S,D:Hash,P:Primitives,G>(
    a:common::Program<S,G>, z:common::Environment, rows:Population<S,P,G>,
) -> nat {
    law::sum(rows,|row:Row<S,P,G>| ballot::<_,D,_,_>(a,z,row))
}

pub open spec fn unresolved<S,P:Primitives,G>(rows:Population<S,P,G>) -> nat {
    law::sum(rows,|row:Row<S,P,G>| missed(row))
}

pub proof fn partial_source<A,S,D:Hash,P:Primitives,G>(
    install:common::Installation<A,S,G>, host:A, reference:common::Environment, target:common::Environment,
    rows:Population<S,P,G>,
)
    requires forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 && rows[i].0.1
        ==> covered::<_,D,_,_>((install.code)(host),reference,target,rows[i].0.0),
    ensures ({
        let a = (install.code)(host);
        let l = score::<_,D,_,_>(a,reference,rows);
        let r = score::<_,D,_,_>(a,target,rows);
        l <= r+unresolved(rows) && r <= l+unresolved(rows)
    }),
{
    hide(covered);
    hide(m::run);
    hide(ordinary::driver);
    let a = (install.code)(host);
    let left = |x:Row<S,P,G>| ballot::<_,D,_,_>(a,reference,x);
    let right = |x:Row<S,P,G>| ballot::<_,D,_,_>(a,target,x);
    let lost = |x:Row<S,P,G>| missed(x);
    assert forall|i:int| 0<=i<rows.len() && (#[trigger] rows[i]).1>0 implies ({
        let x = rows[i].0;
        left(x)<=right(x)+lost(x) && right(x)<=left(x)+lost(x)
    }) by {
        let x = rows[i].0;
        if x.1 { exact_trial::<_,D,_,_>(a,reference,target,x); }
    }
    weight_bound(rows,left,right,lost);
}

// The same pre-scoring Consult mask bounds every common Boolean retest
// of the exact original stopped local state, including a rejection cut.
pub open spec fn retest_score<S,D:Hash,P:Primitives,G>(
    a:common::Program<S,G>, z:common::Environment, rows:Population<S,P,G>, test:spec_fn(common::App<G>)->bool,
) -> nat {
    law::sum(rows,|row:Row<S,P,G>| workers::value(test(stopped::<_,D,_,_>(a,z,row.0))))
}

pub proof fn all_common_retests<A,S,D:Hash,P:Primitives,G>(
    install:common::Installation<A,S,G>, host:A, reference:common::Environment, target:common::Environment,
    rows:Population<S,P,G>,
)
    requires forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 && rows[i].0.1 ==> ({
        let a = (install.code)(host);
        let t = rows[i].0.0;
        consults_only(source(a,reference,t),source(a,target,t),source_keys::<_,D,_,_>(a,reference,t))
    }),
    ensures forall|test:spec_fn(common::App<G>)->bool| ({
        let l = #[trigger] retest_score::<_,D,_,_>((install.code)(host),reference,rows,test);
        let r = retest_score::<_,D,_,_>((install.code)(host),target,rows,test);
        l <= r+unresolved(rows) && r <= l+unresolved(rows)
    }),
{
    hide(stopped);
    hide(consults_only);
    let a = (install.code)(host);
    assert forall|i:int| 0<=i<rows.len() && (#[trigger] rows[i]).1>0 && rows[i].0.1
        implies stopped::<_,D,_,_>(a,reference,rows[i].0.0)
            == stopped::<_,D,_,_>(a,target,rows[i].0.0) by {
        same_stop::<_,D,_,_>(a,reference,target,rows[i].0.0);
    }
    assert forall|test:spec_fn(common::App<G>)->bool| ({
        let l = #[trigger] retest_score::<_,D,_,_>(a,reference,rows,test);
        let r = retest_score::<_,D,_,_>(a,target,rows,test);
        l <= r+unresolved(rows) && r <= l+unresolved(rows)
    }) by {
        let left = |row:Row<S,P,G>| workers::value(test(stopped::<_,D,_,_>(a,reference,row.0)));
        let right = |row:Row<S,P,G>| workers::value(test(stopped::<_,D,_,_>(a,target,row.0)));
        let loss = |row:Row<S,P,G>| missed(row);
        assert forall|i:int| 0<=i<rows.len() && (#[trigger] rows[i]).1>0 implies ({
            let x = rows[i].0;
            left(x)<=right(x)+loss(x) && right(x)<=left(x)+loss(x)
        }) by {
            if rows[i].0.1 {
                assert(stopped::<_,D,_,_>(a,reference,rows[i].0.0) == stopped::<_,D,_,_>(a,target,rows[i].0.0));
            }
        }
        weight_bound(rows,left,right,loss);
    }
}

pub open spec fn mass<S,P:Primitives,G>(rows:Population<S,P,G>) -> nat {
    law::sum(rows,|_:Row<S,P,G>| 1nat)
}

pub open spec fn cap(x:real) -> real { if x < 1real { x } else { 1real } }

// The real-to-ideal and ideal-to-alternate portions of the original
// bridge. Its simulator condition has no place in this comparison.
pub open spec fn attached(t:bridge::Tape, original_alternate:real) -> bool {
    &&& 0real <= t.real <= 1real
    &&& t.alternate == original_alternate
    &&& match t.credit {
        Some((release,middle,_)) =>
            bridge::within(t.real,t.reviewed_ideal,release) && bridge::within(t.reviewed_ideal,t.alternate,middle),
        None => false,
    }
}

pub open spec fn exterior(t:bridge::Tape) -> real {
    match t.credit { Some((release,middle,_)) => release+middle, None => 1real }
}

proof fn alternate_allowance(t:bridge::Tape, alternate:real)
    requires attached(t,alternate),
    ensures bridge::within(t.real,alternate,exterior(t)),
{}

proof fn normalize(a:nat,b:nat,loss:nat,denominator:nat)
    requires denominator>0, a<=b+loss, b<=a+loss,
    ensures bridge::within(intervals::share(a,denominator),intervals::share(b,denominator),intervals::share(loss,denominator)),
{
    intervals::share_order(a,b+loss,denominator);
    intervals::share_order(b,a+loss,denominator);
    let d = denominator as real;
    let x = intervals::share(a,denominator);
    let y = intervals::share(b,denominator);
    let c = intervals::share(loss,denominator);
    let u = intervals::share(b+loss,denominator);
    let v = intervals::share(a+loss,denominator);
    assert(u == y+c && v == x+c) by (nonlinear_arith)
        requires d > 0real,
            u == ((b as real)+(loss as real))/d, v == ((a as real)+(loss as real))/d,
            x == (a as real)/d, y == (b as real)/d, c == (loss as real)/d;
}

pub proof fn real_arms<A,S,D:Hash,P:Primitives,G>(
    install:common::Installation<A,S,G>, host:A, reference:common::Environment, target:common::Environment,
    rows:Population<S,P,G>, ref_arm:bridge::Tape, target_arm:bridge::Tape,
)
    requires mass(rows)>0,
        forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 && rows[i].0.1
           ==> covered::<_,D,_,_>((install.code)(host),reference,target,rows[i].0.0),
        attached(ref_arm,intervals::share(score::<_,D,_,_>((install.code)(host),reference,rows),mass(rows))),
        attached(target_arm,intervals::share(score::<_,D,_,_>((install.code)(host),target,rows),mass(rows))),
    ensures bridge::within(target_arm.real,ref_arm.real,
        cap(exterior(ref_arm)+intervals::share(unresolved(rows),mass(rows))+exterior(target_arm))),
{
    hide(covered);
    hide(ballot);
    let a = (install.code)(host);
    let x = score::<_,D,_,_>(a,reference,rows);
    let y = score::<_,D,_,_>(a,target,rows);
    let n = mass(rows);
    partial_source::<_,_,D,_,_>(install,host,reference,target,rows);
    normalize(x,y,unresolved(rows),n);
    alternate_allowance(ref_arm,intervals::share(x,n));
    alternate_allowance(target_arm,intervals::share(y,n));
}

pub open spec fn jointly_credited<A,S,D:Hash,P:Primitives,G>(
    install:common::Installation<A,S,G>, host:A, reference:common::Environment,
    target:common::Environment, row:Row<S,P,G>,
) -> bool {
    let a = (install.code)(host);
    &&& covered::<_,D,_,_>(a,reference,target,row.0)
    &&& reached::candidate_covered::<_,_,D,_,_>(install,host,reference,target,row.0)
    &&& ballot::<_,D,_,_>(a,reference,row) == reached::stopped::<_,_,D,_,_>(install,host,reference,row)
}

pub proof fn reference_clean<A,S,D:Hash,P:Primitives,G>(
    install:common::Installation<A,S,G>, host:A, reference:common::Environment, row:Row<S,P,G>,
)
    requires ({
        let a = (install.code)(host);
        let t = row.0;
        let p = source(a,reference,t);
        common::first::<_,D,_,_>(a,t.seed,t.channels,p,start(p,t),common::fresh(p,t.setup),t.setup.fuel,0).is_none()
    }),
    ensures ballot::<_,D,_,_>((install.code)(host),reference,row)
        == reached::stopped::<_,_,D,_,_>(install,host,reference,row),
{
    hide(common::first);
    hide(common::run);
    hide(m::run);
    let a = (install.code)(host);
    let t = row.0;
    let p = source(a,reference,t);
    common::coupled::<_,D,_,_>(a,t.seed,t.channels,p,start(p,t),common::fresh(p,t.setup),t.setup.fuel,0);
}

proof fn jointly_agrees<A,S,D:Hash,P:Primitives,G>(
    install:common::Installation<A,S,G>, host:A, reference:common::Environment,
    target:common::Environment, row:Row<S,P,G>,
)
    requires jointly_credited::<_,_,D,_,_>(install,host,reference,target,row),
    ensures ballot::<_,D,_,_>((install.code)(host),target,row)
        == reached::stopped::<_,_,D,_,_>(install,host,target,row),
{
    hide(common::run);
    hide(m::run);
    let a = (install.code)(host);
    let t = row.0;
    let p = source(a,reference,t);
    let q = source(a,target,t);
    exact_trial::<_,D,_,_>(a,reference,target,row);
    reached::sim_run::<_,D,_,_>(a,t.seed,crate::ideal_sender::retained_epochs(t.channels),
        p,q,common::fresh(p,t.setup),t.setup.fuel);
}

// One combined credit mask for the target's actual alternate and
// installed simulator endpoints. Every other occurrence keeps its weight.
pub proof fn target_comparison<A,S,D:Hash,P:Primitives,G>(
    install:common::Installation<A,S,G>, host:A, reference:common::Environment,
    target:common::Environment, rows:Population<S,P,G>,
)
    requires forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 && rows[i].0.1
       ==> jointly_credited::<_,_,D,_,_>(install,host,reference,target,rows[i].0),
    ensures ({
        let l = score::<_,D,_,_>((install.code)(host),target,rows);
        let r = law::sum(rows,|row:Row<S,P,G>| reached::stopped::<_,_,D,_,_>(install,host,target,row));
        l <= r+unresolved(rows) && r <= l+unresolved(rows)
    }),
{
    hide(jointly_credited);
    hide(common::run);
    hide(m::run);
    let left = |x:Row<S,P,G>| ballot::<_,D,_,_>((install.code)(host),target,x);
    let right = |x:Row<S,P,G>| reached::stopped::<_,_,D,_,_>(install,host,target,x);
    let lost = |x:Row<S,P,G>| missed(x);
    assert forall|i:int| 0<=i<rows.len() && (#[trigger] rows[i]).1>0 implies ({
        let x = rows[i].0;
        left(x)<=right(x)+lost(x) && right(x)<=left(x)+lost(x)
    }) by {
        let x = rows[i].0;
        if x.1 { jointly_agrees::<_,_,D,_,_>(install,host,reference,target,x); }
    }
    weight_bound(rows,left,right,lost);
}

pub open spec fn expansion(gap:intervals::Directed, fee:real) -> intervals::Directed {
    intervals::Directed {
        lower:completed::upper(-1real,gap.lower-fee),
        upper:completed::lower(1real,gap.upper+fee),
    }
}

pub proof fn target_application<A,S,D:Hash,P:Primitives,G>(
    install:common::Installation<A,S,G>, host:A, reference:common::Environment,
    target:common::Environment, rows:Population<S,P,G>, deployed:real, simulator:real,
    real_minus_alternate:intervals::Directed,
)
    requires mass(rows)>0, 0real<=deployed<=1real, 0real<=simulator<=1real,
        simulator == intervals::share(law::sum(rows,
            |row:Row<S,P,G>| reached::stopped::<_,_,D,_,_>(install,host,target,row)),mass(rows)),
        completed::contains(real_minus_alternate,deployed -
            intervals::share(score::<_,D,_,_>((install.code)(host),target,rows),mass(rows))),
        forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 && rows[i].0.1
           ==> jointly_credited::<_,_,D,_,_>(install,host,reference,target,rows[i].0),
    ensures completed::contains(expansion(real_minus_alternate,intervals::share(unresolved(rows),mass(rows))),
        deployed-simulator),
{
    hide(jointly_credited);
    hide(ballot);
    hide(reached::stopped);
    let alternate = score::<_,D,_,_>((install.code)(host),target,rows);
    let candidate = law::sum(rows,|row:Row<S,P,G>| reached::stopped::<_,_,D,_,_>(install,host,target,row));
    target_comparison::<_,_,D,_,_>(install,host,reference,target,rows);
    normalize(alternate,candidate,unresolved(rows),mass(rows));
}

} // verus!
