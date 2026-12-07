//! Charge disagreement of the actual focused ballots on the same original row.
use super as h;
use crate::{machine as m, tester};
use roster::{continuation, noise, product::rows, support, traffic, workers as w};
use vstd::prelude::*;

verus! {

// Focus ordinal, actual fixed ideal suffix, and original real prefix rows.
pub type Masses = spec_fn(nat, Seq<m::Channel>, w::Rows) -> nat;

pub open spec fn disagreement<N: noise::Primitives, S>(pre: h::Roster, last: tester::Worker,
    after: Seq<m::Channel>, z: m::Driver<S>, initial: S, fuel: nat, u: w::Rows, j: nat,
) -> nat {
    traffic::dist(h::point::<N, S>(pre, last, after, z, initial, fuel, u, j, true, false),
        h::point::<N, S>(pre, last, after, z, initial, fuel, u, j, true, true))
}

pub open spec fn disagreements<N: noise::Primitives, S>(pre: h::Roster, last: tester::Worker,
    after: Seq<m::Channel>, z: m::Driver<S>, initial: S, fuel: nat, u: w::Rows,
) -> nat {
    rows::sum(last.start.law, |j: nat| disagreement::<N, S>(pre, last, after, z, initial, fuel, u, j))
}

pub proof fn sharpens_reach<N: noise::Primitives, S>(pre: h::Roster, last: tester::Worker,
    after: Seq<m::Channel>, z: m::Driver<S>, initial: S, fuel: nat, u: w::Rows,
)
    ensures disagreements::<N, S>(pre, last, after, z, initial, fuel, u)
        <= h::sensitive::hits::<N, S>(pre, last, after, z, initial, fuel, u),
{
    let p = last.start.law;
    let diffs = |j: nat| disagreement::<N, S>(pre, last, after, z, initial, fuel, u, j);
    let hits = |j: nat| h::sensitive::hit::<N, S>(pre, last, after, z, initial, fuel, u, j);
    assert forall|j: nat| h::active(p,j) implies traffic::dist(1 * diffs(j), 1 * 0nat) <= #[trigger] hits(j) by {
        h::sensitive::point::<N, S>(pre, last, after, z, initial, fuel, u, j);
        assert(diffs(j) <= hits(j));
    }
    h::collect(p, diffs, |_: nat| 0nat, hits, 1);
    support::constant_row(p, 0);
}

pub open spec fn qualified<N: noise::Primitives, S>(s: h::Roster, after: Seq<m::Channel>,
    z: m::Driver<S>, initial: S, fuel: nat, masses: Masses,
) -> bool
    decreases s.len(),
{
    s.len() == 0 || {
        let pre = s.drop_last();
        let last = s.last();
        &&& forall|u: w::Rows| #[trigger] h::supported(pre, u) ==>
            disagreements::<N, S>(pre, last, after, z, initial, fuel, u) <= masses(pre.len(), after, u)
        &&& forall|j: nat| #[trigger] h::active(last.start.law, j) ==> qualified::<N, S>(
            pre, seq![tester::channel::<N>(last, j, false)] + after, z, initial, fuel, masses)
    }
}

pub open spec fn charges<N: noise::Primitives>(s: h::Roster, masses: Masses) -> h::Costs
    decreases s.len(),
{
    if s.len() == 0 { |_: Seq<m::Channel>| 0nat }
    else {
        let pre = s.drop_last();
        let last = s.last();
        let prior = charges::<N>(pre, masses);
        |after: Seq<m::Channel>| rows::sum(last.start.law,
            |j: nat| prior(seq![tester::channel::<N>(last, j, false)] + after))
            + w::integrate(h::laws(pre), |u: w::Rows| masses(pre.len(), after, u))
    }
}

pub open spec fn exact<N: noise::Primitives, S>(roster: h::Roster,
    z: m::Driver<S>, initial: S, fuel: nat,
) -> Masses {
    |i: nat, after: Seq<m::Channel>, u: w::Rows| disagreements::<N, S>(
        roster.take(i as int), roster[i as int], after, z, initial, fuel, u)
}

pub proof fn exact_qualifies<N: noise::Primitives, S>(roster: h::Roster, n: nat,
    after: Seq<m::Channel>, z: m::Driver<S>, initial: S, fuel: nat,
)
    requires n <= roster.len(),
    ensures qualified::<N, S>(roster.take(n as int), after, z, initial, fuel, exact::<N, S>(roster, z, initial, fuel)),
    decreases n,
{
    if n > 0 {
        let p = (n - 1) as nat;
        let s = roster.take(n as int);
        let pre = s.drop_last();
        let last = s.last();
        assert(pre =~= roster.take(p as int));
        assert(last == roster[p as int] && pre.len() == p);
        assert forall|j: nat| #[trigger] h::active(last.start.law, j) implies qualified::<N, S>(
            pre, seq![tester::channel::<N>(last,j,false)] + after, z, initial, fuel,
            exact::<N,S>(roster,z,initial,fuel)) by {
            exact_qualifies::<N,S>(roster, p, seq![tester::channel::<N>(last,j,false)] + after,
                z, initial, fuel);
        }
    }
}

pub proof fn stratum<N: noise::Primitives, S>(pre: h::Roster, last: tester::Worker,
    after: Seq<m::Channel>, z: m::Driver<S>, initial: S, fuel: nat, u: w::Rows,
)
    ensures traffic::dist(h::sensitive::col::<N, S>(pre, last, after, z, initial, fuel, u, false),
        h::sensitive::col::<N, S>(pre, last, after, z, initial, fuel, u, true))
        <= disagreements::<N, S>(pre, last, after, z, initial, fuel, u),
{
    let p = last.start.law;
    let a = |j: nat| h::point::<N, S>(pre, last, after, z, initial, fuel, u, j, true, false);
    let b = |j: nat| h::point::<N, S>(pre, last, after, z, initial, fuel, u, j, true, true);
    let q = |j: nat| disagreement::<N, S>(pre, last, after, z, initial, fuel, u, j);
    h::collect(p, a, b, q, 1);
}

pub proof fn telescope<N: noise::Primitives, S>(s: h::Roster, after: Seq<m::Channel>,
    z: m::Driver<S>, initial: S, fuel: nat, masses: Masses,
)
    requires qualified::<N, S>(s, after, z, initial, fuel, masses),
    ensures traffic::dist(h::score::<N, S>(s, after, z, initial, fuel, false),
        h::score::<N, S>(s, after, z, initial, fuel, true)) <= charges::<N>(s, masses)(after),
    decreases s.len(),
{
    hide(tester::channel);
    hide(h::channels);
    hide(h::vote);
    if s.len() == 0 {
        assert(h::channels::<N>(s, seq![], false) == h::channels::<N>(s, seq![], true)) by { reveal(h::channels); }
        assert(h::laws(s).len() == 0);
        assert(h::score::<N, S>(s, after, z, initial, fuel, false)
            == h::score::<N, S>(s, after, z, initial, fuel, true));
    } else {
        let pre = s.drop_last();
        let last = s.last();
        let p = last.start.law;
        let prior = charges::<N>(pre, masses);
        let eval = |j: nat, bit: bool| h::score::<N, S>(
            pre, seq![tester::channel::<N>(last, j, false)] + after, z, initial, fuel, bit);
        let q = |j: nat| prior(seq![tester::channel::<N>(last, j, false)] + after);
        assert forall|j: nat| h::active(p, j) implies traffic::dist(1 * eval(j,false), 1 * eval(j,true)) <= #[trigger] q(j) by {
            telescope::<N, S>(pre, seq![tester::channel::<N>(last, j, false)] + after, z, initial, fuel, masses);
        }
        h::collect(p, |j: nat| eval(j,false), |j: nat| eval(j,true), q, 1);
        let col = |u: w::Rows, bit: bool| h::sensitive::col::<N, S>(pre, last, after, z, initial, fuel, u, bit);
        let fee = |u: w::Rows| masses(pre.len(), after, u);
        assert forall|u: w::Rows| h::supported(pre, u) implies traffic::dist(1 * col(u,false), 1 * col(u,true)) <= #[trigger] fee(u) by {
            stratum::<N,S>(pre, last, after, z, initial, fuel, u);
        }
        h::gather(pre, |u: w::Rows| col(u,false), |u: w::Rows| col(u,true), fee, 1);
        h::extend::<N, S>(s, after, z, initial, fuel, false);
        h::extend::<N, S>(s, after, z, initial, fuel, true);
        assert forall|bit: bool| #[trigger] h::middle::<N, S>(pre,last,after,z,initial,fuel,bit,false)
            == rows::sum(p, |j: nat| eval(j,bit)) by {
            assert((|j: nat| eval(j,bit)) =~= (|j: nat| h::score::<N, S>(
                pre, seq![tester::channel::<N>(last,j,false)] + after, z, initial, fuel, bit)));
            h::commute::<N, S>(pre,last,after,z,initial,fuel,bit);
        }
        assert forall|bit: bool| #[trigger] h::middle::<N, S>(pre,last,after,z,initial,fuel,true,bit)
            == w::integrate(h::laws(pre), |u: w::Rows| col(u,bit)) by {
            assert((|u: w::Rows| col(u,bit)) =~= (|u: w::Rows| rows::sum(p,
                |j: nat| h::point::<N, S>(pre,last,after,z,initial,fuel,u,j,true,bit))));
        }
        let low = h::score::<N, S>(s, after, z, initial, fuel, false);
        let high = h::score::<N, S>(s, after, z, initial, fuel, true);
        let mid = h::middle::<N, S>(pre, last, after, z, initial, fuel, true, false);
        assert(traffic::dist(low, mid) <= rows::sum(p, q));
        assert(traffic::dist(mid, high) <= w::integrate(h::laws(pre), fee));
        assert(traffic::dist(low, high) <= rows::sum(p, q) + w::integrate(h::laws(pre), fee));
        assert(charges::<N>(s, masses)(after) == rows::sum(p, q) + w::integrate(h::laws(pre), fee));
    }
}

pub open spec fn packet<N: noise::Primitives, S>(s: h::Roster, z: m::Driver<S>,
    initial: S, fuel: nat, precision: nat, masses: Masses,
) -> crate::host_composition::Packet {
    crate::host_composition::Packet {
        real: h::score::<N,S>(s, seq![], z, initial, fuel, true),
        ideal: h::score::<N,S>(s, seq![], z, initial, fuel, false),
        roster: support::mass(h::laws(s)),
        precision,
        fee: precision * charges::<N>(s, masses)(seq![]),
    }
}

pub proof fn packet_bound<N: noise::Primitives, S>(s: h::Roster, z: m::Driver<S>,
    initial: S, fuel: nat, precision: nat, masses: Masses,
)
    requires support::mass(h::laws(s)) > 0, precision > 0,
        qualified::<N,S>(s, seq![], z, initial, fuel, masses),
    ensures crate::host_composition::middle(packet::<N,S>(s,z,initial,fuel,precision,masses)),
{
    telescope::<N,S>(s, seq![], z, initial, fuel, masses);
    let p = packet::<N,S>(s,z,initial,fuel,precision,masses);
    continuation::scaled(p.ideal, p.real, precision);
    assert(traffic::dist(precision*p.ideal, precision*p.real) <= p.fee) by(nonlinear_arith)
        requires traffic::dist(p.ideal,p.real) <= charges::<N>(s,masses)(seq![]),
            traffic::dist(precision*p.ideal, precision*p.real) == precision * traffic::dist(p.ideal,p.real),
            p.fee == precision * charges::<N>(s,masses)(seq![]);
    assert(crate::host_composition::distance(precision * p.ideal, precision * p.real)
        == traffic::dist(precision * p.ideal, precision * p.real));
}

} // verus!
