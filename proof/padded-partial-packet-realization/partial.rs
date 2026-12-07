//! Account for rows lacking an exact packet realization at their original weight.
use crate::{adaptive_law as law, deterministic as det, envelope as host, host_composition as combined,
    hybrid, machine as m, packet_chunks as chunks, population as pop, tape_law};
use confined_boundary::finite_oracle as f;
use roster::{noise, support, workers as w};
use vstd::arithmetic::mul::{lemma_mul_inequality, lemma_mul_is_commutative,
    lemma_mul_is_distributive_add_other_way};
use vstd::prelude::*;
use super::{self as raw, packet_rate as rate};

verus! {

proof fn weighted_gap<X, L, M, C>(
    rows: f::Law<X>, map: rate::MapStart<X, L, M, C>,
    actual: spec_fn(host::Setup<L, M, C>) -> nat, exact: spec_fn(X) -> nat,
    missing: spec_fn(X) -> nat,
)
    requires forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 ==> ({
        let a = actual(rate::setup(rows[i], map));
        let b = exact(rows[i].0);
        let s = missing(rows[i].0);
        a <= b + s && b <= a + s
    }),
    ensures ({
        let a = host::weighted(rate::starts(rows, map), |r: host::Setup<L, M, C>| r.weight, actual);
        let b = f::expectation(rows, exact);
        let s = f::expectation(rows, missing);
        &&& law::sum(rate::starts(rows, map), |r: host::Setup<L, M, C>| r.weight) == f::weight(rows)
        &&& a <= b + s && b <= a + s
    }),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prefix = rows.drop_last();
        assert forall|i: int| 0 <= i < prefix.len() && (#[trigger] prefix[i]).1 > 0 implies ({
            let a = actual(rate::setup(prefix[i], map));
            let b = exact(prefix[i].0);
            let s = missing(prefix[i].0);
            a <= b + s && b <= a + s
        }) by { assert(prefix[i] == rows[i]); }
        weighted_gap(prefix, map, actual, exact, missing);
        let starts = rate::starts(rows, map);
        let weight = |r: host::Setup<L, M, C>| r.weight;
        let row = rows.last();
        let a = actual(rate::setup(row, map));
        let b = exact(row.0);
        let s = missing(row.0);
        assert(row == rows[rows.len() - 1]);
        assert(starts.drop_last() =~= rate::starts(prefix, map));
        assert(starts.last() == rate::setup(row, map));
        assert(row.1 * a <= row.1 * b + row.1 * s && row.1 * b <= row.1 * a + row.1 * s)
            by(nonlinear_arith) requires row.1 == 0 || (a <= b + s && b <= a + s);
    }
}

proof fn scaled_expectation<X>(rows: f::Law<X>, ballot: spec_fn(X) -> nat, multiplier: nat)
    ensures f::expectation(rows, |x: X| multiplier * ballot(x)) == multiplier * f::expectation(rows, ballot),
    decreases rows.len(),
{
    let scaled = |x: X| multiplier * ballot(x);
    if rows.len() > 0 {
        let prefix = rows.drop_last();
        scaled_expectation(prefix, ballot, multiplier);
        let a = f::expectation(prefix, ballot);
        let w = rows.last().1;
        let b = ballot(rows.last().0);
        assert(f::expectation(prefix, scaled) == multiplier * a);
        assert(f::expectation(rows, scaled) == f::expectation(prefix, scaled) + w * scaled(rows.last().0));
        assert(f::expectation(rows, ballot) == a + w * b);
        assert(multiplier * a + w * (multiplier * b) == multiplier * (a + w * b))
            by(nonlinear_arith) requires multiplier >= 0, a >= 0, w >= 0, b >= 0;
    } else {
        assert(f::expectation(rows, ballot) == 0);
        assert(f::expectation(rows, scaled) == 0);
    }
}

pub open spec fn missed<X>(rows: f::Law<X>, licensed: spec_fn(X) -> bool) -> nat {
    f::expectation(rows, |x: X| if licensed(x) { 0nat } else { 1nat })
}

pub proof fn roster_gap<N: noise::Primitives, L, M, C, A, H, E, X, S>(
    arm: combined::Arm<L, M, C, A, H, E>, kernel: raw::Kernel<X>,
    map: rate::MapStart<(w::Rows, X), L, M, C>, copies: nat,
    guides: rate::Guides<(w::Rows, X), S, M, A, H, E>, licensed: spec_fn((w::Rows, X)) -> bool,
    policy: host::Policy<C, A, H>, test: host::Test<C, A, H, E>,
    roster: hybrid::Roster, driver: m::Driver<S>, initial: S, fuel: nat, bit: bool,
)
    requires ({
        let base = pop::rows(hybrid::laws(roster));
        let rows = raw::paired(base, kernel);
        &&& raw::balanced(base, kernel, copies)
        &&& arm.starts == rate::starts(rows, map)
        &&& host::normalized(arm.system, arm.width)
        &&& forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 && licensed(rows[i].0) ==> ({
            let at = rate::setup(rows[i], map);
            let guide = guides(rows[i].0);
            let channels = hybrid::channels::<N>(roster, rows[i].0.0, bit) + seq![];
            &&& (guide.cursor)(at.right) == (chunks::Cursor {
                state: m::initial(initial, channels.len()), remaining: fuel,
            })
            &&& det::agrees(arm.system.right, guide.next, policy, at.tape,
                at.right, arm.history, arm.width, arm.depth)
            &&& chunks::conforms(guide, channels, driver, policy, at.tape, test,
                at.right, arm.history, arm.depth)
        })
    }),
    ensures ({
        let mass = support::mass(hybrid::laws(roster));
        let rows = raw::paired(pop::rows(hybrid::laws(roster)), kernel);
        let score = hybrid::score::<N, S>(roster, seq![], driver, initial, fuel, bit);
        let c = combined::counts(arm, policy, test);
        let slack = missed(rows, licensed) * law::volume(arm.width, arm.depth) * mass;
        &&& c.modeled * mass <= score * c.total + slack
        &&& score * c.total <= c.modeled * mass + slack
    }),
{
    let ws = hybrid::laws(roster);
    let base = pop::rows(ws);
    let rows = raw::paired(base, kernel);
    let volume = law::volume(arm.width, arm.depth);
    let mass = support::mass(ws);
    let score = hybrid::score::<N, S>(roster, seq![], driver, initial, fuel, bit);
    let vote = |r: w::Rows| rate::original_vote::<N, S>(roster, driver, initial, fuel, bit, r);
    let ballot = |r: (w::Rows, X)| vote(r.0);
    let missed_row = |r: (w::Rows, X)| if licensed(r) { 0nat } else { 1nat };
    let actual = |a: host::Setup<L, M, C>| host::votes(
        arm.system.right, policy, a.tape, test, a.right, arm.history, arm.width, arm.depth);
    let exact = |r: (w::Rows, X)| volume * ballot(r);
    let missing = |r: (w::Rows, X)| volume * missed_row(r);
    assert forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 implies ({
        let a = actual(rate::setup(rows[i], map));
        let b = exact(rows[i].0);
        let s = missing(rows[i].0);
        a <= b + s && b <= a + s
    }) by {
        let row = rows[i].0;
        let at = rate::setup(rows[i], map);
        let cs = hybrid::channels::<N>(roster, row.0, bit) + seq![];
        let seen = actual(at);
        let want = exact(row);
        let b = (driver.vote)(m::run(cs, driver, m::initial(initial, cs.len()), fuel));
        assert(ballot(row) == w::value(b));
        assert(want == if b { volume } else { 0nat }) by(nonlinear_arith)
            requires want == volume * (if b { 1nat } else { 0nat });
        if licensed(row) {
            let g = guides(row);
            det::tally(arm.system.right, g.next, policy, at.tape, test,
                at.right, arm.history, arm.width, arm.depth);
            chunks::vote(g, cs, driver, policy, at.tape, test, at.right, arm.history, arm.depth);
            assert(seen == want);
        } else {
            let right = host::world(arm.system.right, policy, at.tape);
            assert forall|state: M, h: host::History<A, H, E>|
                #[trigger] right(state, h).len() == arm.width by {
                let action = host::host_action(policy, at.tape, h).unwrap_or(arbitrary::<A>());
                assert(host::columns_at(arm.system, at.left, state, h, action, arm.width));
            }
            let stop = host::stop(policy, at.tape);
            let finish = |h: host::History<A, H, E>| test(at.tape, h);
            let absent = |_: M, _: host::History<A, H, E>| false;
            tape_law::independent(right, at.right, arm.history, stop, finish, absent, arm.width, arm.depth);
            law::bounded_vote(right, at.right, stop, finish, absent, arm.history, arm.width, arm.depth);
            assert(seen <= volume && want <= volume);
        }
    }
    weighted_gap(rows, map, actual, exact, missing);
    scaled_expectation(rows, ballot, volume);
    scaled_expectation(rows, missed_row, volume);
    raw::marginal(base, kernel, copies, vote);
    raw::mass(ws, kernel, copies);
    pop::integrate(ws, vote);
    assert(vote =~= (|u: w::Rows| hybrid::vote(hybrid::channels::<N>(roster, u, bit) + seq![], driver,
        initial, fuel)));
    assert(w::integrate(ws, vote) == score);
    let c = combined::counts(arm, policy, test);
    let goal_count = f::expectation(rows, exact);
    let cost = f::expectation(rows, missing);
    assert(goal_count == volume * (copies * score) && c.total == (copies * mass) * volume);
    assert(goal_count * mass == score * c.total) by(nonlinear_arith)
        requires goal_count == volume * (copies * score), c.total == (copies * mass) * volume;
    let slack = missed(rows, licensed) * volume * mass;
    assert(missed(rows, licensed) == f::expectation(rows, missed_row));
    assert(cost == volume * missed(rows, licensed));
    lemma_mul_is_commutative(volume as int, missed(rows, licensed) as int);
    assert(cost * mass == slack);
    lemma_mul_inequality(c.modeled as int, (goal_count + cost) as int, mass as int);
    lemma_mul_inequality(goal_count as int, (c.modeled + cost) as int, mass as int);
    lemma_mul_is_distributive_add_other_way(mass as int, goal_count as int, cost as int);
    lemma_mul_is_distributive_add_other_way(mass as int, c.modeled as int, cost as int);
    lemma_mul_is_commutative(mass as int, (goal_count + cost) as int);
    lemma_mul_is_commutative(mass as int, (c.modeled + cost) as int);
    lemma_mul_is_commutative(mass as int, goal_count as int);
    lemma_mul_is_commutative(mass as int, c.modeled as int);
    lemma_mul_is_commutative(mass as int, cost as int);
    assert(c.modeled * mass <= goal_count * mass + cost * mass);
    assert(goal_count * mass <= c.modeled * mass + cost * mass);
}

} // verus!
