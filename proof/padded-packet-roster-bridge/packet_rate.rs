//! Recover the original stopped packet score from weighted outer host tables.
use crate::{adaptive_law as law, deterministic as det, host_composition as combined,
    envelope as host, hybrid as h, machine as m, packet_chunks as chunks, population as pop};
use confined_boundary::finite_oracle as f;
use roster::{noise, support, traffic, two, workers as w};
use vstd::prelude::*;

verus! {

pub type MapStart<X, L, M, C> = spec_fn(X) -> (L, M, C);

pub open spec fn setup<X, L, M, C>(row: (X, nat), map: MapStart<X, L, M, C>)
    -> host::Setup<L, M, C>
{
    let s = map(row.0);
    host::Setup { left: s.0, right: s.1, tape: s.2, weight: row.1 }
}

pub open spec fn starts<X, L, M, C>(rows: f::Law<X>, map: MapStart<X, L, M, C>)
    -> Seq<host::Setup<L, M, C>>
{
    rows.map(|_, row| setup(row, map))
}

proof fn weighted<X, L, M, C>(rows: f::Law<X>, map: MapStart<X, L, M, C>,
    actual: spec_fn(host::Setup<L, M, C>) -> nat, intended: spec_fn(X) -> nat, scale: nat)
    requires forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 ==>
        actual(setup(rows[i], map)) == scale * intended(rows[i].0),
    ensures
        host::weighted(starts(rows, map), |r: host::Setup<L, M, C>| r.weight, actual)
            == scale * f::expectation(rows, intended),
        law::sum(starts(rows, map), |r: host::Setup<L, M, C>| r.weight) == f::weight(rows),
    decreases rows.len(),
{
    let p = starts(rows, map);
    if rows.len() > 0 {
        let prefix = rows.drop_last();
        assert forall|i: int| 0 <= i < prefix.len() && (#[trigger] prefix[i]).1 > 0
            implies actual(setup(prefix[i], map)) == scale * intended(prefix[i].0) by {
            assert(prefix[i] == rows[i]);
        }
        weighted(prefix, map, actual, intended, scale);
        assert(p.drop_last() =~= starts(prefix, map));
        let (x, w) = rows.last();
        assert(rows[rows.len() - 1] == rows.last());
        assert(p.last() == setup((x, w), map));
        let prior = f::expectation(prefix, intended);
        let score = intended(x);
        let got = actual(p.last());
        assert(scale * prior + w * got == scale * (prior + w * score))
            by(nonlinear_arith) requires w == 0 || got == scale * score;
    } else {
        assert(scale * f::expectation(rows, intended) == 0)
            by(nonlinear_arith) requires f::expectation(rows, intended) == 0;
    }
}

pub open spec fn original_vote<N: noise::Primitives, S>(roster: h::Roster,
    driver: m::Driver<S>, initial: S, fuel: nat, bit: bool, row: w::Rows) -> nat
{
    h::vote(h::channels::<N>(roster, row, bit) + seq![], driver, initial, fuel)
}

pub open spec fn realizes<N: noise::Primitives, L, M, C, A, H, E, X, S>(
    arm: combined::Arm<L, M, C, A, H, E>, kernel: super::Kernel<X>,
    map: MapStart<(w::Rows, X), L, M, C>, copies: nat,
    policy: host::Policy<C, A, H>, test: host::Test<C, A, H, E>,
    roster: h::Roster, driver: m::Driver<S>, initial: S, fuel: nat, bit: bool,
) -> bool {
    let base = pop::rows(h::laws(roster));
    let rows = super::paired(base, kernel);
    &&& super::balanced(base, kernel, copies)
    &&& arm.starts == starts(rows, map)
    &&& forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 ==> ({
        let r = setup(rows[i], map);
        let v = law::volume(arm.width, arm.depth);
        host::votes(arm.system.right, policy, r.tape, test, r.right, arm.history, arm.width, arm.depth)
            == v * original_vote::<N, S>(roster, driver, initial, fuel, bit, rows[i].0.0)
    })
}

pub type Guides<X, S, M, A, H, E> = spec_fn(X) -> chunks::Guide<S, M, A, H, E>;

pub open spec fn row_cuts<N: noise::Primitives, L, M, C, A, H, E, X, S>(
    arm: combined::Arm<L, M, C, A, H, E>, kernel: super::Kernel<X>,
    map: MapStart<(w::Rows, X), L, M, C>, copies: nat,
    guides: Guides<(w::Rows, X), S, M, A, H, E>,
    policy: host::Policy<C, A, H>, test: host::Test<C, A, H, E>,
    roster: h::Roster, driver: m::Driver<S>, initial: S, fuel: nat, bit: bool,
) -> bool {
    let base = pop::rows(h::laws(roster));
    let rows = super::paired(base, kernel);
    &&& super::balanced(base, kernel, copies)
    &&& arm.starts == starts(rows, map)
    &&& forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 ==> ({
        let r = setup(rows[i], map);
        let guide = guides(rows[i].0);
        let cs = h::channels::<N>(roster, rows[i].0.0, bit) + seq![];
        &&& (guide.cursor)(r.right) == (chunks::Cursor { state: m::initial(initial, cs.len()), remaining: fuel })
        &&& det::agrees(arm.system.right, guide.next, policy, r.tape, r.right, arm.history, arm.width, arm.depth)
        &&& chunks::conforms(guide, cs, driver, policy, r.tape, test, r.right, arm.history, arm.depth)
    })
}

pub proof fn realizes_from_cuts<N: noise::Primitives, L, M, C, A, H, E, X, S>(
    arm: combined::Arm<L, M, C, A, H, E>, kernel: super::Kernel<X>,
    map: MapStart<(w::Rows, X), L, M, C>, copies: nat,
    guides: Guides<(w::Rows, X), S, M, A, H, E>,
    policy: host::Policy<C, A, H>, test: host::Test<C, A, H, E>,
    roster: h::Roster, driver: m::Driver<S>, initial: S, fuel: nat, bit: bool,
)
    requires row_cuts::<N, L, M, C, A, H, E, X, S>(
        arm, kernel, map, copies, guides, policy, test, roster, driver, initial, fuel, bit),
    ensures realizes::<N, L, M, C, A, H, E, X, S>(
        arm, kernel, map, copies, policy, test, roster, driver, initial, fuel, bit),
{
    let rows = super::paired(pop::rows(h::laws(roster)), kernel);
    assert forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 implies ({
        let r = setup(rows[i], map);
        let v = law::volume(arm.width, arm.depth);
        host::votes(arm.system.right, policy, r.tape, test, r.right, arm.history, arm.width, arm.depth)
            == v * original_vote::<N, S>(roster, driver, initial, fuel, bit, rows[i].0.0)
    }) by {
        let r = setup(rows[i], map);
        let guide = guides(rows[i].0);
        let cs = h::channels::<N>(roster, rows[i].0.0, bit) + seq![];
        det::tally(arm.system.right, guide.next, policy, r.tape, test, r.right, arm.history, arm.width, arm.depth);
        chunks::vote(guide, cs, driver, policy, r.tape, test, r.right, arm.history, arm.depth);
        let at = (guide.cursor)(r.right);
        assert(at == (chunks::Cursor { state: m::initial(initial, cs.len()), remaining: fuel }));
        let b = (driver.vote)(m::run(cs, driver, at.state, at.remaining));
        assert(original_vote::<N, S>(roster, driver, initial, fuel, bit, rows[i].0.0) == w::value(b));
        let v = law::volume(arm.width, arm.depth);
        assert(v * w::value(b) == if b { v } else { 0nat }) by(nonlinear_arith)
            requires w::value(b) == if b { 1nat } else { 0nat };
    }
}

pub proof fn rate<N: noise::Primitives, L, M, C, A, H, E, X, S>(
    arm: combined::Arm<L, M, C, A, H, E>, kernel: super::Kernel<X>,
    map: MapStart<(w::Rows, X), L, M, C>, copies: nat,
    policy: host::Policy<C, A, H>, test: host::Test<C, A, H, E>,
    roster: h::Roster, driver: m::Driver<S>, initial: S, fuel: nat, bit: bool,
)
    requires realizes::<N, L, M, C, A, H, E, X, S>(
        arm, kernel, map, copies, policy, test, roster, driver, initial, fuel, bit),
    ensures ({
        let c = combined::counts(arm, policy, test);
        let mass = support::mass(h::laws(roster));
        let score = h::score::<N, S>(roster, seq![], driver, initial, fuel, bit);
        c.modeled * mass == score * c.total
    }),
{
    let ws = h::laws(roster);
    let base = pop::rows(ws);
    let rows = super::paired(base, kernel);
    let v = law::volume(arm.width, arm.depth);
    let vote = |u: w::Rows| original_vote::<N, S>(roster, driver, initial, fuel, bit, u);
    let point = |x: (w::Rows, X)| vote(x.0);
    let actual = |r: host::Setup<L, M, C>| host::votes(
        arm.system.right, policy, r.tape, test, r.right, arm.history, arm.width, arm.depth);
    weighted(rows, map, actual, point, v);
    super::marginal(base, kernel, copies, vote);
    super::mass(ws, kernel, copies);
    pop::integrate(ws, vote);
    let mass = support::mass(ws);
    let score = h::score::<N, S>(roster, seq![], driver, initial, fuel, bit);
    let c = combined::counts(arm, policy, test);
    assert(arm.starts == starts(rows, map));
    assert(c.modeled == host::weighted(starts(rows, map), |r: host::Setup<L, M, C>| r.weight, actual));
    assert(c.total == f::weight(rows) * v);
    assert(f::expectation(rows, point) == copies * pop::weighted(base, vote));
    assert(vote =~= (|u: w::Rows|
        h::vote(h::channels::<N>(roster, u, bit) + seq![], driver, initial, fuel)));
    assert(w::integrate(ws, vote) == score);
    assert(pop::weighted(base, vote) == score);
    assert(c.modeled == v * (copies * score) && c.total == (copies * mass) * v);
    normalized_arithmetic(c.modeled, c.total, copies, v, score, mass);
}

proof fn normalized_arithmetic(modeled: nat, total: nat, copies: nat, volume: nat, score: nat, mass: nat)
    requires modeled == volume * (copies * score), total == (copies * mass) * volume,
    ensures modeled * mass == score * total,
{
    assert(modeled * mass == score * total) by(nonlinear_arith)
        requires modeled == volume * (copies * score), total == (copies * mass) * volume;
}

pub open spec fn packet<N: noise::Primitives, S>(roster: h::Roster, driver: m::Driver<S>,
    initial: S, fuel: nat, precision: nat, caps: Seq<nat>) -> combined::Packet
{
    combined::Packet {
        real: h::score::<N, S>(roster, seq![], driver, initial, fuel, true),
        ideal: h::score::<N, S>(roster, seq![], driver, initial, fuel, false),
        roster: support::mass(h::laws(roster)),
        precision,
        fee: h::sensitive::charges::<N, S>(roster, driver, initial, fuel, precision, caps)(seq![]),
    }
}

pub proof fn application<N: noise::Primitives, L, R, M, I, C, A, H, E, X, Y, S>(
    real_arm: combined::Arm<L, M, C, A, H, E>, ideal: combined::Arm<R, I, C, A, H, E>,
    left_kernel: super::Kernel<X>, right_kernel: super::Kernel<Y>,
    left_map: MapStart<(w::Rows, X), L, M, C>, right_map: MapStart<(w::Rows, Y), R, I, C>,
    left_copies: nat, right_copies: nat,
    left_guides: Guides<(w::Rows, X), S, M, A, H, E>,
    right_guides: Guides<(w::Rows, Y), S, I, A, H, E>,
    policy: host::Policy<C, A, H>, test: host::Test<C, A, H, E>,
    roster: h::Roster, driver: m::Driver<S>, initial: S, fuel: nat,
    precision: nat, caps: Seq<nat>,
)
    requires
        combined::certified(real_arm, policy, test), combined::certified(ideal, policy, test),
        row_cuts::<N, L, M, C, A, H, E, X, S>(
            real_arm, left_kernel, left_map, left_copies, left_guides, policy, test, roster, driver, initial, fuel, true),
        row_cuts::<N, R, I, C, A, H, E, Y, S>(
            ideal, right_kernel, right_map, right_copies, right_guides, policy, test, roster, driver, initial, fuel, false),
        precision > 0, support::mass(h::laws(roster)) > 0, two::scale() > 0,
        h::sensitive::qualified::<N, S>(roster, seq![], driver, initial, fuel, precision, caps),
    ensures ({
        let a = combined::counts(real_arm, policy, test);
        let b = combined::counts(ideal, policy, test);
        let p = packet::<N, S>(roster, driver, initial, fuel, precision, caps);
        &&& combined::compatible(a, b, p)
        &&& (p.precision * p.roster) as int * combined::score(a, b) <= combined::numer(a, b, p)
        &&& -(p.precision * p.roster) as int * combined::score(a, b) <= combined::numer(a, b, p)
    }),
{
    realizes_from_cuts::<N, L, M, C, A, H, E, X, S>(
        real_arm, left_kernel, left_map, left_copies, left_guides, policy, test, roster, driver, initial, fuel, true);
    realizes_from_cuts::<N, R, I, C, A, H, E, Y, S>(
        ideal, right_kernel, right_map, right_copies, right_guides, policy, test, roster, driver, initial, fuel, false);
    rate::<N, L, M, C, A, H, E, X, S>(
        real_arm, left_kernel, left_map, left_copies, policy, test, roster, driver, initial, fuel, true);
    rate::<N, R, I, C, A, H, E, Y, S>(
        ideal, right_kernel, right_map, right_copies, policy, test, roster, driver, initial, fuel, false);
    h::sensitive::telescope::<N, S>(roster, seq![], driver, initial, fuel, precision, caps);
    let p = packet::<N, S>(roster, driver, initial, fuel, precision, caps);
    assert(combined::distance(p.precision * p.ideal, p.precision * p.real)
        == traffic::dist(p.precision * p.ideal, p.precision * p.real));
    combined::application(real_arm, ideal, policy, test, p);
}

}
