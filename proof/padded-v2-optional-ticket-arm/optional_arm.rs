//! Attach both optional running laws to the original weighted packet roster.
use crate::{adaptive_law as law, envelope as host, gap, host_composition as combined,
    hybrid, machine as m, packet_chunks as chunks, paired_law as paired, population as pop,
    silent_stop as silent, tape_law, typed_application as typed};
use confined_boundary::finite_oracle as f;
use roster::{noise, support, workers as w};
use vstd::arithmetic::mul::{lemma_mul_is_commutative, lemma_mul_inequality};
use vstd::prelude::*;
use super::{self as raw, packet_rate as rate};

verus! {

#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(H)]
#[verifier::reject_recursive_types(E)]
pub struct Arm<L, M, A, H, E> {
    pub left: silent::Table<L, A, H, E>,
    pub right: silent::Table<M, A, H, E>,
    pub left_missing: law::Missing<L, host::Round<A, H, E>>,
    pub right_missing: law::Missing<M, host::Round<A, H, E>>,
    pub history: host::History<A, H, E>,
    pub width: nat,
    pub depth: nat,
}

pub type Guides<X, S, M, A, H, E> = spec_fn(X) -> silent::Guide<S, M, A, H, E>;

pub open spec fn normalized<M, A, H, E>(table: silent::Table<M, A, H, E>, width: nat) -> bool {
    forall|s: M, h: host::History<A, H, E>, a: A| #[trigger] table(s, h, a).len() == width
}

proof fn normalized_world<M, C, A, H, E>(table: silent::Table<M, A, H, E>,
    policy: host::Policy<C, A, H>, tape: C, width: nat)
    requires normalized(table, width),
    ensures forall|s: M, h: host::History<A, H, E>| #[trigger] silent::world(table, policy, tape)(s, h).len() == width,
{
    assert forall|s: M, h: host::History<A, H, E>|
        #[trigger] silent::world(table, policy, tape)(s, h).len() == width by {
        let action = host::host_action(policy, tape, h).unwrap_or(arbitrary::<A>());
        assert(table(s, h, action).len() == width);
    }
}

pub open spec fn row_counts<L, M, C, A, H, E>(arm: Arm<L, M, A, H, E>,
    policy: host::Policy<C, A, H>, test: host::Test<C, A, H, E>, left: L, model: M, tape: C,
) -> combined::Counts {
    let l = silent::world(arm.left, policy, tape);
    let r = silent::world(arm.right, policy, tape);
    let stop = host::stop(policy, tape);
    let ballot = |h| test(tape, h);
    let n = law::volume(arm.width, arm.depth);
    let loss = law::charge(paired::couple(l, r), left, model, stop, arm.history, arm.width, arm.depth);
    combined::Counts {
        total: n,
        deployment: law::votes(l, left, stop, ballot, arm.left_missing, arm.history, arm.width, arm.depth),
        modeled: law::votes(r, model, stop, ballot, arm.right_missing, arm.history, arm.width, arm.depth),
        retained: (n - loss) as nat,
    }
}

pub proof fn original_tapes<L, M, C, A, H, E>(arm: Arm<L, M, A, H, E>,
    policy: host::Policy<C, A, H>, test: host::Test<C, A, H, E>, left: L, model: M, tape: C,
)
    requires normalized(arm.left, arm.width), normalized(arm.right, arm.width),
    ensures ({
        let c = row_counts(arm, policy, test, left, model, tape);
        let l = silent::world(arm.left, policy, tape);
        let r = silent::world(arm.right, policy, tape);
        let stop = host::stop(policy, tape);
        let ballot = |h| test(tape, h);
        &&& c.deployment == tape_law::tally(arm.width, arm.depth, |t: tape_law::Tape|
            tape_law::run(l, left, arm.history, stop, ballot, arm.left_missing, t))
        &&& c.modeled == tape_law::tally(arm.width, arm.depth, |t: tape_law::Tape|
            tape_law::run(r, model, arm.history, stop, ballot, arm.right_missing, t))
    }),
{
    normalized_world(arm.left, policy, tape, arm.width);
    normalized_world(arm.right, policy, tape, arm.width);
    let stop = host::stop(policy, tape);
    let ballot = |h| test(tape, h);
    tape_law::independent(silent::world(arm.left, policy, tape), left, arm.history,
        stop, ballot, arm.left_missing, arm.width, arm.depth);
    tape_law::independent(silent::world(arm.right, policy, tape), model, arm.history,
        stop, ballot, arm.right_missing, arm.width, arm.depth);
}

pub open spec fn row_for<X, L, M, C, A, H, E>(arm: Arm<L, M, A, H, E>, x: X,
    map: rate::MapStart<X, L, M, C>, policy: host::Policy<C, A, H>, test: host::Test<C, A, H, E>,
) -> combined::Counts {
    let (left, model, tape) = map(x);
    row_counts(arm, policy, test, left, model, tape)
}

pub open spec fn counts<X, L, M, C, A, H, E>(arm: Arm<L, M, A, H, E>, rows: f::Law<X>,
    map: rate::MapStart<X, L, M, C>, policy: host::Policy<C, A, H>, test: host::Test<C, A, H, E>,
) -> combined::Counts {
    let get = |x: X| row_for(arm, x, map, policy, test);
    combined::Counts {
        total: law::volume(arm.width, arm.depth) * f::weight(rows),
        deployment: f::expectation(rows, |x: X| get(x).deployment),
        modeled: f::expectation(rows, |x: X| get(x).modeled),
        retained: f::expectation(rows, |x: X| get(x).retained),
    }
}

pub open spec fn allowance<X>(rows: f::Law<X>, licensed: spec_fn(X) -> bool,
    width: nat, depth: nat, roster_mass: nat,
) -> nat {
    (law::volume(width, depth) * f::expectation(rows, |x: X| if licensed(x) { 0nat } else { 1nat }))
        * roster_mass
}

pub open spec fn qualified<N: noise::Primitives, L, M, C, A, H, E, X, S>(
    arm: Arm<L, M, A, H, E>, kernel: raw::Kernel<X>,
    map: rate::MapStart<(w::Rows, X), L, M, C>, copies: nat,
    guides: Guides<(w::Rows, X), S, M, A, H, E>, licensed: spec_fn((w::Rows, X)) -> bool,
    game: typed::Experiment<S, C, A, H, E>, roster: hybrid::Roster, initial: S, fuel: nat, bit: bool,
) -> bool {
    let ws = hybrid::laws(roster);
    let base = pop::rows(ws);
    let rows = raw::paired(base, kernel);
    &&& arm.width > 0 && copies > 0 && support::mass(ws) > 0
    &&& raw::balanced(base, kernel, copies)
    &&& normalized(arm.left, arm.width) && normalized(arm.right, arm.width)
    &&& forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 && licensed(rows[i].0) ==> ({
        let x = rows[i].0;
        let g = guides(x);
        let (_, model, tape) = map(x);
        let cs = hybrid::channels::<N>(roster, x.0, bit) + seq![];
        &&& (g.cursor)(model) == (chunks::Cursor { state: m::initial(initial, cs.len()), remaining: fuel })
        &&& silent::covered(game, g, arm.right, arm.right_missing, cs, tape, model,
            arm.history, arm.width, arm.depth)
    })
}

proof fn positive_volume(width: nat, depth: nat)
    requires width > 0,
    ensures law::volume(width, depth) > 0,
    decreases depth,
{
    if depth > 0 {
        let k = (depth - 1) as nat;
        positive_volume(width, k);
        assert(width * law::volume(width, k) > 0) by(nonlinear_arith)
            requires width > 0, law::volume(width, k) > 0;
    }
}

proof fn weighted_inequality<X>(rows: f::Law<X>, first: spec_fn(X) -> nat,
    second: spec_fn(X) -> nat, third: spec_fn(X) -> nat, fourth: spec_fn(X) -> nat,
)
    requires forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 ==>
        first(rows[i].0) + second(rows[i].0) <= third(rows[i].0) + fourth(rows[i].0),
    ensures f::expectation(rows, first) + f::expectation(rows, second)
        <= f::expectation(rows, third) + f::expectation(rows, fourth),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prefix = rows.drop_last();
        assert forall|i: int| 0 <= i < prefix.len() && (#[trigger] prefix[i]).1 > 0 implies
            first(prefix[i].0) + second(prefix[i].0) <= third(prefix[i].0) + fourth(prefix[i].0) by {
            assert(prefix[i] == rows[i]);
        }
        weighted_inequality(prefix, first, second, third, fourth);
        let (x, w) = rows.last();
        assert(rows.last() == rows[rows.len() - 1]);
        let (a, b, c, d) = (first(x), second(x), third(x), fourth(x));
        assert(w * a + w * b <= w * c + w * d) by(nonlinear_arith) requires w == 0 || a + b <= c + d;
    }
}

proof fn scale<X>(rows: f::Law<X>, vote: spec_fn(X) -> nat, n: nat)
    ensures f::expectation(rows, |x: X| n * vote(x)) == n * f::expectation(rows, vote),
    decreases rows.len(),
{
    let scaled = |x: X| n * vote(x);
    if rows.len() > 0 {
        let prefix = rows.drop_last();
        scale(prefix, vote, n);
        let a = f::expectation(prefix, vote);
        let (x, w) = rows.last();
        let b = vote(x);
        assert(f::expectation(rows, scaled) == n * a + w * (n * b));
        assert(n * a + w * (n * b) == n * (a + w * b)) by(nonlinear_arith);
    } else {
        assert(n * f::expectation(rows, vote) == 0) by(nonlinear_arith)
            requires f::expectation(rows, vote) == 0;
    }
}

proof fn compare_row<L, M, C, A, H, E>(arm: Arm<L, M, A, H, E>, policy: host::Policy<C, A, H>,
    test: host::Test<C, A, H, E>, left: L, model: M, tape: C,
)
    requires arm.width > 0, normalized(arm.left, arm.width), normalized(arm.right, arm.width),
    ensures ({
        let c = row_counts(arm, policy, test, left, model, tape);
        &&& c.deployment + c.retained <= c.modeled + c.total
        &&& c.modeled + c.retained <= c.deployment + c.total
        &&& c.deployment <= c.total && c.modeled <= c.total && c.retained <= c.total
    }),
{
    let l = silent::world(arm.left, policy, tape);
    let r = silent::world(arm.right, policy, tape);
    let stop = host::stop(policy, tape);
    let vote = |h| test(tape, h);
    normalized_world(arm.left, policy, tape, arm.width);
    normalized_world(arm.right, policy, tape, arm.width);
    paired::compare(l, r, left, model, stop, vote, arm.left_missing, arm.right_missing,
        arm.history, arm.width, arm.depth);
    law::bounded_vote(l, left, stop, vote, arm.left_missing, arm.history, arm.width, arm.depth);
    law::bounded_vote(r, model, stop, vote, arm.right_missing, arm.history, arm.width, arm.depth);
}

proof fn exterior<X, L, M, C, A, H, E>(arm: Arm<L, M, A, H, E>, rows: f::Law<X>,
    map: rate::MapStart<X, L, M, C>, policy: host::Policy<C, A, H>, test: host::Test<C, A, H, E>,
)
    requires arm.width > 0, f::weight(rows) > 0,
        normalized(arm.left, arm.width), normalized(arm.right, arm.width),
    ensures ({
        let c = counts(arm, rows, map, policy, test);
        &&& combined::covered(c)
        &&& c.deployment <= c.total && c.modeled <= c.total && c.retained <= c.total
    }),
{
    let n = law::volume(arm.width, arm.depth);
    let get = |x: X| row_for(arm, x, map, policy, test);
    let outer = |x: X| get(x).deployment;
    let inner = |x: X| get(x).modeled;
    let kept = |x: X| get(x).retained;
    let full = |_: X| n;
    let zero = |_: X| 0nat;
    assert forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 implies ({
        let c = get(rows[i].0);
        &&& c.deployment <= n && c.modeled <= n && c.retained <= n
        &&& c.deployment + c.retained <= c.modeled + n
        &&& c.modeled + c.retained <= c.deployment + n
    }) by {
        let (left, model, tape) = map(rows[i].0);
        compare_row(arm, policy, test, left, model, tape);
    }
    weighted_inequality(rows, outer, kept, inner, full);
    weighted_inequality(rows, inner, kept, outer, full);
    weighted_inequality(rows, outer, zero, full, zero);
    weighted_inequality(rows, inner, zero, full, zero);
    weighted_inequality(rows, kept, zero, full, zero);
    f::constant(rows, full, n);
    f::constant(rows, zero, 0);
    assert(f::expectation(rows, zero) == 0) by(nonlinear_arith)
        requires f::expectation(rows, zero) == f::weight(rows) * 0nat;
    lemma_mul_is_commutative(n as int, f::weight(rows) as int);
    positive_volume(arm.width, arm.depth);
    assert(n * f::weight(rows) > 0) by(nonlinear_arith)
        requires n > 0, f::weight(rows) > 0;
}

proof fn rescale(modeled: nat, exact: nat, cost: nat, score: nat, total: nat,
    copies: nat, volume: nat, mass: nat,
)
    requires exact == volume * (copies * score), total == volume * (copies * mass),
        modeled <= exact + cost, exact <= modeled + cost,
    ensures combined::distance(modeled * mass, score * total) <= cost * mass,
{
    assert(exact * mass == score * total) by(nonlinear_arith)
        requires exact == volume * (copies * score), total == volume * (copies * mass);
    lemma_mul_inequality(modeled as int, (exact + cost) as int, mass as int);
    lemma_mul_inequality(exact as int, (modeled + cost) as int, mass as int);
    assert(modeled * mass <= exact * mass + cost * mass) by(nonlinear_arith)
        requires modeled * mass <= (exact + cost) * mass;
    assert(exact * mass <= modeled * mass + cost * mass) by(nonlinear_arith)
        requires exact * mass <= (modeled + cost) * mass;
}

pub proof fn attached<N: noise::Primitives, L, M, C, A, H, E, X, S>(
    arm: Arm<L, M, A, H, E>, kernel: raw::Kernel<X>,
    map: rate::MapStart<(w::Rows, X), L, M, C>, copies: nat,
    guides: Guides<(w::Rows, X), S, M, A, H, E>, licensed: spec_fn((w::Rows, X)) -> bool,
    game: typed::Experiment<S, C, A, H, E>, roster: hybrid::Roster, initial: S, fuel: nat, bit: bool,
)
    requires qualified::<N, L, M, C, A, H, E, X, S>(arm, kernel, map, copies, guides, licensed,
        game, roster, initial, fuel, bit),
    ensures ({
        let ws = hybrid::laws(roster);
        let rows = raw::paired(pop::rows(ws), kernel);
        let mass = support::mass(ws);
        let score = hybrid::score::<N, S>(roster, seq![], game.driver, initial, fuel, bit);
        let c = counts(arm, rows, map, game.policy, game.test);
        &&& c.total == law::volume(arm.width, arm.depth) * (copies * mass)
        &&& combined::covered(c)
        &&& c.deployment <= c.total && c.modeled <= c.total && c.retained <= c.total
        &&& gap::rate_gap(c, mass, score) <= allowance(rows, licensed, arm.width, arm.depth, mass)
    }),
{
    let ws = hybrid::laws(roster);
    let base = pop::rows(ws);
    let rows = raw::paired(base, kernel);
    let mass = support::mass(ws);
    let n = law::volume(arm.width, arm.depth);
    let score = hybrid::score::<N, S>(roster, seq![], game.driver, initial, fuel, bit);
    let packet = |u: w::Rows| rate::original_vote::<N, S>(roster, game.driver, initial, fuel, bit, u);
    let vote = |x: (w::Rows, X)| packet(x.0);
    let exact = |x: (w::Rows, X)| n * vote(x);
    let absent = |x: (w::Rows, X)| if licensed(x) { 0nat } else { 1nat };
    let miss = |x: (w::Rows, X)| n * absent(x);
    let zero = |_: (w::Rows, X)| 0nat;
    let modeled = |x: (w::Rows, X)| row_for(arm, x, map, game.policy, game.test).modeled;
    raw::mass(ws, kernel, copies);
    assert(copies * mass > 0) by(nonlinear_arith) requires copies > 0, mass > 0;
    exterior(arm, rows, map, game.policy, game.test);
    assert forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 implies ({
        let x = rows[i].0;
        modeled(x) <= exact(x) + miss(x) && exact(x) <= modeled(x) + miss(x)
    }) by {
        let x = rows[i].0;
        let (left, model, tape) = map(x);
        let cs = hybrid::channels::<N>(roster, x.0, bit) + seq![];
        let bit_value = (game.driver.vote)(m::run(cs, game.driver, m::initial(initial, cs.len()), fuel));
        assert(vote(x) == if bit_value { 1nat } else { 0nat });
        assert(exact(x) == if bit_value { n } else { 0nat }) by(nonlinear_arith)
            requires exact(x) == n * vote(x), vote(x) == if bit_value { 1nat } else { 0nat };
        if licensed(x) {
            let guide = guides(x);
            silent::stopped_count(game, guide, arm.right, arm.right_missing, cs, tape, model,
                arm.history, arm.width, arm.depth);
            assert(modeled(x) == exact(x));
        } else {
            compare_row(arm, game.policy, game.test, left, model, tape);
            assert(modeled(x) <= n && exact(x) <= n);
            assert(miss(x) == n);
        }
    }
    weighted_inequality(rows, modeled, zero, exact, miss);
    weighted_inequality(rows, exact, zero, modeled, miss);
    scale(rows, vote, n);
    scale(rows, absent, n);
    raw::marginal(base, kernel, copies, packet);
    pop::integrate(ws, packet);
    assert(packet =~= (|u: w::Rows| hybrid::vote(hybrid::channels::<N>(roster, u, bit) + seq![],
        game.driver, initial, fuel)));
    assert(w::integrate(ws, packet) == score);
    f::constant(rows, zero, 0);
    assert(f::expectation(rows, zero) == 0) by(nonlinear_arith)
        requires f::expectation(rows, zero) == f::weight(rows) * 0nat;
    let c = counts(arm, rows, map, game.policy, game.test);
    let get = |x: (w::Rows, X)| row_for(arm, x, map, game.policy, game.test);
    assert(modeled =~= (|x: (w::Rows, X)| get(x).modeled));
    assert(c.modeled == f::expectation(rows, modeled));
    let cost = f::expectation(rows, miss);
    rescale(c.modeled, f::expectation(rows, exact), cost, score, c.total, copies, n, mass);
}

} // verus!
