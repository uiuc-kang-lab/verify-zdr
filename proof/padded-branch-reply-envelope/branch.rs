//! Bound every adaptive policy using branch-specific retained ticket mass.
use crate::{adaptive_law as law, envelope as env, host_composition as combined, supported, tape_law};
use vstd::prelude::*;

verus! {

pub type History<A, H, E> = env::History<A, H, E>;
pub type Reserve<L, R, T> = spec_fn(L, R, Seq<T>, nat) -> nat;

pub open spec fn credit<L, R, T>(support: supported::Support<L, R, T>,
    reserve: Reserve<L, R, T>, history: Seq<T>, remaining: nat)
    -> spec_fn(law::Pair<L, R, T>) -> nat {
    |row| if supported::retain(support, history, row) {
        reserve(row.0.0, row.1.0, history.push(row.0.1.unwrap()), remaining)
    } else { 0 }
}

pub open spec fn fits<L, R, T>(reserve: Reserve<L, R, T>, width: nat, end: nat) -> bool {
    forall|x: L, y: R, h: Seq<T>, d: nat| h.len() + d == end
        ==> #[trigger] reserve(x, y, h, d) <= law::volume(width, d)
}

pub open spec fn allowance<L, R, A, H, E>(system: env::System<L, R, A, H, E>,
    reserve: Reserve<L, R, env::Round<A, H, E>>, l: L, r: R,
    h: History<A, H, E>, action: A, d: nat) -> bool {
    reserve(l, r, h, d) <= law::sum(env::pairs((system.pair)(l, r, h, action), action),
        credit(system.support, reserve, h, (d - 1) as nat))
}

pub open spec fn certificate<L, R, A, H, E>(system: env::System<L, R, A, H, E>,
    reserve: Reserve<L, R, env::Round<A, H, E>>, width: nat, end: nat) -> bool {
    &&& fits(reserve, width, end)
    &&& forall|l: L, r: R, h: History<A, H, E>, action: A, d: nat|
        d > 0 && h.len() + d == end && (system.support)(l, r, h)
            && (system.allowed)(env::host_view(h), action)
            ==> #[trigger] allowance(system, reserve, l, r, h, action, d)
}

proof fn sum_budget<T>(rows: Seq<T>, first: spec_fn(T) -> nat, second: spec_fn(T) -> nat, unit: nat)
    requires forall|i: int| 0 <= i < rows.len() ==>
        first(#[trigger] rows[i]) + second(rows[i]) <= unit,
    ensures law::sum(rows, first) + law::sum(rows, second) <= rows.len() * unit,
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prior = rows.drop_last();
        assert forall|i: int| 0 <= i < prior.len() implies
            first(#[trigger] prior[i]) + second(prior[i]) <= unit by {
            assert(prior[i] == rows[i]);
        }
        sum_budget(prior, first, second, unit);
        assert(rows.last() == rows[rows.len() - 1]);
        assert(rows.len() * unit == prior.len() * unit + unit)
            by(nonlinear_arith) requires rows.len() == prior.len() + 1;
    } else {
        assert(rows.len() * unit == 0) by(nonlinear_arith) requires rows.len() == 0;
    }
}

proof fn bounded_charge<L, R, T>(a: law::Tickets<L, T>, b: law::Tickets<R, T>,
    p: law::Pairs<L, R, T>, support: supported::Support<L, R, T>,
    reserve: Reserve<L, R, T>, stop: law::Test<T>, x: L, y: R, h: Seq<T>,
    n: nat, d: nat, end: nat)
    requires n > 0, h.len() + d == end, support(x, y, h), fits(reserve, n, end),
        forall|l: L, r: R, v: Seq<T>| #[trigger] law::columns(a(l, v), b(r, v), p(l, r, v), n),
        forall|l: L, r: R, v: Seq<T>, k: nat| k > 0 && v.len() + k == end
            && support(l, r, v) && !stop(v) ==> #[trigger] reserve(l, r, v, k)
                <= law::sum(p(l, r, v), credit(support, reserve, v, (k - 1) as nat)),
    ensures law::charge(p, x, y, stop, h, n, d) + reserve(x, y, h, d) <= law::volume(n, d),
    decreases d,
{
    if d > 0 && !stop(h) {
        let k = (d - 1) as nat;
        let rows = p(x, y, h);
        let loss = law::edge(p, stop, h, n, k);
        let saved = credit(support, reserve, h, k);
        let unit = law::volume(n, k);
        assert forall|i: int| 0 <= i < rows.len() implies
            loss(#[trigger] rows[i]) + saved(rows[i]) <= unit by {
            let row = rows[i];
            if row.0.1.is_some() && row.0.1 == row.1.1 {
                let next = h.push(row.0.1.unwrap());
                if support(row.0.0, row.1.0, next) {
                    bounded_charge(a, b, p, support, reserve, stop, row.0.0, row.1.0, next, n, k, end);
                } else {
                    // This branch earns zero credit and may lose every suffix.
                    law::stopped(a, b, p, row.0.0, row.1.0, stop, |_: Seq<T>| false,
                        |_: L, _: Seq<T>| false, |_: R, _: Seq<T>| false, next, n, k);
                }
            }
        }
        sum_budget(rows, loss, saved, unit);
        assert(law::columns(a(x, h), b(y, h), rows, n));
        assert(reserve(x, y, h, d) <= law::sum(rows, saved));
    }
}

pub proof fn all_policies<L, R, C, A, H, E>(system: env::System<L, R, A, H, E>,
    reserve: Reserve<L, R, env::Round<A, H, E>>, policy: env::Policy<C, A, H>, tape: C,
    test: env::Test<C, A, H, E>, x: L, y: R, h: History<A, H, E>, n: nat, d: nat)
    requires n > 0, env::normalized(system, n), certificate(system, reserve, n, h.len() + d),
        env::lawful(policy, tape, system.allowed), (system.support)(x, y, h),
    ensures ({
        let a = env::votes(system.left, policy, tape, test, x, h, n, d);
        let b = env::votes(system.right, policy, tape, test, y, h, n, d);
        let k = reserve(x, y, h, d);
        let total = law::volume(n, d);
        &&& a + k <= b + total
        &&& b + k <= a + total
    }),
{
    let left = env::world(system.left, policy, tape);
    let right = env::world(system.right, policy, tape);
    let pairs = env::joint(system, policy, tape);
    let stop = env::stop(policy, tape);
    let ballot = |v: History<A, H, E>| test(tape, v);
    let end = h.len() + d;
    assert forall|l: L, r: R, v: History<A, H, E>|
        #[trigger] law::columns(left(l, v), right(r, v), pairs(l, r, v), n) by {
        let action = env::host_action(policy, tape, v).unwrap_or(arbitrary::<A>());
        assert(env::columns_at(system, l, r, v, action, n));
    }
    assert forall|l: L, v: History<A, H, E>| #[trigger] left(l, v).len() == n by {
        assert(law::columns(left(l, v), right(y, v), pairs(l, y, v), n));
    }
    assert forall|r: R, v: History<A, H, E>| #[trigger] right(r, v).len() == n by {
        assert(law::columns(left(x, v), right(r, v), pairs(x, r, v), n));
    }
    assert forall|l: L, r: R, v: History<A, H, E>, k: nat| k > 0 && v.len() + k == end
        && (system.support)(l, r, v) && !stop(v) implies #[trigger] reserve(l, r, v, k)
            <= law::sum(pairs(l, r, v), credit(system.support, reserve, v, (k - 1) as nat)) by {
        let av = env::host_view(v);
        let action = policy(tape, av).unwrap();
        assert((system.allowed)(av, action));
        assert(allowance(system, reserve, l, r, v, action, k));
    }
    tape_law::independent(left, x, h, stop, ballot, |_, _| false, n, d);
    tape_law::independent(right, y, h, stop, ballot, |_, _| false, n, d);
    law::stopped(left, right, pairs, x, y, stop, ballot, |_, _| false, |_, _| false, h, n, d);
    bounded_charge(left, right, pairs, system.support, reserve, stop, x, y, h, n, d, end);
}

pub open spec fn retained<L, R, C, A, H, E>(
    rows: Seq<env::Setup<L, R, C>>, reserve: Reserve<L, R, env::Round<A, H, E>>,
    h: History<A, H, E>, d: nat) -> nat
{
    env::weighted(rows, |r: env::Setup<L, R, C>| r.weight,
        |r: env::Setup<L, R, C>| reserve(r.left, r.right, h, d))
}

pub proof fn weighted_tapes<L, R, C, A, H, E>(system: env::System<L, R, A, H, E>,
    reserve: Reserve<L, R, env::Round<A, H, E>>, policy: env::Policy<C, A, H>,
    test: env::Test<C, A, H, E>, rows: Seq<env::Setup<L, R, C>>, h: History<A, H, E>,
    n: nat, d: nat)
    requires n > 0, env::normalized(system, n), certificate(system, reserve, n, h.len() + d),
        forall|row: env::Setup<L, R, C>| #[trigger] rows.contains(row) && row.weight > 0
            ==> env::lawful(policy, row.tape, system.allowed) && (system.support)(row.left, row.right, h),
    ensures ({
        let w = |r: env::Setup<L, R, C>| r.weight;
        let a = env::weighted(rows, w, |r: env::Setup<L, R, C>|
            env::votes(system.left, policy, r.tape, test, r.left, h, n, d));
        let b = env::weighted(rows, w, |r: env::Setup<L, R, C>|
            env::votes(system.right, policy, r.tape, test, r.right, h, n, d));
        let total = law::sum(rows, w) * law::volume(n, d);
        let saved = retained(rows, reserve, h, d);
        &&& a + saved <= b + total
        &&& b + saved <= a + total
    }),
    decreases rows.len(),
{
    let w = |r: env::Setup<L, R, C>| r.weight;
    let a = |r: env::Setup<L, R, C>| env::votes(system.left, policy, r.tape, test, r.left, h, n, d);
    let b = |r: env::Setup<L, R, C>| env::votes(system.right, policy, r.tape, test, r.right, h, n, d);
    let unit = law::volume(n, d);
    if rows.len() > 0 {
        let prior = rows.drop_last();
        assert forall|r: env::Setup<L, R, C>| prior.contains(r) && r.weight > 0
            implies env::lawful(policy, r.tape, system.allowed) && (system.support)(r.left, r.right, h) by {
            let i = choose|i: int| 0 <= i < prior.len() && prior[i] == r;
            assert(prior[i] == rows[i]);
            assert(rows[i] == r);
            assert(rows.contains(r));
        }
        weighted_tapes(system, reserve, policy, test, prior, h, n, d);
        let r = rows.last();
        assert(rows[rows.len() - 1] == r && rows.contains(r));
        let m = r.weight;
        let l = a(r);
        let q = b(r);
        let k = reserve(r.left, r.right, h, d);
        if m > 0 {
            all_policies(system, reserve, policy, r.tape, test, r.left, r.right, h, n, d);
        }
        assert(m * l + m * k <= m * q + m * unit && m * q + m * k <= m * l + m * unit)
            by(nonlinear_arith) requires m == 0 || (l + k <= q + unit && q + k <= l + unit);
        assert(law::sum(rows, w) * unit == law::sum(prior, w) * unit + m * unit)
            by(nonlinear_arith) requires law::sum(rows, w) == law::sum(prior, w) + m;
    } else {
        assert(law::sum(rows, w) * unit == 0)
            by(nonlinear_arith) requires law::sum(rows, w) == 0;
    }
}

pub open spec fn counts<L, R, C, A, H, E>(
    arm: combined::Arm<L, R, C, A, H, E>,
    reserve: Reserve<L, R, env::Round<A, H, E>>, policy: env::Policy<C, A, H>,
    test: env::Test<C, A, H, E>) -> combined::Counts
{
    let c = combined::counts(arm, policy, test);
    combined::Counts {
        total: c.total,
        deployment: c.deployment,
        modeled: c.modeled,
        retained: retained(arm.starts, reserve, arm.history, arm.depth),
    }
}

pub open spec fn arm_certificate<L, R, C, A, H, E>(
    arm: combined::Arm<L, R, C, A, H, E>,
    reserve: Reserve<L, R, env::Round<A, H, E>>, policy: env::Policy<C, A, H>,
    test: env::Test<C, A, H, E>) -> bool
{
    &&& arm.width > 0
    &&& counts(arm, reserve, policy, test).total > 0
    &&& env::normalized(arm.system, arm.width)
    &&& certificate(arm.system, reserve, arm.width, arm.history.len() + arm.depth)
    &&& forall|r: env::Setup<L, R, C>| #[trigger] arm.starts.contains(r) && r.weight > 0
        ==> env::lawful(policy, r.tape, arm.system.allowed)
            && (arm.system.support)(r.left, r.right, arm.history)
}

pub proof fn application<L, R, M, I, C, A, H, E>(
    real_arm: combined::Arm<L, M, C, A, H, E>,
    ideal: combined::Arm<R, I, C, A, H, E>,
    real_reserve: Reserve<L, M, env::Round<A, H, E>>,
    ideal_reserve: Reserve<R, I, env::Round<A, H, E>>,
    policy: env::Policy<C, A, H>, test: env::Test<C, A, H, E>,
    packet: combined::Packet)
    requires arm_certificate(real_arm, real_reserve, policy, test),
        arm_certificate(ideal, ideal_reserve, policy, test),
        combined::middle(packet),
        combined::compatible(combined::counts(real_arm, policy, test),
            combined::counts(ideal, policy, test), packet),
    ensures ({
        let a = counts(real_arm, real_reserve, policy, test);
        let b = counts(ideal, ideal_reserve, policy, test);
        &&& (packet.precision * packet.roster) as int * combined::score(a, b)
            <= combined::numer(a, b, packet)
        &&& -(packet.precision * packet.roster) as int * combined::score(a, b)
            <= combined::numer(a, b, packet)
    }),
{
    weighted_tapes(real_arm.system, real_reserve, policy, test, real_arm.starts, real_arm.history, real_arm.width, real_arm.depth);
    weighted_tapes(ideal.system, ideal_reserve, policy, test, ideal.starts, ideal.history, ideal.width, ideal.depth);
    combined::combine(counts(real_arm, real_reserve, policy, test),
        counts(ideal, ideal_reserve, policy, test), packet);
}

type ExampleRound = env::Round<bool, bool, ()>;

spec fn sample_reply(bit: bool) -> env::Reply<bool, ()> {
    env::Reply { host: bit, environment: () }
}

spec fn sample_system() -> env::System<u8, u8, bool, bool, ()> {
    env::System {
        left: |x: u8, _: Seq<ExampleRound>, _: bool| {
            if x == 0 { seq![(1u8, sample_reply(false)), (2u8, sample_reply(false))] }
            else { seq![(3u8, sample_reply(false)), (3u8, sample_reply(false))] }
        },
        right: |y: u8, _: Seq<ExampleRound>, _: bool| {
            if y == 0 { seq![(1u8, sample_reply(false)), (2u8, sample_reply(false))] }
            else { seq![(3u8, sample_reply(y != 1)), (3u8, sample_reply(y != 1))] }
        },
        pair: |x: u8, y: u8, _: Seq<ExampleRound>, _: bool| {
            let first = if x == 0 { 1u8 } else { 3u8 };
            let second = if x == 0 { 2u8 } else { 3u8 };
            let third = if y == 0 { 1u8 } else { 3u8 };
            let fourth = if y == 0 { 2u8 } else { 3u8 };
            let bit = y != 0 && y != 1;
            seq![((first, sample_reply(false)), (third, sample_reply(bit))),
                ((second, sample_reply(false)), (fourth, sample_reply(bit)))]
        },
        support: |x: u8, y: u8, _: Seq<ExampleRound>| x == y,
        allowed: |_: env::HostView<bool, bool>, _: bool| true,
    }
}

spec fn sample_reserve() -> Reserve<u8, u8, ExampleRound> {
    |x: u8, y: u8, h: Seq<ExampleRound>, d: nat|
        if h.len() + d != 2 { 0nat }
        else if d == 0 { 1nat }
        else if x == y && ((d == 1 && x == 1) || (d == 2 && x == 0)) { 2nat }
        else { 0nat }
}

proof fn healthy_branch_keeps_its_weight()
    ensures ({
        let s = sample_system();
        let k = sample_reserve();
        let h: Seq<ExampleRound> = seq![];
        let bad = h.push(ExampleRound { action: true, reply: sample_reply(false) });
        &&& certificate(s, k, 2, 2)
        &&& supported::kept(s.support, bad, env::pairs((s.pair)(2u8, 2u8, bad, true), true)) == 0
        &&& k(0u8, 0u8, h, 2) == 2
        &&& law::volume(2, 2) == 4
    }),
{
    let s = sample_system();
    let k = sample_reserve();
    let h: Seq<ExampleRound> = seq![];
    let bad = h.push(ExampleRound { action: true, reply: sample_reply(false) });
    reveal_with_fuel(law::volume, 3);
    assert(law::volume(2, 0) == 1 && law::volume(2, 1) == 2 && law::volume(2, 2) == 4);
    reveal_with_fuel(law::sum, 3);
    assert(supported::kept(s.support, bad, env::pairs((s.pair)(2u8, 2u8, bad, true), true)) == 0);
    assert(fits(k, 2, 2));
    assert forall|l: u8, r: u8, v: Seq<ExampleRound>, a: bool, d: nat|
        d > 0 && v.len() + d == 2 && (s.support)(l, r, v)
        implies #[trigger] allowance(s, k, l, r, v, a, d) by {
        if k(l, r, v, d) > 0 {
            let rows = env::pairs((s.pair)(l, r, v, a), a);
            let saved = credit(s.support, k, v, (d - 1) as nat);
            let next = v.push(ExampleRound { action: a, reply: sample_reply(false) });
            assert(rows.len() == 2);
            assert(next.len() + (d - 1) == 2);
            if d == 1 {
                assert(saved(rows[0]) == 1 && saved(rows[1]) == 1);
            } else {
                assert(saved(rows[0]) == 2 && saved(rows[1]) == 0);
            }
            assert(law::sum(rows, saved) == 2);
        }
    }
}

}
