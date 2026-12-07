//! Use one indexed coupling for routine and timing-qualified reply tickets.
use crate::{adaptive_law as law, agreement, envelope as env, routine, supported};
use vstd::prelude::*;

verus! {

pub type PublicRule<A, H, W> = spec_fn(env::HostView<A, H>, A, W) -> H;

pub open spec fn project_rule<A, H, E, W>(rule: PublicRule<A, H, W>) -> routine::SharedReply<A, H, E, W> {
    |h: env::History<A, H, E>, a: A, witness: W| rule(env::host_view(h), a, witness)
}

proof fn sum_concat<T>(prefix: Seq<T>, suffix: Seq<T>, f: spec_fn(T) -> nat)
    ensures law::sum(prefix + suffix, f) == law::sum(prefix, f) + law::sum(suffix, f),
    decreases suffix.len(),
{
    if suffix.len() > 0 {
        let prior = suffix.drop_last();
        sum_concat(prefix, prior, f);
        assert((prefix + suffix).drop_last() =~= prefix + prior);
        assert((prefix + suffix).last() == suffix.last());
    } else {
        assert(prefix + suffix =~= prefix);
    }
}

pub open spec fn exceptional_rows<L, R, H, E, W>(
    left: Seq<env::Row<L, H, E>>, right: Seq<env::Row<R, H, E>>, plan: routine::Plan<W>,
) -> Seq<env::Pair<L, R, H, E>> {
    routine::project(left, right, plan.exceptional)
}

pub proof fn covered_at<L, R, A, H, E, W>(
    system: env::System<L, R, A, H, E>, l: L, r: R, h: env::History<A, H, E>, a: A,
    plan: routine::Plan<W>, shared: routine::SharedReply<A, H, E, W>,
    timing: Seq<Option<agreement::Fact<H, E>>>,
)
    requires
        routine::covered_plan(system, shared, l, r, h, a, plan, 0),
        agreement::supported_facts(system, a, h,
            exceptional_rows((system.left)(l, h, a), (system.right)(r, h, a), plan), timing),
    ensures ({
        let rows = routine::project((system.left)(l, h, a), (system.right)(r, h, a),
            routine::indices(plan));
        supported::kept(system.support, h, env::pairs(rows, a))
            >= plan.routine.len() + agreement::credits(timing)
    }),
{
    let left = (system.left)(l, h, a);
    let right = (system.right)(r, h, a);
    let routine_only = routine::Plan { routine: plan.routine, exceptional: seq![] };
    let prefix = routine::project(left, right, routine::indices(routine_only));
    let suffix = exceptional_rows(left, right, plan);
    let all = routine::project(left, right, routine::indices(plan));
    routine::covered_at(left, right, system.support, h, a, |w: W| shared(h, a, w), routine_only);
    agreement::table_bound(system, a, h, suffix, timing);

    assert(routine::indices(plan) =~= routine::indices(routine_only) + plan.exceptional);
    assert(all =~= prefix + suffix);
    let front = env::pairs(prefix, a);
    let back = env::pairs(suffix, a);
    assert(env::pairs(all, a) =~= front + back);
    sum_concat(front, back, |row| if supported::retain(system.support, h, row) { 1nat } else { 0nat });
}

pub open spec fn covers<L, R, A, H, E, W>(
    original: env::System<L, R, A, H, E>, plans: routine::Plans<L, R, A, H, E, W>,
    shared: PublicRule<A, H, W>, timings: agreement::FactTable<L, R, A, H, E>,
    keep: spec_fn(nat) -> nat, end: nat,
) -> bool
{
    forall|l: L, r: R, h: env::History<A, H, E>, a: A| h.len() < end
        && (original.support)(l, r, h) && (original.allowed)(env::host_view(h), a) ==> ({
            let plan = #[trigger] plans(l, r, h, a);
            let timing = timings(l, r, h, a);
            let lcol = (original.left)(l, h, a);
            let rcol = (original.right)(r, h, a);
            &&& routine::covered_plan(original, project_rule(shared), l, r, h, a, plan, 0)
            &&& agreement::supported_facts(original, a, h, exceptional_rows(lcol, rcol, plan), timing)
            &&& plan.routine.len() + agreement::credits(timing) >= keep((end - h.len()) as nat)
        })
}

pub proof fn certificate<L, R, A, H, E, W>(
    original: env::System<L, R, A, H, E>, plans: routine::Plans<L, R, A, H, E, W>,
    shared: PublicRule<A, H, W>, timings: agreement::FactTable<L, R, A, H, E>,
    n: nat, keep: spec_fn(nat) -> nat, end: nat,
)
    requires
        forall|l: L, h: env::History<A, H, E>, a: A| #[trigger] (original.left)(l, h, a).len() == n,
        forall|r: R, h: env::History<A, H, E>, a: A| #[trigger] (original.right)(r, h, a).len() == n,
        forall|l: L, r: R, h: env::History<A, H, E>, a: A| routine::valid(#[trigger] plans(l, r, h, a), n),
        forall|i: nat| 0 < i <= end ==> #[trigger] keep(i) <= n,
        covers(original, plans, shared, timings, keep, end),
    ensures ({
        let system = routine::assemble(original, plans);
        &&& system.left == original.left && system.right == original.right
        &&& system.support == original.support && system.allowed == original.allowed
        &&& env::normalized(system, n) && supported::certificate(system, n, keep, end)
    }),
{
    let system = routine::assemble(original, plans);
    assert forall|l: L, r: R, h: env::History<A, H, E>, a: A|
        #[trigger] env::columns_at(system, l, r, h, a, n) by {
        routine::normalized_at((original.left)(l, h, a), (original.right)(r, h, a),
            plans(l, r, h, a), a, n);
    }
    assert forall|l: L, r: R, h: env::History<A, H, E>, a: A| h.len() < end
        && (system.support)(l, r, h) && (system.allowed)(env::host_view(h), a)
        implies #[trigger] supported::kept(system.support, h, env::pairs((system.pair)(l, r, h, a), a))
            >= keep((end - h.len()) as nat) by {
        let plan = plans(l, r, h, a);
        covered_at(original, l, r, h, a, plan, project_rule(shared), timings(l, r, h, a));
    }
}

proof fn mixed_example() {
    reveal_with_fuel(law::sum, 2);
    let routine_reply = env::Reply { host: 4u64, environment: false };
    let pending = env::Reply { host: 7u64, environment: false };
    let done = env::Reply { host: 8u64, environment: false };
    let left = seq![(10u64, routine_reply), (11u64, pending)];
    let right = seq![(21u64, pending), (20u64, routine_reply)];
    let system: env::System<u64, u64, (), u64, bool> = env::System {
        left: |_, _, _| left,
        right: |_, _, _| right,
        pair: |_, _, _, _| seq![],
        support: |l: u64, r: u64, _| r as int == l as int + 10,
        allowed: |_, _| true,
    };
    let plan = routine::Plan {
        routine: seq![routine::Link { left: 0, right: 1, transport: 4u64 }],
        exceptional: seq![(1int, 0int)],
    };
    let shared = |_: env::History<(), u64, bool>, _: (), reply: u64| reply;
    let window = agreement::Window { earliest: 3, latest: Some(8) };
    let fact = agreement::Fact {
        left: agreement::Sample { now: 4, window, returned: Some(6), pending, done },
        right: agreement::Sample { now: 5, window, returned: Some(7), pending, done },
        cases: agreement::Cases { pp: true, pr: false, rp: false, rr: true },
        successor_supported: true,
    };
    let timing = seq![Some(fact)];
    let h = seq![];
    assert(routine::covered_plan(system, shared, 0u64, 0u64, h, (), plan, 0));
    let exceptional = exceptional_rows(left, right, plan);
    assert(exceptional =~= seq![(left[1], right[0])]);
    assert(agreement::supported_facts(system, (), h, exceptional, timing));
    assert(agreement::credit(Some(fact)));
    assert(timing.last() == Some(fact) && timing.drop_last() =~= seq![]);
    assert(agreement::credits(timing) == 1);
    covered_at(system, 0, 0, h, (), plan, shared, timing);
    let rows = routine::project(left, right, routine::indices(plan));
    assert(supported::kept(system.support, h, env::pairs(rows, ())) >= 2);
}

} // verus!
