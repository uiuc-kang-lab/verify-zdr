//! An offline timing certificate for actual paired poll replies.
use crate::{adaptive_law as law, envelope as env, horizon, supported};
use vstd::prelude::*;

verus! {

pub struct Window {
    pub earliest: u64,
    pub latest: Option<u64>,
}

pub open spec fn describes(w: Window, returned: Option<u64>) -> bool {
    &&& returned matches Some(t) ==> w.earliest <= t
    &&& w.latest matches Some(hi) ==> (returned matches Some(t) && t <= hi)
}

pub open spec fn ready(returned: Option<u64>, now: u64) -> bool {
    returned matches Some(t) && t <= now
}

pub open spec fn permits(w: Window, now: u64, is_ready: bool) -> bool {
    if is_ready { w.earliest <= now }
    else { w.latest.is_none() || now < w.latest.unwrap() }
}

proof fn feasible(w: Window, now: u64, returned: Option<u64>)
    requires describes(w, returned),
    ensures permits(w, now, ready(returned, now)),
{}

pub proof fn readiness_witness(w: Window, now: u64, is_ready: bool) -> (returned: Option<u64>)
    requires w.latest.is_none() || w.earliest <= w.latest.unwrap(),
        permits(w, now, is_ready),
    ensures describes(w, returned), ready(returned, now) == is_ready,
{
    if is_ready { Some(w.earliest) } else { w.latest }
}

pub struct Sample<H, E> {
    pub now: u64,
    pub window: Window,
    pub returned: Option<u64>,
    pub pending: env::Reply<H, E>,
    pub done: env::Reply<H, E>,
}

pub open spec fn outcome<H, E>(s: Sample<H, E>, is_ready: bool) -> env::Reply<H, E> {
    if is_ready { s.done } else { s.pending }
}

// These four cases are an outer cover of the joint possibilities on the
// paired ticket. Use every case without stronger evidence about correlation.
pub struct Cases {
    pub pp: bool,
    pub pr: bool,
    pub rp: bool,
    pub rr: bool,
}

pub open spec fn within(c: Cases, l: bool, r: bool) -> bool {
    if l { if r { c.rr } else { c.rp } }
    else { if r { c.pr } else { c.pp } }
}

pub struct Fact<H, E> {
    pub left: Sample<H, E>,
    pub right: Sample<H, E>,
    pub cases: Cases,
    pub successor_supported: bool,
}

pub open spec fn allowed_case<H, E>(f: Fact<H, E>, l: bool, r: bool) -> bool {
    within(f.cases, l, r) && permits(f.left.window, f.left.now, l)
        && permits(f.right.window, f.right.now, r)
}

pub open spec fn agrees<H, E>(f: Fact<H, E>, l: bool, r: bool) -> bool {
    !allowed_case(f, l, r) || outcome(f.left, l) == outcome(f.right, r)
}

pub open spec fn credit<H, E>(f: Option<Fact<H, E>>) -> bool {
    f matches Some(p) && p.successor_supported && agrees(p, false, false)
        && agrees(p, false, true) && agrees(p, true, false) && agrees(p, true, true)
}

pub open spec fn credible<L, R, A, H, E>(s: env::System<L, R, A, H, E>, a: A,
    h: env::History<A, H, E>, r: env::Pair<L, R, H, E>, f: Fact<H, E>) -> bool
{
    let l = ready(f.left.returned, f.left.now);
    let q = ready(f.right.returned, f.right.now);
    &&& describes(f.left.window, f.left.returned)
    &&& describes(f.right.window, f.right.returned)
    &&& within(f.cases, l, q)
    &&& outcome(f.left, l) == r.0.1
    &&& outcome(f.right, q) == r.1.1
    &&& f.successor_supported ==> (s.support)(r.0.0, r.1.0,
        h.push(env::Round { action: a, reply: r.0.1 }))
}

pub proof fn covered_poll<L, R, A, H, E>(s: env::System<L, R, A, H, E>, a: A,
    h: env::History<A, H, E>, row: env::Pair<L, R, H, E>, f: Fact<H, E>)
    requires credible(s, a, h, row, f), credit(Some(f)),
    ensures supported::retain(s.support, h, env::paired(a, row)),
{
    feasible(f.left.window, f.left.now, f.left.returned);
    feasible(f.right.window, f.right.now, f.right.returned);
    let l = ready(f.left.returned, f.left.now);
    let r = ready(f.right.returned, f.right.now);
    assert(allowed_case(f, l, r));
    if l {
        if r { assert(agrees(f, true, true)); }
        else { assert(agrees(f, true, false)); }
    } else {
        if r { assert(agrees(f, false, true)); }
        else { assert(agrees(f, false, false)); }
    }
}

pub open spec fn credits<H, E>(facts: Seq<Option<Fact<H, E>>>) -> nat {
    law::sum(facts, |f| if credit(f) { 1nat } else { 0nat })
}

pub open spec fn supported_facts<L, R, A, H, E>(s: env::System<L, R, A, H, E>, a: A,
    h: env::History<A, H, E>, rows: Seq<env::Pair<L, R, H, E>>,
    facts: Seq<Option<Fact<H, E>>>) -> bool
{
    &&& rows.len() == facts.len()
    &&& forall|i: int| 0 <= i < rows.len() && (#[trigger] facts[i]).is_some()
        ==> credible(s, a, h, rows[i], facts[i].unwrap())
}

pub proof fn table_bound<L, R, A, H, E>(s: env::System<L, R, A, H, E>, a: A,
    h: env::History<A, H, E>, rows: Seq<env::Pair<L, R, H, E>>,
    facts: Seq<Option<Fact<H, E>>>)
    requires supported_facts(s, a, h, rows, facts),
    ensures credits(facts) <= supported::kept(s.support, h, env::pairs(rows, a)),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let p = rows.drop_last();
        let q = facts.drop_last();
        assert forall|i: int| 0 <= i < p.len() && (#[trigger] q[i]).is_some()
            implies credible(s, a, h, p[i], q[i].unwrap()) by {
            assert(p[i] == rows[i] && q[i] == facts[i]);
        }
        table_bound(s, a, h, p, q);
        let i = rows.len() - 1;
        assert(rows[i] == rows.last() && facts[i] == facts.last());
        if credit(facts.last()) {
            covered_poll(s, a, h, rows.last(), facts.last().unwrap());
        }
        assert(env::pairs(rows, a).drop_last() =~= env::pairs(p, a));
        assert(env::pairs(rows, a).last() == env::paired(a, rows.last()));
    }
}

pub type FactTable<L, R, A, H, E> = spec_fn(L, R, env::History<A, H, E>, A)
    -> Seq<Option<Fact<H, E>>>;

pub open spec fn certificate<L, R, A, H, E>(s: env::System<L, R, A, H, E>,
    facts: FactTable<L, R, A, H, E>, n: nat, keep: spec_fn(nat) -> nat, end: nat) -> bool
{
    &&& forall|i: nat| 0 < i <= end ==> #[trigger] keep(i) <= n
    &&& forall|x: L, y: R, h: env::History<A, H, E>, a: A| h.len() < end
        && (s.support)(x, y, h) && (s.allowed)(env::host_view(h), a) ==> ({
            let table = #[trigger] facts(x, y, h, a);
            &&& supported_facts(s, a, h, (s.pair)(x, y, h, a), table)
            &&& credits(table) >= keep((end - h.len()) as nat)
        })
}

pub proof fn into_supported<L, R, A, H, E>(s: env::System<L, R, A, H, E>,
    facts: FactTable<L, R, A, H, E>, n: nat, keep: spec_fn(nat) -> nat, end: nat)
    requires certificate(s, facts, n, keep, end),
    ensures supported::certificate(s, n, keep, end),
{
    assert forall|x: L, y: R, h: env::History<A, H, E>, a: A| h.len() < end
        && (s.support)(x, y, h) && (s.allowed)(env::host_view(h), a)
        implies #[trigger] supported::kept(s.support, h, env::pairs((s.pair)(x, y, h, a), a))
            >= keep((end - h.len()) as nat) by {
        let table = facts(x, y, h, a);
        table_bound(s, a, h, (s.pair)(x, y, h, a), table);
    }
}

// Apply the bracket certificate offline. The host rule still sees only its
// existing public history. Its two original transition kernels are unchanged.
pub proof fn stopped_host<L, R, C, A, H, E>(s: env::System<L, R, A, H, E>,
    facts: FactTable<L, R, A, H, E>, policy: env::Policy<C, A, H>, tape: C,
    test: env::Test<C, A, H, E>, x: L, y: R, h: env::History<A, H, E>,
    n: nat, keep: spec_fn(nat) -> nat, d: nat)
    requires n > 0, env::normalized(s, n), certificate(s, facts, n, keep, h.len() + d),
        env::lawful(policy, tape, s.allowed), (s.support)(x, y, h),
    ensures ({
        let a = env::votes(s.left, policy, tape, test, x, h, n, d);
        let b = env::votes(s.right, policy, tape, test, y, h, n, d);
        let loss = env::loss(s, policy, tape, x, y, h, n, d);
        &&& a <= b + loss && b <= a + loss
        &&& loss + horizon::product(keep, d) <= law::volume(n, d)
    }),
{
    into_supported(s, facts, n, keep, h.len() + d);
    supported::all_policies(s, policy, tape, test, x, y, h, n, keep, d);
}

spec fn example(l: u64, r: u64, cover: Cases) -> Fact<u64, ()> {
    Fact {
        left: Sample { now: l, window: Window { earliest: 3, latest: Some(8) },
            returned: Some(6), pending: env::Reply { host: 0, environment: () },
            done: env::Reply { host: 1, environment: () } },
        right: Sample { now: r, window: Window { earliest: 3, latest: Some(8) },
            returned: Some(6), pending: env::Reply { host: 0, environment: () },
            done: env::Reply { host: 1, environment: () } },
        cases: cover,
        successor_supported: true,
    }
}

proof fn joint_case_examples()
    ensures ({
        let joint = Cases { pp: true, pr: false, rp: false, rr: true };
        let product = Cases { pp: true, pr: true, rp: true, rr: true };
        let split = Cases { pp: false, pr: true, rp: false, rr: false };
        &&& credit(Some(example(5, 5, joint)))
        &&& !credit(Some(example(5, 5, product)))
        &&& allowed_case(example(2, 8, split), false, true)
        &&& !credit(Some(example(2, 8, split)))
        &&& !credit::<u64, ()>(None)
    }),
{}

} // verus!
