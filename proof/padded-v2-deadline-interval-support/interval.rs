//! Reuse compact interval certificates for concrete original deadline actions.
use crate::{action_minimum as actions, adaptive_law as law, agreement, envelope as host,
    pair_credit as credit, paired_law as paired, silent_stop as silent, source_bracket as bracket, tape_law};
use vstd::prelude::*;

verus! {

pub struct Band {
    pub lower: nat,
    pub upper: nat,
    pub reserve: nat,
}

pub open spec fn contains(band: Band, now: u64) -> bool {
    band.lower <= now as nat && (now as nat) < band.upper
}

pub open spec fn covers(bands: Seq<Band>, start: nat, end: nat) -> bool
    decreases bands.len(),
{
    if bands.len() == 0 {
        start == end
    } else {
        let band = bands.first();
        &&& band.lower == start && band.lower < band.upper && band.upper <= end
        &&& covers(bands.skip(1), band.upper, end)
    }
}

pub proof fn partition_covers(bands: Seq<Band>, start: nat, end: nat, now: u64) -> (index: int)
    requires start <= now as nat, (now as nat) < end, covers(bands, start, end),
    ensures 0 <= index < bands.len(), contains(bands[index], now),
    decreases bands.len(),
{
    let band = bands.first();
    assert(bands.len() > 0 && band == bands[0]);
    if (now as nat) < band.upper {
        0
    } else {
        let tail = bands.skip(1);
        let index = partition_covers(tail, band.upper, end, now);
        assert(tail[index] == bands[index + 1]);
        index + 1
    }
}

pub open spec fn inside(band: Band, point: u64) -> bool {
    band.lower < point as nat && (point as nat) < band.upper
}

pub open spec fn no_break(band: Band, window: agreement::Window) -> bool {
    &&& !inside(band, window.earliest)
    &&& window.latest matches Some(hi) ==> !inside(band, hi)
}

pub proof fn threshold_in_band(band: Band, threshold: u64, reference: u64, now: u64)
    requires contains(band, reference), contains(band, now), !inside(band, threshold),
    ensures (threshold <= reference) == (threshold <= now),
{}

pub proof fn permitted_in_band(band: Band, window: agreement::Window, reference: u64, now: u64)
    requires contains(band, reference), contains(band, now), no_break(band, window),
    ensures forall|ready: bool| #[trigger] agreement::permits(window, now, ready)
        == agreement::permits(window, reference, ready),
{
    threshold_in_band(band, window.earliest, reference, now);
    if let Some(hi) = window.latest {
        threshold_in_band(band, hi, reference, now);
    }
}

pub open spec fn at_time<H, E>(sample: agreement::Sample<H, E>, now: u64) -> agreement::Sample<H, E> {
    agreement::Sample { now, ..sample }
}

pub proof fn definite_in_band<H, E>(band: Band, sample: agreement::Sample<H, E>,
    now: u64, original_reply: host::Reply<H, E>,
)
    requires contains(band, sample.now), contains(band, now), no_break(band, sample.window),
        bracket::exact(sample, original_reply),
    ensures bracket::exact(at_time(sample, now), original_reply),
{
    permitted_in_band(band, sample.window, sample.now, now);
    let ready = agreement::ready(sample.returned, now);
    assert(agreement::permits(sample.window, now, ready));
    assert(agreement::permits(sample.window, sample.now, ready));
    bracket::classified(sample, original_reply);
    assert(agreement::outcome(sample, ready) == original_reply);
}

pub type Deadline<A> = spec_fn(A) -> Option<u64>;
pub type Claims<L, R, A, H, E> = spec_fn(A) -> Seq<credit::Claim<L, R, host::Round<A, H, E>>>;
pub type Child<L, R, A, H, E> = spec_fn(L, R, host::History<A, H, E>, nat) -> nat;

pub open spec fn lookup(bands: Seq<Band>, found: Option<u64>) -> nat
    decreases bands.len(),
{
    if bands.len() == 0 || found.is_none() {
        0
    } else if contains(bands.first(), found.unwrap()) {
        bands.first().reserve
    } else {
        lookup(bands.skip(1), found)
    }
}

pub proof fn lookup_falls_back_to_zero(bands: Seq<Band>, found: Option<u64>)
    requires found.is_none() || forall|i: int| 0 <= i < bands.len()
        ==> !contains(#[trigger] bands[i], found.unwrap()),
    ensures lookup(bands, found) == 0,
    decreases bands.len(),
{
    if bands.len() > 0 && found.is_some() {
        let tail = bands.skip(1);
        assert(bands.first() == bands[0]);
        assert forall|i: int| 0 <= i < tail.len() implies !contains(#[trigger] tail[i], found.unwrap()) by {
            assert(tail[i] == bands[i + 1]);
        }
        lookup_falls_back_to_zero(tail, found);
    }
}

pub proof fn uncovered_deadline_has_zero_credit(bands: Seq<Band>, start: nat, end: nat, now: u64)
    requires covers(bands, start, end), (now as nat) < start || end <= now as nat,
    ensures lookup(bands, Some(now)) == 0,
    decreases bands.len(),
{
    if bands.len() > 0 {
        let band = bands.first();
        assert(!contains(band, now));
        uncovered_deadline_has_zero_credit(bands.skip(1), band.upper, end, now);
    }
}

pub proof fn lookup_selects_a_band(bands: Seq<Band>, now: u64)
    ensures (exists|i: int| 0 <= i < bands.len() && contains(#[trigger] bands[i], now)) ==>
        exists|i: int| 0 <= i < bands.len() && contains(#[trigger] bands[i], now)
            && lookup(bands, Some(now)) == bands[i].reserve,
    decreases bands.len(),
{
    if bands.len() > 0 {
        if contains(bands.first(), now) {
            assert(bands[0] == bands.first());
        } else {
            let tail = bands.skip(1);
            if exists|i: int| 0 <= i < bands.len() && contains(#[trigger] bands[i], now) {
                let i = choose|i: int| 0 <= i < bands.len() && contains(#[trigger] bands[i], now);
                assert(bands.first() == bands[0] && i > 0);
                assert(tail[i - 1] == bands[i]);
                lookup_selects_a_band(tail, now);
                let j = choose|j: int| 0 <= j < tail.len() && contains(#[trigger] tail[j], now)
                    && lookup(tail, Some(now)) == tail[j].reserve;
                assert(tail[j] == bands[j + 1]);
            }
        }
    }
}

// The credit can share an integer lower bound across a band. All ticket and
// child checks still refer to the concrete action's original tables.
pub open spec fn populated<L, R, A, H, E>(l: silent::Table<L, A, H, E>,
    r: silent::Table<R, A, H, E>, claims: Claims<L, R, A, H, E>, child: Child<L, R, A, H, E>,
    left: L, right: R, h: host::History<A, H, E>, action: A, remaining: nat, lower: nat,
) -> bool {
    let source_left = actions::at_action(l, left, h, action);
    let source_right = actions::at_action(r, right, h, action);
    let records = claims(action);
    &&& credit::unique(records)
    &&& lower <= law::sum(records, |c: credit::Claim<L, R, host::Round<A, H, E>>| c.submitted)
    &&& forall|i: int| 0 <= i < records.len() ==> ({
        let c = #[trigger] records[i];
        &&& c.row.action == action
        &&& credit::fixed(source_left, c.row, c.left) && credit::fixed(source_right, c.row, c.right)
        &&& c.submitted <= credit::overlap(source_left, source_right, c.row) * c.child
        &&& c.child <= child(c.left, c.right, h.push(c.row), remaining)
    })
}

pub open spec fn certified_cut<L, R, A, H, E>(l: silent::Table<L, A, H, E>,
    r: silent::Table<R, A, H, E>, claims: Claims<L, R, A, H, E>, child: Child<L, R, A, H, E>,
    bands: Seq<Band>, deadline: Deadline<A>, allowed: actions::Authority<A, H>,
    left: L, right: R, h: host::History<A, H, E>, remaining: nat,
) -> bool {
    forall|i: int, a: A| 0 <= i < bands.len() && allowed(host::host_view(h), a)
        && (#[trigger] deadline(a)).is_some() && contains(#[trigger] bands[i], deadline(a).unwrap())
        ==> populated(l, r, claims, child, left, right, h, a, remaining, bands[i].reserve)
}

pub proof fn supported_original_action<L, R, A, H, E>(l: silent::Table<L, A, H, E>,
    r: silent::Table<R, A, H, E>, claims: Claims<L, R, A, H, E>, child: Child<L, R, A, H, E>,
    bands: Seq<Band>, deadline: Deadline<A>, allowed: actions::Authority<A, H>,
    left: L, right: R, h: host::History<A, H, E>, action: A, remaining: nat, start: nat, end: nat,
)
    requires covers(bands, start, end), allowed(host::host_view(h), action),
        certified_cut(l, r, claims, child, bands, deadline, allowed, left, right, h, remaining),
        deadline(action) matches Some(now) && start <= now as nat && (now as nat) < end,
    ensures populated(l, r, claims, child, left, right, h, action, remaining, lookup(bands, deadline(action))),
{
    let now = deadline(action).unwrap();
    let found = partition_covers(bands, start, end, now);
    assert(contains(bands[found], now));
    lookup_selects_a_band(bands, now);
    let i = choose|i: int| 0 <= i < bands.len() && contains(#[trigger] bands[i], now)
        && lookup(bands, Some(now)) == bands[i].reserve;
    assert(contains(bands[i], deadline(action).unwrap()));
}

proof fn normalized_world<S, C, A, H, E>(table: silent::Table<S, A, H, E>,
    policy: host::Policy<C, A, H>, tape: C, width: nat,
)
    requires actions::normalized(table, width),
    ensures forall|s: S, h: host::History<A, H, E>| #[trigger] silent::world(table, policy, tape)(s, h).len() == width,
{
    assert forall|s: S, h: host::History<A, H, E>|
        #[trigger] silent::world(table, policy, tape)(s, h).len() == width by {
        let a = host::host_action(policy, tape, h).unwrap_or(arbitrary::<A>());
        assert(table(s, h, a).len() == width);
    }
}

pub proof fn selected_credit<L, R, C, A, H, E>(l: silent::Table<L, A, H, E>,
    r: silent::Table<R, A, H, E>, claims: Claims<L, R, A, H, E>, child: Child<L, R, A, H, E>,
    bands: Seq<Band>, deadline: Deadline<A>, allowed: actions::Authority<A, H>,
    policy: host::Policy<C, A, H>, tape: C, left: L, right: R, history: host::History<A, H, E>,
    action: A, width: nat, remaining: nat, start: nat, end: nat,
)
    requires width > 0, actions::normalized(l, width), actions::normalized(r, width),
        host::host_action(policy, tape, history) == Some(action), host::lawful(policy, tape, allowed),
        covers(bands, start, end),
        certified_cut(l, r, claims, child, bands, deadline, allowed, left, right, history, remaining),
        deadline(action) matches Some(now) && start <= now as nat && (now as nat) < end,
        ({
            let ls = silent::world(l, policy, tape);
            let rs = silent::world(r, policy, tape);
            let stop = host::stop(policy, tape);
            let cs = claims(action);
            forall|i: int| 0 <= i < cs.len() ==> ({
                let c = #[trigger] cs[i];
                child(c.left, c.right, history.push(c.row), remaining) <=
                    (law::volume(width, remaining) - law::charge(paired::couple(ls, rs),
                        c.left, c.right, stop, history.push(c.row), width, remaining)) as nat
            })
        }),
    ensures ({
        let ls = silent::world(l, policy, tape);
        let rs = silent::world(r, policy, tape);
        let stop = host::stop(policy, tape);
        lookup(bands, deadline(action)) <= (law::volume(width, remaining + 1)
            - law::charge(paired::couple(ls, rs), left, right, stop, history, width, remaining + 1)) as nat
    }),
{
    let view = host::host_view(history);
    assert(policy(tape, view) == Some(action) && allowed(view, action));
    supported_original_action(l, r, claims, child, bands, deadline, allowed, left, right,
        history, action, remaining, start, end);
    let ls = silent::world(l, policy, tape);
    let rs = silent::world(r, policy, tape);
    let stop = host::stop(policy, tape);
    assert(ls(left, history) =~= actions::at_action(l, left, history, action));
    assert(rs(right, history) =~= actions::at_action(r, right, history, action));
    normalized_world(l, policy, tape, width);
    normalized_world(r, policy, tape, width);
    let cs = claims(action);
    assert forall|i: int| 0 <= i < cs.len() implies credit::sound(ls(left, history), rs(right, history),
        paired::couple(ls, rs), stop, history, width, remaining, #[trigger] cs[i]) by {
        let c = cs[i];
        assert(c.row.action == action);
    }
    credit::original_action_credit(ls, rs, left, right, cs, stop, history, width, remaining);
}


pub open spec fn minimum(bands: Seq<Band>) -> nat
    decreases bands.len(),
{
    if bands.len() == 0 {
        0
    } else if bands.len() == 1 {
        bands.first().reserve
    } else {
        let first = bands.first().reserve;
        let rest = minimum(bands.skip(1));
        if first <= rest { first } else { rest }
    }
}

proof fn minimum_at_most(bands: Seq<Band>, i: int)
    requires 0 <= i < bands.len(),
    ensures minimum(bands) <= bands[i].reserve,
    decreases bands.len(),
{
    if i > 0 {
        let tail = bands.skip(1);
        assert(tail[i - 1] == bands[i]);
        minimum_at_most(tail, i - 1);
    } else {
        assert(bands.first() == bands[i]);
    }
}

pub struct Scope {
    pub start: nat,
    pub end: nat,
    pub bands: Seq<Band>,
}

pub type Registry<L, R, A, H, E> = spec_fn(L, R, host::History<A, H, E>, nat) -> Option<Scope>;
pub type ClaimsAt<L, R, A, H, E> = spec_fn(L, R, host::History<A, H, E>, nat, A)
    -> Seq<credit::Claim<L, R, host::Round<A, H, E>>>;

pub open spec fn reserve<L, R, A, H, E>(registry: Registry<L, R, A, H, E>,
    left: L, right: R, history: host::History<A, H, E>, depth: nat,
) -> nat {
    if depth == 0 { 1 }
    else {
        match registry(left, right, history, depth) {
            Some(scope) => minimum(scope.bands),
            None => 0,
        }
    }
}

pub open spec fn certified<L, R, A, H, E>(l: silent::Table<L, A, H, E>, r: silent::Table<R, A, H, E>,
    claims: ClaimsAt<L, R, A, H, E>, registry: Registry<L, R, A, H, E>, deadline: Deadline<A>,
    allowed: actions::Authority<A, H>, width: nat,
) -> bool {
    forall|left: L, right: R, h: host::History<A, H, E>, depth: nat|
        depth > 0 && (#[trigger] registry(left, right, h, depth)).is_some()
        && reserve(registry, left, right, h, depth) > 0 ==> ({
            let scope = registry(left, right, h, depth).unwrap();
            let occurrences = |a: A| claims(left, right, h, depth, a);
            let child = |x: L, y: R, h: host::History<A, H, E>, d: nat| reserve(registry, x, y, h, d);
            &&& scope.end <= u64::MAX as nat + 1
            &&& covers(scope.bands, scope.start, scope.end)
            &&& reserve(registry, left, right, h, depth) <= law::volume(width, depth)
            &&& (forall|a: A| #[trigger] allowed(host::host_view(h), a) ==>
                (deadline(a) matches Some(now) && scope.start <= now as nat && (now as nat) < scope.end))
            &&& certified_cut(l, r, occurrences, child, scope.bands, deadline, allowed, left, right, h, (depth - 1) as nat)
        })
}

pub proof fn all_deadline_policies<L, R, C, A, H, E>(l: silent::Table<L, A, H, E>,
    r: silent::Table<R, A, H, E>, claims: ClaimsAt<L, R, A, H, E>, registry: Registry<L, R, A, H, E>,
    deadline: Deadline<A>, allowed: actions::Authority<A, H>, policy: host::Policy<C, A, H>, tape: C,
    left: L, right: R, h: host::History<A, H, E>, width: nat, depth: nat,
)
    requires width > 0, actions::normalized(l, width), actions::normalized(r, width),
        certified(l, r, claims, registry, deadline, allowed, width), host::lawful(policy, tape, allowed),
    ensures ({
        let ls = silent::world(l, policy, tape);
        let rs = silent::world(r, policy, tape);
        let stop = host::stop(policy, tape);
        reserve(registry, left, right, h, depth) <= (law::volume(width, depth)
            - law::charge(paired::couple(ls, rs), left, right, stop, h, width, depth)) as nat
    }),
    decreases depth,
{
    if depth > 0 && reserve(registry, left, right, h, depth) > 0 {
        let scope = registry(left, right, h, depth).unwrap();
        assert(reserve(registry, left, right, h, depth) <= law::volume(width, depth));
        if let Some(action) = host::host_action(policy, tape, h) {
            let ls = silent::world(l, policy, tape);
            let rs = silent::world(r, policy, tape);
            let stop = host::stop(policy, tape);
            let pairs = paired::couple(ls, rs);
            let k = (depth - 1) as nat;
            let occurrences = |a: A| claims(left, right, h, depth, a);
            let child = |x: L, y: R, v: host::History<A, H, E>, d: nat| reserve(registry, x, y, v, d);
            let cs = occurrences(action);
            let view = host::host_view(h);
            assert(policy(tape, view) == Some(action) && allowed(view, action));
            let now = deadline(action).unwrap();
            let found = partition_covers(scope.bands, scope.start, scope.end, now);
            assert(contains(scope.bands[found], now));
            lookup_selects_a_band(scope.bands, now);
            let i = choose|i: int| 0 <= i < scope.bands.len() && contains(#[trigger] scope.bands[i], now)
                && lookup(scope.bands, Some(now)) == scope.bands[i].reserve;
            minimum_at_most(scope.bands, i);
            assert forall|j: int| 0 <= j < cs.len() implies ({
                let c = #[trigger] cs[j];
                child(c.left, c.right, h.push(c.row), k) <=
                    (law::volume(width, k) - law::charge(pairs, c.left, c.right, stop, h.push(c.row), width, k)) as nat
            }) by {
                let c = cs[j];
                all_deadline_policies(l, r, claims, registry, deadline, allowed, policy, tape,
                    c.left, c.right, h.push(c.row), width, k);
            }
            selected_credit(l, r, occurrences, child, scope.bands, deadline, allowed, policy, tape,
                left, right, h, action, width, k, scope.start, scope.end);
        }
    }
}

pub proof fn original_ballots<L, R, C, A, H, E>(l: silent::Table<L, A, H, E>,
    r: silent::Table<R, A, H, E>, claims: ClaimsAt<L, R, A, H, E>, registry: Registry<L, R, A, H, E>,
    deadline: Deadline<A>, allowed: actions::Authority<A, H>, policy: host::Policy<C, A, H>, tape: C,
    test: host::Test<C, A, H, E>, left_missing: law::Missing<L, host::Round<A, H, E>>,
    right_missing: law::Missing<R, host::Round<A, H, E>>,
    left: L, right: R, h: host::History<A, H, E>, width: nat, depth: nat,
)
    requires width > 0, actions::normalized(l, width), actions::normalized(r, width),
        certified(l, r, claims, registry, deadline, allowed, width), host::lawful(policy, tape, allowed),
    ensures ({
        let ls = silent::world(l, policy, tape);
        let rs = silent::world(r, policy, tape);
        let stop = host::stop(policy, tape);
        let ballot = |v| test(tape, v);
        let a = tape_law::tally(width, depth, |t: tape_law::Tape|
            tape_law::run(ls, left, h, stop, ballot, left_missing, t));
        let b = tape_law::tally(width, depth, |t: tape_law::Tape|
            tape_law::run(rs, right, h, stop, ballot, right_missing, t));
        let kept = reserve(registry, left, right, h, depth);
        let total = law::volume(width, depth);
        &&& a + kept <= b + total && b + kept <= a + total
    }),
{
    all_deadline_policies(l, r, claims, registry, deadline, allowed, policy, tape, left, right, h, width, depth);
    normalized_world(l, policy, tape, width);
    normalized_world(r, policy, tape, width);
    let ls = silent::world(l, policy, tape);
    let rs = silent::world(r, policy, tape);
    let stop = host::stop(policy, tape);
    let ballot = |v| test(tape, v);
    paired::compare(ls, rs, left, right, stop, ballot, left_missing, right_missing, h, width, depth);
    tape_law::independent(ls, left, h, stop, ballot, left_missing, width, depth);
    tape_law::independent(rs, right, h, stop, ballot, right_missing, width, depth);
}

} // verus!
