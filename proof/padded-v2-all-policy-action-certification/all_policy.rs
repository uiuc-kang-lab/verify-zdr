//! Certify one original optional-ticket audit for all lawful host policies.
use crate::{action_minimum as actions, adaptive_law as law, envelope as host, optional_arm as arm,
    silent_stop as silent, soundness, tape_law};
use crate::raw_application::packet_rate as rate;
use confined_boundary::finite_oracle as f;
use vstd::prelude::*;

verus! {

pub type Registry<A, H> = spec_fn(host::HostView<A, H>) -> Option<Set<A>>;

pub open spec fn registry_matches<A, H>(view: host::HostView<A, H>, allowed: actions::Authority<A, H>,
    declared: Set<A>,
) -> bool {
    forall|a: A| #[trigger] declared.contains(a) == allowed(view, a)
}

pub open spec fn complete_entries<L, R, A, H, E>(entries: actions::Entries<L, R, A, H, E>,
    declared: Set<A>,
) -> bool {
    &&& forall|a: A| #[trigger] declared.contains(a) ==> actions::lists(entries, a)
    &&& forall|i: int| 0 <= i < entries.len() ==> declared.contains((#[trigger] entries[i]).action)
}

pub open spec fn checked_cut<L, R, A, H, E>(graph: actions::Graph<L, R, A, H, E>,
    left_table: silent::Table<L, A, H, E>, right_table: silent::Table<R, A, H, E>,
    allowed: actions::Authority<A, H>, registry: Registry<A, H>, width: nat,
    left: L, right: R, h: host::History<A, H, E>, depth: nat,
) -> bool {
    let (scope, entries) = graph(left, right, h, depth).unwrap();
    let view = host::host_view(h);
    let known = registry(view);
    &&& scope is AllActions
    &&& known.is_some()
    &&& registry_matches(view, allowed, known.unwrap())
    &&& complete_entries(entries, known.unwrap())
    &&& actions::minimum(entries) <= law::volume(width, depth)
    &&& forall|i: int| 0 <= i < entries.len() ==> actions::checked_entry(
        graph, left_table, right_table, left, right, h, width, depth, #[trigger] entries[i])
}

pub open spec fn checked<L, R, A, H, E>(graph: actions::Graph<L, R, A, H, E>,
    left_table: silent::Table<L, A, H, E>, right_table: silent::Table<R, A, H, E>,
    allowed: actions::Authority<A, H>, registry: Registry<A, H>, width: nat,
) -> bool {
    forall|l: L, r: R, h: host::History<A, H, E>, d: nat|
        d > 0 && (#[trigger] graph(l, r, h, d)).is_some()
        ==> checked_cut(graph, left_table, right_table, allowed, registry, width, l, r, h, d)
}

proof fn declared_actions_are_exact<L, R, A, H, E>(entries: actions::Entries<L, R, A, H, E>,
    allowed: actions::Authority<A, H>, view: host::HostView<A, H>, declared: Set<A>,
)
    requires registry_matches(view, allowed, declared), complete_entries(entries, declared),
    ensures actions::covers(entries, allowed, view),
        forall|i: int| 0 <= i < entries.len() ==> allowed(view, (#[trigger] entries[i]).action),
{
    assert forall|a: A| #[trigger] allowed(view, a) implies
        exists|i: int| 0 <= i < entries.len() && (#[trigger] entries[i]).action == a by {
        assert(declared.contains(a));
        assert(actions::lists(entries, a));
    }
    assert forall|i: int| 0 <= i < entries.len() implies allowed(view, (#[trigger] entries[i]).action) by {
        assert(declared.contains(entries[i].action));
    }
}

pub proof fn for_policy<L, R, C, A, H, E>(graph: actions::Graph<L, R, A, H, E>,
    left_table: silent::Table<L, A, H, E>, right_table: silent::Table<R, A, H, E>,
    allowed: actions::Authority<A, H>, registry: Registry<A, H>, width: nat,
    policy: host::Policy<C, A, H>, tape: C,
)
    requires checked(graph, left_table, right_table, allowed, registry, width),
    ensures actions::certified(graph, left_table, right_table, allowed, policy, tape, width),
{
    assert forall|l: L, r: R, h: host::History<A, H, E>, d: nat|
        d > 0 && (#[trigger] graph(l, r, h, d)).is_some() implies ({
            let (scope, entries) = graph(l, r, h, d).unwrap();
            &&& scope is AllActions
            &&& actions::minimum(entries) <= law::volume(width, d)
            &&& actions::covers(entries, allowed, host::host_view(h))
            &&& forall|i: int| 0 <= i < entries.len() ==> ({
                let e = #[trigger] entries[i];
                &&& allowed(host::host_view(h), e.action)
                &&& actions::checked_entry(graph, left_table, right_table, l, r, h, width, d, e)
            })
        }) by {
            let (_, entries) = graph(l, r, h, d).unwrap();
            let view = host::host_view(h);
            assert(checked_cut(graph, left_table, right_table, allowed, registry, width, l, r, h, d));
            declared_actions_are_exact(entries, allowed, view, registry(view).unwrap());
        }
}

pub open spec fn ballot_bound<L, R, C, A, H, E>(graph: actions::Graph<L, R, A, H, E>,
    left_table: silent::Table<L, A, H, E>, right_table: silent::Table<R, A, H, E>,
    policy: host::Policy<C, A, H>, tape: C, test: host::Test<C, A, H, E>,
    left_missing: law::Missing<L, host::Round<A, H, E>>,
    right_missing: law::Missing<R, host::Round<A, H, E>>,
    left: L, right: R, h: host::History<A, H, E>, width: nat, depth: nat,
) -> bool {
    let l = silent::world(left_table, policy, tape);
    let r = silent::world(right_table, policy, tape);
    let stop = host::stop(policy, tape);
    let ballot = |h| test(tape, h);
    let a = tape_law::tally(width, depth, |t: tape_law::Tape|
        tape_law::run(l, left, h, stop, ballot, left_missing, t));
    let b = tape_law::tally(width, depth, |t: tape_law::Tape|
        tape_law::run(r, right, h, stop, ballot, right_missing, t));
    let keep = actions::reserve(graph, left, right, h, width, depth);
    let total = law::volume(width, depth);
    &&& a + keep <= b + total
    &&& b + keep <= a + total
}

pub proof fn all_ballots<L, R, C, A, H, E>(graph: actions::Graph<L, R, A, H, E>,
    left_table: silent::Table<L, A, H, E>, right_table: silent::Table<R, A, H, E>,
    allowed: actions::Authority<A, H>, registry: Registry<A, H>,
    left_missing: law::Missing<L, host::Round<A, H, E>>,
    right_missing: law::Missing<R, host::Round<A, H, E>>,
    left: L, right: R, h: host::History<A, H, E>, width: nat, depth: nat,
)
    requires width > 0, actions::normalized(left_table, width), actions::normalized(right_table, width),
        checked(graph, left_table, right_table, allowed, registry, width),
    ensures forall|policy: host::Policy<C, A, H>, tape: C, test: host::Test<C, A, H, E>|
        host::lawful(policy, tape, allowed) ==> #[trigger] ballot_bound(graph, left_table, right_table,
            policy, tape, test, left_missing, right_missing, left, right, h, width, depth),
{
    assert forall|policy: host::Policy<C, A, H>, tape: C, test: host::Test<C, A, H, E>|
        host::lawful(policy, tape, allowed) implies #[trigger] ballot_bound(graph, left_table, right_table,
            policy, tape, test, left_missing, right_missing, left, right, h, width, depth) by {
        for_policy(graph, left_table, right_table, allowed, registry, width, policy, tape);
        actions::original_ballots(graph, left_table, right_table, allowed, policy, tape, test,
            left_missing, right_missing, left, right, h, width, depth);
    }
}

pub open spec fn original_roots<X, L, R, C, A, H, E>(a: arm::Arm<L, R, A, H, E>, rows: f::Law<X>,
    map: rate::MapStart<X, L, R, C>, allowed: actions::Authority<A, H>, registry: Registry<A, H>,
    source: soundness::Source<X, L, R, A, H, E>,
) -> bool {
    forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 ==> ({
        let x = rows[i].0;
        let (left, right, _) = map(x);
        let graph = (source.graph)(x);
        if (source.root_authorized)(x) {
            &&& checked(graph, a.left, a.right, allowed, registry, a.width)
            &&& (source.priced_reserve)(x) <= actions::reserve(graph, left, right, a.history, a.width, a.depth)
        } else {
            (source.priced_reserve)(x) == 0
        }
    })
}

pub proof fn original_release_qualification<X, L, R, C, A, H, E>(a: arm::Arm<L, R, A, H, E>,
    rows: f::Law<X>, map: rate::MapStart<X, L, R, C>, allowed: actions::Authority<A, H>,
    registry: Registry<A, H>, source: soundness::Source<X, L, R, A, H, E>,
    policy: host::Policy<C, A, H>, legal: spec_fn(X) -> bool,
)
    requires original_roots(a, rows, map, allowed, registry, source),
        forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 && (source.packet_covered)(rows[i].0)
            ==> legal(rows[i].0),
    ensures soundness::qualified(a, rows, map, policy, allowed, legal, source),
{
    assert forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 implies ({
        let x = rows[i].0;
        let (left, right, tape) = map(x);
        let graph = (source.graph)(x);
        &&& ((source.packet_covered)(x) ==> legal(x))
        &&& if (source.root_authorized)(x) {
            &&& actions::certified(graph, a.left, a.right, allowed, policy, tape, a.width)
            &&& (source.priced_reserve)(x) <= actions::reserve(graph, left, right, a.history, a.width, a.depth)
        } else {
            (source.priced_reserve)(x) == 0
        }
    }) by {
        let x = rows[i].0;
        if (source.root_authorized)(x) {
            for_policy((source.graph)(x), a.left, a.right, allowed, registry, a.width, policy, map(x).2);
        }
    }
}

} // verus!
