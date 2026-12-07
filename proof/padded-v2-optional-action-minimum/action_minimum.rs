//! Replay compact action minima against the original optional-ticket host law.
use crate::{adaptive_law as law, envelope as host, pair_credit as credit, paired_law as paired,
    silent_stop as silent, tape_law};
use vstd::prelude::*;

verus! {

#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(T)]
pub struct Entry<L, R, A, T> {
    pub action: A,
    pub claims: Seq<credit::Claim<L, R, T>>,
}

#[verifier::reject_recursive_types(A)]
pub enum AuthorityScope<A> {
    AllActions,
    Selected(Option<A>),
}

pub type Entries<L, R, A, H, E> = Seq<Entry<L, R, A, host::Round<A, H, E>>>;
pub type Graph<L, R, A, H, E> =
    spec_fn(L, R, host::History<A, H, E>, nat) -> Option<(AuthorityScope<A>, Entries<L, R, A, H, E>)>;
pub type Authority<A, H> = spec_fn(host::HostView<A, H>, A) -> bool;

pub open spec fn audited_credit<L, R, A, T>(entry: Entry<L, R, A, T>) -> nat {
    law::sum(entry.claims, |c: credit::Claim<L, R, T>| c.submitted)
}

pub open spec fn minimum<L, R, A, T>(rows: Seq<Entry<L, R, A, T>>) -> nat
    decreases rows.len(),
{
    if rows.len() == 0 {
        0
    } else if rows.len() == 1 {
        audited_credit(rows.last())
    } else {
        let prior = minimum(rows.drop_last());
        let value = audited_credit(rows.last());
        if prior <= value { prior } else { value }
    }
}

pub proof fn minimum_below_selected<L, R, A, T>(rows: Seq<Entry<L, R, A, T>>, selected: int)
    requires 0 <= selected < rows.len(),
    ensures minimum(rows) <= audited_credit(rows[selected]),
    decreases rows.len(),
{
    if selected == rows.len() - 1 {
        assert(rows[selected] == rows.last());
    } else {
        let prior = rows.drop_last();
        assert(prior[selected] == rows[selected]);
        minimum_below_selected(prior, selected);
    }
}

pub open spec fn reserve<L, R, A, H, E>(graph: Graph<L, R, A, H, E>, left: L, right: R,
    history: host::History<A, H, E>, width: nat, depth: nat,
) -> nat {
    if depth == 0 {
        1
    } else {
        match graph(left, right, history, depth) {
            Some((AuthorityScope::Selected(None), _)) => law::volume(width, depth),
            Some((_, entries)) => minimum(entries),
            None => 0,
        }
    }
}

pub open spec fn at_action<S, A, H, E>(table: silent::Table<S, A, H, E>, state: S,
    h: host::History<A, H, E>, action: A,
) -> Seq<law::Ticket<S, host::Round<A, H, E>>> {
    table(state, h, action).map(|_, t: (S, Option<host::Reply<H, E>>)|
        (t.0, match t.1 {
            Some(reply) => Some(host::Round { action, reply }),
            None => None,
        }))
}

proof fn selected_original<S, C, A, H, E>(table: silent::Table<S, A, H, E>,
    policy: host::Policy<C, A, H>, tape: C, state: S, h: host::History<A, H, E>, action: A,
)
    requires host::host_action(policy, tape, h) == Some(action),
    ensures silent::world(table, policy, tape)(state, h) == at_action(table, state, h, action),
{
    assert(silent::world(table, policy, tape)(state, h) =~= at_action(table, state, h, action));
}

pub open spec fn normalized<S, A, H, E>(table: silent::Table<S, A, H, E>, width: nat) -> bool {
    forall|s: S, h: host::History<A, H, E>, a: A| #[trigger] table(s, h, a).len() == width
}

proof fn normalized_world<S, C, A, H, E>(table: silent::Table<S, A, H, E>,
    policy: host::Policy<C, A, H>, tape: C, width: nat,
)
    requires normalized(table, width),
    ensures forall|s: S, h: host::History<A, H, E>| #[trigger] silent::world(table, policy, tape)(s, h).len() == width,
{
    assert forall|s: S, h: host::History<A, H, E>|
        #[trigger] silent::world(table, policy, tape)(s, h).len() == width by {
        let a = host::host_action(policy, tape, h).unwrap_or(arbitrary::<A>());
        assert(table(s, h, a).len() == width);
    }
}

pub open spec fn checked_entry<L, R, A, H, E>(graph: Graph<L, R, A, H, E>,
    left_table: silent::Table<L, A, H, E>, right_table: silent::Table<R, A, H, E>,
    left: L, right: R, h: host::History<A, H, E>, width: nat, depth: nat, entry: Entry<L, R, A, host::Round<A, H, E>>,
) -> bool {
    let l = at_action(left_table, left, h, entry.action);
    let r = at_action(right_table, right, h, entry.action);
    &&& credit::unique(entry.claims)
    &&& forall|j: int| 0 <= j < entry.claims.len() ==> ({
        let c = #[trigger] entry.claims[j];
        &&& c.row.action == entry.action
        &&& credit::fixed(l, c.row, c.left) && credit::fixed(r, c.row, c.right)
        &&& c.submitted <= credit::overlap(l, r, c.row) * c.child
        &&& c.child <= reserve(graph, c.left, c.right, h.push(c.row), width, (depth - 1) as nat)
    })
}

pub open spec fn covers<L, R, A, H, E>(entries: Entries<L, R, A, H, E>,
    allowed: Authority<A, H>, view: host::HostView<A, H>,
) -> bool {
    forall|a: A| #[trigger] allowed(view, a) ==> exists|i: int| 0 <= i < entries.len() && (#[trigger] entries[i]).action == a
}

pub open spec fn lists<L, R, A, H, E>(entries: Entries<L, R, A, H, E>, picked: A) -> bool {
    exists|i: int| 0 <= i < entries.len() && (#[trigger] entries[i]).action == picked
}

pub open spec fn certified<L, R, C, A, H, E>(graph: Graph<L, R, A, H, E>,
    left_table: silent::Table<L, A, H, E>, right_table: silent::Table<R, A, H, E>,
    allowed: Authority<A, H>, policy: host::Policy<C, A, H>, tape: C, width: nat,
) -> bool {
    forall|l: L, r: R, h: host::History<A, H, E>, d: nat|
        0 < d && (#[trigger] graph(l, r, h, d)).is_some() ==> ({
            let (scope, entries) = graph(l, r, h, d).unwrap();
            &&& minimum(entries) <= law::volume(width, d)
            &&& match scope {
                AuthorityScope::AllActions => covers(entries, allowed, host::host_view(h)),
                AuthorityScope::Selected(picked) => {
                    &&& picked == host::host_action(policy, tape, h)
                    &&& match picked {
                        Some(action) => lists(entries, action),
                        None => entries.len() == 0,
                    }
                }
            }
            &&& forall|i: int| 0 <= i < entries.len() ==> ({
                let entry = #[trigger] entries[i];
                &&& allowed(host::host_view(h), entry.action)
                &&& checked_entry(graph, left_table, right_table, l, r, h, width, d, entry)
            })
        })
}

pub proof fn selected_survival<L, R, C, A, H, E>(graph: Graph<L, R, A, H, E>,
    left_table: silent::Table<L, A, H, E>, right_table: silent::Table<R, A, H, E>,
    allowed: Authority<A, H>, policy: host::Policy<C, A, H>, tape: C,
    left: L, right: R, h: host::History<A, H, E>, width: nat, depth: nat,
)
    requires width > 0, normalized(left_table, width), normalized(right_table, width),
        certified(graph, left_table, right_table, allowed, policy, tape, width), host::lawful(policy, tape, allowed),
    ensures ({
        let l = silent::world(left_table, policy, tape);
        let r = silent::world(right_table, policy, tape);
        let stop = host::stop(policy, tape);
        reserve(graph, left, right, h, width, depth) <=
            (law::volume(width, depth) - law::charge(paired::couple(l, r), left, right, stop, h, width, depth)) as nat
    }),
    decreases depth,
{
    let l = silent::world(left_table, policy, tape);
    let r = silent::world(right_table, policy, tape);
    let stop = host::stop(policy, tape);
    let pairs = paired::couple(l, r);
    let record = graph(left, right, h, depth);
    if depth == 0 || record.is_none() { return; }
    let (scope, entries) = record.unwrap();
    assert(minimum(entries) <= law::volume(width, depth));
    if let Some(action) = host::host_action(policy, tape, h) {
        let view = host::host_view(h);
        assert(policy(tape, view) == Some(action));
        assert(allowed(view, action));
        match scope {
            AuthorityScope::AllActions => {
                assert(covers(entries, allowed, view));
                assert(lists(entries, action));
            }
            AuthorityScope::Selected(picked) => {
                assert(picked == Some(action));
                assert(lists(entries, action));
            }
        }
        let i = choose|i: int| 0 <= i < entries.len() && (#[trigger] entries[i]).action == action;
        let entry = entries[i];
        minimum_below_selected(entries, i);
        assert(checked_entry(graph, left_table, right_table, left, right, h, width, depth, entry));
        selected_original(left_table, policy, tape, left, h, action);
        selected_original(right_table, policy, tape, right, h, action);
        normalized_world(left_table, policy, tape, width);
        normalized_world(right_table, policy, tape, width);
        let k = (depth - 1) as nat;
        assert forall|j: int| 0 <= j < entry.claims.len() implies
            credit::sound(l(left, h), r(right, h), pairs, stop, h, width, k, #[trigger] entry.claims[j]) by {
            let c = entry.claims[j];
            selected_survival(graph, left_table, right_table, allowed, policy, tape,
                c.left, c.right, h.push(c.row), width, k);
        }
        credit::original_action_credit(l, r, left, right, entry.claims, stop, h, width, k);
    }
}

pub proof fn uncovered_scope_has_zero_reserve<L, R, A, H, E>(graph: Graph<L, R, A, H, E>,
    left: L, right: R, h: host::History<A, H, E>, width: nat, depth: nat,
)
    requires depth > 0, graph(left, right, h, depth).is_none(),
    ensures reserve(graph, left, right, h, width, depth) == 0,
{}

pub proof fn certified_stop_keeps_full_volume<L, R, C, A, H, E>(graph: Graph<L, R, A, H, E>,
    left_table: silent::Table<L, A, H, E>, right_table: silent::Table<R, A, H, E>,
    allowed: Authority<A, H>, policy: host::Policy<C, A, H>, tape: C,
    left: L, right: R, h: host::History<A, H, E>, width: nat, depth: nat,
)
    requires 0 < depth, certified(graph, left_table, right_table, allowed, policy, tape, width),
        graph(left, right, h, depth) == Some((AuthorityScope::Selected(None), Seq::empty())),
    ensures ({
        let l = silent::world(left_table, policy, tape);
        let r = silent::world(right_table, policy, tape);
        &&& host::host_action(policy, tape, h).is_none()
        &&& law::charge(paired::couple(l, r), left, right, host::stop(policy, tape), h, width, depth) == 0
        &&& reserve(graph, left, right, h, width, depth) == law::volume(width, depth)
    }),
{}

pub proof fn original_ballots<L, R, C, A, H, E>(graph: Graph<L, R, A, H, E>,
    left_table: silent::Table<L, A, H, E>, right_table: silent::Table<R, A, H, E>,
    allowed: Authority<A, H>, policy: host::Policy<C, A, H>, tape: C, test: host::Test<C, A, H, E>,
    left_missing: law::Missing<L, host::Round<A, H, E>>,
    right_missing: law::Missing<R, host::Round<A, H, E>>,
    left: L, right: R, h: host::History<A, H, E>, width: nat, depth: nat,
)
    requires width > 0, normalized(left_table, width), normalized(right_table, width),
        certified(graph, left_table, right_table, allowed, policy, tape, width), host::lawful(policy, tape, allowed),
    ensures ({
        let l = silent::world(left_table, policy, tape);
        let r = silent::world(right_table, policy, tape);
        let stop = host::stop(policy, tape);
        let ballot = |h| test(tape, h);
        let a = tape_law::tally(width, depth, |t: tape_law::Tape|
            tape_law::run(l, left, h, stop, ballot, left_missing, t));
        let b = tape_law::tally(width, depth, |t: tape_law::Tape|
            tape_law::run(r, right, h, stop, ballot, right_missing, t));
        let kept = reserve(graph, left, right, h, width, depth);
        let total = law::volume(width, depth);
        &&& a + kept <= b + total
        &&& b + kept <= a + total
    }),
{
    selected_survival(graph, left_table, right_table, allowed, policy, tape, left, right, h, width, depth);
    normalized_world(left_table, policy, tape, width);
    normalized_world(right_table, policy, tape, width);
    let l = silent::world(left_table, policy, tape);
    let r = silent::world(right_table, policy, tape);
    let stop = host::stop(policy, tape);
    let ballot = |h| test(tape, h);
    paired::compare(l, r, left, right, stop, ballot, left_missing, right_missing, h, width, depth);
    tape_law::independent(l, left, h, stop, ballot, left_missing, width, depth);
    tape_law::independent(r, right, h, stop, ballot, right_missing, width, depth);
}

} // verus!
