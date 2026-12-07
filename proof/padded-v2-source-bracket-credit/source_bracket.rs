//! Credit definite, source-qualified timing replies in the original optional tables.
use crate::{adaptive_law as law, agreement, auxiliary as aux, direct_receive as direct,
    envelope as host, machine as m, optional_arm as arm, packet_chunks as chunks,
    optional_application as app, pair_credit as credit, prepending_terminal as terminal, rows,
    serial_timing as serial, silent_stop as silent, timing_session as timing, typed_application as typed, uniform};
use crate::raw_application::packet_rate as rate;
use confined_boundary::{effects::Hash, finite_oracle as f, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub open spec fn definite(w: agreement::Window, sample: u64) -> bool {
    agreement::permits(w, sample, true) != agreement::permits(w, sample, false)
}

pub open spec fn exact<H, E>(s: agreement::Sample<H, E>, reply: host::Reply<H, E>) -> bool {
    &&& agreement::describes(s.window, s.returned)
    &&& definite(s.window, s.now)
    &&& agreement::outcome(s, agreement::ready(s.returned, s.now)) == reply
}

pub proof fn classified<H, E>(s: agreement::Sample<H, E>, reply: host::Reply<H, E>)
    requires exact(s, reply),
    ensures forall|b: bool| #[trigger] agreement::permits(s.window, s.now, b) ==>
        agreement::outcome(s, b) == reply,
{}

pub type Reply<V> = host::Reply<timing::Public<V>, aux::Private>;

pub open spec fn wrapper_window(o: rows::Observation) -> agreement::Window {
    agreement::Window { earliest: o.entry, latest: match o.returned {
        Some(r) => Some(r.after),
        None => None,
    } }
}

pub open spec fn observed_return<V>(o: rows::Observation, reply: Reply<V>) -> agreement::Sample<timing::Public<V>, aux::Private>
    recommends o.returned.is_some(),
{
    agreement::Sample {
        now: o.sample, window: wrapper_window(o), returned: Some(o.returned.unwrap().after),
        pending: arbitrary(), done: reply,
    }
}

pub proof fn captured_return_is_definite<V>(cut: rows::Stopped, o: rows::Observation, reply: Reply<V>)
    requires cut.response == Some(o), rows::reached(cut, o), o.returned.is_some(),
        reply.host.timing == Some(o),
    ensures exact(observed_return(o, reply), reply),
        agreement::ready(observed_return(o, reply).returned, o.sample),
        !agreement::permits(wrapper_window(o), o.sample, false),
{}

pub proof fn pending_entry_alone_is_uncertain(cut: rows::Stopped, o: rows::Observation)
    requires cut.response == Some(o), rows::reached(cut, o), o.returned.is_none(),
    ensures !definite(wrapper_window(o), o.sample),
        agreement::permits(wrapper_window(o), o.sample, false),
        agreement::permits(wrapper_window(o), o.sample, true),
{}

pub proof fn deadline_before_qualified_earliest<H, E>(s: agreement::Sample<H, E>, reply: host::Reply<H, E>)
    requires s.now < s.window.earliest, agreement::describes(s.window, s.returned), s.pending == reply,
    ensures exact(s, reply), !agreement::ready(s.returned, s.now),
        !agreement::permits(s.window, s.now, true),
{}

// The same one-step transition used by the optional application, with a
// returned observation supplied by the exact direct receipt and permit.
pub proof fn selected_native_return<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, boundary: serial::Source<Q, V>,
    returns: direct::Source<Q, V>, terminal_source: terminal::Source<Q, V>,
    channels: Seq<m::Channel>, at: chunks::Cursor<serial::Session<B, C, G, K, Q, V>>, r: direct::Receipt,
)
    requires ({ let s = at.state.local;
        &&& at.remaining > 0
        &&& terminal::plan::<D, _, _, _, _, _, _, _, _>(p, terminal_source, s) == terminal::Plan::Delegate
        &&& direct::selected::<D, _, _, _, _, _, _, _, _>(p, returns, s) == Some(r)
        &&& direct::disclosed(p, s.timed, r) == Some(r.returned)
    }),
    ensures ({
        let s = at.state.local;
        let z = terminal::driver::<D, _, _, _, _, _, _, _, _>(p, boundary, returns, terminal_source);
        let after = chunks::advance(channels, z, at, 1);
        let row = after.state.local.timed.journal.last();
        &&& (p.policy)(p.native.tape, host::host_view(s.timed.journal)) == Some(row.action)
        &&& row.action == aux::Action::Packet(r.token.original.action)
        &&& after.state.local.timed.journal == s.timed.journal.push(row)
        &&& after.remaining + 1 == at.remaining
        &&& row.reply.host.timing == Some(r.returned)
        &&& row.reply.environment == seq![]
        &&& exact(observed_return(r.returned, row.reply), row.reply)
    }),
{
    let s = at.state.local;
    direct::one_local_return::<D, _, _, _, _, _, _, _, _>(p, boundary, returns, channels, at, r);
    terminal::delegates_other_cases::<D, _, _, _, _, _, _, _, _>(p, boundary, returns, terminal_source, s, m::Event::Local);
    let base = direct::driver::<D, _, _, _, _, _, _, _, _>(p, boundary, returns);
    let z = terminal::driver::<D, _, _, _, _, _, _, _, _>(p, boundary, returns, terminal_source);
    reveal_with_fuel(chunks::advance, 2);
    assert(chunks::advance(channels, z, at, 1) == chunks::advance(channels, base, at, 1));
    let row = chunks::advance(channels, z, at, 1).state.local.timed.journal.last();
    assert(direct::qualifies::<D, _, _, _, _, _, _, _, _>(p, s, r));
    captured_return_is_definite(r.cut, r.returned, row.reply);
}

// The existing attachment's claimed first append must be this reached row.
// Even a source-qualified completion cannot cover an absent original ticket.
pub proof fn first_append_identifies_original_ticket<S, M, C, A, H, E>(
    game: typed::Experiment<S, C, A, H, E>, guide: silent::Guide<S, M, A, H, E>,
    table: silent::Table<M, A, H, E>, missing: law::Missing<M, host::Round<A, H, E>>,
    channels: Seq<m::Channel>, tape: C, model: M, history: host::History<A, H, E>,
    width: nat, depth: nat, row: host::Round<A, H, E>, i: int,
)
    requires silent::covered(game, guide, table, missing, channels, tape, model, history, width, depth),
        depth > 0, 0 <= i < width, host::host_action(game.policy, tape, history) == Some(row.action),
        (game.journal)(chunks::advance(channels, game.driver, (guide.cursor)(model), 1).state.local) == history.push(row),
    ensures ({
        let original = table(model, history, row.action)[i];
        &&& (guide.steps)(model, history, row.action) == 1
        &&& original.1 == Some(row.reply)
        &&& (guide.cursor)(original.0) == chunks::advance(channels, game.driver, (guide.cursor)(model), 1)
    }),
{
    let at = (guide.cursor)(model);
    let after = chunks::advance(channels, game.driver, at, 1);
    let steps = (guide.steps)(model, history, row.action);
    if steps > 1 {
        assert((game.journal)(after.state.local) == history);
        assert(false);
    }
    assert(steps == 1);
    let tickets = silent::world(table, game.policy, tape)(model, history);
    assert(tickets.len() == width);
    assert(tickets.len() == table(model, history, row.action).len());
    silent::world_keeps_reply_or_absence(table, game.policy, tape, model, history, row.action, i);
    let ticket = tickets[i];
    assert((guide.cursor)(ticket.0) == after);
    match ticket.1 {
        Some(first) => {
            assert(silent::covered(game, guide, table, missing, channels, tape, ticket.0,
                history.push(first), width, (depth - 1) as nat));
            assert(history.push(first) == history.push(row));
            assert(history.push(first).last() == history.push(row).last());
        },
        None => {
            assert(silent::at_stop(game, after, tape, history));
            assert(false);
        },
    }
}

pub proof fn original_ticket_at_selected_native_return<D: Hash, P: Primitives, B, C, G, K, Q, V, Z, M>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, boundary: serial::Source<Q, V>,
    returns: direct::Source<Q, V>, terminal_source: terminal::Source<Q, V>, game: app::Game<B, C, G, K, Q, V, Z>,
    guide: silent::Guide<serial::Session<B, C, G, K, Q, V>, M, timing::Action<Q>, timing::Public<V>, aux::Private>,
    table: silent::Table<M, timing::Action<Q>, timing::Public<V>, aux::Private>,
    missing: law::Missing<M, timing::Round<Q, V>>, channels: Seq<m::Channel>,
    model: M, width: nat, depth: nat, index: int, receipt: direct::Receipt,
)
    requires ({
        let at = (guide.cursor)(model);
        let s = at.state.local;
        &&& game.driver == terminal::driver::<D, _, _, _, _, _, _, _, _>(p, boundary, returns, terminal_source)
        &&& game.policy == p.policy
        &&& forall|state: serial::Session<B, C, G, K, Q, V>| #[trigger] (game.journal)(state) == state.timed.journal
        &&& silent::covered(game, guide, table, missing, channels, p.native.tape, model, s.timed.journal, width, depth)
        &&& at.remaining > 0 && depth > 0 && 0 <= index < width
        &&& terminal::plan::<D, _, _, _, _, _, _, _, _>(p, terminal_source, s) == terminal::Plan::Delegate
        &&& direct::selected::<D, _, _, _, _, _, _, _, _>(p, returns, s) == Some(receipt)
        &&& direct::disclosed(p, s.timed, receipt) == Some(receipt.returned)
    }),
    ensures ({
        let at = (guide.cursor)(model);
        let history = at.state.local.timed.journal;
        let action = aux::Action::Packet(receipt.token.original.action);
        let after = chunks::advance(channels, game.driver, at, 1);
        let row = after.state.local.timed.journal.last();
        let ticket = table(model, history, action)[index];
        &&& row.action == action && ticket.1 == Some(row.reply) && (guide.cursor)(ticket.0) == after
        &&& exact(observed_return(receipt.returned, row.reply), row.reply)
    }),
{
    let at = (guide.cursor)(model);
    let history = at.state.local.timed.journal;
    selected_native_return::<D, _, _, _, _, _, _, _, _>(p, boundary, returns, terminal_source, channels, at, receipt);
    let after = chunks::advance(channels, game.driver, at, 1);
    let row = after.state.local.timed.journal.last();
    first_append_identifies_original_ticket(game, guide, table, missing, channels, p.native.tape, model,
        history, width, depth, row, index);
}

// Each original matching occurrence needs its own observation. Supplying a
// window alone never identifies a row, successor or observed payload.
pub type Sources<X, H, E> = spec_fn(X, int) -> Option<agreement::Sample<H, E>>;

pub open spec fn qualified_source<X, S, H, E>(row: X, tickets: Seq<(S, Option<host::Reply<H, E>>)>,
    reply: host::Reply<H, E>, sources: Sources<X, H, E>,
) -> bool {
    forall|i: int| 0 <= i < tickets.len() && (#[trigger] tickets[i]).1 == Some(reply) ==> ({
        let s = sources(row, i);
        s.is_some() && exact(s.unwrap(), reply)
    })
}

pub open spec fn qualified_claim<X, L, M, C, A, H, E>(a: arm::Arm<L, M, A, H, E>,
    x: X, map: rate::MapStart<X, L, M, C>, policy: host::Policy<C, A, H>,
    left: Sources<X, H, E>, right: Sources<X, H, E>, c: credit::Claim<L, M, host::Round<A, H, E>>,
) -> bool {
    let (l, r, tape) = map(x);
    let action = c.row.action;
    &&& host::host_action(policy, tape, a.history) == Some(action)
    &&& qualified_source(x, (a.left)(l, a.history, action), c.row.reply, left)
    &&& qualified_source(x, (a.right)(r, a.history, action), c.row.reply, right)
}

pub open spec fn filtered<X, L, M, C, A, H, E>(a: arm::Arm<L, M, A, H, E>,
    map: rate::MapStart<X, L, M, C>, policy: host::Policy<C, A, H>,
    left: Sources<X, H, E>, right: Sources<X, H, E>, claims: uniform::Claims<X, L, M, A, H, E>,
) -> uniform::Claims<X, L, M, A, H, E> {
    |x: X| claims(x).map_values(|c: credit::Claim<L, M, host::Round<A, H, E>>|
        if qualified_claim(a, x, map, policy, left, right, c) { c }
        else { credit::Claim { submitted: 0, ..c } })
}

pub proof fn uncertain_matching_ticket_charges_all<X, L, M, C, A, H, E>(a: arm::Arm<L, M, A, H, E>,
    x: X, map: rate::MapStart<X, L, M, C>, policy: host::Policy<C, A, H>,
    left: Sources<X, H, E>, right: Sources<X, H, E>, claims: uniform::Claims<X, L, M, A, H, E>,
    j: int, i: int, on_left: bool,
)
    requires 0 <= j < claims(x).len(), ({
        let c = claims(x)[j];
        let (l, r, _) = map(x);
        let source = if on_left { left(x, i) } else { right(x, i) };
        &&& if on_left {
            let ts = (a.left)(l, a.history, c.row.action);
            0 <= i < ts.len() && ts[i].1 == Some(c.row.reply)
        } else {
            let ts = (a.right)(r, a.history, c.row.action);
            0 <= i < ts.len() && ts[i].1 == Some(c.row.reply)
        }
        &&& source.is_none() || !definite(source.unwrap().window, source.unwrap().now)
    }),
    ensures filtered(a, map, policy, left, right, claims)(x)[j].submitted == 0,
{
    let c = claims(x)[j];
    let (l, r, _) = map(x);
    if qualified_claim(a, x, map, policy, left, right, c) {
        if on_left {
            assert((a.left)(l, a.history, c.row.action)[i].1 == Some(c.row.reply));
        } else {
            assert((a.right)(r, a.history, c.row.action)[i].1 == Some(c.row.reply));
        }
        assert(false);
    }
}

pub proof fn bracket_retention<X, L, M, C, A, H, E>(a: arm::Arm<L, M, A, H, E>,
    rows: f::Law<X>, map: rate::MapStart<X, L, M, C>, policy: host::Policy<C, A, H>,
    test: host::Test<C, A, H, E>, left: Sources<X, H, E>, right: Sources<X, H, E>,
    claims: uniform::Claims<X, L, M, A, H, E>,
)
    requires a.width > 0, arm::normalized(a.left, a.width), arm::normalized(a.right, a.width),
        forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 ==>
            uniform::qualified_credit(a, rows[i].0, map, policy, claims),
    ensures f::expectation(rows, |x: X| uniform::compact_root(a, x, map, policy,
        filtered(a, map, policy, left, right, claims))) <= arm::counts(a, rows, map, policy, test).retained,
{
    let reduced = filtered(a, map, policy, left, right, claims);
    assert forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 implies
        uniform::qualified_credit(a, rows[i].0, map, policy, reduced) by {
        let x = rows[i].0;
        let original = claims(x);
        let current = reduced(x);
        let (l, r, tape) = map(x);
        let left_world = crate::silent_stop::world(a.left, policy, tape);
        let right_world = crate::silent_stop::world(a.right, policy, tape);
        let pairs = crate::paired_law::couple(left_world, right_world);
        let stop = host::stop(policy, tape);
        if a.depth > 0 && !stop(a.history) {
            assert forall|j: int, k: int| 0 <= j < k < current.len() implies
                (#[trigger] current[j]).row != (#[trigger] current[k]).row by {
                assert(current[j].row == original[j].row && current[k].row == original[k].row);
            }
            assert forall|j: int| 0 <= j < current.len() implies credit::sound(
                left_world(l, a.history), right_world(r, a.history), pairs, stop, a.history,
                a.width, (a.depth - 1) as nat, #[trigger] current[j]) by {
                let c = current[j];
                assert(credit::sound(left_world(l, a.history), right_world(r, a.history), pairs, stop,
                    a.history, a.width, (a.depth - 1) as nat, original[j]));
                assert(c.row == original[j].row && c.left == original[j].left && c.right == original[j].right
                    && c.child == original[j].child && c.submitted <= original[j].submitted);
            }
        }
    }
    uniform::weighted_compact_retained(a, rows, map, policy, test, reduced);
}

} // verus!
