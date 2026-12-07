//! Relate actual silent stops to the original optional-ticket running law.
use crate::{adaptive_law as law, auxiliary as aux, direct_receive as direct, envelope as host,
    machine as m, packet_chunks as chunks, paired_law as paired, prepending_terminal as serial_stop,
    serial_timing as serial, tape_law, timing_session as timing, typed_application as typed};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub type Table<M, A, H, E> = spec_fn(M, host::History<A, H, E>, A) -> Seq<(M, Option<host::Reply<H, E>>)>;

pub open spec fn world<M, C, A, H, E>(table: Table<M, A, H, E>, policy: host::Policy<C, A, H>, tape: C)
    -> law::Tickets<M, host::Round<A, H, E>> {
    |state, history| {
        let action = host::host_action(policy, tape, history).unwrap_or(arbitrary::<A>());
        table(state, history, action).map(|_, ticket: (M, Option<host::Reply<H, E>>)|
            (ticket.0, match ticket.1 {
                Some(reply) => Some(host::Round { action, reply }),
                None => None,
            }))
    }
}

pub proof fn world_keeps_reply_or_absence<M, C, A, H, E>(table: Table<M, A, H, E>,
    policy: host::Policy<C, A, H>, tape: C, model: M, history: host::History<A, H, E>, a: A, i: int,
)
    requires host::host_action(policy, tape, history) == Some(a), 0 <= i < table(model, history, a).len(),
    ensures ({
        let original = table(model, history, a)[i];
        let linked = world(table, policy, tape)(model, history)[i];
        &&& linked.0 == original.0
        &&& linked.1 == match original.1 {
            Some(reply) => Some(host::Round { action: a, reply }),
            None => None,
        }
    }),
{}

#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(H)]
#[verifier::reject_recursive_types(E)]
pub struct Guide<S, M, A, H, E> {
    pub cursor: spec_fn(M) -> chunks::Cursor<S>,
    pub steps: spec_fn(M, host::History<A, H, E>, A) -> nat,
    // This premise identifies a reached source-authorized silent terminal,
    // rather than just an absent or unverifiable report.
    pub licensed_stop: spec_fn(M, host::History<A, H, E>, A, M) -> bool,
}

pub open spec fn at_stop<S, C, A, H, E>(game: typed::Experiment<S, C, A, H, E>,
    at: chunks::Cursor<S>, tape: C, history: host::History<A, H, E>,
) -> bool {
    &&& at.remaining == 0 || (game.driver.choose)(at.state.local).is_none()
    &&& (game.journal)(at.state.local) == history
    &&& (game.driver.vote)(at.state.local) == (game.test)(tape, history)
}

pub open spec fn covered<S, M, C, A, H, E>(game: typed::Experiment<S, C, A, H, E>,
    guide: Guide<S, M, A, H, E>, table: Table<M, A, H, E>, missing: law::Missing<M, host::Round<A, H, E>>,
    channels: Seq<m::Channel>, tape: C, model: M, history: host::History<A, H, E>, width: nat, depth: nat,
) -> bool
    decreases depth,
{
    let at = (guide.cursor)(model);
    let action = host::host_action(game.policy, tape, history);
    &&& (game.journal)(at.state.local) == history
    &&& if depth == 0 || action.is_none() {
        at_stop(game, at, tape, history)
    } else {
        let a = action.unwrap();
        let steps = (guide.steps)(model, history, a);
        let tickets = world(table, game.policy, tape)(model, history);
        let after = chunks::advance(channels, game.driver, at, steps);
        &&& (game.driver.choose)(at.state.local).is_some() && steps > 0
        &&& after.remaining + steps == at.remaining && tickets.len() == width
        &&& forall|i: nat| i < steps ==> (game.journal)(
            (#[trigger] chunks::advance(channels, game.driver, at, i)).state.local) == history
        &&& forall|i: int| 0 <= i < tickets.len() ==> ({
            let t = #[trigger] tickets[i];
            &&& (guide.cursor)(t.0) == after
            &&& match t.1 {
                Some(row) => covered(game, guide, table, missing, channels, tape, t.0,
                    history.push(row), width, (depth - 1) as nat),
                None => {
                    &&& (guide.licensed_stop)(model, history, a, t.0)
                    &&& at_stop(game, after, tape, history)
                    &&& missing(t.0, history) == (game.test)(tape, history)
                },
            }
        })
    }
}

pub proof fn absent_ticket_is_a_licensed_stop<S, M, C, A, H, E>(game: typed::Experiment<S, C, A, H, E>,
    guide: Guide<S, M, A, H, E>, table: Table<M, A, H, E>, missing: law::Missing<M, host::Round<A, H, E>>,
    channels: Seq<m::Channel>, tape: C, model: M, history: host::History<A, H, E>, width: nat, depth: nat,
    action: A, index: int,
)
    requires covered(game, guide, table, missing, channels, tape, model, history, width, depth),
        depth > 0, host::host_action(game.policy, tape, history) == Some(action), 0 <= index < width,
        world(table, game.policy, tape)(model, history)[index].1.is_none(),
    ensures ({
        let t = world(table, game.policy, tape)(model, history)[index];
        &&& (guide.licensed_stop)(model, history, action, t.0)
        &&& at_stop(game, (guide.cursor)(t.0), tape, history)
        &&& missing(t.0, history) == (game.test)(tape, history)
    }),
{}

proof fn sum_equal<T>(xs: Seq<T>, score: spec_fn(T) -> nat, unit: nat)
    requires forall|i: int| 0 <= i < xs.len() ==> #[trigger] score(xs[i]) == unit,
    ensures law::sum(xs, score) == xs.len() * unit,
    decreases xs.len(),
{
    if xs.len() > 0 {
        let prior = xs.drop_last();
        assert forall|i: int| 0 <= i < prior.len() implies #[trigger] score(prior[i]) == unit by {
            assert(prior[i] == xs[i]);
        }
        sum_equal(prior, score, unit);
        assert(xs.last() == xs[xs.len() - 1]);
        assert(prior.len() * unit + unit == xs.len() * unit) by(nonlinear_arith)
            requires prior.len() + 1 == xs.len();
    } else {
        assert(xs.len() * unit == 0) by(nonlinear_arith) requires xs.len() == 0;
    }
}

pub proof fn stopped_count<S, M, C, A, H, E>(game: typed::Experiment<S, C, A, H, E>,
    guide: Guide<S, M, A, H, E>, table: Table<M, A, H, E>, missing: law::Missing<M, host::Round<A, H, E>>,
    channels: Seq<m::Channel>, tape: C, model: M, history: host::History<A, H, E>, width: nat, depth: nat,
)
    requires covered(game, guide, table, missing, channels, tape, model, history, width, depth),
    ensures ({
        let at = (guide.cursor)(model);
        let count = law::votes(world(table, game.policy, tape), model, host::stop(game.policy, tape),
            |h| (game.test)(tape, h), missing, history, width, depth);
        let final_state = m::run(channels, game.driver, at.state, at.remaining);
        count == if (game.driver.vote)(final_state) { law::volume(width, depth) } else { 0nat }
    }),
    decreases depth,
{
    let at = (guide.cursor)(model);
    let action = host::host_action(game.policy, tape, history);
    let w = world(table, game.policy, tape);
    let stop = host::stop(game.policy, tape);
    let test = |h| (game.test)(tape, h);
    if depth > 0 && action.is_some() {
        let k = (depth - 1) as nat;
        let steps = (guide.steps)(model, history, action.unwrap());
        let tickets = w(model, history);
        let after = chunks::advance(channels, game.driver, at, steps);
        chunks::split(channels, game.driver, at, steps);
        let bit = (game.driver.vote)(m::run(channels, game.driver, after.state, after.remaining));
        let unit = if bit { law::volume(width, k) } else { 0nat };
        let score = law::ballot(w, stop, test, missing, history, width, k);
        assert forall|i: int| 0 <= i < tickets.len() implies #[trigger] score(tickets[i]) == unit by {
            let t = tickets[i];
            assert((guide.cursor)(t.0) == after);
            if let Some(row) = t.1 {
                stopped_count(game, guide, table, missing, channels, tape, t.0, history.push(row), width, k);
            } else {
                assert(at_stop(game, after, tape, history));
                reveal_with_fuel(m::run, 1);
            }
        }
        sum_equal(tickets, score, unit);
        assert(width * unit == if bit { law::volume(width, depth) } else { 0nat }) by(nonlinear_arith)
            requires law::volume(width, depth) == width * law::volume(width, k),
                unit == if bit { law::volume(width, k) } else { 0nat };
    } else {
        reveal_with_fuel(m::run, 1);
    }
}

pub proof fn original_tapes_match_packet<S, M, C, A, H, E>(game: typed::Experiment<S, C, A, H, E>,
    guide: Guide<S, M, A, H, E>, table: Table<M, A, H, E>, missing: law::Missing<M, host::Round<A, H, E>>,
    channels: Seq<m::Channel>, tape: C, model: M, history: host::History<A, H, E>, width: nat, depth: nat,
)
    requires covered(game, guide, table, missing, channels, tape, model, history, width, depth),
        forall|m: M, h: host::History<A, H, E>| #[trigger] world(table, game.policy, tape)(m, h).len() == width,
    ensures ({
        let at = (guide.cursor)(model);
        let run = |words: tape_law::Tape| tape_law::run(world(table, game.policy, tape), model, history,
            host::stop(game.policy, tape), |h| (game.test)(tape, h), missing, words);
        let final_state = m::run(channels, game.driver, at.state, at.remaining);
        tape_law::tally(width, depth, run)
            == if (game.driver.vote)(final_state) { law::volume(width, depth) } else { 0nat }
    }),
{
    tape_law::independent(world(table, game.policy, tape), model, history, host::stop(game.policy, tape),
        |h| (game.test)(tape, h), missing, width, depth);
    stopped_count(game, guide, table, missing, channels, tape, model, history, width, depth);
}

pub proof fn exterior_comparison<S, L, M, C, A, H, E>(game: typed::Experiment<S, C, A, H, E>,
    guide: Guide<S, M, A, H, E>, left_table: Table<L, A, H, E>, right_table: Table<M, A, H, E>,
    left_missing: law::Missing<L, host::Round<A, H, E>>, right_missing: law::Missing<M, host::Round<A, H, E>>,
    channels: Seq<m::Channel>, tape: C, left: L, model: M, history: host::History<A, H, E>, width: nat, depth: nat,
)
    requires width > 0, covered(game, guide, right_table, right_missing, channels, tape, model, history, width, depth),
        forall|s: L, h: host::History<A, H, E>| #[trigger] world(left_table, game.policy, tape)(s, h).len() == width,
        forall|s: M, h: host::History<A, H, E>| #[trigger] world(right_table, game.policy, tape)(s, h).len() == width,
    ensures ({
        let at = (guide.cursor)(model);
        let l = world(left_table, game.policy, tape);
        let r = world(right_table, game.policy, tape);
        let stop = host::stop(game.policy, tape);
        let outer = law::votes(l, left, stop, |h| (game.test)(tape, h), left_missing, history, width, depth);
        let vote = (game.driver.vote)(m::run(channels, game.driver, at.state, at.remaining));
        let packet = if vote { law::volume(width, depth) } else { 0nat };
        let loss = law::charge(paired::couple(l, r), left, model, stop, history, width, depth);
        &&& outer <= packet + loss && packet <= outer + loss && loss <= law::volume(width, depth)
    }),
{
    let l = world(left_table, game.policy, tape);
    let r = world(right_table, game.policy, tape);
    paired::compare(l, r, left, model, host::stop(game.policy, tape), |h| (game.test)(tape, h),
        left_missing, right_missing, history, width, depth);
    stopped_count(game, guide, right_table, right_missing, channels, tape, model, history, width, depth);
}

pub proof fn live_journal_certificate_requires_a_reply<S, M, C, A, H, E>(
    game: typed::Experiment<S, C, A, H, E>, guide: chunks::Guide<S, M, A, H, E>,
    channels: Seq<m::Channel>, tape: C, model: M, history: host::History<A, H, E>, depth: nat, action: A,
)
    requires ({
        let at = (guide.cursor)(model);
        let after = chunks::advance(channels, game.driver, at, 1);
        &&& depth > 0 && host::host_action(game.policy, tape, history) == Some(action)
        &&& at.remaining > 0 && (game.driver.choose)(at.state.local).is_some()
        &&& at_stop(game, after, tape, history)
    }),
    ensures !typed::journal_cuts(game, guide, channels, tape, model, history, depth),
{
    if typed::journal_cuts(game, guide, channels, tape, model, history, depth) {
        typed::first_return(game, guide, channels, tape, model, history, depth, action);
        let at = (guide.cursor)(model);
        let after = chunks::advance(channels, game.driver, at, 1);
        let steps = (guide.steps)(model, history, action);
        reveal_with_fuel(chunks::advance, 2);
        assert(chunks::advance(channels, game.driver, at, steps) == after);
        assert(false);
    }
}

pub proof fn serial_latch_is_a_stopped_cursor<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, boundary: serial::Source<Q, V>, returns: direct::Source<Q, V>,
    terminal: serial_stop::Source<Q, V>, channels: Seq<m::Channel>, at: chunks::Cursor<serial::Session<B, C, G, K, Q, V>>,
    receipt: serial_stop::Receipt, game: typed::Experiment<serial::Session<B, C, G, K, Q, V>,
        Z, timing::Action<Q>, timing::Public<V>, aux::Private>,
)
    requires at.remaining > 0,
        game.driver == serial_stop::driver::<D, _, _, _, _, _, _, _, _>(p, boundary, returns, terminal),
        game.journal == (|s: serial::Session<B, C, G, K, Q, V>| s.timed.journal), game.test == p.test,
        serial_stop::plan::<D, _, _, _, _, _, _, _, _>(p, terminal, at.state.local) == serial_stop::Plan::Retire(receipt),
    ensures ({
        let reached = chunks::advance(channels, game.driver, at, 1);
        &&& at_stop(game, reached, p.native.tape, at.state.local.timed.journal)
        &&& reached.remaining + 1 == at.remaining
        &&& reached.state.local.timed == at.state.local.timed
    }),
{
    serial_stop::silent_failure_keeps_reached_score::<D, _, _, _, _, _, _, _, _>(p, boundary, returns, terminal,
        channels, at.state, receipt, at.remaining);
    reveal_with_fuel(chunks::advance, 2);
}

} // verus!
