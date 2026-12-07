//! Replay a finite terminal certificate against the original optional-ticket packet machine.
use crate::{adaptive_law as law, envelope as host, machine as m, packet_chunks as chunks,
    silent_stop as silent, tape_law, typed_application as typed};
use vstd::prelude::*;

verus! {

pub struct Step<M, A, H, E> {
    pub action: A,
    pub ticket: nat,
    pub successor: M,
    pub reply: Option<host::Reply<H, E>>,
    pub steps: nat,
}

#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(H)]
#[verifier::reject_recursive_types(E)]
pub struct Source<S, M, A, H, E> {
    pub table: silent::Table<M, A, H, E>,
    pub guide: silent::Guide<S, M, A, H, E>,
    pub missing: law::Missing<M, host::Round<A, H, E>>,
    pub committed: spec_fn(M, host::History<A, H, E>, A, M, host::Reply<H, E>) -> bool,
}

pub struct Endpoint<M, A, H, E> {
    pub model: M,
    pub history: host::History<A, H, E>,
}

pub open spec fn row<M, A, H, E>(step: Step<M, A, H, E>, reply: host::Reply<H, E>) -> host::Round<A, H, E> {
    host::Round { action: step.action, reply }
}

pub open spec fn endpoint<M, A, H, E>(model: M, history: host::History<A, H, E>,
    trace: Seq<Step<M, A, H, E>>,
) -> Endpoint<M, A, H, E>
    decreases trace.len(),
{
    if trace.len() == 0 {
        Endpoint { model, history }
    } else {
        let step = trace.first();
        match step.reply {
            Some(reply) => endpoint(step.successor, history.push(row(step, reply)), trace.skip(1)),
            None => Endpoint { model: step.successor, history },
        }
    }
}

pub open spec fn matches_ticket<S, M, A, H, E>(source: Source<S, M, A, H, E>, model: M,
    history: host::History<A, H, E>, step: Step<M, A, H, E>, uniform_width: Option<nat>,
) -> bool {
    let tickets = (source.table)(model, history, step.action);
    let value = (step.successor, step.reply);
    &&& step.ticket < tickets.len()
    &&& tickets[step.ticket as int] == value
    &&& if let Some(width) = uniform_width {
        &&& tickets.len() == width
        &&& forall|i: int| 0 <= i < tickets.len() ==> #[trigger] tickets[i] == value
    } else { true }
}

pub open spec fn certified<S, M, C, A, H, E>(game: typed::Experiment<S, C, A, H, E>,
    source: Source<S, M, A, H, E>, channels: Seq<m::Channel>, tape: C, model: M,
    history: host::History<A, H, E>, depth: nat, trace: Seq<Step<M, A, H, E>>, uniform_width: Option<nat>,
) -> bool
    decreases trace.len(),
{
    let at = (source.guide.cursor)(model);
    let action = host::host_action(game.policy, tape, history);
    &&& (game.journal)(at.state.local) == history
    &&& if trace.len() == 0 {
        &&& depth == 0 || action.is_none()
        &&& silent::at_stop(game, at, tape, history)
    } else {
        let step = trace.first();
        let after = chunks::advance(channels, game.driver, at, step.steps);
        &&& depth > 0 && action == Some(step.action)
        &&& matches_ticket(source, model, history, step, uniform_width)
        &&& step.steps > 0 && step.steps == (source.guide.steps)(model, history, step.action)
        &&& (source.guide.cursor)(step.successor) == after && after.remaining + step.steps == at.remaining
        &&& (game.driver.choose)(at.state.local).is_some()
        &&& forall|i: nat| i < step.steps ==> (game.journal)(
            (#[trigger] chunks::advance(channels, game.driver, at, i)).state.local) == history
        &&& match step.reply {
            Some(reply) => {
                &&& (source.committed)(model, history, step.action, step.successor, reply)
                &&& certified(game, source, channels, tape, step.successor, history.push(row(step, reply)),
                    (depth - 1) as nat, trace.skip(1), uniform_width)
            }
            None => {
                &&& trace.len() == 1
                &&& (source.guide.licensed_stop)(model, history, step.action, step.successor)
                &&& silent::at_stop(game, after, tape, history)
                &&& (source.missing)(step.successor, history) == (game.test)(tape, history)
            }
        }
    }
}

pub proof fn first_outcome<S, M, C, A, H, E>(game: typed::Experiment<S, C, A, H, E>,
    source: Source<S, M, A, H, E>, channels: Seq<m::Channel>, tape: C, model: M,
    history: host::History<A, H, E>, depth: nat, trace: Seq<Step<M, A, H, E>>, uniform_width: Option<nat>,
)
    requires trace.len() > 0,
        certified(game, source, channels, tape, model, history, depth, trace, uniform_width),
    ensures ({
        let step = trace.first();
        let at = (source.guide.cursor)(model);
        let after = (source.guide.cursor)(step.successor);
        let tickets = (source.table)(model, history, step.action);
        &&& host::host_action(game.policy, tape, history) == Some(step.action)
        &&& step.ticket < tickets.len() && tickets[step.ticket as int] == (step.successor, step.reply)
        &&& after == chunks::advance(channels, game.driver, at, step.steps)
        &&& after.remaining + step.steps == at.remaining
        &&& forall|i: nat| i < step.steps ==> (game.journal)(
            (#[trigger] chunks::advance(channels, game.driver, at, i)).state.local) == history
        &&& match step.reply {
            Some(reply) => {
                &&& (source.committed)(model, history, step.action, step.successor, reply)
                &&& (game.journal)(after.state.local) == history.push(row(step, reply))
            }
            None => {
                &&& trace.len() == 1
                &&& (source.guide.licensed_stop)(model, history, step.action, step.successor)
                &&& silent::at_stop(game, after, tape, history)
            }
        }
    }),
{
    reveal_with_fuel(certified, 2);
}

pub proof fn exact_terminal<S, M, C, A, H, E>(game: typed::Experiment<S, C, A, H, E>,
    source: Source<S, M, A, H, E>, channels: Seq<m::Channel>, tape: C, model: M,
    history: host::History<A, H, E>, depth: nat, trace: Seq<Step<M, A, H, E>>, uniform_width: Option<nat>,
)
    requires certified(game, source, channels, tape, model, history, depth, trace, uniform_width),
    ensures ({
        let start = (source.guide.cursor)(model);
        let end = endpoint(model, history, trace);
        let at = (source.guide.cursor)(end.model);
        let final_local = m::run(channels, game.driver, start.state, start.remaining);
        &&& final_local == at.state.local
        &&& (game.journal)(final_local) == end.history
        &&& silent::at_stop(game, at, tape, end.history)
        &&& (game.driver.vote)(final_local) == (game.test)(tape, end.history)
    }),
    decreases trace.len(),
{
    let start = (source.guide.cursor)(model);
    if trace.len() > 0 {
        let step = trace.first();
        chunks::split(channels, game.driver, start, step.steps);
        if let Some(reply) = step.reply {
            exact_terminal(game, source, channels, tape, step.successor, history.push(row(step, reply)),
                (depth - 1) as nat, trace.skip(1), uniform_width);
        } else {
            reveal_with_fuel(m::run, 1);
        }
    } else {
        reveal_with_fuel(m::run, 1);
    }
}

pub open spec fn follows<M, A, H, E>(trace: Seq<Step<M, A, H, E>>, words: tape_law::Tape) -> bool {
    &&& trace.len() <= words.len()
    &&& forall|i: int| 0 <= i < trace.len() ==> (#[trigger] trace[i]).ticket == words[i]
}

pub proof fn original_ticket_ballot<S, M, C, A, H, E>(game: typed::Experiment<S, C, A, H, E>,
    source: Source<S, M, A, H, E>, channels: Seq<m::Channel>, tape: C, model: M,
    history: host::History<A, H, E>, trace: Seq<Step<M, A, H, E>>, words: tape_law::Tape, uniform_width: Option<nat>,
)
    requires follows(trace, words),
        certified(game, source, channels, tape, model, history, words.len(), trace, uniform_width),
    ensures ({
        let at = (source.guide.cursor)(model);
        let end = endpoint(model, history, trace);
        let original = tape_law::run(silent::world(source.table, game.policy, tape), model, history,
            host::stop(game.policy, tape), |h| (game.test)(tape, h), source.missing, words);
        &&& original == (game.test)(tape, end.history)
        &&& original == (game.driver.vote)(m::run(channels, game.driver, at.state, at.remaining))
    }),
    decreases trace.len(),
{
    let at = (source.guide.cursor)(model);
    exact_terminal(game, source, channels, tape, model, history, words.len(), trace, uniform_width);
    if trace.len() > 0 {
        let step = trace.first();
        assert(trace[0] == step && step.ticket == words[0]);
        silent::world_keeps_reply_or_absence(source.table, game.policy, tape, model, history,
            step.action, step.ticket as int);
        if let Some(reply) = step.reply {
            let suffix = trace.skip(1);
            let remaining = words.skip(1);
            assert forall|i: int| 0 <= i < suffix.len() implies (#[trigger] suffix[i]).ticket == remaining[i] by {
                assert(suffix[i] == trace[i + 1] && remaining[i] == words[i + 1]);
            }
            original_ticket_ballot(game, source, channels, tape, step.successor, history.push(row(step, reply)),
                suffix, remaining, uniform_width);
        }
    }
}

pub proof fn deterministic_coverage<S, M, C, A, H, E>(game: typed::Experiment<S, C, A, H, E>,
    source: Source<S, M, A, H, E>, channels: Seq<m::Channel>, tape: C, model: M,
    history: host::History<A, H, E>, depth: nat, trace: Seq<Step<M, A, H, E>>, width: nat,
)
    requires certified(game, source, channels, tape, model, history, depth, trace, Some(width)),
    ensures silent::covered(game, source.guide, source.table, source.missing, channels, tape,
        model, history, width, depth),
    decreases trace.len(),
{
    if trace.len() > 0 {
        let step = trace.first();
        let w = silent::world(source.table, game.policy, tape);
        assert(w(model, history).len() == width);
        let round = match step.reply { Some(reply) => Some(row(step, reply)), None => None };
        if let Some(reply) = step.reply {
            deterministic_coverage(game, source, channels, tape, step.successor, history.push(row(step, reply)),
                (depth - 1) as nat, trace.skip(1), width);
        }
        assert forall|i: int| 0 <= i < width implies #[trigger] w(model, history)[i] == (step.successor, round) by {
            silent::world_keeps_reply_or_absence(source.table, game.policy, tape, model, history, step.action, i);
            assert((source.table)(model, history, step.action)[i] == (step.successor, step.reply));
        }
    }
}

pub proof fn original_packet_ballot<S, M, C, A, H, E>(game: typed::Experiment<S, C, A, H, E>,
    source: Source<S, M, A, H, E>, channels: Seq<m::Channel>, tape: C, model: M,
    history: host::History<A, H, E>, depth: nat, trace: Seq<Step<M, A, H, E>>, width: nat,
)
    requires (source.guide.cursor)(model) == (chunks::Cursor {
        state: m::initial(game.initial, channels.len()), remaining: game.fuel }),
        certified(game, source, channels, tape, model, history, depth, trace, Some(width)),
    ensures ({
        let end = endpoint(model, history, trace);
        let final_local = m::run(channels, game.driver, m::initial(game.initial, channels.len()), game.fuel);
        let ballot = (game.test)(tape, end.history);
        let count = law::votes(silent::world(source.table, game.policy, tape), model,
            host::stop(game.policy, tape), |h| (game.test)(tape, h), source.missing, history, width, depth);
        &&& (game.journal)(final_local) == end.history
        &&& (game.driver.vote)(final_local) == ballot
        &&& count == if ballot { law::volume(width, depth) } else { 0nat }
    }),
{
    exact_terminal(game, source, channels, tape, model, history, depth, trace, Some(width));
    deterministic_coverage(game, source, channels, tape, model, history, depth, trace, width);
    silent::stopped_count(game, source.guide, source.table, source.missing, channels, tape, model, history, width, depth);
}

} // verus!
