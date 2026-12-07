//! Couple the licensed native return metadata to the scored receive's one actual row.
use crate::{
    auxiliary as aux, causal, demand, envelope as host, invocation, machine as m,
    native_scored as native, ordinary, packet_chunks as chunks, raw_history,
    rows, session_application as cuts, successor,
};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub type Body<B, C, G, K, Q, V> = native::Body<B, C, G, K, Q, V>;
pub type State<B, C, G, K, Q, V> = native::State<Body<B, C, G, K, Q, V>>;
pub type Action<Q> = aux::Action<native::Request<Q>>;
pub type BaseRound<Q, V> = aux::Round<native::Request<Q>, native::Notice<V>>;

pub struct Public {
    pub packet: causal::Public,
    pub timing: rows::Observation,
}

pub type Round<Q> = host::Round<Action<Q>, Public, aux::Private>;
pub type Permit<Q, V> =
    spec_fn(native::View<Q, V>, causal::Action, rows::Observation) -> bool;

pub struct FusedCut<S, Q> {
    pub cursor: chunks::Cursor<S>,
    pub steps: nat,
    pub row: Round<Q>,
}

pub open spec fn fuse<Q, V>(row: BaseRound<Q, V>, observation: rows::Observation) -> Option<Round<Q>> {
    match (row.action, row.reply.host) {
        (aux::Action::Packet(_), aux::Public::Packet(packet)) => Some(host::Round {
            action: row.action,
            reply: host::Reply {
                host: Public { packet, timing: observation },
                environment: row.reply.environment,
            },
        }),
        _ => None,
    }
}

pub open spec fn project<Q, V>(row: Round<Q>) -> BaseRound<Q, V> {
    host::Round {
        action: row.action,
        reply: host::Reply {
            host: aux::Public::Packet(row.reply.host.packet),
            environment: row.reply.environment,
        },
    }
}

pub proof fn fused_fields<Q, V>(row: BaseRound<Q, V>, observation: rows::Observation)
    requires row.action is Packet, row.reply.host is Packet,
    ensures fuse(row, observation) matches Some(fused)
        && fused.reply.host.timing == observation && project::<Q, V>(fused) == row,
{}

pub open spec fn certified<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: native::Setup<P, B, C, G, K, Q, V, Z>, work: native::Work<Z, Q, V>,
    pace: native::Pace<Z, Q, V>, outer: native::Policy<Z, Q, V>,
    enter: native::Enter<K, Q, V>, finish: native::Return<K, Q, V>, permit: Permit<Q, V>,
    channels: Seq<m::Channel>, at: chunks::Cursor<State<B, C, G, K, Q, V>>,
) -> Option<FusedCut<State<B, C, G, K, Q, V>, Q>> {
    let s = at.state.local;
    let view = host::host_view(s.body.history);
    let z = native::driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish);
    let journal = |state: State<B, C, G, K, Q, V>| state.body.history;
    match native::plan::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish, s) {
        native::Plan::Return(frozen, next) => {
            let call = frozen.call;
            match finish(s.body.auxiliary, view, call.action, call.observation.request) {
                Some((state, _, observation)) if state == next && permit(view, call.action, observation) => {
                    let cut = cuts::scan(z, journal, channels, at);
                    match cut.row {
                        Some(row) if cut.steps == 1 && row.action == aux::Action::Packet(call.action) => {
                            match fuse(row, observation) {
                                Some(combined) => Some(FusedCut { cursor: cut.cursor, steps: cut.steps, row: combined }),
                                None => None,
                            }
                        },
                        _ => None,
                    }
                },
                _ => None,
            }
        },
        _ => None,
    }
}

pub proof fn authorized_return<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: native::Setup<P, B, C, G, K, Q, V, Z>, work: native::Work<Z, Q, V>,
    pace: native::Pace<Z, Q, V>, outer: native::Policy<Z, Q, V>,
    enter: native::Enter<K, Q, V>, finish: native::Return<K, Q, V>, permit: Permit<Q, V>,
    channels: Seq<m::Channel>, at: chunks::Cursor<State<B, C, G, K, Q, V>>,
    frozen: native::Frozen, stop: rows::Stopped, observation: rows::Observation, next: K,
)
    requires ({
        let s = at.state.local;
        let b = s.body;
        let view = host::host_view(b.history);
        let call = frozen.call;
        &&& at.remaining > 0 && s.outstanding == Some(frozen) && !b.broken && b.held.is_none()
        &&& outer(p.tape, view) == Some(aux::Action::Packet(call.action))
        &&& finish(b.auxiliary, view, call.action, call.observation.request) == Some((next, stop, observation))
        &&& invocation::releasable::<D, _, _, _, _>(native::frozen_setup(p.raw, b.raw, frozen),
                b.raw, call, stop, observation, true)
        &&& permit(view, call.action, observation)
    }),
    ensures ({
        let z = native::driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish);
        let after = chunks::advance(channels, z, at, 1);
        let call = frozen.call;
        let built = certified::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish, permit, channels, at);
        let original = after.state.local.body.raw.history.last();
        let journal = |s: State<B, C, G, K, Q, V>| s.body.history;
        &&& built matches Some(cut)
            && cut.cursor == after && cut.steps == 1 && cut.cursor.remaining + 1 == at.remaining
            && cut.row.action == aux::Action::Packet(call.action)
            && cut.row.reply.host.timing == observation
            && cut.row.reply.host.packet == causal::reply(Some(original)).host
            && cut.row.reply.environment == original.private && original.private == seq![]
            && after.state.local.body.history == at.state.local.body.history.push(project(cut.row))
            && cuts::scan(z, journal, channels, at) == (cuts::Cut {
                cursor: after, steps: 1, row: Some(project(cut.row)),
            })
            && (original.public matches raw_history::Event::Physical(physical)
                && physical.ticket == call.lane.ticket
                && physical.cut == successor::position(call.lane)
                && physical.demand == observation.request.demand
                && (observation.returned matches Some(ret)
                    && if ret.bytes.len() == 0 { physical.returned is Eof }
                    else { physical.returned matches demand::RawRow::Bytes(bytes) && bytes@ == ret.bytes }))
        &&& (z.vote)(after.state.local) == (p.test)(p.tape, after.state.local.body.history)
        &&& after.state.local.outstanding.is_none()
    }),
{
    native::frozen_receive_returns::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer,
        enter, finish, channels, at, frozen, stop, observation, next);
    let b = at.state.local.body;
    let call = frozen.call;
    let fed = native::frozen_setup(p.raw, b.raw, frozen);
    invocation::original_return::<D, _, _, _, _>(fed, b.raw, call, stop, observation, true);
    successor::count_and_kind(call.frame, call.lane, call.seen, observation);
}

pub proof fn no_timing_without_scope<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: native::Setup<P, B, C, G, K, Q, V, Z>, work: native::Work<Z, Q, V>,
    pace: native::Pace<Z, Q, V>, outer: native::Policy<Z, Q, V>,
    enter: native::Enter<K, Q, V>, finish: native::Return<K, Q, V>, permit: Permit<Q, V>,
    channels: Seq<m::Channel>, at: chunks::Cursor<State<B, C, G, K, Q, V>>,
)
    requires ({
        let s = at.state.local;
        let view = host::host_view(s.body.history);
        forall|action: causal::Action, result: rows::Observation| !#[trigger] permit(view, action, result)
    }),
    ensures certified::<D, _, _, _, _, _, _, _, _>(
        p, work, pace, outer, enter, finish, permit, channels, at).is_none(),
{}

} // verus!
