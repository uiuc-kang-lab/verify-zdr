//! Record an actual receive that completed between two observed serial cuts.
use crate::{auxiliary as aux, causal, envelope as host, feed, hybrid, machine as m,
    native_scored as native, ordinary, packet_chunks as chunks, raw_driver as raw, raw_history,
    rows, scored, serial, serial_timing as gate, successor, timing_session as timing,
    typed_application as typed, wire_port::Read};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub struct Receipt {
    pub token: gate::Token,
    pub prefix: Seq<u8>,
    pub cut: rows::Stopped,
    pub returned: rows::Observation,
}

pub type Source<Q, V> = spec_fn(gate::Gate, host::HostView<timing::Action<Q>, timing::Public<V>>) -> Option<Receipt>;

pub open spec fn fed<P: Primitives, B, C, G, K, Q, V, Z>(p: timing::Setup<P, B, C, G, K, Q, V, Z>,
    s: timing::Session<B, C, G, K, Q, V>, action: causal::Action,
) -> ordinary::Setup<P, B, C, G> {
    let b = s.base.inner.body;
    feed::install(p.native.raw, feed::key(b.raw.history), action, (p.work)(p.native.tape, host::host_view(b.history), action))
}

pub open spec fn qualifies<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, s: gate::Session<B, C, G, K, Q, V>, r: Receipt,
) -> bool {
    let token = r.token;
    let action = token.original.action;
    let b = s.timed.base.inner.body;
    let local = fed(p, s.timed, action);
    let state = ordinary::raw(local, b.raw, b.raw.src);
    let cfg = ordinary::unit::<D, _, _, _, _>(local, b.raw, b.raw.src, m::Command::Local);
    &&& timing::coherent(s.timed) && s.gate.mode == serial::Mode::Open && s.gate.pending.is_none()
    &&& s.timed.base.inner.outstanding.is_none() && b.held.is_none() && !b.broken
    &&& timing::selected(p, s.timed) == Some(aux::Action::Packet(action))
    &&& token == serial::original(s.gate, token.original)
    &&& token.address == token.original.request.address && gate::later_native_request(s.gate, token)
    &&& r.returned.request == token.original.request && r.cut.response == Some(r.returned)
    &&& rows::reached(r.cut, r.returned) && r.returned.returned.is_some()
    &&& (r.returned.returned.unwrap().bytes.len() > 0 ==> raw::vector(r.returned.returned.unwrap().bytes).is_some())
    &&& feed::eligible(p.native.raw, b.raw, action)
    &&& (action.choice matches raw_history::Choice::Receive(k) && {
        let lane = state.lanes[k.socket as int];
        &&& raw::raw_ready(cfg, state, k)
        &&& successor::agreed(raw::frame(state, k), lane, r.prefix, r.returned)
        &&& raw::measure(cfg, state, k) == successor::geometry(r.returned).unwrap()
    })
}

pub open spec fn selected<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, source: Source<Q, V>, s: gate::Session<B, C, G, K, Q, V>,
) -> Option<Receipt> {
    if s.gate.mode == serial::Mode::Open && s.gate.pending.is_none() && s.timed.base.inner.outstanding.is_none() {
        match source(s.gate, host::host_view(s.timed.journal)) {
            Some(receipt) if qualifies::<D, _, _, _, _, _, _, _, _>(p, s, receipt) => Some(receipt),
            _ => None,
        }
    } else { None }
}

pub open spec fn commit(g: gate::Gate, receipt: Receipt) -> gate::Gate {
    let token = receipt.token;
    let called = serial::step(g, serial::Input::Admit(token.address, token.original), true);
    serial::step(called, serial::Input::Commit(token, serial::Outcome::Success(receipt.returned)), true)
}

pub open spec fn disclosed<P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, s: timing::Session<B, C, G, K, Q, V>, r: Receipt,
) -> Option<rows::Observation> {
    if (p.permit)(host::host_view(s.base.inner.body.history), r.token.original.action, r.returned) {
        Some(r.returned)
    } else { None }
}

pub open spec fn driver<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, boundary: gate::Source<Q, V>, source: Source<Q, V>,
) -> m::Driver<gate::Session<B, C, G, K, Q, V>> {
    let base = gate::driver::<D, _, _, _, _, _, _, _, _>(p, boundary);
    m::Driver {
        choose: |s: gate::Session<B, C, G, K, Q, V>| {
            match selected::<D, _, _, _, _, _, _, _, _>(p, source, s) {
                Some(_) => (timing::underlying::<D, _, _, _, _, _, _, _, _>(p, s.timed).choose)(s.timed.base),
                None => (base.choose)(s),
            }
        },
        receive: |s: gate::Session<B, C, G, K, Q, V>, event| {
            match selected::<D, _, _, _, _, _, _, _, _>(p, source, s) {
                Some(r) if event is Local => {
                    let original = timing::underlying::<D, _, _, _, _, _, _, _, _>(p, s.timed);
                    let next = (original.receive)(s.timed.base, event);
                    gate::State { timed: timing::lift(s.timed, next, timing::selected(p, s.timed), disclosed(p, s.timed, r)),
                        gate: commit(s.gate, r) }
                },
                Some(_) => s,
                None => (base.receive)(s, event),
            }
        },
        vote: base.vote,
    }
}

pub open spec fn experiment<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, boundary: gate::Source<Q, V>, source: Source<Q, V>,
    roster: hybrid::Roster, body: native::Body<B, C, G, K, Q, V>, epoch: nat, address: nat, fuel: nat,
) -> typed::Experiment<gate::Session<B, C, G, K, Q, V>, Z, timing::Action<Q>, timing::Public<V>, aux::Private> {
    typed::Experiment { driver: driver::<D, _, _, _, _, _, _, _, _>(p, boundary, source),
        ..gate::experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, roster, body, epoch, address, fuel) }
}

pub proof fn exact_original_receive<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, s: gate::Session<B, C, G, K, Q, V>, r: Receipt, k: Read,
)
    requires qualifies::<D, _, _, _, _, _, _, _, _>(p, s, r), r.token.original.action.choice == raw_history::Choice::Receive(k),
    ensures ({
        let b = s.timed.base.inner.body;
        let action = r.token.original.action;
        let local = fed(p, s.timed, action);
        let state = ordinary::raw(local, b.raw, b.raw.src);
        let lane = state.lanes[k.socket as int];
        let frame = raw::frame(state, k);
        let next = ordinary::take::<D, _, _, _, _>(local, b.raw, m::Event::Local);
        &&& ordinary::command(local, b.raw) == Some(m::Command::Local)
        &&& next.history == b.raw.history.push(raw_history::row(action.signal, successor::physical(frame, lane, r.returned).unwrap()))
        &&& next.history.last().private == seq![]
        &&& next.lanes == b.raw.lanes.update(k.socket as int, successor::lane_after(lane, r.returned))
        &&& next.tape == b.raw.tape.skip(1) && next.bank == b.raw.bank && next.problem == b.raw.problem
        &&& next.held.is_none()
    }),
{
    let action = r.token.original.action;
    let b = s.timed.base.inner.body;
    let work = (p.work)(p.native.tape, host::host_view(b.history), action);
    let local = fed(p, s.timed, action);
    let state = ordinary::raw(local, b.raw, b.raw.src);
    let cfg = ordinary::unit::<D, _, _, _, _>(local, b.raw, b.raw.src, m::Command::Local);
    let lane = state.lanes[k.socket as int];
    let frame = raw::frame(state, k);
    feed::input_and_choice(p.native.raw, b.raw, action, work);
    let input = ordinary::choice(local, b.raw).unwrap().0;
    assert(raw_history::turn(raw::lift(cfg.observer), state.history).0
        == Some((input, action.signal, raw_history::Choice::Receive(k))));
    successor::original_receive(cfg, state, input, action.signal, frame, lane, r.prefix, r.returned);
}

pub proof fn one_local_return<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, boundary: gate::Source<Q, V>, source: Source<Q, V>,
    channels: Seq<m::Channel>, at: chunks::Cursor<gate::Session<B, C, G, K, Q, V>>, r: Receipt,
)
    requires at.remaining > 0, selected::<D, _, _, _, _, _, _, _, _>(p, source, at.state.local) == Some(r),
    ensures ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, boundary, source);
        let s = at.state.local;
        let after = chunks::advance(channels, z, at, 1);
        let local = after.state.local;
        let act = r.token.original.action;
        let next = local.timed.base.inner.body.raw;
        let row = local.timed.journal.last();
        &&& (z.choose)(s) == Some(m::Command::Local) && after.remaining + 1 == at.remaining
        &&& local.timed.journal == s.timed.journal.push(row)
        &&& timing::coherent(local.timed)
        &&& row.action == aux::Action::Packet(act) && row.reply.host.timing == disclosed(p, s.timed, r)
        &&& row.reply.host.base == aux::Public::Packet(causal::reply(Some(next.history.last())).host)
        &&& row.reply.environment == next.history.last().private && row.reply.environment == seq![]
        &&& forall|i: nat| i < 1 ==> (#[trigger] chunks::advance(channels, z, at, i)).state.local.timed.journal == s.timed.journal
        &&& local.timed.base.inner.outstanding.is_none() && local.timed.base.last_sample.is_none()
        &&& local.gate.mode == serial::Mode::Open && local.gate.pending.is_none()
        &&& local.gate.completed == s.gate.completed.push(serial::Completed { token: r.token,
            outcome: serial::Outcome::Success(r.returned) })
        &&& after.state.phases == at.state.phases
        &&& (z.vote)(local) == (p.test)(p.native.tape, local.timed.journal)
    }),
{
    let s = at.state.local;
    let b = s.timed.base.inner.body;
    let act = r.token.original.action;
    let k = act.choice->Receive_0;
    exact_original_receive::<D, _, _, _, _, _, _, _, _>(p, s, r, k);
    let scoped = timing::scoped(p.native, Some(aux::Action::Packet(act)));
    let outer = timing::fixed::<Z, Q, V>(Some(aux::Action::Packet(act)));
    let finish = crate::repoll::limit_return(p.finish, s.timed.base.last_sample);
    let raw = ordinary::take::<D, _, _, _, _>(fed(p, s.timed, act), b.raw, m::Event::Local);
    let expected = scored::packet_row::<native::Request<Q>, native::Notice<V>>(act, causal::reply(Some(raw.history.last())));
    native::ordinary_selection::<D, _, _, _, _, _, _, _, _>(scoped, p.work, p.pace, outer,
        p.enter, finish, s.timed.base.inner, m::Event::Local);
    crate::repoll::delegates_exactly::<D, _, _, _, _, _, _, _, _>(scoped, p.work, p.pace, outer,
        p.enter, p.finish, p.poll, s.timed.base, m::Event::Local);
    feed::input_and_choice(p.native.raw, b.raw, act, (p.work)(p.native.tape, host::host_view(b.history), act));
    assert(raw.history.len() == b.raw.history.len() + 1);
    let original = timing::underlying::<D, _, _, _, _, _, _, _, _>(p, s.timed);
    let next = (original.receive)(s.timed.base, m::Event::Local);
    assert(next.inner.body.history == b.history.push(expected));
    assert(next.inner.body.history.last() == expected);
    timing::strip_append(s.timed.journal, expected, disclosed(p, s.timed, r));
    reveal_with_fuel(chunks::advance, 2);
    let z = driver::<D, _, _, _, _, _, _, _, _>(p, boundary, source);
    let after = chunks::advance(channels, z, at, 1);
    assert(after.state.local.timed.journal.len() == s.timed.journal.len() + 1);
    assert(after.state.local.timed.journal.last() == timing::enrich(expected, disclosed(p, s.timed, r)));
}

pub proof fn no_timing_without_permit<P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, s: timing::Session<B, C, G, K, Q, V>, r: Receipt,
)
    requires !(p.permit)(host::host_view(s.base.inner.body.history), r.token.original.action, r.returned),
    ensures disclosed(p, s, r).is_none(),
{}

pub proof fn no_direct_receive_while_pending<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, source: Source<Q, V>, s: gate::Session<B, C, G, K, Q, V>,
)
    requires s.gate.mode != serial::Mode::Open || s.gate.pending.is_some() || s.timed.base.inner.outstanding.is_some(),
    ensures selected::<D, _, _, _, _, _, _, _, _>(p, source, s).is_none(),
{}

pub proof fn fresh_receive_has_no_ordinary_fallback<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, boundary: gate::Source<Q, V>, source: Source<Q, V>,
    s: gate::Session<B, C, G, K, Q, V>, action: causal::Action,
)
    requires s.gate.pending.is_none(), s.timed.base.inner.outstanding.is_none(),
        timing::selected(p, s.timed) == Some(aux::Action::Packet(action)), action.choice is Receive,
    ensures ({
        let base = gate::driver::<D, _, _, _, _, _, _, _, _>(p, boundary);
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, boundary, source);
        &&& (base.choose)(s).is_none()
        &&& selected::<D, _, _, _, _, _, _, _, _>(p, source, s).is_none() ==> (z.choose)(s).is_none()
    }),
{
    assert(gate::plan::<D, _, _, _, _, _, _, _, _>(p, boundary, s) == gate::Plan::Stop);
}

} // verus!
