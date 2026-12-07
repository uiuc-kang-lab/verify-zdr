//! Record a qualified terminal callback before the first pending observation.
use crate::{auxiliary as aux, causal, direct_receive as direct, envelope as host, feed, hybrid, machine as m,
    native_scored as native, ordinary, raw_driver as raw, raw_history, serial,
    serial_timing as gate, successor, timing_session as timing, typed_application as typed};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub enum Disclosure { Silent, Observable }

// The protected source has independently checked the original admitted
// callback and terminal commit. This carries no returned bytes or timestamp.
pub struct Receipt {
    pub token: gate::Token,
    pub prefix: Seq<u8>,
    pub failure: gate::Failure,
    pub disclosure: Disclosure,
}

pub type Source<Q, V> = spec_fn(gate::Gate, host::HostView<timing::Action<Q>, timing::Public<V>>) -> Option<Receipt>;

pub enum Plan { Delegate, Retire(Receipt), Unresolved }

pub open spec fn fresh<B, C, G, K, Q, V>(s: gate::Session<B, C, G, K, Q, V>) -> bool {
    s.gate.mode == serial::Mode::Open && s.gate.pending.is_none() && s.timed.base.inner.outstanding.is_none()
}

pub open spec fn qualifies<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, s: gate::Session<B, C, G, K, Q, V>, receipt: Receipt,
) -> bool {
    let token = receipt.token;
    let action = token.original.action;
    let request = token.original.request;
    let b = s.timed.base.inner.body;
    let local = direct::fed(p, s.timed, action);
    let raw = ordinary::raw(local, b.raw, b.raw.src);
    let cfg = ordinary::unit::<D, _, _, _, _>(local, b.raw, b.raw.src, m::Command::Local);
    &&& fresh(s) && timing::coherent(s.timed) && b.held.is_none() && !b.broken
    &&& timing::selected(p, s.timed) == Some(aux::Action::Packet(action))
    &&& token == serial::original(s.gate, token.original)
    &&& token.address == request.address && gate::later_native_request(s.gate, token)
    &&& feed::eligible(p.native.raw, b.raw, action)
    &&& (action.choice matches raw_history::Choice::Receive(k) && {
        let frame = raw::frame(raw, k);
        &&& request.call is RelayReceive && request.address == k.socket as nat
        &&& k.phase == 4 && (k.offset == 0 || k.offset == 4) && k.budget == successor::cap(k)
        &&& frame.len() == 61474 && frame.take(4) == seq![0u8, 0u8, 240u8, 30u8]
        &&& raw::raw_ready(cfg, raw, k) && request.demand == raw::ask(raw, k)
        &&& receipt.prefix == frame.take(raw::cut(raw, k) as int)
    })
}

pub open spec fn plan<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, source: Source<Q, V>, s: gate::Session<B, C, G, K, Q, V>,
) -> Plan {
    if fresh(s) {
        match source(s.gate, host::host_view(s.timed.journal)) {
            Some(r) if r.disclosure is Silent && qualifies::<D, _, _, _, _, _, _, _, _>(p, s, r) => Plan::Retire(r),
            Some(_) => Plan::Unresolved,
            None => Plan::Delegate,
        }
    } else { Plan::Delegate }
}

pub open spec fn coverage_admissible<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, source: Source<Q, V>, s: gate::Session<B, C, G, K, Q, V>,
) -> bool {
    !(plan::<D, _, _, _, _, _, _, _, _>(p, source, s) is Unresolved)
}

pub open spec fn retire(g: gate::Gate, r: Receipt) -> gate::Gate {
    let token = r.token;
    let admitted = serial::step(g, serial::Input::Admit(token.address, token.original), true);
    serial::step(admitted, serial::Input::Commit(token, gate::outcome(r.failure)), true)
}

pub open spec fn driver<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, boundary: gate::Source<Q, V>, returns: direct::Source<Q, V>,
    terminal: Source<Q, V>,
) -> m::Driver<gate::Session<B, C, G, K, Q, V>> {
    let base = direct::driver::<D, _, _, _, _, _, _, _, _>(p, boundary, returns);
    m::Driver {
        choose: |s: gate::Session<B, C, G, K, Q, V>| match plan::<D, _, _, _, _, _, _, _, _>(p, terminal, s) {
            Plan::Delegate => (base.choose)(s),
            Plan::Retire(_) => Some(m::Command::Local),
            Plan::Unresolved => None,
        },
        receive: |s: gate::Session<B, C, G, K, Q, V>, event| match plan::<D, _, _, _, _, _, _, _, _>(p, terminal, s) {
            Plan::Delegate => (base.receive)(s, event),
            Plan::Retire(r) if event is Local => gate::State { gate: retire(s.gate, r), ..s },
            _ => s,
        },
        vote: base.vote,
    }
}

pub open spec fn experiment<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, boundary: gate::Source<Q, V>, returns: direct::Source<Q, V>,
    terminal: Source<Q, V>, roster: hybrid::Roster, body: native::Body<B, C, G, K, Q, V>, epoch: nat, address: nat, fuel: nat,
) -> typed::Experiment<gate::Session<B, C, G, K, Q, V>, Z, timing::Action<Q>, timing::Public<V>, aux::Private> {
    typed::Experiment { driver: driver::<D, _, _, _, _, _, _, _, _>(p, boundary, returns, terminal),
        ..direct::experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, returns, roster, body, epoch, address, fuel) }
}

pub proof fn original_selected_receive<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, s: gate::Session<B, C, G, K, Q, V>, r: Receipt,
)
    requires qualifies::<D, _, _, _, _, _, _, _, _>(p, s, r),
    ensures ({
        let b = s.timed.base.inner.body;
        let action = r.token.original.action;
        let input = (p.native.raw.observer.env)(raw::full(b.raw.history)).0.unwrap().0;
        let local = direct::fed(p, s.timed, action);
        &&& ordinary::choice(local, b.raw) == Some((input, action.signal, action.choice))
        &&& causal::selected(local, b.raw) == Some(action)
        &&& action.choice is Receive
    }),
{
    let b = s.timed.base.inner.body;
    let action = r.token.original.action;
    feed::input_and_choice(p.native.raw, b.raw, action, (p.work)(p.native.tape, host::host_view(b.history), action));
}

pub proof fn silent_failure_keeps_reached_score<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, boundary: gate::Source<Q, V>, returns: direct::Source<Q, V>,
    terminal: Source<Q, V>, channels: Seq<m::Channel>, s: m::State<gate::Session<B, C, G, K, Q, V>>, r: Receipt, fuel: nat,
)
    requires fuel > 0, plan::<D, _, _, _, _, _, _, _, _>(p, terminal, s.local) == Plan::Retire(r),
    ensures ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, boundary, returns, terminal);
        let after = m::step(channels, z, s, m::Command::Local);
        &&& r.disclosure is Silent
        &&& s.local.gate.pending.is_none() && s.local.timed.base.inner.outstanding.is_none()
        &&& (z.choose)(s.local) == Some(m::Command::Local)
        &&& after.local.timed == s.local.timed && after.phases == s.phases
        &&& after.local.gate.mode == serial::Mode::Retired && after.local.gate.pending.is_none()
        &&& after.local.gate.completed == s.local.gate.completed.push(serial::Completed {
            token: r.token, outcome: gate::outcome(r.failure),
        })
        &&& (z.choose)(after.local).is_none()
        &&& m::run(channels, z, s, fuel) == after.local
        &&& (z.vote)(after.local) == (z.vote)(s.local)
    }),
{
    let z = driver::<D, _, _, _, _, _, _, _, _>(p, boundary, returns, terminal);
    let after = m::step(channels, z, s, m::Command::Local);
    gate::terminal_prevents_resume::<D, _, _, _, _, _, _, _, _>(p, boundary, after.local, m::Event::Local);
    reveal_with_fuel(m::run, 2);
}

pub proof fn observed_failure_remains_unresolved<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, boundary: gate::Source<Q, V>, returns: direct::Source<Q, V>,
    terminal: Source<Q, V>, s: gate::Session<B, C, G, K, Q, V>, r: Receipt, event: m::Event,
)
    requires fresh(s), r.disclosure is Observable, terminal(s.gate, host::host_view(s.timed.journal)) == Some(r),
    ensures ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, boundary, returns, terminal);
        &&& !coverage_admissible::<D, _, _, _, _, _, _, _, _>(p, terminal, s)
        &&& (z.choose)(s).is_none() && (z.receive)(s, event) == s
    }),
{}

pub proof fn wrong_address_is_unresolved<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, terminal: Source<Q, V>, s: gate::Session<B, C, G, K, Q, V>, r: Receipt,
)
    requires fresh(s), r.token.original.request.address != s.gate.address,
        terminal(s.gate, host::host_view(s.timed.journal)) == Some(r),
    ensures !coverage_admissible::<D, _, _, _, _, _, _, _, _>(p, terminal, s),
{}

pub proof fn delegates_other_cases<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, boundary: gate::Source<Q, V>, returns: direct::Source<Q, V>,
    terminal: Source<Q, V>, s: gate::Session<B, C, G, K, Q, V>, event: m::Event,
)
    requires plan::<D, _, _, _, _, _, _, _, _>(p, terminal, s) == Plan::Delegate,
    ensures ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, boundary, returns, terminal);
        let base = direct::driver::<D, _, _, _, _, _, _, _, _>(p, boundary, returns);
        &&& (z.choose)(s) == (base.choose)(s)
        &&& (z.receive)(s, event) == (base.receive)(s, event)
        &&& z.vote == base.vote
    }),
{}

} // verus!
