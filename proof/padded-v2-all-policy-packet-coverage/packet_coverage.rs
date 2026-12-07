//! Lift coverage of the original packet driver under each allowed local choice.
use crate::{direct_receive as direct, envelope as host, hybrid, machine as m,
    optional_application as app, packet_chunks as chunks, prepending_terminal as terminal,
    serial_timing as serial, timing_session as timing};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, workers as w};
use vstd::prelude::*;

verus! {

pub type Allowed<Q,V> = spec_fn(host::HostView<timing::Action<Q>, timing::Public<V>>, timing::Action<Q>) -> bool;
pub type State<B,C,G,K,Q,V> = serial::Session<B,C,G,K,Q,V>;
pub type Cursor<B,C,G,K,Q,V> = chunks::Cursor<State<B,C,G,K,Q,V>>;

pub open spec fn force<P: Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, action: Option<timing::Action<Q>>,
) -> timing::Setup<P,B,C,G,K,Q,V,Z> {
    timing::Setup { policy: |_, _| action, ..p }
}

proof fn timed_at_choice<D: Hash,P: Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, action: Option<timing::Action<Q>>,
    s: timing::Session<B,C,G,K,Q,V>, event: m::Event,
)
    requires timing::selected(p, s) == action,
    ensures ({
        let fixed = force(p, action);
        let driver = timing::driver::<D,_,_,_,_,_,_,_,_>(p);
        let forced = timing::driver::<D,_,_,_,_,_,_,_,_>(fixed);
        &&& timing::selected(fixed, s) == action
        &&& timing::underlying::<D,_,_,_,_,_,_,_,_>(p, s) ==
            timing::underlying::<D,_,_,_,_,_,_,_,_>(fixed, s)
        &&& (driver.choose)(s) == (forced.choose)(s)
        &&& (driver.receive)(s, event) == (forced.receive)(s, event)
        &&& (driver.vote)(s) == (forced.vote)(s)
    }),
{
    let fixed = force(p, action);
    assert(timing::selected(fixed, s) == action);
    assert(timing::timing_at::<D,_,_,_,_,_,_,_,_>(p, s, event)
        == timing::timing_at::<D,_,_,_,_,_,_,_,_>(fixed, s, event));
}

pub proof fn at_choice<D: Hash,P: Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>,
    returns: direct::Source<Q,V>, end: terminal::Source<Q,V>,
    s: State<B,C,G,K,Q,V>, action: Option<timing::Action<Q>>, event: m::Event,
)
    requires timing::selected(p, s.timed) == action,
    ensures ({
        let fixed = force(p, action);
        let driver = terminal::driver::<D,_,_,_,_,_,_,_,_>(p, boundary, returns, end);
        let forced = terminal::driver::<D,_,_,_,_,_,_,_,_>(fixed, boundary, returns, end);
        &&& terminal::coverage_admissible::<D,_,_,_,_,_,_,_,_>(p, end, s) ==
            terminal::coverage_admissible::<D,_,_,_,_,_,_,_,_>(fixed, end, s)
        &&& (driver.choose)(s) == (forced.choose)(s)
        &&& (driver.receive)(s, event) == (forced.receive)(s, event)
        &&& (driver.vote)(s) == (forced.vote)(s)
    }),
{
    let fixed = force(p, action);
    timed_at_choice::<D,_,_,_,_,_,_,_,_>(p, action, s.timed, event);
    assert(serial::plan::<D,_,_,_,_,_,_,_,_>(p, boundary, s)
        == serial::plan::<D,_,_,_,_,_,_,_,_>(fixed, boundary, s));
    assert(direct::selected::<D,_,_,_,_,_,_,_,_>(p, returns, s)
        == direct::selected::<D,_,_,_,_,_,_,_,_>(fixed, returns, s));
    assert(terminal::plan::<D,_,_,_,_,_,_,_,_>(p, end, s)
        == terminal::plan::<D,_,_,_,_,_,_,_,_>(fixed, end, s));
}

pub open spec fn allowed_action<Q,V>(
    permitted: Allowed<Q,V>, h: timing::History<Q,V>, action: Option<timing::Action<Q>>,
) -> bool {
    action.is_none() || permitted(host::host_view(h), action.unwrap())
}

pub proof fn all_choices_terminal_admissible<D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, end: terminal::Source<Q,V>,
    s: State<B,C,G,K,Q,V>, permitted: Allowed<Q,V>,
)
    ensures (!terminal::fresh(s) || end(s.gate,host::host_view(s.timed.journal)).is_none())
        <==> (forall|a:Option<timing::Action<Q>>| #[trigger] allowed_action(permitted,s.timed.journal,a)
            ==> terminal::coverage_admissible::<D,_,_,_,_,_,_,_,_>(force(p,a),end,s)),
{
    if terminal::fresh(s) && end(s.gate,host::host_view(s.timed.journal)).is_some() {
        let stop: Option<timing::Action<Q>> = None;
        assert(allowed_action(permitted,s.timed.journal,stop));
        assert(timing::selected(force(p,stop),s.timed).is_none());
        assert(!terminal::coverage_admissible::<D,_,_,_,_,_,_,_,_>(force(p,stop),end,s));
    } else {
        assert forall|a:Option<timing::Action<Q>>| #[trigger] allowed_action(permitted,s.timed.journal,a)
            implies terminal::coverage_admissible::<D,_,_,_,_,_,_,_,_>(force(p,a),end,s) by {};
    }
}

pub open spec fn stable<D: Hash,P: Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>,
    returns: direct::Source<Q,V>, end: terminal::Source<Q,V>,
    channels: Seq<m::Channel>, permitted: Allowed<Q,V>,
    supports: spec_fn(Cursor<B,C,G,K,Q,V>) -> bool,
) -> bool {
    forall|at: Cursor<B,C,G,K,Q,V>, a: Option<timing::Action<Q>>|
        #[trigger] supports(at) && #[trigger] allowed_action(permitted, at.state.local.timed.journal, a) ==> {
            let fixed = force(p, a);
            let driver = terminal::driver::<D,_,_,_,_,_,_,_,_>(fixed, boundary, returns, end);
            &&& terminal::coverage_admissible::<D,_,_,_,_,_,_,_,_>(fixed, end, at.state.local)
            &&& supports(chunks::advance(channels, driver, at, 1))
        }
}

pub proof fn actual_first<D: Hash,P: Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>,
    returns: direct::Source<Q,V>, end: terminal::Source<Q,V>,
    channels: Seq<m::Channel>, at: Cursor<B,C,G,K,Q,V>, a: Option<timing::Action<Q>>,
)
    requires timing::selected(p, at.state.local.timed) == a,
    ensures chunks::advance(channels, terminal::driver::<D,_,_,_,_,_,_,_,_>(p, boundary, returns, end), at, 1) ==
        chunks::advance(channels, terminal::driver::<D,_,_,_,_,_,_,_,_>(force(p,a), boundary, returns, end), at, 1),
{
    let s = at.state.local;
    let actual = terminal::driver::<D,_,_,_,_,_,_,_,_>(p, boundary, returns, end);
    let forced = terminal::driver::<D,_,_,_,_,_,_,_,_>(force(p,a), boundary, returns, end);
    at_choice::<D,_,_,_,_,_,_,_,_>(p, boundary, returns, end, s, a, m::Event::Local);
    assert forall|event: m::Event| #[trigger] (actual.receive)(s,event) == (forced.receive)(s,event) by {
        at_choice::<D,_,_,_,_,_,_,_,_>(p, boundary, returns, end, s, a, event);
    }
    if at.remaining > 0 {
        if let Some(cmd) = (actual.choose)(s) {
            assert(m::step(channels, actual, at.state, cmd) == m::step(channels, forced, at.state, cmd));
        }
    }
    reveal_with_fuel(chunks::advance, 2);
}

pub proof fn reached<D: Hash,P: Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>,
    returns: direct::Source<Q,V>, end: terminal::Source<Q,V>,
    channels: Seq<m::Channel>, permitted: Allowed<Q,V>,
    supports: spec_fn(Cursor<B,C,G,K,Q,V>) -> bool,
    at: Cursor<B,C,G,K,Q,V>, steps: nat,
)
    requires host::lawful(p.policy, p.native.tape, permitted), supports(at),
        stable::<D,_,_,_,_,_,_,_,_>(p, boundary, returns, end, channels, permitted, supports),
    ensures ({
        let driver = terminal::driver::<D,_,_,_,_,_,_,_,_>(p, boundary, returns, end);
        let cut = chunks::advance(channels, driver, at, steps);
        &&& supports(cut)
        &&& terminal::coverage_admissible::<D,_,_,_,_,_,_,_,_>(p, end, cut.state.local)
    }),
    decreases steps,
{
    let s = at.state.local;
    let a = timing::selected(p, s.timed);
    assert(allowed_action(permitted, s.timed.journal, a));
    let driver = terminal::driver::<D,_,_,_,_,_,_,_,_>(p, boundary, returns, end);
    let first = chunks::advance(channels, driver, at, 1);
    at_choice::<D,_,_,_,_,_,_,_,_>(p, boundary, returns, end, s, a, m::Event::Local);
    actual_first::<D,_,_,_,_,_,_,_,_>(p, boundary, returns, end, channels, at, a);
    assert(supports(first));
    if steps > 0 && at.remaining > 0 && (driver.choose)(s).is_some() {
        reached::<D,_,_,_,_,_,_,_,_>(
            p, boundary, returns, end, channels, permitted, supports, first, (steps - 1) as nat);
        reveal_with_fuel(chunks::advance, 2);
    }
}

pub proof fn original_is_terminal_covered<N:noise::Primitives,D:Hash,P:Primitives,X,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>,
    returns: direct::Source<Q,V>, end: terminal::Source<Q,V>, game: app::Game<B,C,G,K,Q,V,Z>,
    original: spec_fn((w::Rows,X)) -> bool, row: (w::Rows,X), bit: bool, permitted: Allowed<Q,V>,
    supports: spec_fn(Cursor<B,C,G,K,Q,V>) -> bool,
)
    requires ({
        let channels = hybrid::channels::<N>(game.roster, row.0, bit) + seq![];
        let at = chunks::Cursor { state: m::initial(game.initial, channels.len()), remaining: game.fuel };
        &&& game.driver == terminal::driver::<D,_,_,_,_,_,_,_,_>(p, boundary, returns, end)
        &&& original(row)
        &&& host::lawful(p.policy, p.native.tape, permitted)
        &&& supports(at)
        &&& stable::<D,_,_,_,_,_,_,_,_>(p, boundary, returns, end, channels, permitted, supports)
    }),
    ensures app::terminal_covered::<N,D,_,_,_,_,_,_,_,_,_>(p, end, game, original, bit)(row),
{
    let channels = hybrid::channels::<N>(game.roster, row.0, bit) + seq![];
    let at = chunks::Cursor { state: m::initial(game.initial, channels.len()), remaining: game.fuel };
    assert forall|n: nat| n <= game.fuel implies {
        let cut = #[trigger] chunks::advance(channels, game.driver, at, n);
        terminal::coverage_admissible::<D,_,_,_,_,_,_,_,_>(p, end, cut.state.local)
    } by {
        reached::<D,_,_,_,_,_,_,_,_>(p, boundary, returns, end, channels, permitted, supports, at, n);
    }
}

}
