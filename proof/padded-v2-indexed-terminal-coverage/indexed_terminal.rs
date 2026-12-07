//! Adapt local terminal admissibility to one fixed action-indexed source law.
use crate::{auxiliary as aux, direct_receive as direct, envelope as host, hybrid,
    machine as m, optional_application as app, packet_chunks as chunks, packet_coverage as packet,
    prepending_terminal as terminal, selected_source as indexed, serial_timing as serial,
    timing_session as timing};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, workers as w};
use vstd::prelude::*;

verus! {

pub open spec fn stable<D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>,
    returns: direct::Source<Q,V>, end: indexed::Source<Q,V>, channels: Seq<m::Channel>,
    permitted: packet::Allowed<Q,V>, supports: spec_fn(packet::Cursor<B,C,G,K,Q,V>) -> bool,
) -> bool {
    forall|at:packet::Cursor<B,C,G,K,Q,V>, a:Option<timing::Action<Q>>|
        #[trigger] supports(at) && #[trigger] packet::allowed_action(permitted,at.state.local.timed.journal,a)
        ==> {
            let p = packet::force(p,a);
            let end = indexed::selected(p,end);
            let driver = terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end);
            &&& terminal::coverage_admissible::<D,_,_,_,_,_,_,_,_>(p,end,at.state.local)
            &&& supports(chunks::advance(channels,driver,at,1))
        }
}

proof fn next_with_plan<D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>, returns: direct::Source<Q,V>,
    left: terminal::Source<Q,V>, right: terminal::Source<Q,V>, channels: Seq<m::Channel>,
    at: packet::Cursor<B,C,G,K,Q,V>,
)
    requires terminal::plan::<D,_,_,_,_,_,_,_,_>(p,left,at.state.local)
        == terminal::plan::<D,_,_,_,_,_,_,_,_>(p,right,at.state.local),
    ensures chunks::advance(channels,terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,left),at,1)
        == chunks::advance(channels,terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,right),at,1),
{
    let s = at.state.local;
    let l = terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,left);
    let r = terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,right);
    if at.remaining > 0 {
        if let Some(cmd) = (l.choose)(s) {
            assert forall|event:m::Event| #[trigger] (l.receive)(s,event) == (r.receive)(s,event) by {}
            assert(m::step(channels,l,at.state,cmd) == m::step(channels,r,at.state,cmd));
        }
    }
    reveal_with_fuel(chunks::advance,2);
}

pub proof fn same_first<D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>,
    returns: direct::Source<Q,V>, end: indexed::Source<Q,V>, channels: Seq<m::Channel>,
    at: packet::Cursor<B,C,G,K,Q,V>, a: Option<timing::Action<Q>>,
)
    requires timing::selected(p,at.state.local.timed) == a,
    ensures ({
        let forced = packet::force(p,a);
        let current = indexed::selected(p,end);
        let scoped = indexed::selected(forced,end);
        let actual = terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,current);
        let alternate = terminal::driver::<D,_,_,_,_,_,_,_,_>(forced,boundary,returns,scoped);
        &&& terminal::coverage_admissible::<D,_,_,_,_,_,_,_,_>(p,current,at.state.local) ==
            terminal::coverage_admissible::<D,_,_,_,_,_,_,_,_>(forced,scoped,at.state.local)
        &&& chunks::advance(channels,actual,at,1) == chunks::advance(channels,alternate,at,1)
    }),
{
    let s = at.state.local;
    let forced = packet::force(p,a);
    let current = indexed::selected(p,end);
    indexed::same_plan::<D,_,_,_,_,_,_,_,_>(forced,end,current,s);
    packet::at_choice::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,current,s,a,m::Event::Local);
    packet::actual_first::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,current,channels,at,a);
    next_with_plan::<D,_,_,_,_,_,_,_,_>(
        forced,boundary,returns,current,indexed::selected(forced,end),channels,at);
}

pub proof fn scoped_receipt_is_admissible<D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, end: indexed::Source<Q,V>,
    s: packet::State<B,C,G,K,Q,V>, receipt: terminal::Receipt,
    a: Option<timing::Action<Q>>,
)
    requires ({
        let packet_action = aux::Action::Packet(receipt.token.original.action);
        let view = host::host_view(s.timed.journal);
        &&& receipt.disclosure is Silent
        &&& terminal::qualifies::<D,_,_,_,_,_,_,_,_>(packet::force(p,Some(packet_action)),s,receipt)
        &&& end(s.gate,view,packet_action) == Some(receipt)
        &&& a.is_some() && a.unwrap() != packet_action ==> end(s.gate,view,a.unwrap()).is_none()
    }),
    ensures ({
        let forced = packet::force(p,a);
        let scoped = indexed::selected(forced,end);
        let plan = terminal::plan::<D,_,_,_,_,_,_,_,_>(forced,scoped,s);
        &&& terminal::coverage_admissible::<D,_,_,_,_,_,_,_,_>(forced,scoped,s)
        &&& plan == if a == Some(aux::Action::Packet(receipt.token.original.action)) {
            terminal::Plan::Retire(receipt)
        } else { terminal::Plan::Delegate }
    }),
{}

pub proof fn actual_stop_keeps_vote<D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>,
    returns: direct::Source<Q,V>, end: indexed::Source<Q,V>, original: terminal::Source<Q,V>,
    channels: Seq<m::Channel>, at: packet::Cursor<B,C,G,K,Q,V>, receipt: terminal::Receipt,
)
    requires ({
        let s = at.state.local;
        &&& terminal::fresh(s)
        &&& timing::selected(p,s.timed).is_none()
        &&& original(s.gate,host::host_view(s.timed.journal)) == Some(receipt)
    }),
    ensures ({
        let s = at.state.local;
        let scoped = indexed::selected(p,end);
        let before = terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,original);
        let after = terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,scoped);
        &&& terminal::plan::<D,_,_,_,_,_,_,_,_>(p,original,s) == terminal::Plan::Unresolved
        &&& terminal::plan::<D,_,_,_,_,_,_,_,_>(p,scoped,s) == terminal::Plan::Delegate
        &&& !terminal::coverage_admissible::<D,_,_,_,_,_,_,_,_>(p,original,s)
        &&& terminal::coverage_admissible::<D,_,_,_,_,_,_,_,_>(p,scoped,s)
        &&& (before.choose)(s).is_none() && (after.choose)(s).is_none()
        &&& m::run(channels,before,at.state,at.remaining) == s
        &&& m::run(channels,after,at.state,at.remaining) == s
        &&& (before.vote)(s) == (after.vote)(s)
        &&& (before.vote)(s) == (p.test)(p.native.tape,s.timed.journal)
    }),
{
    indexed::host_stop::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,at.state.local);
}

proof fn reached<D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>,
    returns: direct::Source<Q,V>, end: indexed::Source<Q,V>, channels: Seq<m::Channel>,
    permitted: packet::Allowed<Q,V>, supports: spec_fn(packet::Cursor<B,C,G,K,Q,V>) -> bool,
    at: packet::Cursor<B,C,G,K,Q,V>, steps: nat,
)
    requires host::lawful(p.policy,p.native.tape,permitted), supports(at),
        stable::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,channels,permitted,supports),
    ensures ({
        let scoped = indexed::selected(p,end);
        let driver = terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,scoped);
        let cut = chunks::advance(channels,driver,at,steps);
        &&& supports(cut)
        &&& terminal::coverage_admissible::<D,_,_,_,_,_,_,_,_>(p,scoped,cut.state.local)
    }),
    decreases steps,
{
    let s = at.state.local;
    let a = timing::selected(p,s.timed);
    assert(packet::allowed_action(permitted,s.timed.journal,a));
    same_first::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,channels,at,a);
    let driver = terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,indexed::selected(p,end));
    let first = chunks::advance(channels,driver,at,1);
    assert(supports(first));
    if steps > 0 && at.remaining > 0 && (driver.choose)(s).is_some() {
        reached::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,channels,permitted,supports,first,(steps-1) as nat);
        reveal_with_fuel(chunks::advance,2);
    }
}

pub proof fn original_row_covered<N:noise::Primitives,D:Hash,P:Primitives,X,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>,
    returns: direct::Source<Q,V>, end: indexed::Source<Q,V>, original: terminal::Source<Q,V>,
    game: app::Game<B,C,G,K,Q,V,Z>, claimed: spec_fn((w::Rows,X)) -> bool,
    row: (w::Rows,X), bit: bool, permitted: packet::Allowed<Q,V>,
    supports: spec_fn(packet::Cursor<B,C,G,K,Q,V>) -> bool,
)
    requires ({
        let channels = hybrid::channels::<N>(game.roster,row.0,bit) + seq![];
        let at = chunks::Cursor { state:m::initial(game.initial,channels.len()), remaining:game.fuel };
        &&& game.driver == terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,original)
        &&& indexed::agrees(p,end,original)
        &&& claimed(row) && host::lawful(p.policy,p.native.tape,permitted) && supports(at)
        &&& stable::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,channels,permitted,supports)
    }),
    ensures app::terminal_covered::<N,D,_,_,_,_,_,_,_,_,_>(p,original,game,claimed,bit)(row),
{
    let channels = hybrid::channels::<N>(game.roster,row.0,bit) + seq![];
    let at = chunks::Cursor { state:m::initial(game.initial,channels.len()), remaining:game.fuel };
    indexed::same_driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,original);
    assert forall|n:nat| n <= game.fuel implies {
        let cut = #[trigger] chunks::advance(channels,game.driver,at,n);
        terminal::coverage_admissible::<D,_,_,_,_,_,_,_,_>(p,original,cut.state.local)
    } by {
        let cut = chunks::advance(channels,game.driver,at,n);
        reached::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,channels,permitted,supports,at,n);
        indexed::same_plan::<D,_,_,_,_,_,_,_,_>(p,end,original,cut.state.local);
    }
}

}
