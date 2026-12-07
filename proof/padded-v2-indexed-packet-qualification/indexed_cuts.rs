//! Transport exact optional cuts through action-indexed terminal lookup.
use crate::{auxiliary as aux, direct_receive as direct, envelope as host, hybrid,
    indexed_terminal as admissible, machine as m, optional_application as app,
    packet_chunks as chunks, packet_coverage as packet, policy_cuts as cuts,
    prepending_terminal as terminal, selected_source as indexed, serial_timing as serial,
    silent_stop as silent, timing_session as timing};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, workers as w};
use vstd::prelude::*;

verus! {

pub open spec fn fixed_game<D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>, returns: direct::Source<Q,V>,
    end: indexed::Source<Q,V>, game: app::Game<B,C,G,K,Q,V,Z>, action: Option<timing::Action<Q>>,
) -> app::Game<B,C,G,K,Q,V,Z> {
    let fixed = packet::force(p,action);
    app::Game { policy: fixed.policy, driver: terminal::driver::<D,_,_,_,_,_,_,_,_>(fixed,boundary,returns,indexed::selected(fixed,end)), ..game }
}

pub open spec fn closed<D:Hash,P:Primitives,M,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>, returns: direct::Source<Q,V>,
    end: indexed::Source<Q,V>, game: app::Game<B,C,G,K,Q,V,Z>, channels: Seq<m::Channel>,
    c: cuts::Closure<M,B,C,G,K,Q,V>, horizon: nat,
) -> bool {
    forall|model:M,h:timing::History<Q,V>,depth:nat,action:Option<timing::Action<Q>>|
        depth <= horizon && #[trigger] (c.supports)(model,h,depth)
            && #[trigger] packet::allowed_action(c.allowed,h,action)
        ==> cuts::local_cut(c,fixed_game::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,game,action),
            channels,p.native.tape,model,h,depth,action)
}

pub proof fn host_stop_cut<D:Hash,P:Primitives,M,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>, returns: direct::Source<Q,V>,
    end: indexed::Source<Q,V>, game: app::Game<B,C,G,K,Q,V,Z>, channels: Seq<m::Channel>,
    c: cuts::Closure<M,B,C,G,K,Q,V>, model:M, h:timing::History<Q,V>, depth:nat,
)
    requires game.test == p.test,
        forall|s:packet::State<B,C,G,K,Q,V>| #[trigger] (game.journal)(s) == s.timed.journal,
        (c.guide.cursor)(model).state.local.timed.journal == h,
    ensures ({
        let s = (c.guide.cursor)(model).state.local;
        let stop = packet::force(p,None);
        let source = indexed::selected(stop,end);
        &&& terminal::coverage_admissible::<D,_,_,_,_,_,_,_,_>(stop,source,s)
        &&& cuts::local_cut(c,fixed_game::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,game,None),
            channels,p.native.tape,model,h,depth,None)
    }),
{
    let stop = packet::force(p,None);
    indexed::host_stop::<D,_,_,_,_,_,_,_,_>(stop,boundary,returns,end,(c.guide.cursor)(model).state.local);
}

pub proof fn fresh_silent_cut<D:Hash,P:Primitives,M,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>, returns: direct::Source<Q,V>,
    end: indexed::Source<Q,V>, game: app::Game<B,C,G,K,Q,V,Z>, channels: Seq<m::Channel>,
    c: cuts::Closure<M,B,C,G,K,Q,V>, model:M, h:timing::History<Q,V>, depth:nat, receipt:terminal::Receipt,
)
    requires game.test == p.test, receipt.disclosure is Silent, depth > 0,
        forall|s:packet::State<B,C,G,K,Q,V>| #[trigger] (game.journal)(s) == s.timed.journal,
        ({
            let a = aux::Action::Packet(receipt.token.original.action);
            let forced = packet::force(p,Some(a));
            let fixed = fixed_game::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,game,Some(a));
            let at = (c.guide.cursor)(model);
            let after = chunks::advance(channels,fixed.driver,at,1);
            let tickets = (c.table)(model,h,a);
            &&& at.remaining > 0 && at.state.local.timed.journal == h
            &&& terminal::qualifies::<D,_,_,_,_,_,_,_,_>(forced,at.state.local,receipt)
            &&& end(at.state.local.gate,host::host_view(h),a) == Some(receipt)
            &&& (c.guide.steps)(model,h,a) == 1 && tickets.len() == c.width
            &&& forall|i:int| 0 <= i < tickets.len() ==> {
                let ticket = #[trigger] tickets[i];
                &&& ticket.1.is_none() && (c.guide.cursor)(ticket.0) == after
                &&& (c.guide.licensed_stop)(model,h,a,ticket.0)
                &&& (c.missing)(ticket.0,h) == (game.test)(p.native.tape,h)
            }
        }),
    ensures ({
        let a = Some(aux::Action::Packet(receipt.token.original.action));
        cuts::local_cut(c,fixed_game::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,game,a),
            channels,p.native.tape,model,h,depth,a)
    }),
{
    let a = Some(aux::Action::Packet(receipt.token.original.action));
    let forced = packet::force(p,a);
    let at = (c.guide.cursor)(model);
    indexed::silent_matching_cut::<D,_,_,_,_,_,_,_,_>(forced,boundary,returns,end,channels,at.state,receipt,at.remaining);
    let fixed = fixed_game::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,game,a);
    let after = chunks::advance(channels,fixed.driver,at,1);
    reveal_with_fuel(chunks::advance,2);
    assert(silent::at_stop(fixed,after,p.native.tape,h));
}

proof fn choose_and_vote<D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>, returns: direct::Source<Q,V>,
    end: indexed::Source<Q,V>, s: packet::State<B,C,G,K,Q,V>, a: Option<timing::Action<Q>>,
)
    requires timing::selected(p,s.timed) == a,
    ensures ({
        let forced = packet::force(p,a);
        let actual = terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,indexed::selected(p,end));
        let fixed = terminal::driver::<D,_,_,_,_,_,_,_,_>(forced,boundary,returns,indexed::selected(forced,end));
        &&& (actual.choose)(s) == (fixed.choose)(s)
        &&& (actual.vote)(s) == (fixed.vote)(s)
    }),
{
    let forced = packet::force(p,a);
    let scoped = indexed::selected(p,end);
    indexed::same_plan::<D,_,_,_,_,_,_,_,_>(forced,end,scoped,s);
    packet::at_choice::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,scoped,s,a,m::Event::Local);
}

proof fn first_suffix<S>(channels: Seq<m::Channel>, driver: m::Driver<S>, at: chunks::Cursor<S>, rest: nat)
    requires at.remaining > 0, (driver.choose)(at.state.local).is_some(),
    ensures chunks::advance(channels, driver, at, rest + 1)
        == chunks::advance(channels,driver,chunks::advance(channels,driver,at,1),rest),
{
    reveal_with_fuel(chunks::advance, 2);
}

proof fn unappended<D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>, returns: direct::Source<Q,V>,
    end: indexed::Source<Q,V>, channels: Seq<m::Channel>, at: packet::Cursor<B,C,G,K,Q,V>,
    h: timing::History<Q,V>, a: Option<timing::Action<Q>>, k: nat,
)
    requires host::host_action(p.policy,p.native.tape,h) == a,
        forall|i:nat| i < k ==> (#[trigger] chunks::advance(channels,
            terminal::driver::<D,_,_,_,_,_,_,_,_>(packet::force(p,a),boundary,returns,indexed::selected(packet::force(p,a),end)),at,i)).state.local.timed.journal == h,
    ensures chunks::advance(channels,terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,indexed::selected(p,end)),at,k)
        == chunks::advance(channels,terminal::driver::<D,_,_,_,_,_,_,_,_>(packet::force(p,a),boundary,returns,indexed::selected(packet::force(p,a),end)),at,k),
    decreases k,
{
    let actual = terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,indexed::selected(p,end));
    let fixed = terminal::driver::<D,_,_,_,_,_,_,_,_>(packet::force(p,a),boundary,returns,indexed::selected(packet::force(p,a),end));
    if k > 0 {
        assert(chunks::advance(channels,fixed,at,0nat) == at);
        assert(at.state.local.timed.journal == h);
        choose_and_vote::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,at.state.local,a);
        admissible::same_first::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,channels,at,a);
        if at.remaining > 0 && (fixed.choose)(at.state.local).is_some() {
            let first = chunks::advance(channels,fixed,at,1);
            assert forall|i:nat| i < k - 1 implies
                (#[trigger] chunks::advance(channels,fixed,first,i)).state.local.timed.journal == h by {
                first_suffix(channels,fixed,at,i);
            }
            unappended::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,channels,first,h,a,(k-1) as nat);
            first_suffix(channels,actual,at,(k-1) as nat);
            first_suffix(channels,fixed,at,(k-1) as nat);
        }
    }
}

pub proof fn original_table_for_any_policy<D:Hash,P:Primitives,M,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>, returns: direct::Source<Q,V>,
    end: indexed::Source<Q,V>, game: app::Game<B,C,G,K,Q,V,Z>, channels: Seq<m::Channel>,
    c: cuts::Closure<M,B,C,G,K,Q,V>, model:M, h:timing::History<Q,V>, depth:nat, horizon:nat,
)
    requires game.driver == terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,indexed::selected(p,end)),
        game.policy == p.policy,
        forall|s:packet::State<B,C,G,K,Q,V>| #[trigger] (game.journal)(s) == s.timed.journal,
        host::lawful(p.policy,p.native.tape,c.allowed), depth <= horizon, (c.supports)(model,h,depth),
        closed::<D,_,_,_,_,_,_,_,_,_>(p,boundary,returns,end,game,channels,c,horizon),
    ensures silent::covered(game,c.guide,c.table,c.missing,channels,p.native.tape,model,h,c.width,depth),
    decreases depth,
{
    let a = host::host_action(p.policy,p.native.tape,h);
    let fixed = fixed_game::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,game,a);
    let tape = p.native.tape;
    let at = (c.guide.cursor)(model);
    assert(packet::allowed_action(c.allowed,h,a));
    assert(cuts::local_cut(c,fixed,channels,tape,model,h,depth,a));
    assert(at.state.local.timed.journal == h);
    choose_and_vote::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,at.state.local,a);
    if depth == 0 || a.is_none() {
        assert(silent::at_stop(game,at,tape,h));
    } else {
        let action = a.unwrap();
        let k = (c.guide.steps)(model,h,action);
        let after = chunks::advance(channels,fixed.driver,at,k);
        assert forall|i:nat| i < k implies
            (#[trigger] chunks::advance(channels,fixed.driver,at,i)).state.local.timed.journal == h by {
            assert((game.journal)(chunks::advance(channels,fixed.driver,at,i).state.local) == h);
        }
        unappended::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,channels,at,h,a,k);
        assert forall|i:nat| i < k implies (game.journal)(
            (#[trigger] chunks::advance(channels,game.driver,at,i)).state.local) == h by {
            unappended::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,channels,at,h,a,i);
        }
        let tickets = silent::world(c.table,game.policy,tape)(model,h);
        assert(tickets.len() == c.width);
        assert forall|i:int| 0 <= i < tickets.len() implies {
            let t = #[trigger] tickets[i];
            &&& (c.guide.cursor)(t.0) == after
            &&& match t.1 {
                Some(row) => silent::covered(game,c.guide,c.table,c.missing,channels,tape,t.0,
                    h.push(row),c.width,(depth-1) as nat),
                None => {
                    &&& (c.guide.licensed_stop)(model,h,action,t.0)
                    &&& silent::at_stop(game,after,tape,h)
                    &&& (c.missing)(t.0,h) == (game.test)(tape,h)
                },
            }
        } by {
            silent::world_keeps_reply_or_absence(c.table,game.policy,tape,model,h,action,i);
            let original = (c.table)(model,h,action)[i];
            if let Some(reply) = original.1 {
                let next = h.push(host::Round { action, reply });
                original_table_for_any_policy::<D,_,_,_,_,_,_,_,_,_>(
                    p,boundary,returns,end,game,channels,c,original.0,next,(depth-1) as nat,horizon);
            } else {
                assert(silent::at_stop(fixed,after,tape,h));
                assert(after.state.local.timed.journal == h);
                choose_and_vote::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,after.state.local,a);
            }
        }
    }
}

pub proof fn covers_original_row<N:noise::Primitives,D:Hash,P:Primitives,M,X,B,C,G,K,Q,V,Z>(
    base: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>, returns: direct::Source<Q,V>,
    end: indexed::Source<Q,V>, game: app::Game<B,C,G,K,Q,V,Z>,
    c: cuts::Closure<M,B,C,G,K,Q,V>, model:M, h:timing::History<Q,V>, depth:nat,
    original: spec_fn((w::Rows,X)) -> bool, row:(w::Rows,X), bit:bool,
    supports: spec_fn(packet::Cursor<B,C,G,K,Q,V>) -> bool,
    policy: host::Policy<Z,timing::Action<Q>,timing::Public<V>>,
)
    requires forall|s:packet::State<B,C,G,K,Q,V>| #[trigger] (game.journal)(s) == s.timed.journal,
        host::lawful(policy,base.native.tape,c.allowed), (c.supports)(model,h,depth), original(row),
        ({
            let channels = hybrid::channels::<N>(game.roster,row.0,bit) + seq![];
            let initial = chunks::Cursor { state: m::initial(game.initial,channels.len()), remaining:game.fuel };
            &&& (c.guide.cursor)(model) == initial && supports(initial)
            &&& closed::<D,_,_,_,_,_,_,_,_,_>(base,boundary,returns,end,game,channels,c,depth)
            &&& admissible::stable::<D,_,_,_,_,_,_,_,_>(base,boundary,returns,end,channels,c.allowed,supports)
        }),
    ensures ({
        let p = cuts::with_policy(base,policy);
        let scoped = indexed::selected(p,end);
        let selected = cuts::selected_game::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,scoped,game);
        let channels = hybrid::channels::<N>(game.roster,row.0,bit) + seq![];
        &&& app::terminal_covered::<N,D,_,_,_,_,_,_,_,_,_>(p,scoped,selected,original,bit)(row)
        &&& silent::covered(selected,c.guide,c.table,c.missing,channels,p.native.tape,model,h,c.width,depth)
    }),
{
    let p = cuts::with_policy(base,policy);
    let scoped = indexed::selected(p,end);
    let selected = cuts::selected_game::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,scoped,game);
    let channels = hybrid::channels::<N>(game.roster,row.0,bit) + seq![];
    assert forall|a:Option<timing::Action<Q>>|
        #[trigger] packet::force(p,a) == packet::force(base,a) by {};
    assert forall|a:Option<timing::Action<Q>>|
        #[trigger] fixed_game::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,selected,a) ==
            fixed_game::<D,_,_,_,_,_,_,_,_>(base,boundary,returns,end,game,a) by {
        assert(packet::force(p,a) == packet::force(base,a));
    }
    assert(closed::<D,_,_,_,_,_,_,_,_,_>(p,boundary,returns,end,selected,channels,c,depth));
    assert(admissible::stable::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,channels,c.allowed,supports));
    assert(indexed::agrees(p,end,scoped));
    admissible::original_row_covered::<N,D,_,_,_,_,_,_,_,_,_>(
        p,boundary,returns,end,scoped,selected,original,row,bit,c.allowed,supports);
    original_table_for_any_policy::<D,_,_,_,_,_,_,_,_,_>(
        p,boundary,returns,end,selected,channels,c,model,h,depth,depth);
}

}
