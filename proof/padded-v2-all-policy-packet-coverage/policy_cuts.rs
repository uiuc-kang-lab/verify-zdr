//! Assemble original optional-ticket coverage from action-local first cuts.
use crate::{adaptive_law as law, auxiliary as aux, direct_receive as direct,
    envelope as host, hybrid, machine as m, optional_application as app, packet_chunks as chunks,
    packet_coverage as packet, prepending_terminal as terminal, serial_timing as serial,
    silent_stop as silent, timing_session as timing};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, workers as w};
use vstd::prelude::*;

verus! {

pub type Guide<B,C,G,K,Q,V,M> =
    silent::Guide<packet::State<B,C,G,K,Q,V>,M,timing::Action<Q>,timing::Public<V>,aux::Private>;
pub type Table<M,Q,V> = silent::Table<M,timing::Action<Q>,timing::Public<V>,aux::Private>;
pub type Missing<M,Q,V> = law::Missing<M,timing::Round<Q,V>>;

#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(B)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(G)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(Q)]
#[verifier::reject_recursive_types(V)]
pub struct Closure<M,B,C,G,K,Q,V> {
    pub guide: Guide<B,C,G,K,Q,V,M>,
    pub table: Table<M,Q,V>,
    pub missing: Missing<M,Q,V>,
    pub allowed: packet::Allowed<Q,V>,
    pub supports: spec_fn(M, timing::History<Q,V>, nat) -> bool,
    pub width: nat,
}

pub open spec fn fixed_game<D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>, returns: direct::Source<Q,V>,
    end: terminal::Source<Q,V>, game: app::Game<B,C,G,K,Q,V,Z>, action: Option<timing::Action<Q>>,
) -> app::Game<B,C,G,K,Q,V,Z> {
    let fixed = packet::force(p,action);
    app::Game { policy: fixed.policy, driver: terminal::driver::<D,_,_,_,_,_,_,_,_>(fixed,boundary,returns,end), ..game }
}

pub open spec fn local_cut<M,B,C,G,K,Q,V,Z>(
    c: Closure<M,B,C,G,K,Q,V>, game: app::Game<B,C,G,K,Q,V,Z>, channels: Seq<m::Channel>,
    tape: Z, model: M, h: timing::History<Q,V>, depth: nat, action: Option<timing::Action<Q>>,
) -> bool {
    let at = (c.guide.cursor)(model);
    &&& (game.journal)(at.state.local) == h
    &&& if depth == 0 || action.is_none() {
        silent::at_stop(game, at, tape, h)
    } else {
        let a = action.unwrap();
        let k = (c.guide.steps)(model,h,a);
        let tickets = (c.table)(model,h,a);
        let after = chunks::advance(channels,game.driver,at,k);
        &&& (game.driver.choose)(at.state.local).is_some() && k > 0
        &&& after.remaining + k == at.remaining && tickets.len() == c.width
        &&& forall|i: nat| i < k ==> (game.journal)(
            (#[trigger] chunks::advance(channels,game.driver,at,i)).state.local) == h
        &&& forall|i: int| 0 <= i < tickets.len() ==> {
            let t = #[trigger] tickets[i];
            &&& (c.guide.cursor)(t.0) == after
            &&& match t.1 {
                Some(reply) => (c.supports)(t.0,h.push(host::Round { action:a, reply }),(depth-1) as nat),
                None => {
                    &&& (c.guide.licensed_stop)(model,h,a,t.0)
                    &&& silent::at_stop(game,after,tape,h)
                    &&& (c.missing)(t.0,h) == (game.test)(tape,h)
                },
            }
        }
    }
}

pub open spec fn closed<D:Hash,P:Primitives,M,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>, returns: direct::Source<Q,V>,
    end: terminal::Source<Q,V>, game: app::Game<B,C,G,K,Q,V,Z>, channels: Seq<m::Channel>,
    c: Closure<M,B,C,G,K,Q,V>, horizon: nat,
) -> bool {
    forall|model:M,h:timing::History<Q,V>,depth:nat,action:Option<timing::Action<Q>>|
        depth <= horizon && #[trigger] (c.supports)(model,h,depth)
            && #[trigger] packet::allowed_action(c.allowed,h,action)
        ==> local_cut(c,fixed_game::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,game,action),
            channels,p.native.tape,model,h,depth,action)
}

proof fn licensed_absence<M,B,C,G,K,Q,V,Z>(
    c: Closure<M,B,C,G,K,Q,V>, game: app::Game<B,C,G,K,Q,V,Z>, channels: Seq<m::Channel>,
    tape: Z, model: M, h: timing::History<Q,V>, depth: nat, action: timing::Action<Q>, i: int,
)
    requires depth > 0, local_cut(c,game,channels,tape,model,h,depth,Some(action)),
        0 <= i < (c.table)(model,h,action).len(), (c.table)(model,h,action)[i].1.is_none(),
    ensures (c.guide.licensed_stop)(model,h,action,(c.table)(model,h,action)[i].0),
{}

proof fn first_suffix<S>(channels: Seq<m::Channel>, driver: m::Driver<S>, at: chunks::Cursor<S>, rest: nat)
    requires at.remaining > 0, (driver.choose)(at.state.local).is_some(),
    ensures chunks::advance(channels, driver, at, rest + 1)
        == chunks::advance(channels,driver,chunks::advance(channels,driver,at,1),rest),
{
    reveal_with_fuel(chunks::advance, 2);
}

proof fn unappended<D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>, returns: direct::Source<Q,V>,
    end: terminal::Source<Q,V>, channels: Seq<m::Channel>, at: packet::Cursor<B,C,G,K,Q,V>,
    h: timing::History<Q,V>, a: Option<timing::Action<Q>>, k: nat,
)
    requires host::host_action(p.policy,p.native.tape,h) == a,
        forall|i:nat| i < k ==> (#[trigger] chunks::advance(channels,
            terminal::driver::<D,_,_,_,_,_,_,_,_>(packet::force(p,a),boundary,returns,end),at,i)).state.local.timed.journal == h,
    ensures chunks::advance(channels,terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end),at,k)
        == chunks::advance(channels,terminal::driver::<D,_,_,_,_,_,_,_,_>(packet::force(p,a),boundary,returns,end),at,k),
    decreases k,
{
    let actual = terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end);
    let fixed = terminal::driver::<D,_,_,_,_,_,_,_,_>(packet::force(p,a),boundary,returns,end);
    if k > 0 {
        assert(chunks::advance(channels,fixed,at,0nat) == at);
        assert(at.state.local.timed.journal == h);
        packet::at_choice::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,at.state.local,a,m::Event::Local);
        packet::actual_first::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,channels,at,a);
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
    end: terminal::Source<Q,V>, game: app::Game<B,C,G,K,Q,V,Z>, channels: Seq<m::Channel>,
    c: Closure<M,B,C,G,K,Q,V>, model:M, h:timing::History<Q,V>, depth:nat, horizon:nat,
)
    requires game.driver == terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end),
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
    assert(local_cut(c,fixed,channels,tape,model,h,depth,a));
    assert(at.state.local.timed.journal == h);
    packet::at_choice::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,at.state.local,a,m::Event::Local);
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
                licensed_absence(c,fixed,channels,tape,model,h,depth,action,i);
                assert(silent::at_stop(fixed,after,tape,h));
                assert(after.state.local.timed.journal == h);
                packet::at_choice::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,after.state.local,a,m::Event::Local);
            }
        }
    }
}

pub open spec fn with_policy<P:Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, policy: host::Policy<Z,timing::Action<Q>,timing::Public<V>>,
) -> timing::Setup<P,B,C,G,K,Q,V,Z> {
    timing::Setup { policy, ..p }
}

pub open spec fn selected_game<D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>, returns: direct::Source<Q,V>,
    end: terminal::Source<Q,V>, game: app::Game<B,C,G,K,Q,V,Z>,
) -> app::Game<B,C,G,K,Q,V,Z> {
    app::Game { policy: p.policy, driver: terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end), ..game }
}

pub proof fn covers_original_row<N:noise::Primitives,D:Hash,P:Primitives,M,X,B,C,G,K,Q,V,Z>(
    base: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>, returns: direct::Source<Q,V>,
    end: terminal::Source<Q,V>, game: app::Game<B,C,G,K,Q,V,Z>,
    c: Closure<M,B,C,G,K,Q,V>, model:M, h:timing::History<Q,V>, depth:nat,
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
            &&& packet::stable::<D,_,_,_,_,_,_,_,_>(base,boundary,returns,end,channels,c.allowed,supports)
        }),
    ensures ({
        let p = with_policy(base,policy);
        let selected = selected_game::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,game);
        let channels = hybrid::channels::<N>(game.roster,row.0,bit) + seq![];
        &&& app::terminal_covered::<N,D,_,_,_,_,_,_,_,_,_>(p,end,selected,original,bit)(row)
        &&& silent::covered(selected,c.guide,c.table,c.missing,channels,p.native.tape,model,h,c.width,depth)
    }),
{
    let p = with_policy(base,policy);
    let selected = selected_game::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,game);
    let channels = hybrid::channels::<N>(game.roster,row.0,bit) + seq![];
    assert forall|a:Option<timing::Action<Q>>|
        #[trigger] packet::force(p,a) == packet::force(base,a) by {};
    assert forall|a:Option<timing::Action<Q>>|
        #[trigger] fixed_game::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,selected,a) ==
            fixed_game::<D,_,_,_,_,_,_,_,_>(base,boundary,returns,end,game,a) by {
        assert(packet::force(p,a) == packet::force(base,a));
    }
    assert(closed::<D,_,_,_,_,_,_,_,_,_>(p,boundary,returns,end,selected,channels,c,depth));
    assert(packet::stable::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,end,channels,c.allowed,supports));
    packet::original_is_terminal_covered::<N,D,_,_,_,_,_,_,_,_,_>(
        p,boundary,returns,end,selected,original,row,bit,c.allowed,supports);
    original_table_for_any_policy::<D,_,_,_,_,_,_,_,_,_>(
        p,boundary,returns,end,selected,channels,c,model,h,depth,depth);
}

}
