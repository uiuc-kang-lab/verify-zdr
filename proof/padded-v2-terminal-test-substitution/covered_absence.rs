//! Project original licensed packet coverage onto the actual reached absence scorer.
use crate::{adaptive_law as law, envelope as host, machine as m, packet_chunks as chunks, reached, substitution,
    silent_stop as silent, typed_application as typed};
use crate::{auxiliary as aux, direct_receive as direct, hybrid, native_scored as native,
    prepending_terminal as terminal, serial_timing as serial, timing_session as timed};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub proof fn covered_absences<S,M,C,A,H,E>(game:typed::Experiment<S,C,A,H,E>,
    guide:silent::Guide<S,M,A,H,E>, table:silent::Table<M,A,H,E>,
    missing:law::Missing<M,host::Round<A,H,E>>, channels:Seq<m::Channel>, tape:C,
    model:M, history:host::History<A,H,E>, width:nat, depth:nat)
    requires silent::covered(game,guide,table,missing,channels,tape,model,history,width,depth),
    ensures reached::agrees_on_reached_absences(silent::world(table,game.policy,tape),model,
        history,host::stop(game.policy,tape),missing,|h| (game.test)(tape,h),depth),
    decreases depth,
{
    reveal(silent::covered);
    reveal(reached::agrees_on_reached_absences);
    let w = silent::world(table,game.policy,tape);
    let stop = host::stop(game.policy,tape);
    let test = |h| (game.test)(tape,h);
    if depth > 0 && !stop(history) {
        let tickets = w(model,history);
        let next = (depth-1) as nat;
        assert forall|i:int| 0 <= i < tickets.len() implies ({
            let ticket = #[trigger] tickets[i];
            match ticket.1 {
                Some(row) => reached::agrees_on_reached_absences(w,ticket.0,history.push(row),
                    stop,missing,test,next),
                None => missing(ticket.0,history) == test(history),
            }
        }) by {
            let ticket = tickets[i];
            if let Some(row) = ticket.1 {
                covered_absences(game,guide,table,missing,channels,tape,ticket.0,
                    history.push(row),width,next);
            }
        }
    }
}

// Reuse source licenses, guide cursors, steps, and journal correspondence
// when only the terminal scorer changes. The new scorer can be arbitrary
// away from absences reached by this original table and policy.
pub proof fn retest_coverage<S,M,C,A,H,E>(
    old:typed::Experiment<S,C,A,H,E>, new:typed::Experiment<S,C,A,H,E>,
    guide:silent::Guide<S,M,A,H,E>, table:silent::Table<M,A,H,E>,
    original:law::Missing<M,host::Round<A,H,E>>, replacement:law::Missing<M,host::Round<A,H,E>>,
    channels:Seq<m::Channel>, tape:C, model:M, history:host::History<A,H,E>, width:nat, depth:nat)
    requires old.policy == new.policy, old.journal == new.journal, substitution::motion(old.driver,new.driver),
        forall|s:S| #[trigger] (new.driver.vote)(s) == (new.test)(tape,(new.journal)(s)),
        silent::covered(old,guide,table,original,channels,tape,model,history,width,depth),
        reached::agrees_on_reached_absences(silent::world(table,new.policy,tape),model,history,
            host::stop(new.policy,tape),replacement,|h| (new.test)(tape,h),depth),
    ensures silent::covered(new,guide,table,replacement,channels,tape,model,history,width,depth),
    decreases depth,
{
    reveal(silent::covered);
    reveal(reached::agrees_on_reached_absences);
    let at = (guide.cursor)(model);
    let action = host::host_action(old.policy,tape,history);
    if depth > 0 && action.is_some() {
        let a = action.unwrap();
        let steps = (guide.steps)(model,history,a);
        let tickets = silent::world(table,old.policy,tape)(model,history);
        substitution::same_advance(channels,old.driver,new.driver,at,steps);
        let after = chunks::advance(channels,new.driver,at,steps);
        assert forall|i:nat| i < steps implies (new.journal)(
            (#[trigger] chunks::advance(channels,new.driver,at,i)).state.local) == history by {
            substitution::same_advance(channels,old.driver,new.driver,at,i);
        }
        assert forall|i:int| 0 <= i < tickets.len() implies ({
            let t = #[trigger] tickets[i];
            &&& (guide.cursor)(t.0) == after
            &&& match t.1 {
                Some(row) => silent::covered(new,guide,table,replacement,channels,tape,t.0,
                    history.push(row),width,(depth-1) as nat),
                None => {
                    &&& (guide.licensed_stop)(model,history,a,t.0)
                    &&& silent::at_stop(new,after,tape,history)
                    &&& replacement(t.0,history) == (new.test)(tape,history)
                }
            }
        }) by {
            let t = tickets[i];
            if let Some(row) = t.1 {
                retest_coverage(old,new,guide,table,original,replacement,channels,tape,t.0,
                    history.push(row),width,(depth-1) as nat);
            }
        }
    }
}

pub proof fn journal_absences<S,T>(world:law::Tickets<S,T>, state:S, history:Seq<T>,
    stop:law::Test<T>, test:law::Test<T>, depth:nat)
    ensures reached::agrees_on_reached_absences(world,state,history,stop,
        |_:S,h:Seq<T>| test(h),test,depth),
    decreases depth,
{
    reveal(reached::agrees_on_reached_absences);
    if depth > 0 && !stop(history) {
        let tickets = world(state,history);
        assert forall|i:int| 0 <= i < tickets.len() implies ({
            let t = #[trigger] tickets[i];
            match t.1 {
                Some(row) => reached::agrees_on_reached_absences(world,t.0,history.push(row),stop,
                    |_:S,h:Seq<T>| test(h),test,(depth-1) as nat),
                None => true,
            }
        }) by {
            let t = tickets[i];
            if let Some(row) = t.1 {
                journal_absences(world,t.0,history.push(row),stop,test,(depth-1) as nat);
            }
        }
    }
}

pub proof fn selected_coverage<D:Hash,P:Primitives,B,C,G,K,Q,V,Z,M>(
    p:substitution::Setup<P,B,C,G,K,Q,V,Z>, test:substitution::Test<Z,Q,V>,
    boundary:serial::Source<Q,V>, returns:direct::Source<Q,V>, stops:terminal::Source<Q,V>,
    roster:hybrid::Roster, body:native::Body<B,C,G,K,Q,V>, epoch:nat, address:nat, fuel:nat,
    guide:silent::Guide<substitution::Session<B,C,G,K,Q,V>,M,timed::Action<Q>,timed::Public<V>,aux::Private>,
    table:silent::Table<M,timed::Action<Q>,timed::Public<V>,aux::Private>,
    original:law::Missing<M,timed::Round<Q,V>>, replacement:law::Missing<M,timed::Round<Q,V>>,
    channels:Seq<m::Channel>, model:M, history:timed::History<Q,V>, width:nat, depth:nat)
    requires ({
        let game = terminal::experiment::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,stops,roster,body,epoch,address,fuel);
        &&& silent::covered(game,guide,table,original,channels,p.native.tape,model,history,width,depth)
        &&& reached::agrees_on_reached_absences(silent::world(table,p.policy,p.native.tape),model,history,
            host::stop(p.policy,p.native.tape),replacement,|h| test(p.native.tape,h),depth)
    }),
    ensures ({
        let game = terminal::experiment::<D,_,_,_,_,_,_,_,_>(substitution::retest(p,test),boundary,returns,stops,
            roster,body,epoch,address,fuel);
        silent::covered(game,guide,table,replacement,channels,p.native.tape,model,history,width,depth)
    }),
{
    let q = substitution::retest(p,test);
    let old = terminal::experiment::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,stops,roster,body,epoch,address,fuel);
    let new = terminal::experiment::<D,_,_,_,_,_,_,_,_>(q,boundary,returns,stops,roster,body,epoch,address,fuel);
    substitution::terminal_motion::<D,_,_,_,_,_,_,_,_>(p,test,boundary,returns,stops);
    assert forall|s:substitution::Session<B,C,G,K,Q,V>| #[trigger] (new.driver.vote)(s) ==
        (new.test)(p.native.tape,(new.journal)(s)) by {
        substitution::terminal_score::<D,_,_,_,_,_,_,_,_>(q,boundary,returns,stops,s);
    }
    retest_coverage(old,new,guide,table,original,replacement,channels,p.native.tape,model,history,width,depth);
}

pub proof fn any_journal_test<D:Hash,P:Primitives,B,C,G,K,Q,V,Z,M>(
    p:substitution::Setup<P,B,C,G,K,Q,V,Z>, test:substitution::Test<Z,Q,V>,
    boundary:serial::Source<Q,V>, returns:direct::Source<Q,V>, stops:terminal::Source<Q,V>,
    roster:hybrid::Roster, body:native::Body<B,C,G,K,Q,V>, epoch:nat, address:nat, fuel:nat,
    guide:silent::Guide<substitution::Session<B,C,G,K,Q,V>,M,timed::Action<Q>,timed::Public<V>,aux::Private>,
    table:silent::Table<M,timed::Action<Q>,timed::Public<V>,aux::Private>,
    original:law::Missing<M,timed::Round<Q,V>>,
    channels:Seq<m::Channel>, model:M, history:timed::History<Q,V>, width:nat, depth:nat)
    requires ({
        let game = terminal::experiment::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,stops,roster,body,epoch,address,fuel);
        silent::covered(game,guide,table,original,channels,p.native.tape,model,history,width,depth)
    }),
    ensures ({
        let game = terminal::experiment::<D,_,_,_,_,_,_,_,_>(substitution::retest(p,test),boundary,returns,stops,
            roster,body,epoch,address,fuel);
        silent::covered(game,guide,table,|_:M,h| test(p.native.tape,h),channels,p.native.tape,model,history,width,depth)
    }),
{
    hide(terminal::experiment);
    hide(silent::covered);
    hide(reached::agrees_on_reached_absences);
    let ballot = |h:timed::History<Q,V>| test(p.native.tape,h);
    let replacement = |_:M,h:timed::History<Q,V>| test(p.native.tape,h);
    assert(replacement =~= (|_:M,h:timed::History<Q,V>| ballot(h)));
    journal_absences(silent::world(table,p.policy,p.native.tape),model,history,host::stop(p.policy,p.native.tape),
        ballot,depth);
    selected_coverage::<D,_,_,_,_,_,_,_,_,_>(p,test,boundary,returns,stops,roster,body,epoch,address,fuel,
        guide,table,original,replacement,channels,model,history,width,depth);
}

} // verus!
