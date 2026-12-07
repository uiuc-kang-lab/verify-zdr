//! Specialize an independently qualified action-indexed terminal source.
use crate::{auxiliary as aux, direct_receive as direct, envelope as host, hybrid, machine as m, native_scored as native,
    prepending_terminal as terminal, serial, serial_timing as gate, timing_session as timing};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub type View<Q,V> = host::HostView<timing::Action<Q>,timing::Public<V>>;
pub type Policy<Z,Q,V> = host::Policy<Z,timing::Action<Q>,timing::Public<V>>;
pub type Source<Q,V> = spec_fn(gate::Gate, View<Q,V>, timing::Action<Q>) -> Option<terminal::Receipt>;

pub open spec fn specialize<Z,Q,V>(source: Source<Q,V>, policy: Policy<Z,Q,V>, tape: Z)
    -> terminal::Source<Q,V>
{
    |g: gate::Gate, view: View<Q,V>| match policy(tape,view) {
        Some(action) => source(g,view,action),
        None => None,
    }
}

pub proof fn lookup_at_choice<Z,Q,V>(
    source: Source<Q,V>, policy: Policy<Z,Q,V>, tape: Z, g: gate::Gate, view: View<Q,V>,
)
    ensures if let Some(action) = policy(tape,view) {
        specialize(source,policy,tape)(g,view) == source(g,view,action)
    } else {
        specialize(source,policy,tape)(g,view).is_none()
    },
{}

pub open spec fn selected<P:Primitives,B,C,G,K,Q,V,Z>(p: timing::Setup<P,B,C,G,K,Q,V,Z>,
    source: Source<Q,V>) -> terminal::Source<Q,V>
{
    specialize(source,p.policy,p.native.tape)
}

// Restrict correspondence to fresh states where the existing driver can query
// the terminal source. The predicate still ranges over the full driver domain.
pub open spec fn agrees<P:Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, source: Source<Q,V>, original: terminal::Source<Q,V>,
) -> bool {
    forall|s: gate::Session<B,C,G,K,Q,V>| #[trigger] terminal::fresh(s) ==> {
        let view = host::host_view(s.timed.journal);
        original(s.gate,view) == selected(p,source)(s.gate,view)
    }
}

pub proof fn same_plan<D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, source: Source<Q,V>, original: terminal::Source<Q,V>,
    s: gate::Session<B,C,G,K,Q,V>,
)
    requires terminal::fresh(s) ==> original(s.gate,host::host_view(s.timed.journal))
        == selected(p,source)(s.gate,host::host_view(s.timed.journal)),
    ensures terminal::plan::<D,_,_,_,_,_,_,_,_>(p,original,s)
        == terminal::plan::<D,_,_,_,_,_,_,_,_>(p,selected(p,source),s),
{}

pub proof fn same_driver<D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: gate::Source<Q,V>, returns: direct::Source<Q,V>,
    source: Source<Q,V>, original: terminal::Source<Q,V>,
)
    requires agrees(p,source,original),
    ensures terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,original)
        =~= terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,selected(p,source)),
{
    let left = terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,original);
    let right = terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,selected(p,source));
    assert forall|s: gate::Session<B,C,G,K,Q,V>| #[trigger] (left.choose)(s) == (right.choose)(s) by {
        same_plan::<D,_,_,_,_,_,_,_,_>(p,source,original,s);
    }
    assert forall|s: gate::Session<B,C,G,K,Q,V>, e:m::Event|
        #[trigger] (left.receive)(s,e) == (right.receive)(s,e) by {
        same_plan::<D,_,_,_,_,_,_,_,_>(p,source,original,s);
    }
    assert(left.choose =~= right.choose);
    assert(left.receive =~= right.receive);
}

pub proof fn same_experiment<D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: gate::Source<Q,V>, returns: direct::Source<Q,V>,
    source: Source<Q,V>, original: terminal::Source<Q,V>, roster: hybrid::Roster,
    body: native::Body<B,C,G,K,Q,V>, epoch: nat, address: nat, fuel: nat,
)
    requires agrees(p,source,original),
    ensures terminal::experiment::<D,_,_,_,_,_,_,_,_>(
        p,boundary,returns,original,roster,body,epoch,address,fuel)
        =~= terminal::experiment::<D,_,_,_,_,_,_,_,_>(
            p,boundary,returns,selected(p,source),roster,body,epoch,address,fuel),
{
    same_driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,source,original);
}

pub proof fn host_stop<D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: gate::Source<Q,V>, returns: direct::Source<Q,V>,
    source: Source<Q,V>, s: gate::Session<B,C,G,K,Q,V>,
)
    requires timing::selected(p,s.timed).is_none(),
    ensures ({
        let source = selected(p,source);
        let z = terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,source);
        &&& source(s.gate,host::host_view(s.timed.journal)).is_none()
        &&& terminal::plan::<D,_,_,_,_,_,_,_,_>(p,source,s) == terminal::Plan::Delegate
        &&& terminal::coverage_admissible::<D,_,_,_,_,_,_,_,_>(p,source,s)
        &&& (z.choose)(s).is_none()
    }),
{}

pub proof fn unresolved_if_unqualified<D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: gate::Source<Q,V>, returns: direct::Source<Q,V>,
    source: Source<Q,V>, s: gate::Session<B,C,G,K,Q,V>,
    action: timing::Action<Q>, r: terminal::Receipt, event: m::Event,
)
    requires terminal::fresh(s), timing::selected(p,s.timed) == Some(action),
        source(s.gate,host::host_view(s.timed.journal),action) == Some(r),
        r.disclosure is Observable || action != aux::Action::Packet(r.token.original.action)
            || !terminal::qualifies::<D,_,_,_,_,_,_,_,_>(p,s,r),
    ensures ({
        let source = selected(p,source);
        let z = terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,source);
        &&& terminal::plan::<D,_,_,_,_,_,_,_,_>(p,source,s) == terminal::Plan::Unresolved
        &&& !terminal::coverage_admissible::<D,_,_,_,_,_,_,_,_>(p,source,s)
        &&& (z.choose)(s).is_none() && (z.receive)(s,event) == s
    }),
{}

pub proof fn silent_matching_cut<D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    p: timing::Setup<P,B,C,G,K,Q,V,Z>, boundary: gate::Source<Q,V>, returns: direct::Source<Q,V>,
    source: Source<Q,V>, channels: Seq<m::Channel>, s: m::State<gate::Session<B,C,G,K,Q,V>>,
    r: terminal::Receipt, fuel: nat,
)
    requires fuel > 0, r.disclosure is Silent,
        terminal::qualifies::<D,_,_,_,_,_,_,_,_>(p,s.local,r),
        source(s.local.gate,host::host_view(s.local.timed.journal),
            aux::Action::Packet(r.token.original.action)) == Some(r),
    ensures ({
        let source = selected(p,source);
        let z = terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,source);
        let after = m::step(channels,z,s,m::Command::Local);
        &&& terminal::coverage_admissible::<D,_,_,_,_,_,_,_,_>(p,source,s.local)
        &&& (z.choose)(s.local) == Some(m::Command::Local)
        &&& after.local.timed == s.local.timed && after.phases == s.phases
        &&& after.local.gate.mode == serial::Mode::Retired && after.local.gate.pending.is_none()
        &&& after.local.gate.completed == s.local.gate.completed.push(serial::Completed {
            token: r.token, outcome: gate::outcome(r.failure),
        })
        &&& (z.choose)(after.local).is_none()
        &&& m::run(channels,z,s,fuel) == after.local
        &&& (z.vote)(after.local) == (z.vote)(s.local)
    }),
{
    terminal::silent_failure_keeps_reached_score::<D,_,_,_,_,_,_,_,_>(
        p,boundary,returns,selected(p,source),channels,s,r,fuel);
}

}
