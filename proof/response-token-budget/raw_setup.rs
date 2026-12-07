//! Weight actual addressed response publications at positive-weight source setups.
use super::{horizon,sampler,sampled_stock as stock,unit_population as pop,unit_source as unit};
use crate::{interval_policy as ip,mixed_sizing::{Action,Move,SourceState,Value,View},
    original_game::{self as game,finite_oracle as law,trial_sampling as sampling},
    recorded_world as records,source_publication::{raw_length,Record}};
use committed_application::Checkpoint;
use confined_boundary::client::Primitives;
use issued_outputs::RawPort;
use owned_application::{self as real,selected_producer::Selected};
use run_custody::ApplicationRoute;
use vstd::prelude::*;

verus! {

pub type Cmd<U>=(U,Option<usize>);

/// The evidence for a setup must name the current state, command, action and
/// signal and must have survived insertion into the fixed transition table.
pub open spec fn aligned<Z,S,U,A>(t:unit::Table<S,View,Cmd<U>,Move<A>>,initial:spec_fn(Z)->S,
    obs:sampling::Observer<Z,View,Cmd<U>,Move<A>>,z:Z,e:records::Step<S,(),View,Cmd<U>,Move<A>>)->bool {
    let h=Seq::<game::Round<View>>::empty();
    (obs(z).env)(h)==Some((e.key.1,e.signal)) && (obs(z).host)(game::host_history(h),e.signal)==e.key.2
        && initial(z)==e.key.0 && records::included(t,e) && e.key.2==Move::At(e.row().public.0)
        && e.row().public.0 matches Action::Submit(0,_,4)
}

/// Each setup gets at most one credit. A missing call or an unmatched context
/// leaves it uncredited. Votes are taken before the artificial word is drawn.
pub open spec fn credited<'p,'a,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,
    P:real::PrivatePort<Selected<'a,X,F>>,Z,U,A>(
    t:unit::Table<SourceState<'p,'a,C,G,R,X,F,P>,View,Cmd<U>,Move<A>>,
    initial:spec_fn(Z)->SourceState<'p,'a,C,G,R,X,F,P>,obs:sampling::Observer<Z,View,Cmd<U>,Move<A>>,
    z:Z,ev:spec_fn(Z)->Option<Record<'p,'a,C,G,R,X,F,P,U,A>>)->nat
{
    if ev(z) matches Some(e) && aligned(t,initial,obs,z,e) && raw_length(e,0)==Some(32nat) {1} else {0}
}

proof fn dominated<Z>(rows:law::Law<Z>,f:spec_fn(Z)->nat,g:spec_fn(Z)->nat)
    requires forall|z:Z|#[trigger] f(z)<=g(z),
    ensures law::expectation(rows,f)<=law::expectation(rows,g),
    decreases rows.len(),
{
    if rows.len()>0 {
        let (z,m)=rows.last();dominated(rows.drop_last(),f,g);
        assert(m*f(z)<=m*g(z)) by(nonlinear_arith) requires f(z)<=g(z);
    }
}

/// The raw-length equivalence premise below is the postcondition of
/// source_publication::recorded on its actual returned transition.
pub proof fn gap<'p,'a,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,
    P:real::PrivatePort<Selected<'a,X,F>>,Z,U,A,S,K:Checkpoint>(
    source:joint_environment::World<SourceState<'p,'a,C,G,R,X,F,P>,u16,View,Cmd<U>,Move<A>>,
    t:unit::Table<SourceState<'p,'a,C,G,R,X,F,P>,View,Cmd<U>,Move<A>>,
    comparison:game::World<S,Option<u16>,View,Cmd<U>,Move<A>>,initial:spec_fn(Z)->SourceState<'p,'a,C,G,R,X,F,P>,
    other:spec_fn(Z)->S,obs:sampling::Observer<Z,View,Cmd<U>,Move<A>>,setup:law::Law<Z>,
    ev:spec_fn(Z)->Option<Record<'p,'a,C,G,R,X,F,P,U,A>>,receipt:spec_fn(Z,u16)->Option<ip::Chosen<K>>)
    requires unit::covers(source,t),
        forall|z:Z| #[trigger] ev(z) matches Some(e) ==> (e.row().public.0 matches Action::Submit(0,_,4) ==>
            ((e.row().public.1==Value::Bytes(ip::prefix(6,4)))==(raw_length(e,0)==Some(32nat)))),
        forall|i:int|0<=i<setup.len() && (#[trigger] setup[i]).1>0 ==>
            stock::faithful::<C,K,Z,S,Cmd<U>,A>(comparison,other,obs,setup[i].0,receipt),
    ensures ({
        let o=stock::observer(obs);
        let rp=sampling::trials(sampler(initial),o,horizon(1),setup);
        let cp=sampling::trials(sampler(other),o,horizon(1),setup);
        let positives=law::expectation(setup,|z:Z|credited(t,initial,obs,z,ev));
        game::shared_bit::accepts(unit::observed(source),rp) as int-game::shared_bit::accepts(stock::world(comparison),cp) as int
            >=65536*positives as int-2*law::weight(setup) as int
    }),
{
    let o=stock::observer(obs);
    let yes=|z:Z|pop::setup_vote(t,initial,o,z,1).unwrap_or(0);
    let credit=|z:Z|credited(t,initial,obs,z,ev);
    assert forall|z:Z|#[trigger] credit(z)<=yes(z) by {
        if credit(z)>0 {
            let e=ev(z).unwrap();
            crate::returned_calibration::interval_event::stock_header::wire_32();
            assert(e.row().public.1==Value::Bytes(stock::header()));
            assert(aligned(t,initial,obs,z,e));
            let h=Seq::<game::Round<View>>::empty();
            let cmd=(obs(z).env)(h).unwrap();
            let key=(initial(z),cmd.0,(obs(z).host)(game::host_history(h),cmd.1),());
            assert(key==e.key);
            assert(t.dom().contains(key) && t[key]==e.result);
            assert(e.row().public.0 matches Action::Submit(0,_,4));
            assert(stock::returned(t[key].1)==Some(stock::header()));
            pop::single(t,initial,obs,z);
        }
    }
    dominated(setup,credit,yes);
    pop::source_gap::<C,K,Z,SourceState<'p,'a,C,G,R,X,F,P>,S,Cmd<U>,A>(
        source,t,comparison,initial,other,obs,setup,receipt);
}
}
