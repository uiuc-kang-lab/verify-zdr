//! Automatic lookup for real source records, whose keys include the supplied u16 on every call.
use super::{compact_game as online,horizon,online_lookup as lookup,sampler};
use crate::{original_game::{self as game,finite_oracle::Law,recorded_trial as typed,trial_sampling as sampling},
    recorded_world as records};
use joint_environment as app;
use vstd::prelude::*;

verus! {

pub type Table<S,P,U,A> = records::Table<S,u16,P,U,A>;

/// Inject the raw source key into the shared walker without merging distinct words.
pub open spec fn encoded<S,P,U,A>(t:Table<S,P,U,A>)->lookup::Table<S,P,U,A> {
    let keys=t.dom().map_by(
        |k:records::Key<S,u16,U,A>|(k.0,k.1,k.2,Some(k.3)),
        |k:records::Key<S,Option<u16>,U,A>|(k.0,k.1,k.2,k.3.unwrap_or(0)));
    Map::new(keys,|k:records::Key<S,Option<u16>,U,A>|t[(k.0,k.1,k.2,k.3.unwrap())])
}

pub open spec fn indexed<S,U,A>()->online::Use<S,U,A> { |_,_,_|true }

pub open spec fn step<S,P,U,A>(e:records::Step<S,u16,P,U,A>)->records::Step<S,Option<u16>,P,U,A> {
    records::Step{key:(e.key.0,e.key.1,e.key.2,Some(e.key.3)),result:e.result,signal:e.signal}
}

pub proof fn preserves<S,P,U,A>(t:Table<S,P,U,A>,e:records::Step<S,u16,P,U,A>,s:S,u:U,a:A)
    ensures records::included(encoded(t),step(e))==records::included(t,e),
        step(e).row()==e.row(),
        !encoded(t).dom().contains((s,u,a,None)),
{
    broadcast use vstd::set::Set::lemma_map_by_contains;
}

pub open spec fn continuation<S,P,U,A>(off:app::World<S,u16,P,U,A>)->app::World<S,Option<u16>,P,U,A>{
    |s:S,u:U,a:A,c:Option<u16>|off(s,u,a,c.unwrap_or(0))
}

pub open spec fn world<S,P,U,A>(t:Table<S,P,U,A>,off:app::World<S,u16,P,U,A>)->game::World<S,nat,P,U,A> {
    typed::draw_world(typed::lift(records::world(t,off)),|i:nat|i as u16)
}

pub proof fn same_world<S,P,U,A>(t:Table<S,P,U,A>,off:app::World<S,u16,P,U,A>)
    ensures online::per_round(typed::lift(records::world(encoded(t),continuation(off))),indexed())==world(t,off),
{
    broadcast use vstd::set::Set::lemma_map_by_contains;
    let left=online::per_round(typed::lift(records::world(encoded(t),continuation(off))),indexed());
    assert(left =~= world(t,off));
}

pub open spec fn vote<S,P,U,A>(t:Table<S,P,U,A>,v:game::Trial<S,nat,P,U,A>)->Option<nat>{
    lookup::vote(encoded(t),indexed(),v)
}

pub proof fn bit_vote<S,P,U,A>(t:Table<S,P,U,A>,v:game::Trial<S,nat,P,U,A>)
    ensures vote(t,v) matches Some(n) ==> n==0 || n==1,
{
}

pub proof fn certified<S,P,U,A>(t:Table<S,P,U,A>,off:app::World<S,u16,P,U,A>,v:game::Trial<S,nat,P,U,A>)
    ensures vote(t,v) matches Some(n) ==> game::bit(world(t,off),v)==n,
{
    same_world(t,off);
    lookup::certified(encoded(t),indexed(),continuation(off),v);
}

pub open spec fn accepting<S,P,U,A>(t:Table<S,P,U,A>,pop:Law<game::Trial<S,nat,P,U,A>>)->nat{
    lookup::accepting(encoded(t),indexed(),pop)
}

pub open spec fn unresolved<S,P,U,A>(t:Table<S,P,U,A>,pop:Law<game::Trial<S,nat,P,U,A>>)->nat{
    lookup::unresolved(encoded(t),indexed(),pop)
}

pub proof fn weighted<S,P,U,A>(t:Table<S,P,U,A>,off:app::World<S,u16,P,U,A>,pop:Law<game::Trial<S,nat,P,U,A>>)
    ensures accepting(t,pop)<=game::shared_bit::accepts(world(t,off),pop)<=accepting(t,pop)+unresolved(t,pop),
{
    same_world(t,off);
    lookup::weighted(encoded(t),indexed(),continuation(off),pop);
}

pub proof fn sampled<Z,S,P,U,A>(t:Table<S,P,U,A>,off:app::World<S,u16,P,U,A>,initial:spec_fn(Z)->S,
    obs:sampling::Observer<Z,P,U,A>,setup:Law<Z>,d:nat)
    ensures ({
        let pop=sampling::trials(sampler(initial),obs,horizon(d),setup);
        accepting(t,pop)<=game::shared_bit::accepts(world(t,off),pop)<=accepting(t,pop)+unresolved(t,pop)
    }),
{
    weighted(t,off,sampling::trials(sampler(initial),obs,horizon(d),setup));
}

}
