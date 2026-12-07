//! Reconstruct original game prefixes from a fixed collection of transition records.
//! The records and equality of their operational states have to come from the application.
use joint_environment as game;
use vstd::prelude::*;

verus! {

pub type Key<S,C,U,A> = (S,U,A,C);
pub type Output<S,P> = (S,P,Seq<game::PrivateReply>);
pub type Table<S,C,P,U,A> = Map<Key<S,C,U,A>,Output<S,P>>;

pub ghost struct Step<S,C,P,U,A> {
    pub key:Key<S,C,U,A>,
    pub result:Output<S,P>,
    pub signal:game::Bytes,
}

impl<S,C,P,U,A> Step<S,C,P,U,A> {
    pub open spec fn row(self)->game::Round<P> {
        game::Round{signal:self.signal,public:self.result.1,private:self.result.2}
    }
}

pub open spec fn included<S,C,P,U,A>(t:Table<S,C,P,U,A>,s:Step<S,C,P,U,A>)->bool {
    t.dom().contains(s.key) && t[s.key]==s.result
}

/// Add an independently witnessed step. A repeated key must have the same
/// successor, public result and complete private reply vector.
pub open spec fn register<S,C,P,U,A>(t:Table<S,C,P,U,A>,s:Step<S,C,P,U,A>)
    ->Option<Table<S,C,P,U,A>>
{
    if t.dom().contains(s.key) && t[s.key]!=s.result {None}
    else {Some(t.insert(s.key,s.result))}
}

pub proof fn insertion<S,C,P,U,A>(t:Table<S,C,P,U,A>,s:Step<S,C,P,U,A>)
    ensures register(t,s) matches Some(next) ==> (
        included(next,s) && forall|k:Key<S,C,U,A>| t.dom().contains(k) ==> #[trigger] next[k]==t[k]
        && next.dom().contains(k)),
        register(t,s).is_none() == (t.dom().contains(s.key) && t[s.key]!=s.result),
{
}

/// The table and off-table continuation are fixed before selecting a trial.
pub open spec fn world<S,C,P,U,A>(t:Table<S,C,P,U,A>,off:game::World<S,C,P,U,A>)
    ->game::World<S,C,P,U,A>
{
    |s:S,u:U,a:A,c:C| if t.dom().contains((s,u,a,c)){t[(s,u,a,c)]}else{off(s,u,a,c)}
}

pub open spec fn represents<S,C,P,U,A>(w:game::World<S,C,P,U,A>,e:Step<S,C,P,U,A>)->bool {
    w(e.key.0,e.key.1,e.key.2,e.key.3)==e.result
}

/// Conflicting records cannot belong to a single deterministic World on this key.
pub proof fn consistency<S,C,P,U,A>(w:game::World<S,C,P,U,A>,e:Step<S,C,P,U,A>,f:Step<S,C,P,U,A>)
    requires represents(w,e),represents(w,f),e.key==f.key,
    ensures e.result==f.result,
{}

pub open spec fn trail<S,C,P,U,A>(xs:Seq<Step<S,C,P,U,A>>)->game::History<P> {
    xs.map(|_:int,e:Step<S,C,P,U,A>|e.row())
}

pub open spec fn ending<S,C,P,U,A>(s:S,xs:Seq<Step<S,C,P,U,A>>)->S {
    if xs.len()==0 {s} else {xs.last().result.0}
}

/// Only the reached calls require records. The host receives the game's own
/// public history and current signal; the environment receives the whole history.
pub open spec fn aligned<S,C,P,U,A>(t:Table<S,C,P,U,A>,env:game::Env<P,U>,host:game::Host<P,A>,
    s:S,h:game::History<P>,coins:Seq<C>,xs:Seq<Step<S,C,P,U,A>>)->bool
    decreases xs.len(),
{
    if xs.len()==0 {true} else {
        let e=xs[0];
        &&& coins.len()>0 && e.key.0==s && e.key.3==coins[0]
        &&& env(h)==Some((e.key.1,e.signal))
        &&& host(game::host_history(h),e.signal)==e.key.2
        &&& included(t,e)
        &&& aligned(t,env,host,e.result.0,h.push(e.row()),coins.skip(1),xs.skip(1))
    }
}

/// Run the actual joint game. Any off-table completion has the same recorded
/// prefix. The remaining game starts at the actual successor on the unused tape.
pub proof fn suffix<S,C,P,U,A>(t:Table<S,C,P,U,A>,off:game::World<S,C,P,U,A>,
    env:game::Env<P,U>,host:game::Host<P,A>,s:S,h:game::History<P>,coins:Seq<C>,xs:Seq<Step<S,C,P,U,A>>)
    requires aligned(t,env,host,s,h,coins,xs),
    ensures xs.len()<=coins.len(), ({
        let w=world(t,off);let past=h+trail(xs);
        &&& game::run(w,env,host,s,h,coins)==
            game::run(w,env,host,ending(s,xs),past,coins.skip(xs.len() as int))
    }),
    decreases xs.len(),
{
    if xs.len()==0 {
        assert(h+trail(xs) =~= h);
        assert(coins.skip(0) =~= coins);
    } else {
        let e=xs[0];let rest=xs.skip(1);let w=world(t,off);
        assert(w(s,e.key.1,e.key.2,coins[0])==e.result);
        assert(game::advance(w,host,s,h,(e.key.1,e.signal),coins[0])==(e.result.0,e.row()));
        suffix(t,off,env,host,e.result.0,h.push(e.row()),coins.skip(1),rest);
        assert(h.push(e.row())+trail(rest) =~= h+trail(xs));
        assert(coins.skip(1).skip(rest.len() as int) =~= coins.skip(xs.len() as int));
        if rest.len()>0 {assert(rest.last()==xs.last());}
    }
}

pub proof fn stopped_trial<S,C,P,U,A>(t:Table<S,C,P,U,A>,off:game::World<S,C,P,U,A>,
    v:game::Trial<S,C,P,U,A>,xs:Seq<Step<S,C,P,U,A>>)
    requires aligned(t,v.env,v.host,v.state,Seq::empty(),v.tape,xs),
        xs.len()==v.tape.len() || (v.env)(trail(xs)).is_none(),
    ensures game::bit(world(t,off),v)==(if (v.test)(trail(xs)){1nat}else{0nat}),
{
    suffix(t,off,v.env,v.host,v.state,Seq::empty(),v.tape,xs);
    assert(Seq::<game::Round<P>>::empty()+trail(xs) =~= trail(xs));
}

}
