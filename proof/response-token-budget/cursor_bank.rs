//! Construct the two finite transition tables from paired cursor and optional-word records.
use super::{bank_game, compact_game as online, horizon, sampler};
use crate::{fair_word::value,original_game::{self as game,causal_coin_tree::{fair,Tape},
    finite_oracle::{expectation,Law},preloaded_trial as stored,recorded_trial as typed,trial_sampling as sampling},
    recorded_world as records};
use stored::{Setup,State};
use joint_environment as app;
use vstd::prelude::*;

verus! {

pub ghost struct Pair<S,J,P,U,A> {
    pub stored:records::Step<State<S,J>,(),P,U,A>,
    pub normalized:records::Step<Setup<S,J>,Option<u16>,P,U,A>,
}

pub ghost struct Tables<S,J,P,U,A> {
    pub stored:records::Table<State<S,J>,(),P,U,A>,
    pub normalized:records::Table<Setup<S,J>,Option<u16>,P,U,A>,
}

pub open spec fn word_key<S,J,U,A>(k:records::Key<State<S,J>,(),U,A>,draw:online::Use<Setup<S,J>,U,A>)
    ->records::Key<Setup<S,J>,Option<u16>,U,A>
{
    let x=k.0;
    let z=(x.0,x.1);
    (z,k.1,k.2,if draw(z,k.1,k.2){Some(value(x.2.skip(x.3 as int).take(16)) as u16)}else{None})
}

pub open spec fn restore<S,J,P,U,A>(k:records::Key<State<S,J>,(),U,A>,r:records::Output<Setup<S,J>,P>,
    draw:online::Use<Setup<S,J>,U,A>)->records::Output<State<S,J>,P>
{
    let x=k.0;
    ((r.0.0,r.0.1,x.2,if draw((x.0,x.1),k.1,k.2){x.3+16}else{x.3}),r.1,r.2)
}

pub open spec fn shape<S,J,P,U,A>(p:Pair<S,J,P,U,A>,draw:online::Use<Setup<S,J>,U,A>)->bool {
    let k=p.stored.key;
    let x=k.0;
    &&& x.3<=x.2.len()
    &&& draw((x.0,x.1),k.1,k.2) ==> x.3+16<=x.2.len()
    &&& p.normalized.key==word_key(k,draw)
    &&& p.stored.result==restore(k,p.normalized.result,draw)
    &&& p.stored.signal==p.normalized.signal
}

pub open spec fn append<S,J,P,U,A>(t:Tables<S,J,P,U,A>,p:Pair<S,J,P,U,A>,draw:online::Use<Setup<S,J>,U,A>)
    ->Option<Tables<S,J,P,U,A>>
{
    let s=records::register(t.stored,p.stored);
    let n=records::register(t.normalized,p.normalized);
    if shape(p,draw) && s.is_some() && n.is_some(){
        Some(Tables{stored:s.unwrap(),normalized:n.unwrap()})
    }else{None}
}

pub open spec fn build<S,J,P,U,A>(xs:Seq<Pair<S,J,P,U,A>>,draw:online::Use<Setup<S,J>,U,A>)
    ->Option<Tables<S,J,P,U,A>> decreases xs.len(),
{
    if xs.len()==0{Some(Tables{stored:Map::empty(),normalized:Map::empty()})}
    else{match build(xs.drop_last(),draw){None=>None,Some(t)=>append(t,xs.last(),draw)}}
}

pub open spec fn linked<S,J,P,U,A>(t:Tables<S,J,P,U,A>,draw:online::Use<Setup<S,J>,U,A>)->bool {
    forall|k:records::Key<State<S,J>,(),U,A>| #[trigger] t.stored.dom().contains(k) ==> {
        let n=word_key(k,draw);
        t.normalized.dom().contains(n) && t.stored[k]==restore(k,t.normalized[n],draw)
    }
}

pub open spec fn includes<S,J,P,U,A>(t:Tables<S,J,P,U,A>,p:Pair<S,J,P,U,A>)->bool {
    records::included(t.stored,p.stored) && records::included(t.normalized,p.normalized)
}

/// A repeated normalized key must preserve its complete result even when the
/// stored witnesses carry different tapes. Failure propagates through the fold.
pub proof fn registration<S,J,P,U,A>(t:Tables<S,J,P,U,A>,p:Pair<S,J,P,U,A>,draw:online::Use<Setup<S,J>,U,A>)
    ensures append(t,p,draw).is_none()==(!shape(p,draw)
        || (t.normalized.dom().contains(p.normalized.key) && t.normalized[p.normalized.key]!=p.normalized.result)
        || (t.stored.dom().contains(p.stored.key) && t.stored[p.stored.key]!=p.stored.result)),
{
    records::insertion(t.normalized,p.normalized);
    records::insertion(t.stored,p.stored);
}

pub proof fn built<S,J,P,U,A>(xs:Seq<Pair<S,J,P,U,A>>,draw:online::Use<Setup<S,J>,U,A>)
    ensures build(xs,draw) matches Some(t) ==> (linked(t,draw)
        && forall|i:int| 0<=i<xs.len() ==> includes(t,#[trigger] xs[i]) && shape(xs[i],draw)),
    decreases xs.len(),
{
    reveal_with_fuel(build,2);
    if xs.len()==0{
        assert(linked(build(xs,draw).unwrap(),draw));
    }else if build(xs,draw).is_some(){
        let prefix=xs.drop_last();
        assert(build(prefix,draw).is_some());
        let old=build(prefix,draw).unwrap();
        let p=xs.last();
        let next=build(xs,draw).unwrap();
        built(prefix,draw);
        records::insertion(old.stored,p.stored);
        records::insertion(old.normalized,p.normalized);
        assert forall|k:records::Key<State<S,J>,(),U,A>| #[trigger] next.stored.dom().contains(k) implies {
            let n=word_key(k,draw);
            next.normalized.dom().contains(n) && next.stored[k]==restore(k,next.normalized[n],draw)
        } by {
            if k!=p.stored.key{
                let n=word_key(k,draw);
                assert(old.stored.dom().contains(k));
                assert(old.normalized.dom().contains(n));
                assert(old.stored[k]==restore(k,old.normalized[n],draw));
            }
        }
        assert(linked(next,draw));
        assert forall|i:int| 0<=i<xs.len() implies includes(next,#[trigger] xs[i]) && shape(xs[i],draw) by {
            if i<prefix.len(){
                assert(xs[i]==prefix[i]);
                assert(includes(old,prefix[i]));
            }else{assert(xs[i]==p);}
        }
    }
}

pub proof fn extends<S,J,P,U,A>(xs:Seq<Pair<S,J,P,U,A>>,draw:online::Use<Setup<S,J>,U,A>,
    off:app::World<Setup<S,J>,Option<u16>,P,U,A>,t:Tables<S,J,P,U,A>)
    requires build(xs,draw)==Some(t),
    ensures typed::extends(bank_game::backed(records::world(t.normalized,off),draw),t.stored),
{
    built(xs,draw);
    assert(linked(t,draw));
    let w=bank_game::backed(records::world(t.normalized,off),draw);
    assert forall|k:records::Key<State<S,J>,(),U,A>| t.stored.dom().contains(k) implies
        w(k.0,k.1,k.2,k.3)==#[trigger] t.stored[k] by {
        let n=word_key(k,draw);
        assert(t.normalized.dom().contains(n));
        assert(w(k.0,k.1,k.2,k.3)==restore(k,t.normalized[n],draw));
    }
}

pub proof fn online_bounds<S,J,P,U,A>(xs:Seq<Pair<S,J,P,U,A>>,draw:online::Use<Setup<S,J>,U,A>,
    off:app::World<Setup<S,J>,Option<u16>,P,U,A>,obs:sampling::Observer<Setup<S,J>,P,U,A>,
    setup:Law<Setup<S,J>>,d:nat,t:Tables<S,J,P,U,A>,e:typed::Evidence<State<S,J>,(),P,U,A>)
    requires build(xs,draw)==Some(t),
    ensures ({
        let w=records::world(t.normalized,off);
        let read=|_:nat|();
        let yes=|v:game::Trial<State<S,J>,nat,P,U,A>|typed::vote(t.stored,v,read,e).unwrap_or(0);
        let unknown=|v:game::Trial<State<S,J>,nat,P,U,A>|if typed::vote(t.stored,v,read,e).is_none(){1nat}else{0nat};
        let lower=expectation(setup,|z:Setup<S,J>|expectation(fair(16*d),|b:Tape|yes(stored::trial(obs,z,b,d))));
        let missing=expectation(setup,|z:Setup<S,J>|expectation(fair(16*d),|b:Tape|unknown(stored::trial(obs,z,b,d))));
        let accepted=game::shared_bit::accepts(online::per_round(typed::lift(w),draw),
            sampling::trials(sampler(|z:Setup<S,J>|z),obs,horizon(d),setup));
        lower<=accepted<=lower+missing
    }),
{
    extends(xs,draw,off,t);
    bank_game::online_bounds(records::world(t.normalized,off),draw,obs,setup,d,t.stored,e);
}

}
