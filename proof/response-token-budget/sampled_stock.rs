//! The stock four-byte header test on the actual one-round fair-word game.
use super::{compact_game as online,horizon,sampler,source_lookup,sums,trial_ballot,weighted_trials,whole_trial};
use crate::{adaptive_law,interval_policy as ip,mixed_sizing::{Action,Move,Value,View},
    original_game::{self as game,finite_oracle as law,recorded_trial as typed,trial_sampling as sampling},recorded_world as records,
    returned_calibration::interval_event::stock_header,tape_law as tape};
use committed_application::Checkpoint;
use confined_boundary::client::Primitives;
use vstd::prelude::*;

verus! {

pub open spec fn header()->Seq<u8> {seq![0u8,0u8,0u8,32u8]}

pub open spec fn returned(public:View)->Option<Seq<u8>> {
    match public {
        (Action::Submit(0,_,4),Value::Bytes(bytes))=>Some(bytes),
        _=>None,
    }
}

pub open spec fn test(h:game::History<View>)->bool {
    h.len()==1 && returned(h[0].public)==Some(header())
}

pub open spec fn observer<Z,U,A>(obs:sampling::Observer<Z,View,U,Move<A>>)->sampling::Observer<Z,View,U,Move<A>>{
    |z:Z|sampling::Strategies{env:obs(z).env,host:obs(z).host,test:|h:game::History<View>|test(h)}
}

pub open spec fn world<S,U,A>(w:game::World<S,Option<u16>,View,U,Move<A>>)->game::World<S,nat,View,U,Move<A>> {
    online::per_round(w,|_,_,a:Move<A>|a matches Move::At(Action::Submit(..)))
}

/// A reported addressed byte vector follows the issued action. Its bytes come
/// from the reached call's Chosen record, or are empty in the absence of a return.
pub open spec fn faithful<C:Primitives,K:Checkpoint,Z,S,U,A>(w:game::World<S,Option<u16>,View,U,Move<A>>,
    initial:spec_fn(Z)->S,obs:sampling::Observer<Z,View,U,Move<A>>,z:Z,receipt:spec_fn(Z,u16)->Option<ip::Chosen<K>>)->bool {
    let h=Seq::<game::Round<View>>::empty();
    match (obs(z).env)(h) {
        None=>true,
        Some(cmd)=>{
            let a=(obs(z).host)(game::host_history(h),cmd.1);
            forall|i:u16|{
                let output=world(w)(initial(z),cmd.0,a,i as nat).1;
                returned(output) matches Some(bytes) ==> (a==Move::At(output.0) && match #[trigger] receipt(z,i){
                    Some(r)=>r.valid::<C>(0,256,61440,4) && r.word()==i && bytes==r.record().cut().bytes,
                    None=>bytes.len()==0,
                })
            }
        }
    }
}

proof fn matching<C:Primitives,K:Checkpoint>(r:ip::Chosen<K>)
    requires r.valid::<C>(0,256,61440,4),r.record().cut().bytes==header(),
    ensures r.record().cut().initial_header() && (r.word()==6 || r.word()==36871),
{
    let body=ip::selected(256,61440,r.word());
    stock_header::wire_32();stock_header::matches_word(r.word(),6);
    assert(ip::size(256,61440)==36865);
    assert(body<36865);
    ip::prefix_class(body,6,4);
}

proof fn count(f:tape::Ballot,n:nat)
    requires n<=65536,forall|i:nat|i<65536 && #[trigger] f(seq![i]) ==> i==6 || i==36871,
    ensures adaptive_law::sum(tape::slots(n),tape::branches(65536,0,f))
        <=(if n>6{1nat}else{0nat})+(if n>36871{1nat}else{0nat}),
    decreases n,
{
    if n>0{
        let i=(n-1) as nat;count(f,i);
        assert(tape::slots(n).drop_last() =~= tape::slots(i));
        assert(tape::slots(n).last()==i);
        assert(seq![i]+Seq::<nat>::empty() =~= seq![i]);
        if f(seq![i]) {assert(i==6 || i==36871);}
    }
}

pub proof fn one_setup<C:Primitives,K:Checkpoint,Z,S,U,A>(w:game::World<S,Option<u16>,View,U,Move<A>>,
    initial:spec_fn(Z)->S,obs:sampling::Observer<Z,View,U,Move<A>>,z:Z,receipt:spec_fn(Z,u16)->Option<ip::Chosen<K>>)
    requires faithful::<C,K,Z,S,U,A>(w,initial,obs,z,receipt),
    ensures tape::tally(65536,1,trial_ballot(initial,observer(obs),z,whole_trial::full(world(w))))<=2,
{
    reveal_with_fuel(game::run,2);
    let f=trial_ballot(initial,observer(obs),z,whole_trial::full(world(w)));
    let h=Seq::<game::Round<View>>::empty();
    assert forall|i:nat|i<65536 && #[trigger] f(seq![i]) implies i==6 || i==36871 by {
        let t=seq![i];assert(t.skip(1) =~= Seq::<nat>::empty());
        if let Some(cmd)=(obs(z).env)(h){
            let a=(obs(z).host)(game::host_history(h),cmd.1);
            let r=world(w)(initial(z),cmd.0,a,i);
            let row=game::Round{signal:cmd.1,public:r.1,private:r.2};
            assert(game::run(world(w),obs(z).env,obs(z).host,initial(z),h,t)==h.push(row));
            assert(returned(r.1)==Some(header()));
            let witness=receipt(z,i as u16);
            assert(i as u16 as nat==i);
            assert(witness.is_some());
            matching::<C,K>(witness.unwrap());
        }
    }
    count(f,65536);
}

proof fn average<Z>(setup:law::Law<Z>,f:spec_fn(Z)->nat)
    requires forall|i:int|0<=i<setup.len() && (#[trigger] setup[i]).1>0 ==> f(setup[i].0)<=2,
    ensures law::expectation(setup,f)<=2*law::weight(setup),
    decreases setup.len(),
{
    if setup.len()>0{
        let prior=setup.drop_last();let (z,m)=setup.last();
        assert forall|i:int|0<=i<prior.len() && (#[trigger] prior[i]).1>0 implies f(prior[i].0)<=2 by {
            assert(prior[i]==setup[i]);
        }
        average(prior,f);
        assert(setup.last()==setup[setup.len()-1]);
        assert(m*f(z)<=2*m) by(nonlinear_arith) requires m==0 || f(z)<=2;
    }
}

/// Every setup keeps its original weight. Publication and empty returns can
/// depend on the word. Neither a prior stop nor a silent row passes this test.
pub proof fn sampled<C:Primitives,K:Checkpoint,Z,S,U,A>(w:game::World<S,Option<u16>,View,U,Move<A>>,
    initial:spec_fn(Z)->S,obs:sampling::Observer<Z,View,U,Move<A>>,setup:law::Law<Z>,receipt:spec_fn(Z,u16)->Option<ip::Chosen<K>>)
    requires forall|i:int|0<=i<setup.len() && (#[trigger] setup[i]).1>0 ==>
        faithful::<C,K,Z,S,U,A>(w,initial,obs,setup[i].0,receipt),
    ensures ({
        let pop=sampling::trials(sampler(initial),observer(obs),horizon(1),setup);
        &&& game::shared_bit::accepts(world(w),pop)<=2*law::weight(setup)
        &&& law::weight(pop)==65536*law::weight(setup)
    }),
{
    let o=observer(obs);let pop=sampling::trials(sampler(initial),o,horizon(1),setup);
    let b=whole_trial::full(world(w));
    let score=|t:game::Trial<S,nat,View,U,Move<A>>|if b(t){1nat}else{0nat};
    assert(score =~= (|t:game::Trial<S,nat,View,U,Move<A>>|game::bit(world(w),t)));
    let f=|z:Z|tape::tally(65536,1,trial_ballot(initial,o,z,b));
    weighted_trials(initial,o,setup,b,1);sums(pop,score);sums(setup,f);
    assert forall|i:int|0<=i<setup.len() && (#[trigger] setup[i]).1>0 implies f(setup[i].0)<=2 by {
        one_setup::<C,K,Z,S,U,A>(w,initial,obs,setup[i].0,receipt);
    }
    average(setup,f);
    let tickets=sampling::tickets(setup,16);
    let project=|x:(Z,Seq<bool>)|sampling::sample(sampler(initial),o,horizon(1),x.0,x.1);
    let one=|_:game::Trial<S,nat,View,U,Move<A>>|1nat;
    game::weighted_push(tickets,project,one);law::constant(pop,one,1);
    law::constant(tickets,|x:(Z,Seq<bool>)|one(project(x)),1);
    sampling::ticket_weight(setup,16);game::causal_coin_tree::fair_support(16);
    assert(law::power(2,16)==65536) by(compute_only);
}

/// Compare the same fixed header test in both arms. Only certified source
/// tickets contribute to the measured lower bound.
pub proof fn source_gap<C:Primitives,K:Checkpoint,Z,R,S,U,A>(
    source:joint_environment::World<R,u16,View,U,Move<A>>,table:source_lookup::Table<R,View,U,Move<A>>,
    w:game::World<S,Option<u16>,View,U,Move<A>>,real_initial:spec_fn(Z)->R,initial:spec_fn(Z)->S,
    obs:sampling::Observer<Z,View,U,Move<A>>,setup:law::Law<Z>,receipt:spec_fn(Z,u16)->Option<ip::Chosen<K>>)
    requires typed::extends(source,table),forall|i:int|0<=i<setup.len() && (#[trigger] setup[i]).1>0 ==>
        faithful::<C,K,Z,S,U,A>(w,initial,obs,setup[i].0,receipt),
    ensures ({
        let o=observer(obs);
        let source_population=sampling::trials(sampler(real_initial),o,horizon(1),setup);
        let comparison=sampling::trials(sampler(initial),o,horizon(1),setup);
        let source_world=typed::draw_world(typed::lift(source),|i:nat|i as u16);
        game::shared_bit::accepts(source_world,source_population) as int-game::shared_bit::accepts(world(w),comparison) as int
            >=source_lookup::accepting(table,source_population) as int-2*law::weight(setup) as int
    }),
{
    sampled::<C,K,Z,S,U,A>(w,initial,obs,setup,receipt);
    source_lookup::sampled(table,source,real_initial,observer(obs),setup,1);
    assert(records::world(table,source) =~= source);
}

}
