//! Map the executed uniform four-case batch into the original one-round stock game.
use super::{fresh_mass as mass,horizon,sampler,sampled_stock,sums,trial_ballot,weighted_trials,whole_trial,stock_range as range};
use crate::{four_setup::{self as workload,Setup},fresh_batch::{Entry,Result},
    mixed_sizing::{Move,View},original_game::{self as game,finite_oracle as law,trial_sampling as sampling}};
use committed_application::Checkpoint;
use confined_boundary::client::Primitives;
use vstd::prelude::*;

verus! {

proof fn sum_four<X>(d:law::Law<X>,f:spec_fn(X)->nat)
    requires d.len()==4,
    ensures law::expectation(d,f)==d[0].1*f(d[0].0)+d[1].1*f(d[1].0)+d[2].1*f(d[2].0)+d[3].1*f(d[3].0),
{
    let p=d.drop_last();let q=p.drop_last();let r=q.drop_last();
    assert(d.last()==d[3] && p.last()==d[2] && q.last()==d[1] && r.last()==d[0]);
    reveal_with_fuel(law::expectation,5);
}

pub proof fn enumeration(rows:Seq<Entry<Setup,Result>>)
    requires workload::complete(rows),
    ensures law::weight(mass::setups(rows))==4,
        law::expectation(mass::outcomes(rows),|r:Result|mass::terminal(r))==workload::public_count(rows),
        forall|b:bool,c:bool|({
            let k=#[trigger] workload::label(b,c);
            law::expectation(mass::setups(rows),|s:Setup|if s==k{1nat}else{0nat})==1
        }),
{
    let setups=mass::setups(rows);let outcomes=mass::outcomes(rows);
    assert(setups =~= seq![(Setup::Unavailable,1nat),(Setup::Denied,1nat),(Setup::Quiet,1nat),(Setup::Enabled,1nat)]);
    assert(outcomes =~= seq![(rows[0].value,1nat),(rows[1].value,1nat),(rows[2].value,1nat),(rows[3].value,1nat)]);
    sum_four(outcomes,|r:Result|mass::terminal(r));
    mass::point(rows[0].value);mass::point(rows[1].value);mass::point(rows[2].value);mass::point(rows[3].value);
    reveal_with_fuel(law::weight,5);reveal_with_fuel(law::expectation,5);
    assert forall|b:bool,c:bool|({
        let k=#[trigger] workload::label(b,c);
        law::expectation(setups,|s:Setup|if s==k{1nat}else{0nat})==1
    }) by {
        let k=workload::label(b,c);
        sum_four(setups,|s:Setup|if s==k{1nat}else{0nat});
        if b {if c {}else{}} else {if c {}else{}}
    }
}

pub proof fn bound<C:Primitives,K:Checkpoint,S>(rows:Seq<Entry<Setup,Result>>,count:u8,
    comparison:game::World<S,Option<u16>,View,((),Option<usize>),Move<()>>,
    initial:spec_fn(Setup)->S,ready:spec_fn(Setup)->bool,receipts:spec_fn(Setup)->range::Witness<S,((),Option<usize>),(),K>)
    requires workload::complete(rows),count==workload::public_count(rows),
        forall|s:Setup|({
            let o=mass::observer(ready)(s);
            range::faithful::<C,K,S,((),Option<usize>),()>(comparison,o.env,o.host,initial(s),Seq::empty(),1,0,#[trigger] receipts(s))
        }),
    ensures ({
        let o=range::observer(mass::observer(ready),0,1);
        let pop=sampling::trials(sampler(initial),o,horizon(1),mass::setups(rows));
        let other=game::shared_bit::accepts(sampled_stock::world(comparison),pop);
        &&& law::weight(pop)==262144
        &&& count as nat+mass::losses(rows)==4
        &&& 65536*count as int-other as int>=65536*count as int-2312
        &&& count==1 ==> 65536*count as int-other as int>=63224
    }),
{
    enumeration(rows);
    mass::compare::<C,K,Setup,S>(rows,comparison,initial,ready,receipts);
}


pub open spec fn reached(s:Setup)->bool {s==Setup::Enabled || s==Setup::Quiet}

proof fn two_reached(pool:law::Law<Setup>,score:spec_fn(Setup)->nat)
    requires pool==seq![(Setup::Unavailable,1nat),(Setup::Denied,1nat),(Setup::Quiet,1nat),(Setup::Enabled,1nat)],
        score(Setup::Unavailable)==0,score(Setup::Denied)==0,score(Setup::Enabled)<=578,score(Setup::Quiet)<=578,
    ensures law::expectation(pool,score)<=1156,
{
    sum_four(pool,score);
    assert(pool[0]==(Setup::Unavailable,1nat));
    assert(pool[0].1*score(pool[0].0)==score(Setup::Unavailable)) by(nonlinear_arith)
        requires pool[0].1==1,score(pool[0].0)==score(Setup::Unavailable);
    assert(pool[1]==(Setup::Denied,1nat));
    assert(pool[1].1*score(pool[1].0)==score(Setup::Denied)) by(nonlinear_arith)
        requires pool[1].1==1,score(pool[1].0)==score(Setup::Denied);
    assert(pool[2]==(Setup::Quiet,1nat));
    assert(pool[2].1*score(pool[2].0)==score(Setup::Quiet)) by(nonlinear_arith)
        requires pool[2].1==1,score(pool[2].0)==score(Setup::Quiet);
    assert(pool[3]==(Setup::Enabled,1nat));
    assert(pool[3].1*score(pool[3].0)==score(Setup::Enabled)) by(nonlinear_arith)
        requires pool[3].1==1,score(pool[3].0)==score(Setup::Enabled);
}

/// For the specified gate, denied and unavailable setups stop on the comparison side too.
/// The two reached cases may still return empty bytes.
pub proof fn scheduled<C:Primitives,K:Checkpoint,S>(rows:Seq<Entry<Setup,Result>>,count:u8,
    comparison:game::World<S,Option<u16>,View,((),Option<usize>),Move<()>>,
    initial:spec_fn(Setup)->S,receipts:spec_fn(Setup)->range::Witness<S,((),Option<usize>),(),K>)
    requires workload::complete(rows),count==workload::public_count(rows),
        forall|s:Setup|({
            let o=mass::observer(|v:Setup|reached(v))(s);
            range::faithful::<C,K,S,((),Option<usize>),()>(comparison,o.env,o.host,initial(s),Seq::empty(),1,0,#[trigger] receipts(s))
        }),
    ensures ({
        let o=range::observer(mass::observer(|v:Setup|reached(v)),0,1);
        let pop=sampling::trials(sampler(initial),o,horizon(1),mass::setups(rows));
        let other=game::shared_bit::accepts(sampled_stock::world(comparison),pop);
        &&& law::weight(pop)==262144 && other<=1156
        &&& count as nat+mass::losses(rows)==4
        &&& count==1 ==> 65536*count as int-other as int>=64380
    }),
{
    let ready=|v:Setup|reached(v);let obs=mass::observer(ready);let o=range::observer(obs,0,1);
    bound::<C,K,S>(rows,count,comparison,initial,ready,receipts);
    let pool=mass::setups(rows);let pop=sampling::trials(sampler(initial),o,horizon(1),pool);
    let test=whole_trial::full(sampled_stock::world(comparison));
    let read=|t:game::Trial<S,nat,View,((),Option<usize>),Move<()>>|if test(t){1nat}else{0nat};
    assert(read =~= (|t:game::Trial<S,nat,View,((),Option<usize>),Move<()>>|game::bit(sampled_stock::world(comparison),t)));
    let score=|z:Setup|crate::tape_law::tally(65536,1,trial_ballot(initial,o,z,test));
    weighted_trials(initial,o,pool,test,1);sums(pop,read);sums(pool,score);
    assert forall|z:Setup|#[trigger] score(z)<=(if ready(z){578nat}else{0nat}) by {
        let h=Seq::empty();let b=range::ballot(comparison,obs(z).env,obs(z).host,initial(z),h,0,1);
        assert(trial_ballot(initial,o,z,test) =~= b);
        let w=receipts(z);
        if ready(z) {
            range::conditional::<C,K,S,((),Option<usize>),()>(comparison,obs(z).env,obs(z).host,initial(z),h,1,0,w);
            assert(crate::adaptive_law::volume(65536,0)==1);
        }else{
            assert(b =~= (|_:Seq<nat>|false));
            crate::tape_law::constant(65536,1,false);
        }
    }
    assert(pool =~= seq![(Setup::Unavailable,1nat),(Setup::Denied,1nat),(Setup::Quiet,1nat),(Setup::Enabled,1nat)]);
    two_reached(pool,score);
    assert(law::expectation(pop,read)==law::expectation(pool,score));
    assert(game::shared_bit::accepts(sampled_stock::world(comparison),pop)<=1156);
}

}
