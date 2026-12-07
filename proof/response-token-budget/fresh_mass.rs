//! Exact finite accounting of fresh source executions against the stock terminal game.
use super::{horizon,sampler,sampled_stock,stock_range as range};
use crate::{fresh_batch::{Case,Entry,Result},fresh_publication as fresh,mixed_sizing::{self as mixed,Action,Move,View},
    original_game::{self as game,finite_oracle as law,recorded_trial as typed,trial_sampling as sampling}};
use crate::mixed_sizing::{Environment,MixedHost};
use committed_application::Checkpoint;
use confined_boundary::client::Primitives;
use vstd::prelude::*;

verus! {

pub type Rows<Z>=Seq<Entry<Z,Result>>;
pub open spec fn valid<Z>(rows:Rows<Z>)->bool {
    forall|i:int|0<=i<rows.len() ==> (#[trigger] rows[i]).value.valid()
}

/// Project the same weighted batch onto the comparison setups. Repeated labels,
/// zero weights and unavailable source inputs remain in their original rows.
pub open spec fn setups<Z>(rows:Rows<Z>)->law::Law<Z> {
    rows.map(|_:int,e:Entry<Z,Result>|(e.setup,e.weight as nat))
}
pub open spec fn outcomes<Z>(rows:Rows<Z>)->law::Law<Result> {
    rows.map(|_:int,e:Entry<Z,Result>|(e.value,e.weight as nat))
}
pub open spec fn weight<Z>(rows:Rows<Z>,k:Case)->nat {
    law::expectation(outcomes(rows),|r:Result|if r.class@==k{1nat}else{0nat})
}
pub open spec fn score(r:Result)->nat {if r.accept{1}else{0}}
pub open spec fn raw(r:Result)->nat {if r.raw_length@.is_some(){1}else{0}}
pub open spec fn terminal(r:Result)->nat {
    let history=match r.row@{Some(row)=>seq![typed::row(row)],None=>Seq::empty()};
    if range::test(history,0,1){1}else{0}
}

pub open spec fn losses<Z>(rows:Rows<Z>)->nat {
    weight(rows,Case::Unavailable)+weight(rows,Case::StartStopped)+weight(rows,Case::GrantRefused)+
        weight(rows,Case::Cap)+weight(rows,Case::NotDue)+weight(rows,Case::Unpublished)
}

pub proof fn point(r:Result)
    requires r.valid(),
    ensures terminal(r)==score(r)==raw(r),
{
    let row=match r.row@{Some(x)=>Some(typed::row(x)),None=>None};
    range::issued_vote(r.issued,row,Seq::empty(),0);
    if let Some(x)=row {assert(Seq::empty().push(x) =~= seq![x]);}
}

pub proof fn partition<Z>(rows:Rows<Z>)
    requires valid(rows),
    ensures law::weight(setups(rows))==law::weight(outcomes(rows)),
        law::expectation(outcomes(rows),|r:Result|score(r))==law::expectation(outcomes(rows),|r:Result|raw(r)),
        law::expectation(outcomes(rows),|r:Result|score(r))==law::expectation(outcomes(rows),|r:Result|terminal(r)),
        law::expectation(outcomes(rows),|r:Result|score(r))==weight(rows,Case::Published),
        weight(rows,Case::Published)+losses(rows)==law::weight(setups(rows)),
        weight(rows,Case::MissingEndpoint)==0,weight(rows,Case::Unreturned)==0,
    decreases rows.len(),
{
    if rows.len()>0 {
        let p=rows.drop_last();let e=rows.last();
        assert forall|i:int|0<=i<p.len() implies (#[trigger] p[i]).value.valid() by {assert(p[i]==rows[i]);}
        partition(p);assert(e==rows[rows.len()-1]);point(e.value);
        assert(setups(rows).drop_last() =~= setups(p));
        assert(outcomes(rows).drop_last() =~= outcomes(p));
        assert(setups(rows).last()==(e.setup,e.weight as nat));assert(outcomes(rows).last()==(e.value,e.weight as nat));
        match e.value.class@ {
            Case::Unavailable=>{},Case::StartStopped=>{},Case::GrantRefused=>{},Case::MissingEndpoint=>{},
            Case::Cap=>{},Case::NotDue=>{},Case::Unreturned=>{},Case::Unpublished=>{},Case::Published=>{},
        }
    }
}

/// The terminal environment stops when comparison preparation did not reach its
/// read. On a reached read its host, signal and command are the fresh driver's.
pub open spec fn observer<Z>(ready:spec_fn(Z)->bool)->sampling::Observer<Z,View,((),Option<usize>),Move<()>> {
    |z:Z|sampling::Strategies{
        env:|h:game::History<View>|if ready(z) && h.len()==0{Some((((),None),seq![4u8]))}else{None},
        host:|_,_|Move::At(Action::Submit(0,true,4)),test:|h:game::History<View>|range::test(h,0,1)}
}
pub proof fn strategy<Z>(ready:spec_fn(Z)->bool,z:Z,h:joint_environment::History<View>,signal:game::Bytes)
    ensures ready(z) ==> (observer(ready)(z).env)(typed::history(h))==(fresh::Read.law())(h),
        (observer(ready)(z).host)(game::host_history(typed::history(h)),signal)==
            (fresh::HeaderHost::rule(()))(joint_environment::host_history(h),signal),
{
}

/// A label supplies the comparison's own preparation outcome and initial state.
/// To instantiate a target experiment, the batch inputs/weights must represent
/// its source randomness, and these projections must give its comparison marginal.
/// No equality of the two arms' preparation success is required.
pub proof fn compare<C:Primitives,K:Checkpoint,Z,S>(rows:Rows<Z>,
    comparison:game::World<S,Option<u16>,View,((),Option<usize>),Move<()>>,
    initial:spec_fn(Z)->S,ready:spec_fn(Z)->bool,
    receipts:spec_fn(Z)->range::Witness<S,((),Option<usize>),(),K>)
    requires valid(rows),forall|i:int|0<=i<rows.len() && (#[trigger] rows[i]).weight>0 ==> ({
        let z=rows[i].setup;let o=observer(ready)(z);
        range::faithful::<C,K,S,((),Option<usize>),()>(comparison,o.env,o.host,initial(z),Seq::empty(),1,0,receipts(z))
    }),
    ensures ({
        let z=setups(rows);let obs=observer(ready);
        let cp=sampling::trials(sampler(initial),range::observer(obs,0,1),horizon(1),z);
        let source=law::expectation(outcomes(rows),|r:Result|terminal(r));let other=game::shared_bit::accepts(sampled_stock::world(comparison),cp);
        let total=law::weight(z);let lost=losses(rows);
        &&& law::weight(cp)==65536*total
        &&& source==law::expectation(outcomes(rows),|r:Result|raw(r))
        &&& source+lost==total
        &&& (65536*source) as int-other as int>=65536*weight(rows,Case::Published) as int-578*total as int
        &&& (65536*source) as int-other as int>=64958*total as int-65536*lost as int
    }),
{
    let z=setups(rows);let obs=observer(ready);let o=range::observer(obs,0,1);
    assert forall|i:int|0<=i<z.len() && (#[trigger] z[i]).1>0 implies ({
        let key=z[i].0;range::faithful::<C,K,S,((),Option<usize>),()>(comparison,obs(key).env,obs(key).host,
            initial(key),Seq::empty(),1,0,receipts(key))
    }) by {assert(z[i]==(rows[i].setup,rows[i].weight as nat));}
    range::sampled::<C,K,Z,S,((),Option<usize>),()>(comparison,initial,obs,z,1,0,receipts);
    partition(rows);
    let pop=sampling::trials(sampler(initial),o,horizon(1),z);
    let tickets=sampling::tickets(z,16);
    let project=|x:(Z,Seq<bool>)|sampling::sample(sampler(initial),o,horizon(1),x.0,x.1);
    let one=|_:game::Trial<S,nat,View,((),Option<usize>),Move<()>>|1nat;
    game::weighted_push(tickets,project,one);law::constant(pop,one,1);
    law::constant(tickets,|x:(Z,Seq<bool>)|one(project(x)),1);
    sampling::ticket_weight(z,16);game::causal_coin_tree::fair_support(16);
    assert(law::power(2,16)==65536) by(compute_only);
    let total=law::weight(z);let yes=law::expectation(outcomes(rows),|r:Result|terminal(r));
    let other=game::shared_bit::accepts(sampled_stock::world(comparison),pop);
    assert(law::weight(pop)==65536*total);
    assert(crate::adaptive_law::volume(65536,0)==1);
    assert(other<=578*total);
    assert(yes==weight(rows,Case::Published));
    assert(yes+losses(rows)==total);
    assert((65536*yes) as int-other as int>=64958*total as int-65536*losses(rows) as int);
}

}
