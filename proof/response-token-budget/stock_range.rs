//! Count the stock comparison's terminal four-byte return on a finite observer schedule.
use super::{horizon,sampler,sampled_stock,unit_population,unit_source,trial_ballot,weighted_trials,sums,whole_trial};
use crate::{adaptive_law as tree,interval_policy as ip,mixed_sizing::{Action,Move,Value,View},
    original_game::{self as game,finite_oracle as law,trial_sampling as sampling},
    returned_calibration::interval_event::stock_header,tape_law as tape};
use committed_application::Checkpoint;
use confined_boundary::client::Primitives;
use vstd::prelude::*;
use vstd::view::View as VecView;

verus! {

/// Ciphertext lengths 26..=314 encode body lengths 0..=288 in network order.
pub open spec fn in_range(bytes:Seq<u8>)->bool {
    exists|body:u32|body<=288 && bytes==#[trigger] ip::prefix(body,4)
}

pub open spec fn test(h:game::History<View>,socket:usize,rounds:nat)->bool {
    h.len()==rounds && rounds>0 && (h.last().public matches (Action::Submit(s,_,4),Value::Bytes(b))
        && s==socket && in_range(b))
}

/// Score the exact issued status and corresponding final game row with the same predicate.
pub proof fn issued_vote(issued:Option<(crate::mixed_sizing::Issued<(),()>,crate::mixed_sizing::Status)>,
    row:Option<game::Round<View>>,prior:game::History<View>,socket:usize)
    requires row.is_some()==(issued matches Some((_,crate::mixed_sizing::Status::Returned(..)))),
        row matches Some(r) ==> ({
            &&& r.public.0 matches Action::Submit(s,_,4) && s==socket
            &&& issued.unwrap().1 matches crate::mixed_sizing::Status::Returned(v,_) && r.public.1==crate::mixed_sizing::value(v)
        }),
    ensures crate::fresh_publication::vote(issued)==test(match row{Some(r)=>prior.push(r),None=>prior},socket,prior.len()+1),
{
    if let Some(r)=row {
        assert(prior.push(r).last()==r);
        if let crate::mixed_sizing::Status::Returned(crate::mixed_sizing::Return::Bytes(b),_)=issued.unwrap().1{
            crate::fresh_publication::range_encoding(b@);
        }
    }
}

pub open spec fn observer<Z,U,A>(base:sampling::Observer<Z,View,U,Move<A>>,socket:usize,d:nat)->sampling::Observer<Z,View,U,Move<A>> {
    |z:Z|sampling::Strategies{env:base(z).env,host:base(z).host,test:|h:game::History<View>|test(h,socket,d)}
}

pub type Witness<S,U,A,K> = spec_fn(S,U,Move<A>,u16)->Option<ip::Chosen<K>>;

/// Check receipts only at reached terminal calls. All earlier host choices can
/// depend on public history and every environment choice may use private replies.
pub open spec fn faithful<C:Primitives,K:Checkpoint,S,U,A>(w:game::World<S,Option<u16>,View,U,Move<A>>,
    env:game::Env<View,U>,host:game::Host<View,Move<A>>,s:S,h:game::History<View>,d:nat,socket:usize,
    receipt:Witness<S,U,A,K>)->bool
    decreases d,
{
    if d==0 {true} else {match env(h) {
        None=>true,
        Some(cmd)=>{
            let a=host(game::host_history(h),cmd.1);
            forall|i:u16| {
                let (next,row)=game::advance(sampled_stock::world(w),host,s,h,cmd,i as nat);
                if d==1 {
                    match row.public {
                      (Action::Submit(k,_,4),Value::Bytes(b)) if k==socket=>
                        (a==Move::At(row.public.0) && match #[trigger] receipt(s,cmd.0,a,i){
                            Some(r)=>r.valid::<C>(socket,256,61440,4) && r.word()==i && b==r.record().cut().bytes,
                            None=>b.len()==0,
                        }),
                      _=>true,
                    }
                } else {faithful::<C,K,S,U,A>(w,env,host,next,h.push(row),(d-1) as nat,socket,receipt)}
            }
        }
    }}
}

pub open spec fn eligible(i:nat)->bool {i<289 || 36865<=i<37154}

pub proof fn matching<C:Primitives,K:Checkpoint>(r:ip::Chosen<K>,socket:usize)
    requires r.valid::<C>(socket,256,61440,4),in_range(r.record().cut().bytes),
    ensures eligible(r.word() as nat),
{
    let b=choose|b:u32|b<=288 && r.record().cut().bytes==#[trigger] ip::prefix(b,4);
    assert(ip::prefix(b,4).len()==4);
    let body=ip::selected(256,61440,r.word());
    ip::prefix_class(body,b,4);
    stock_header::matches_word(r.word(),b);
}

pub open spec fn count(n:nat)->nat {
    (if n<289{n}else{289})+(if n<=36865{0}else if n<37154{(n-36865) as nat}else{289})
}

proof fn final_words(f:tape::Ballot,n:nat)
    requires n<=65536,forall|i:nat|i<65536 && #[trigger] f(seq![i]) ==> eligible(i),
    ensures tree::sum(tape::slots(n),tape::branches(65536,0,f))<=count(n),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;final_words(f,i);
        assert(tape::slots(n).drop_last() =~= tape::slots(i));
        assert(tape::slots(n).last()==i);
        assert(seq![i]+Seq::<nat>::empty() =~= seq![i]);
        if f(seq![i]) {assert(eligible(i));}
    }
}

proof fn average<X>(rows:law::Law<X>,f:spec_fn(X)->nat,b:nat)
    requires forall|i:int|0<=i<rows.len() && (#[trigger] rows[i]).1>0 ==> f(rows[i].0)<=b,
    ensures law::expectation(rows,f)<=b*law::weight(rows),
    decreases rows.len(),
{
    if rows.len()>0 {
        let p=rows.drop_last();let (x,m)=rows.last();
        assert forall|i:int|0<=i<p.len() && (#[trigger] p[i]).1>0 implies f(p[i].0)<=b by {assert(p[i]==rows[i]);}
        average(p,f,b);
        assert(rows.last()==rows[rows.len()-1]);
        assert(m*f(x)<=b*m) by(nonlinear_arith) requires m==0 || f(x)<=b;
        assert(b*(law::weight(p)+m)==b*law::weight(p)+b*m) by(nonlinear_arith);
    } else {assert(b*0nat==0) by(nonlinear_arith);}
}

proof fn cap(f:spec_fn(nat)->nat,n:nat,b:nat)
    requires forall|i:nat|i<n ==> #[trigger] f(i)<=b,
    ensures tree::sum(tape::slots(n),f)<=n*b,
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat;cap(f,k,b);
        assert(tape::slots(n).drop_last() =~= tape::slots(k));assert(tape::slots(n).last()==k);
        assert(n*b==k*b+b) by(nonlinear_arith) requires k+1==n;
    } else {assert(0nat*b==0) by(nonlinear_arith);}
}

pub open spec fn ballot<S,U,A>(w:game::World<S,Option<u16>,View,U,Move<A>>,env:game::Env<View,U>,
    host:game::Host<View,Move<A>>,s:S,h:game::History<View>,socket:usize,goal:nat)->tape::Ballot {
    |t:Seq<nat>|test(game::run(sampled_stock::world(w),env,host,s,h,t),socket,goal)
}

pub proof fn conditional<C:Primitives,K:Checkpoint,S,U,A>(w:game::World<S,Option<u16>,View,U,Move<A>>,
    env:game::Env<View,U>,host:game::Host<View,Move<A>>,s:S,h:game::History<View>,d:nat,socket:usize,
    receipt:Witness<S,U,A,K>)
    requires d>0,faithful::<C,K,S,U,A>(w,env,host,s,h,d,socket,receipt),
    ensures tape::tally(65536,d,ballot(w,env,host,s,h,socket,h.len()+d))<=578*tree::volume(65536,(d-1) as nat),
    decreases d,
{
    let goal=h.len()+d;let f=ballot(w,env,host,s,h,socket,goal);let k=(d-1) as nat;
    let world=sampled_stock::world(w);
    if d==1 {
        assert forall|i:nat|i<65536 && #[trigger] f(seq![i]) implies eligible(i) by {
            let t=seq![i];assert(t.skip(1) =~= Seq::<nat>::empty());
            if let Some(cmd)=env(h){
                let (next,row)=game::advance(world,host,s,h,cmd,i);
                assert(game::run(world,env,host,s,h,t)==h.push(row)) by {reveal_with_fuel(game::run,2);}
                assert(h.push(row).last()==row);
                let a=host(game::host_history(h),cmd.1);
                let r=receipt(s,cmd.0,a,i as u16);assert(i as u16 as nat==i);
                let b=row.public.1->Bytes_0;
                let q=choose|q:u32|q<=288 && b==#[trigger] ip::prefix(q,4);
                assert(ip::prefix(q,4).len()==4);
                assert(r.is_some());
                matching::<C,K>(r.unwrap(),socket);
            }
        }
        final_words(f,65536);
    } else if let Some(cmd)=env(h) {
        let branches=tape::branches(65536,k,f);let b=578*tree::volume(65536,(k-1) as nat);
        assert forall|i:nat|i<65536 implies #[trigger] branches(i)<=b by {
            let (next,row)=game::advance(world,host,s,h,cmd,i);
            let a=host(game::host_history(h),cmd.1);
            let witness=receipt(s,cmd.0,a,i as u16);assert(i as u16 as nat==i);
            assert(faithful::<C,K,S,U,A>(w,env,host,next,h.push(row),k,socket,receipt));
            conditional::<C,K,S,U,A>(w,env,host,next,h.push(row),k,socket,receipt);
            let g=ballot(w,env,host,next,h.push(row),socket,goal);
            assert forall|rest:Seq<nat>| #[trigger] f(seq![i]+rest)==g(rest) by {
                let t=seq![i]+rest;assert(t.skip(1) =~= rest);
            }
            assert((|rest:Seq<nat>|f(seq![i]+rest)) =~= g);
        }
        cap(branches,65536,b);
        assert(tree::volume(65536,k)==65536*tree::volume(65536,(k-1) as nat));
    } else {
        assert(f =~= (|_:Seq<nat>|false));
        tape::constant(65536,d,false);
    }
}

pub proof fn sampled<C:Primitives,K:Checkpoint,Z,S,U,A>(w:game::World<S,Option<u16>,View,U,Move<A>>,initial:spec_fn(Z)->S,
    obs:sampling::Observer<Z,View,U,Move<A>>,setup:law::Law<Z>,d:nat,socket:usize,receipts:spec_fn(Z)->Witness<S,U,A,K>)
    requires d>0,forall|i:int|0<=i<setup.len() && (#[trigger] setup[i]).1>0 ==> ({
        let z=setup[i].0;faithful::<C,K,S,U,A>(w,obs(z).env,obs(z).host,initial(z),Seq::empty(),d,socket,receipts(z))
    }),
    ensures ({
        let pop=sampling::trials(sampler(initial),observer(obs,socket,d),horizon(d),setup);
        let yes=game::shared_bit::accepts(sampled_stock::world(w),pop);
        &&& yes<=578*tree::volume(65536,(d-1) as nat)*law::weight(setup)
        &&& 65536*yes<=578*law::weight(pop)
    }),
{
    let o=observer(obs,socket,d);let pop=sampling::trials(sampler(initial),o,horizon(d),setup);
    let b=whole_trial::full(sampled_stock::world(w));
    let score=|t:game::Trial<S,nat,View,U,Move<A>>|if b(t){1nat}else{0nat};
    let f=|z:Z|tape::tally(65536,d,trial_ballot(initial,o,z,b));
    weighted_trials(initial,o,setup,b,d);sums(pop,score);sums(setup,f);
    assert(score =~= (|t:game::Trial<S,nat,View,U,Move<A>>|game::bit(sampled_stock::world(w),t)));
    assert forall|i:int|0<=i<setup.len() && (#[trigger] setup[i]).1>0 implies f(setup[i].0)<=578*tree::volume(65536,(d-1) as nat) by {
        let z=setup[i].0;let h=Seq::empty();
        conditional::<C,K,S,U,A>(w,obs(z).env,obs(z).host,initial(z),h,d,socket,receipts(z));
        assert(trial_ballot(initial,o,z,b) =~= ballot(w,obs(z).env,obs(z).host,initial(z),h,socket,d));
    }
    average(setup,f,578*tree::volume(65536,(d-1) as nat));
    let one=|_:game::Trial<S,nat,View,U,Move<A>>|true;
    weighted_trials(initial,o,setup,one,d);
    let ones=|z:Z|tape::tally(65536,d,trial_ballot(initial,o,z,one));
    assert forall|z:Z|#[trigger] ones(z)==tree::volume(65536,d) by {
        assert(trial_ballot(initial,o,z,one) =~= (|_:Seq<nat>|true));
        tape::constant(65536,d,true);
    }
    sums(setup,ones);law::constant(setup,ones,tree::volume(65536,d));
    let yes=|v:game::Trial<S,nat,View,U,Move<A>>|if one(v){1nat}else{0nat};
    sums(pop,yes);law::constant(pop,yes,1);
    assert(tree::volume(65536,d)==65536*tree::volume(65536,(d-1) as nat));
    assert(65536*(578*tree::volume(65536,(d-1) as nat)*law::weight(setup))==578*law::weight(pop)) by(nonlinear_arith)
        requires law::weight(pop)==65536*tree::volume(65536,(d-1) as nat)*law::weight(setup);
}


/// Compare the same terminal test on separate applications and one common weighted setup.
pub proof fn source_gap<C:Primitives,K:Checkpoint,Z,R,S,U,A>(
    source:joint_environment::World<R,u16,View,U,Move<A>>,table:unit_source::Table<R,View,U,Move<A>>,
    w:game::World<S,Option<u16>,View,U,Move<A>>,real_initial:spec_fn(Z)->R,initial:spec_fn(Z)->S,
    obs:sampling::Observer<Z,View,U,Move<A>>,setup:law::Law<Z>,d:nat,socket:usize,receipts:spec_fn(Z)->Witness<S,U,A,K>)
    requires d>0,unit_source::covers(source,table),
        forall|i:int|0<=i<setup.len() && (#[trigger] setup[i]).1>0 ==> ({
            let z=setup[i].0;faithful::<C,K,S,U,A>(w,obs(z).env,obs(z).host,initial(z),Seq::empty(),d,socket,receipts(z))
        }),
    ensures ({
        let o=observer(obs,socket,d);let rp=sampling::trials(sampler(real_initial),o,horizon(d),setup);
        let cp=sampling::trials(sampler(initial),o,horizon(d),setup);
        let yes=law::expectation(setup,|z:Z|unit_population::setup_vote(table,real_initial,o,z,d).unwrap_or(0));
        let delta=game::shared_bit::accepts(unit_source::observed(source),rp) as int-game::shared_bit::accepts(sampled_stock::world(w),cp) as int;
        &&& delta>=law::weight(game::causal_coin_tree::fair(16*d)) as int*yes as int-
            578*tree::volume(65536,(d-1) as nat) as int*law::weight(setup) as int
        &&& d==1 ==> delta>=65536*yes as int-578*law::weight(setup) as int
    }),
{
    let o=observer(obs,socket,d);let rp=sampling::trials(sampler(real_initial),o,horizon(d),setup);
    let read=|v:Option<nat>|v.unwrap_or(0);
    unit_population::mass(table,real_initial,o,setup,d,read);
    assert((|v:game::Trial<R,nat,View,U,Move<A>>|read(unit_source::vote(table,v))) =~=
        (|v:game::Trial<R,nat,View,U,Move<A>>|unit_source::vote(table,v).unwrap_or(0)));
    assert((|z:Z|read(unit_population::setup_vote(table,real_initial,o,z,d))) =~=
        (|z:Z|unit_population::setup_vote(table,real_initial,o,z,d).unwrap_or(0)));
    unit_source::weighted(source,table,rp);
    sampled::<C,K,Z,S,U,A>(w,initial,obs,setup,d,socket,receipts);
    if d==1 {game::causal_coin_tree::fair_support(16);assert(law::power(2,16)==65536) by(compute_only);}
}

}
