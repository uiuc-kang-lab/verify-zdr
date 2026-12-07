//! The two stopped histories evaluated on the very same complete coordinate tape.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use roster::{noise,support,traffic,workers as w};
use crate::{actors as a,decoding,dynamic_retry as retry,emission as send,exhaustion as ex,failed,
    frame_backend as frames,hybrid,interleaved,joint as g,joint_law as law,mixed_application as mixed,prices,
    public_charge as boot,public_failure as fail,public_law as bound,queue_game,setup as outer,stops,timed};

verus! {
pub type Policy<Seed,P,L>=(send::Policy,boot::Interface<Seed,P,L>);
pub open spec fn stopped_histories<N:noise::Primitives,D:Hash,S,K,T,L,BR,P>(
    v:boot::Case<S,K,T,L,BR,P>,p:send::Policy,t:stops::Tape)->(a::Full,a::Full){
    let z=interleaved::backed(v.setup);let c=z.config;let obs=z.observer;let proto=a::protocol(c,obs);
    let ws=hybrid::laws(v.roster);let quota=z.idx.len();
    if ex::passed(ws,t,0){
        let u=decoding::selected(ws,t);
        (retry::exterior(v.deployed,v.outside,c,obs,quota,v.horizon,u),send::run::<N,D>(v.roster,v.setup,v.tape,v.fuel,p,u))
    }else{
        let left=failed::producer(v.real_base,c,ws,v.after_real)(t);
        let right=failed::producer(v.boot.base,c,ws,boot::recorded(v.boot))(t);
        let env=timed::environment(proto,quota);
        (g::run(v.deployed,env,proto.host,left.0,seq![],left.1),
         g::run(fail::hidden(v.boot.policy),env,proto.host,right.0,seq![],right.1))
    }
}
pub open spec fn score<N:noise::Primitives,D:Hash,S,K,T,L,BR,P>(
    v:boot::Case<S,K,T,L,BR,P>,p:send::Policy,ideal:bool)->stops::Score{
    |_:bool,t:stops::Tape|{
        let pair=stopped_histories::<N,D,_,_,_,_,_,_>(v,p,t);
        let test=a::protocol(v.setup.config,v.setup.observer).test;
        w::value(test(if ideal{pair.1}else{pair.0}))
    }
}
pub proof fn failed_history<N:noise::Primitives,D:Hash,S,K,T,L,BR,P>(v:boot::Case<S,K,T,L,BR,P>,p:send::Policy,t:stops::Tape)
    requires t.len()==hybrid::laws(v.roster).len(),!ex::passed(hybrid::laws(v.roster),t,0),
    ensures stopped_histories::<N,D,_,_,_,_,_,_>(v,p,t).1==boot::actual(v.boot,v.setup.config,v.setup.observer,v.setup.idx.len()),
{
    let ws=hybrid::laws(v.roster);ex::classified(ws,t,0);
    boot::receipt(v.boot,v.setup.config,v.setup.observer,ws,v.setup.idx.len(),t);
}
pub open spec fn counts<N:noise::Primitives,D:Hash,S,K,T,L,BR,P>(v:boot::Case<S,K,T,L,BR,P>,p:send::Policy,d:nat)->outer::Counts{
    let z=interleaved::backed(v.setup);let ws=hybrid::laws(v.roster);let c=z.config;let obs=z.observer;let protocol=a::protocol(c,obs);
    let left=|u:w::Rows|retry::exterior(v.deployed,v.outside,c,obs,z.idx.len(),v.horizon,u);
    let real_failure=mixed::failure(v.deployed,protocol,z.idx.len(),failed::producer(v.real_base,c,ws,v.after_real));
    let ballot=(protocol.test)(boot::actual(v.boot,c,obs,z.idx.len()));
    let real_gap=w::integrate(ws,retry::gaps::<N,D,_,_>(v.roster,z,queue_game::fresh(()),frames::initial(),v.tape,v.fuel,true,left));
    let dispatch_gap=w::integrate(ws,|u:w::Rows|send::gap::<N,D>(v.roster,v.setup,v.tape,v.fuel,p,u));
    let copies=law::scale(ws,v.plan);
    outer::Counts{tapes:law::all(ws,v.plan),
        real:stops::tally(ws,v.plan,score::<N,D,_,_,_,_,_,_>(v,p,false)),
        ideal:stops::tally(ws,v.plan,score::<N,D,_,_,_,_,_,_>(v,p,true)),
        fee:copies*support::mass(ws)*prices::total(v.caps)+d*(copies*real_gap+boot::fee(ws,v.plan,real_failure,ballot))+d*copies*dispatch_gap}
}
pub proof fn votes<N:noise::Primitives,D:Hash,S,K,T,L,BR,P>(v:boot::Case<S,K,T,L,BR,P>,p:send::Policy,d:nat)
    requires law::admissible(hybrid::laws(v.roster),v.plan),
    ensures counts::<N,D,_,_,_,_,_,_>(v,p,d)==bound::revised::<N,D,_,_,_,_,_,_>(outer::Outcome::Active(boot::install(v)),p,d),
{
    let z=interleaved::backed(v.setup);let ws=hybrid::laws(v.roster);let obs=z.observer;let c=z.config;let proto=a::protocol(c,obs);
    let left=|u:w::Rows|retry::exterior(v.deployed,v.outside,c,obs,z.idx.len(),v.horizon,u);
    let right=|u:w::Rows|send::run::<N,D>(v.roster,v.setup,v.tape,v.fuel,p,u);
    let lr=mixed::failure(v.deployed,proto,z.idx.len(),failed::producer(v.real_base,c,ws,v.after_real));
    let rr=boot::ideal_vote(v.boot,c,obs,ws,z.idx.len());
    let yes=retry::ballot(c,obs,right);let no=retry::ballot(c,obs,left);
    assert(score::<N,D,_,_,_,_,_,_>(v,p,true) =~= decoding::stopped(ws,yes,rr)) by{
        assert forall|ok:bool,t:stops::Tape|#[trigger] score::<N,D,_,_,_,_,_,_>(v,p,true)(ok,t)==decoding::stopped(ws,yes,rr)(ok,t) by{
            if ex::passed(ws,t,0){}else{}
        }
    }
    assert(score::<N,D,_,_,_,_,_,_>(v,p,false) =~= decoding::stopped(ws,no,lr)) by{
        assert forall|ok:bool,t:stops::Tape|#[trigger] score::<N,D,_,_,_,_,_,_>(v,p,false)(ok,t)==decoding::stopped(ws,no,lr)(ok,t) by{
            if ex::passed(ws,t,0){}else{}
        }
    }
    decoding::tally(ws,v.plan,yes,rr);decoding::tally(ws,v.plan,no,lr);
    boot::counts::<N,D,_,_,_,_,_,_>(v,d);
}
pub open spec fn both<N:noise::Primitives,D:Hash,S,K,T,L,BR,P>(case:boot::Setup<S,K,T,L,BR,P>,p:send::Policy,d:nat)->outer::Counts{
    match case{boot::Setup::Live(v)=>counts::<N,D,_,_,_,_,_,_>(v,p,d),
        boot::Setup::Stopped(z)=>outer::counts::<N,D,S,K,T,L,BR,(fail::Watch<P>,Option<failed::Failure>)>(outer::Outcome::Stopped(z),d)}
}
pub proof fn application<N:noise::Primitives,D:Hash,U,S,K,T,L,BR,P,Seed>(
    rows:outer::Law<(U,Seed)>,make:spec_fn(U)->boot::Setup<S,K,T,L,BR,P>,prior:spec_fn(U)->a::Full,policy:Policy<Seed,P,L>,common:nat,d:nat)
    requires d>0,{
        let install=|u:(U,Seed)|boot::select(boot::configured(make(u.0),prior(u.0),u.1,policy.1));
        &&& outer::balanced(rows,|u:(U,Seed)|outer::counts::<N,D,_,_,_,_,_,_>(install(u),d),common)
        &&& forall|i:int|0<=i<rows.len() && (#[trigger] rows[i]).1>0 ==> outer::qualified::<N,D,_,_,_,_,_,_>(install(rows[i].0),d)
    },
    ensures ({
        let measure=|u:(U,Seed)|both::<N,D,_,_,_,_,_,_>(boot::configured(make(u.0),prior(u.0),u.1,policy.1),policy.0,d);
        &&& outer::mix(rows,common,measure,|n:outer::Counts|n.tapes)==common*outer::weight(rows)
        &&& d*traffic::dist(outer::mix(rows,common,measure,|n:outer::Counts|n.real),outer::mix(rows,common,measure,|n:outer::Counts|n.ideal))
            <=outer::mix(rows,common,measure,|n:outer::Counts|n.fee)
    }),
{
    let install=|u:(U,Seed)|boot::select(boot::configured(make(u.0),prior(u.0),u.1,policy.1));
    let measure=|u:(U,Seed)|both::<N,D,_,_,_,_,_,_>(boot::configured(make(u.0),prior(u.0),u.1,policy.1),policy.0,d);
    assert forall|j:int|0<=j<rows.len() && (#[trigger] rows[j]).1>0 implies {
        let u=rows[j].0;let n=measure(u);
        outer::divides(n.tapes,common) && d*traffic::dist(n.real,n.ideal)<=n.fee
    } by{
        let u=rows[j].0;let x=boot::configured(make(u.0),prior(u.0),u.1,policy.1);
        bound::conditional::<N,D,_,_,_,_,_,_>(install(u),policy.0,d);
        if let boot::Setup::Live(v)=x{votes::<N,D,_,_,_,_,_,_>(v,policy.0,d);}
        assert(measure(u)==bound::revised::<N,D,_,_,_,_,_,_>(install(u),policy.0,d));
    }
    outer::gather(rows,measure,common,d);
}
}
