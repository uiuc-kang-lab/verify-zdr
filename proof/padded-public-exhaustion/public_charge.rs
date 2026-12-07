//! Instantiate the full-tape and outer setup laws with the protected failure controller.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use roster::{noise,support,traffic,workers as w};
use crate::{actors as a,dynamic_retry as retry,exhausted_application as exhausted,exhaustion as ex,experiment,
    failed as f,frame_backend as frames,hybrid as h,interleaved as i,joint as g,joint_law as law,
    mixed_application as mixed,prices,public_failure as p,setup as s,stops,timed as t};
verus! {
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(L)]
pub struct Boot<T,P,L>{pub base:T,pub watch:p::Watch<P>,pub coins:Seq<L>,pub policy:p::Policy<T,P,L>}
pub open spec fn recorded<T,P,L>(b:Boot<T,P,L>)->f::Continuation<(p::Watch<P>,Option<f::Failure>),L>{
    f::recorded(b.watch,b.coins)
}
pub open spec fn actual<T,P,L>(b:Boot<T,P,L>,c:a::Config,z:a::Observer,quota:nat)->a::Full{
    let protocol=a::protocol(c,z);
    g::run(p::bare(b.policy),t::environment(protocol,quota),protocol.host,(b.base,(b.watch,a::initial(c))),seq![],b.coins)
}
pub open spec fn ideal_vote<T,P,L>(b:Boot<T,P,L>,c:a::Config,z:a::Observer,ws:w::Workers,quota:nat)->spec_fn(stops::Tape)->bool{
    mixed::failure(p::hidden(b.policy),a::protocol(c,z),quota,f::producer(b.base,c,ws,recorded(b)))
}
pub proof fn receipt<T,P,L>(b:Boot<T,P,L>,c:a::Config,z:a::Observer,ws:w::Workers,quota:nat,tape:stops::Tape)
    requires f::failure(ex::scan(ws,tape,0)).is_some(),
    ensures ({
        let diagnostic=f::failure(ex::scan(ws,tape,0));let init=f::producer(b.base,c,ws,recorded(b))(tape);
        let protocol=a::protocol(c,z);let full=actual(b,c,z,quota);
        &&& init.0.1.0.1==diagnostic && init.1==b.coins
        &&& g::run(p::hidden(b.policy),t::environment(protocol,quota),protocol.host,init.0,seq![],init.1)==full
        &&& ideal_vote(b,c,z,ws,quota)(tape)==(protocol.test)(full)
    }),
{
    let st=f::producer(b.base,c,ws,recorded(b))(tape).0;p::erase_run(b.policy,st,a::protocol(c,z),quota,seq![],b.coins);
}
pub open spec fn term(ws:w::Workers,real_vote:spec_fn(stops::Tape)->bool,actual:bool)->stops::Score {
    |_:bool,tape:stops::Tape|if f::failure(ex::scan(ws,tape,0)).is_some() && real_vote(tape)!=actual {1nat}else{0nat}
}
pub open spec fn fee(ws:w::Workers,plan:law::Plans,real_vote:spec_fn(stops::Tape)->bool,actual:bool)->nat {
    stops::tally(ws,plan,term(ws,real_vote,actual))
}
pub proof fn charged<T,P,L>(b:Boot<T,P,L>,c:a::Config,z:a::Observer,ws:w::Workers,plan:law::Plans,quota:nat,real_vote:spec_fn(stops::Tape)->bool)
    requires law::admissible(ws,plan),
    ensures ({
        let ballot=(a::protocol(c,z).test)(actual(b,c,z,quota));let vote=ideal_vote(b,c,z,ws,quota);
        &&& exhausted::charged(ws,plan,real_vote,vote)==fee(ws,plan,real_vote,ballot)
        &&& stops::tally(ws,plan,stops::stops(vote))==if ballot{law::failed(ws,plan)}else{0nat}
    }),
{
    let right=ideal_vote(b,c,z,ws,quota);let ballot=(a::protocol(c,z).test)(actual(b,c,z,quota));
    let gated=|_:bool,tape:stops::Tape|if f::failure(ex::scan(ws,tape,0)).is_some() && real_vote(tape)!=right(tape){1nat}else{0nat};
    let ours=term(ws,real_vote,ballot);
    assert(gated =~= ours) by{
        assert forall|ok:bool,tape:stops::Tape|#[trigger] gated(ok,tape)==ours(ok,tape) by{
            if f::failure(ex::scan(ws,tape,0)).is_some(){receipt(b,c,z,ws,quota,tape);}
        }
    }
    let simple=|ok:bool,_:stops::Tape|if !ok && ballot{1nat}else{0nat};
    assert forall|ok:bool,tape:stops::Tape|tape.len()==ws.len() && ok==ex::passed(ws,tape,0)
        implies #[trigger] stops::stops(right)(ok,tape)==simple(ok,tape) by{
        ex::classified(ws,tape,0);if !ok{receipt(b,c,z,ws,quota,tape);}
    }
    f::congruent(ws,plan,stops::stops(right),simple);
    stops::population(ws,plan,simple,0,if ballot{1nat}else{0nat});
    assert(exhausted::charged(ws,plan,real_vote,right)==stops::tally(ws,plan,gated));
    assert(fee(ws,plan,real_vote,ballot)==stops::tally(ws,plan,ours));
    assert(stops::tally(ws,plan,simple)==if ballot{law::failed(ws,plan)}else{0nat}) by {
        let population=law::product(ws,plan,|_:w::Rows|1nat);let fails=law::failed(ws,plan);
        if ballot {assert(population*0+fails*1==fails) by(nonlinear_arith);}else{assert(population*0+fails*0==0) by(nonlinear_arith);}
    }
}
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(BR)]
#[verifier::reject_recursive_types(P)]
pub struct Case<S,K,T,L,BR,P>{
    pub roster:h::Roster,pub setup:i::Setup<frames::Tickets,frames::Permit>,pub tape:Seq<frames::Permit>,
    pub fuel:nat,pub horizon:nat,pub plan:law::Plans,pub caps:Seq<nat>,
    pub deployed:mixed::World<(S,a::System<BR>),K>,pub outside:t::Outside<(S,a::System<BR>),K>,
    pub real_base:S,pub after_real:f::Continuation<BR,K>,pub boot:Boot<T,P,L>,
}
pub open spec fn install<S,K,T,L,BR,P>(v:Case<S,K,T,L,BR,P>)->s::Live<S,K,T,L,BR,(p::Watch<P>,Option<f::Failure>)>{
    s::Live{roster:v.roster,setup:v.setup,tape:v.tape,fuel:v.fuel,horizon:v.horizon,plan:v.plan,caps:v.caps,
        deployed:v.deployed,outside:v.outside,real_base:v.real_base,after_real:v.after_real,ideal_base:v.boot.base,
        on_exhaustion:p::hidden(v.boot.policy),after_ideal:recorded(v.boot)}
}
pub proof fn counts<N:noise::Primitives,D:Hash,S,K,T,L,BR,P>(v:Case<S,K,T,L,BR,P>,d:nat)
    requires law::admissible(h::laws(v.roster),v.plan),
    ensures ({
        let measured=s::live::<N,D,_,_,_,_,_,_>(install(v),d);
        let z=i::backed(v.setup);let c=z.config;let obs=z.observer;let ws=h::laws(v.roster);let quota=z.idx.len();
        let protocol=a::protocol(c,obs);let real_vote=mixed::failure(v.deployed,protocol,quota,f::producer(v.real_base,c,ws,v.after_real));
        let ballot=(protocol.test)(actual(v.boot,c,obs,quota));
        let l=|u:w::Rows|retry::exterior(v.deployed,v.outside,c,obs,quota,v.horizon,u);
        let r=|u:w::Rows|experiment::installed::<N,D>(v.roster,v.setup,v.tape,v.fuel,u).history;
        let copies=law::scale(ws,v.plan);let loss=w::integrate(ws,retry::gaps::<N,D,_,_>(v.roster,z,crate::queue_game::fresh(()),
            frames::initial(),v.tape,v.fuel,true,l));
        &&& measured.tapes==law::all(ws,v.plan)
        &&& measured.real==retry::accepted(ws,v.plan,c,obs,l,real_vote)
        &&& measured.ideal==law::product(ws,v.plan,retry::ballot(c,obs,r))+(if ballot{law::failed(ws,v.plan)}else{0nat})
        &&& measured.fee==copies*support::mass(ws)*prices::total(v.caps)+d*(copies*loss+fee(ws,v.plan,real_vote,ballot))
    }),
{
    let z=i::backed(v.setup);let c=z.config;let obs=z.observer;let ws=h::laws(v.roster);
    let real_vote=mixed::failure(v.deployed,a::protocol(c,obs),z.idx.len(),f::producer(v.real_base,c,ws,v.after_real));
    charged(v.boot,c,obs,ws,v.plan,z.idx.len(),real_vote);
}
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(BR)]
#[verifier::reject_recursive_types(P)]
pub enum Setup<S,K,T,L,BR,P>{Live(Case<S,K,T,L,BR,P>),Stopped(s::Stop)}
pub open spec fn select<S,K,T,L,BR,P>(x:Setup<S,K,T,L,BR,P>)->s::Outcome<S,K,T,L,BR,(p::Watch<P>,Option<f::Failure>)>{
    match x{Setup::Live(v)=>s::Outcome::Active(install(v)),Setup::Stopped(st)=>s::Outcome::Stopped(st)}
}
pub proof fn censored<N:noise::Primitives,D:Hash,S,K,T,L,BR,P>(z:s::Stop,d:nat)
    requires z.censored,
    ensures ({
        let c=s::counts::<N,D,_,_,_,_,_,_>(select(Setup::<S,K,T,L,BR,P>::Stopped(z)),d);
        let ballot=a::protocol(z.config,z.observer).test;
        &&& c.tapes==1 && c.real==w::value(ballot(z.real)) && c.ideal==w::value(ballot(z.ideal)) && c.fee==d
    }),
{}
// A single program across the whole outer law. The prior public projection and pre-draw
// simulator coin ticket select its initial state/coins; the private setup cannot select its recovery code.
#[verifier::reject_recursive_types(Seed)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(L)]
pub struct Interface<Seed,P,L>{
    pub start:spec_fn(Seed,g::HostHistory<a::Event>)->(P,Seq<L>),pub recover:p::Recovery<P>,pub host:g::Host<a::Event,p::Act>,
}
pub open spec fn configured<S,K,T,L,BR,P,Seed>(x:Setup<S,K,T,L,BR,P>,prefix:a::Full,seed:Seed,api:Interface<Seed,P,L>)->Setup<S,K,T,L,BR,P>{
    match x {
        Setup::Stopped(z)=>Setup::Stopped(z),
        Setup::Live(v)=>{
            let h=g::host_history(prefix);let (base,coins)=(api.start)(seed,h);
            let boot=Boot{base:v.boot.base,watch:p::prior(base,api.host,h),coins,policy:p::Policy{core:v.boot.policy.core,recover:api.recover}};
            Setup::Live(Case{boot,..v})
        },
    }
}
pub proof fn uniform<S,K,T,L,BR,P,Seed>(v:Case<S,K,T,L,BR,P>,w:Case<S,K,T,L,BR,P>,left:a::Full,right:a::Full,seed:Seed,api:Interface<Seed,P,L>)
    requires g::host_history(left)==g::host_history(right),
    ensures ({
        let a=configured(Setup::Live(v),left,seed,api)->Live_0.boot;
        let b=configured(Setup::Live(w),right,seed,api)->Live_0.boot;
        &&& a.watch==b.watch && a.coins==b.coins && a.policy.recover==b.policy.recover && a.policy.recover==api.recover
    }),
{}
pub proof fn application<N:noise::Primitives,D:Hash,U,S,K,T,L,BR,P,Seed>(
    rows:s::Law<(U,Seed)>,make:spec_fn(U)->Setup<S,K,T,L,BR,P>,prefix:spec_fn(U)->a::Full,api:Interface<Seed,P,L>,d:nat,common:nat)
    requires d>0,{
        let boot=|u:(U,Seed)|select(configured(make(u.0),prefix(u.0),u.1,api));
        &&& s::balanced(rows,|u:(U,Seed)|s::counts::<N,D,_,_,_,_,_,_>(boot(u),d),common)
        &&& forall|j:int|0<=j<rows.len() && (#[trigger] rows[j]).1>0 ==> s::qualified::<N,D,_,_,_,_,_,_>(boot(rows[j].0),d)
    },
    ensures ({
        let boot=|u:(U,Seed)|select(configured(make(u.0),prefix(u.0),u.1,api));
        let get=|u:(U,Seed)|s::counts::<N,D,_,_,_,_,_,_>(boot(u),d);
        &&& s::mix(rows,common,get,|x:s::Counts|x.tapes)==common*s::weight(rows)
        &&& d*traffic::dist(s::mix(rows,common,get,|x:s::Counts|x.real),s::mix(rows,common,get,|x:s::Counts|x.ideal))<=s::mix(rows,common,get,|x:s::Counts|x.fee)
    }),
{
    let boot=|u:(U,Seed)|select(configured(make(u.0),prefix(u.0),u.1,api));
    s::application::<N,D,_,_,_,_,_,_,_>(rows,boot,d,common);
    let get=|u:(U,Seed)|s::counts::<N,D,_,_,_,_,_,_>(boot(u),d);
    assert(s::mix(rows,common,get,|x:s::Counts|x.tapes)==common*s::weight(rows));
    assert(d*traffic::dist(s::mix(rows,common,get,|x:s::Counts|x.real),s::mix(rows,common,get,|x:s::Counts|x.ideal))<=s::mix(rows,common,get,|x:s::Counts|x.fee));
}
}
