//! Apply the dynamic tester's primitive caps to the unchanged stopped outer experiment.
use vstd::prelude::*;
use confined_boundary::{effects::Hash,noise_nk::Primitives};
use roster::{noise,traffic,two};
use crate::{actors,complete as c,designation as des,dispatch_population as population,dynamic as x,
    dynamic_emission as send,dynamic_meter as meter,frame_backend as fb,hybrid,joint_law as law,normalized,
    public_charge as boot,queue_game as queue,setup as outer};
verus! {
proof fn positive(n:nat)
    ensures roster::finite::power(256,n)>0,traffic::units(n)>0,decreases n,
{if n>0{positive((n-1) as nat);}}
pub proof fn scale_positive()
    ensures two::scale()>0,
{
    let w=roster::split_law::width();let h=traffic::units(roster::duplex::horizon());let k=roster::reduction::space(1);
    positive(32);positive(roster::duplex::horizon());positive(roster::reduction::bytes_needed(1));
    assert(two::scale()==((h*(w*w*w))*(w*w*w))*k);
    assert(two::scale()>0) by(nonlinear_arith) requires two::scale()==((h*(w*w*w))*(w*w*w))*k,h>0,w>0,k>0;
}
// A supported leaf has exactly one coin per law. The same holds if zero-weight
// alternatives or empty laws make a support condition vacuous.
proof fn supported_tickets<A>(laws:Seq<des::Law<A>>,prefix:Seq<A>,p:spec_fn(Seq<A>)->bool,q:spec_fn(Seq<A>)->bool)
    requires forall|cs:Seq<A>|cs.len()==laws.len()+prefix.len() ==> #[trigger] p(cs)==q(cs),
    ensures des::supported(laws,prefix,p)==des::supported(laws,prefix,q),decreases laws.len(),
{
    if laws.len()>0{
        assert forall|j:int|0<=j<laws[0].len() && #[trigger] laws[0][j].1>0 implies {
            let head=prefix.push(laws[0][j].0);des::supported(laws.skip(1),head,p)==des::supported(laws.skip(1),head,q)
        } by{supported_tickets(laws.skip(1),prefix.push(laws[0][j].0),p,q);}
    }
}
pub open spec fn caps<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(v:c::Case<S,K,T,L,R,Y>,params:c::Params<P>,choice:c::Choice,d:nat)->spec_fn(Seq<x::Bytes>)->bool{
    |cs:Seq<x::Bytes>|{let p=c::active(params,choice,cs);let start=x::initial(p,queue::fresh(()),fb::initial(),v.tape);
        normalized::priced::<N,_>(v.roster,seq![],x::driver::<D,_,_,_>(p),start,v.fuel,d,v.caps)}
}
pub open spec fn setup<N:noise::Primitives,P:Primitives,S,K,T,L,R,Y>(v:c::Case<S,K,T,L,R,Y>,params:c::Params<P>)->bool{
    meter::roster_ok::<N>(v.roster) && params.coins.len()==v.roster.len() && params.platform.base.idx.len()==v.roster.len()
        && law::admissible(hybrid::laws(v.roster),v.plan)
}
pub proof fn active_setup<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(v:c::Case<S,K,T,L,R,Y>,params:c::Params<P>,choice:c::Choice,d:nat)
    requires setup::<N,_,_,_,_,_,_,_>(v,params),
    ensures c::priced::<N,D,_,_,_,_,_,_,_>(v,params,choice,d)==des::supported(params.coins,seq![],caps::<N,D,_,_,_,_,_,_,_>(v,params,choice,d)),
{
    scale_positive();let numeric=caps::<N,D,_,_,_,_,_,_,_>(v,params,choice,d);
    let prior=|cs:Seq<x::Bytes>|c::good::<N,D,_,_,_,_,_,_,_>(v,params,choice,cs,d);
    assert forall|cs:Seq<x::Bytes>|cs.len()==params.coins.len() implies #[trigger] numeric(cs)==prior(cs) by{
        meter::ticket::<N,D,_,_,_,_,_,_,_>(v,params,choice,cs,d);
    }
    supported_tickets(params.coins,seq![],numeric,prior);
}
pub proof fn application<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y,U,Seed>(rows:outer::Law<(U,Seed)>,make:spec_fn(U)->(c::Setup<S,K,T,L,R,Y>,c::Params<P>),
    prefix:spec_fn(U)->actors::Full,api:boot::Interface<Seed,Y,L>,choice:c::Choice,policy:send::Policy,d:nat)
    requires d>0,forall|j:int|0<=j<rows.len() && (#[trigger] rows[j]).1>0 ==> {
        let u=rows[j].0;let(s,p)=make(u.0);
        &&& c::law_counts::<N,D,_,_,_,_,_,_,_,_,_>(make,prefix,api,choice,d)(u).tapes>0
        &&& match boot::configured(s,prefix(u.0),u.1,api){
            c::Setup::Live(v)=>setup::<N,_,_,_,_,_,_,_>(v,p) && des::supported(p.coins,seq![],caps::<N,D,_,_,_,_,_,_,_>(v,p,choice,d)),
            c::Setup::Stopped(_)=>true}
    },
    ensures ({
        let old=c::law_counts::<N,D,_,_,_,_,_,_,_,_,_>(make,prefix,api,choice,d);let common=outer::denominator(rows,old);
        let get=population::mixture::<N,D,_,_,_,_,_,_,_,_,_>(make,prefix,api,choice,policy,d);
        let censored=|u:(U,Seed)|match make(u.0).0{c::Setup::Stopped(st)=>st.censored,_=>false};
        &&& common>0 && outer::balanced(rows,old,common)
        &&& forall|u:(U,Seed)|get(u).real==(#[trigger] old(u)).real && get(u).tapes==old(u).tapes
        &&& outer::mix(rows,common,get,|b:outer::Counts|b.tapes)==common*outer::weight(rows)
        &&& d*traffic::dist(outer::mix(rows,common,get,|b:outer::Counts|b.real),outer::mix(rows,common,get,|b:outer::Counts|b.ideal))<=outer::mix(rows,common,get,|b:outer::Counts|b.fee)
        &&& outer::sum(rows,|u:(U,Seed),w:nat|if censored(u){outer::copies(w,common,get(u).tapes)*get(u).tapes}else{0})==common*outer::sum(rows,|u:(U,Seed),w:nat|if censored(u){w}else{0})
    }),
{
    let old=c::law_counts::<N,D,_,_,_,_,_,_,_,_,_>(make,prefix,api,choice,d);outer::common_denominator(rows,old);
    assert forall|j:int|0<=j<rows.len() && (#[trigger] rows[j]).1>0 implies {
        let u=rows[j].0;let(s,p)=make(u.0);match boot::configured(s,prefix(u.0),u.1,api){c::Setup::Live(v)=>c::priced::<N,D,_,_,_,_,_,_,_>(v,p,choice,d),_=>true}
    } by{
        let u=rows[j].0;let(s,p)=make(u.0);
        if let c::Setup::Live(v)=boot::configured(s,prefix(u.0),u.1,api){active_setup::<N,D,_,_,_,_,_,_,_>(v,p,choice,d);}
    }
    population::application::<N,D,_,_,_,_,_,_,_,_,_>(rows,make,prefix,api,choice,policy,d,outer::denominator(rows,old));
}
}
