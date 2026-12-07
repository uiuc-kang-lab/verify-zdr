//! Same public policy across the original outer setup law and both stopped vote populations.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use roster::{noise,traffic,workers as w};
use crate::{actors as a,dynamic_retry as retry,emission as e,failed,hybrid as h,interleaved as i,joint_law as law,mixed_application as mixed,setup as q};
verus! {
pub open spec fn revised<N:noise::Primitives,D:Hash,S,K,T,L,BR,BI>(o:q::Outcome<S,K,T,L,BR,BI>,p:e::Policy,d:nat)->q::Counts{
    let orig=q::counts::<N,D,_,_,_,_,_,_>(o,d);
    match o{q::Outcome::Stopped(_)=>orig,q::Outcome::Active(v)=>{
        let z=i::backed(v.setup);let ws=h::laws(v.roster);
        let fail=mixed::failure(v.on_exhaustion,a::protocol(z.config,z.observer),z.idx.len(),failed::producer(v.ideal_base,z.config,ws,v.after_ideal));
        let new=|u:w::Rows|e::run::<N,D>(v.roster,v.setup,v.tape,v.fuel,p,u);
        let loss=w::integrate(ws,|u:w::Rows|e::gap::<N,D>(v.roster,v.setup,v.tape,v.fuel,p,u));
        q::Counts{ideal:retry::accepted(ws,v.plan,z.config,z.observer,new,fail),fee:orig.fee+d*law::scale(ws,v.plan)*loss,..orig}
    }}
}
pub proof fn conditional<N:noise::Primitives,D:Hash,S,K,T,L,BR,BI>(o:q::Outcome<S,K,T,L,BR,BI>,p:e::Policy,d:nat)
    requires d>0,q::qualified::<N,D,_,_,_,_,_,_>(o,d),
    ensures ({let n=revised::<N,D,_,_,_,_,_,_>(o,p,d);d*traffic::dist(n.real,n.ideal)<=n.fee &&
        n.real==q::counts::<N,D,_,_,_,_,_,_>(o,d).real && n.tapes==q::counts::<N,D,_,_,_,_,_,_>(o,d).tapes}),
{
    q::conditional::<N,D,_,_,_,_,_,_>(o,d);
    let old=q::counts::<N,D,_,_,_,_,_,_>(o,d);let new=revised::<N,D,_,_,_,_,_,_>(o,p,d);
    if let q::Outcome::Active(v)=o{
        let z=i::backed(v.setup);let ws=h::laws(v.roster);
        let fail=mixed::failure(v.on_exhaustion,a::protocol(z.config,z.observer),z.idx.len(),failed::producer(v.ideal_base,z.config,ws,v.after_ideal));
        let loss=w::integrate(ws,|u:w::Rows|e::gap::<N,D>(v.roster,v.setup,v.tape,v.fuel,p,u));
        e::full::<N,D>(v.roster,v.setup,v.tape,v.fuel,p,v.plan,fail);
        let k=law::scale(ws,v.plan);
        assert(traffic::dist(old.ideal,new.ideal)<=k*loss);
        assert(traffic::dist(old.real,new.ideal)<=traffic::dist(old.real,old.ideal)+traffic::dist(old.ideal,new.ideal));
        assert(d*traffic::dist(old.real,new.ideal)<=old.fee+d*k*loss) by(nonlinear_arith) requires
            traffic::dist(old.real,new.ideal)<=traffic::dist(old.real,old.ideal)+traffic::dist(old.ideal,new.ideal),
            d*traffic::dist(old.real,old.ideal)<=old.fee,traffic::dist(old.ideal,new.ideal)<=k*loss;
    }
}
pub proof fn application<N:noise::Primitives,D:Hash,U,S,K,T,L,BR,BI>(rows:q::Law<U>,make:spec_fn(U)->q::Outcome<S,K,T,L,BR,BI>,
    p:e::Policy,d:nat,common:nat)
    requires d>0,q::balanced(rows,|u:U|q::counts::<N,D,_,_,_,_,_,_>(make(u),d),common),
        forall|j:int|0<=j<rows.len() && (#[trigger] rows[j]).1>0 ==> q::qualified::<N,D,_,_,_,_,_,_>(make(rows[j].0),d),
    ensures ({let get=|u:U|revised::<N,D,_,_,_,_,_,_>(make(u),p,d);
        &&& q::mix(rows,common,get,|x:q::Counts|x.tapes)==common*q::weight(rows)
        &&& d*traffic::dist(q::mix(rows,common,get,|x:q::Counts|x.real),q::mix(rows,common,get,|x:q::Counts|x.ideal))
            <=q::mix(rows,common,get,|x:q::Counts|x.fee)
    }),
{
    let get=|u:U|revised::<N,D,_,_,_,_,_,_>(make(u),p,d);
    assert forall|j:int|0<=j<rows.len() && (#[trigger] rows[j]).1>0 implies {
        let n=get(rows[j].0);d*traffic::dist(n.real,n.ideal)<=n.fee && q::divides(n.tapes,common)} by{
        conditional::<N,D,_,_,_,_,_,_>(make(rows[j].0),p,d);
    }
    q::gather(rows,get,common,d);
}
}
