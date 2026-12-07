//! Mix complete conditional tape laws from a single shared setup draw.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use roster::{noise,support,traffic,two,workers as w};
use crate::{actors as a,dynamic_retry as retry,experiment as e,exhausted_application as exhausted,failed,
    frame_backend as frames,hybrid as h,interleaved as i,joint_law as law,mixed_application as mixed,
    normalized,prices,queue_game as queue,timed as t};
verus! {
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(BR)]
#[verifier::reject_recursive_types(BI)]
pub struct Live<S,K,T,L,BR,BI>{
    pub roster:h::Roster,pub setup:i::Setup<frames::Tickets,frames::Permit>,pub tape:Seq<frames::Permit>,
    pub fuel:nat,pub horizon:nat,pub plan:law::Plans,pub caps:Seq<nat>,
    pub deployed:mixed::World<(S,a::System<BR>),K>,pub outside:t::Outside<(S,a::System<BR>),K>,
    pub on_exhaustion:mixed::World<(T,a::System<BI>),L>,pub real_base:S,pub ideal_base:T,
    pub after_real:failed::Continuation<BR,K>,pub after_ideal:failed::Continuation<BI,L>,
}
pub struct Stop {pub config:a::Config,pub observer:a::Observer,pub real:a::Full,pub ideal:a::Full,pub censored:bool}
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(BR)]
#[verifier::reject_recursive_types(BI)]
pub enum Outcome<S,K,T,L,BR,BI>{Active(Live<S,K,T,L,BR,BI>),Stopped(Stop)}
pub struct Counts {pub tapes:nat,pub real:nat,pub ideal:nat,pub fee:nat}
pub open spec fn live<N:noise::Primitives,D:Hash,S,K,T,L,BR,BI>(v:Live<S,K,T,L,BR,BI>,d:nat)->Counts {
    let s=v.roster;let ws=h::laws(s);let z=i::backed(v.setup);let c=z.config;let obs=z.observer;
    let proto=a::protocol(c,obs);let q=queue::fresh(());let backend=frames::initial();
    let left=|u:w::Rows|retry::exterior(v.deployed,v.outside,c,obs,z.idx.len(),v.horizon,u);
    let right=|u:w::Rows|e::installed::<N,D>(s,v.setup,v.tape,v.fuel,u).history;
    let lf=mixed::failure(v.deployed,proto,z.idx.len(),failed::producer(v.real_base,c,ws,v.after_real));
    let rf=mixed::failure(v.on_exhaustion,proto,z.idx.len(),failed::producer(v.ideal_base,c,ws,v.after_ideal));
    let copies=law::scale(ws,v.plan);
    let loss=w::integrate(ws,retry::gaps::<N,D,_,_>(s,z,q,backend,v.tape,v.fuel,true,left));
    Counts{tapes:law::all(ws,v.plan),real:retry::accepted(ws,v.plan,c,obs,left,lf),ideal:retry::accepted(ws,v.plan,c,obs,right,rf),
        fee:copies*support::mass(ws)*prices::total(v.caps)+d*(copies*loss+exhausted::charged(ws,v.plan,lf,rf))}
}
pub open spec fn qualified<N:noise::Primitives,D:Hash,S,K,T,L,BR,BI>(o:Outcome<S,K,T,L,BR,BI>,d:nat)->bool{
    match o{Outcome::Stopped(_)=>true,Outcome::Active(v)=>{
        let s=v.roster;let z=i::backed(v.setup);let driver=i::driver::<D,_,_>(z);
        let initial=i::initial(z,queue::fresh(()),frames::initial(),v.tape);
        &&& retry::registered(s,v.setup) && two::scale()>0 && law::admissible(h::laws(s),v.plan)
        &&& forall|u:w::Rows|h::supported(s,u) ==> #[trigger] (v.outside.state)(u).1.1==a::initial(z.config)
        &&& h::valid::<N,_>(s,seq![],driver,initial,v.fuel) && normalized::priced::<N,_>(s,seq![],driver,initial,v.fuel,d,v.caps)
    }}
}
pub open spec fn counts<N:noise::Primitives,D:Hash,S,K,T,L,BR,BI>(o:Outcome<S,K,T,L,BR,BI>,d:nat)->Counts{
    match o{Outcome::Active(v)=>live::<N,D,_,_,_,_,_,_>(v,d),Outcome::Stopped(z)=>{
        let test=a::protocol(z.config,z.observer).test;let l=w::value(test(z.real));let r=w::value(test(z.ideal));
        Counts{tapes:1,real:l,ideal:r,fee:if z.censored{d}else{d*traffic::dist(l,r)}}
    }}
}
proof fn conditional<N:noise::Primitives,D:Hash,S,K,T,L,BR,BI>(o:Outcome<S,K,T,L,BR,BI>,d:nat)
    requires d>0,qualified::<N,D,_,_,_,_,_,_>(o,d),
    ensures ({let c=counts::<N,D,_,_,_,_,_,_>(o,d); d*traffic::dist(c.real,c.ideal)<=c.fee}),
{
    match o{Outcome::Active(v)=>{
        e::fresh_release::<N,D,_,_,_,_,_,_>(v.roster,v.setup,v.tape,v.fuel,v.horizon,v.deployed,v.outside,
            v.on_exhaustion,v.plan,v.real_base,v.ideal_base,v.after_real,v.after_ideal,d,v.caps);
        let z=i::backed(v.setup);
        let r=e::candidate::<N,D,_,_>(v.roster,z,queue::fresh(()),frames::initial(),v.tape,v.fuel);
        assert((|u:w::Rows|e::installed::<N,D>(v.roster,v.setup,v.tape,v.fuel,u).history) =~= r);
        let c=live::<N,D,_,_,_,_,_,_>(v,d);
        assert(d*traffic::dist(c.real,c.ideal)<=c.fee);
    },Outcome::Stopped(z)=>{
        let test=a::protocol(z.config,z.observer).test;let c=counts::<N,D,_,_,_,_,_,_>(o,d);
        if test(z.real){} if test(z.ideal){}
        assert(traffic::dist(c.real,c.ideal)<=1);
        if z.censored{assert(d*traffic::dist(c.real,c.ideal)<=d) by(nonlinear_arith) requires traffic::dist(c.real,c.ideal)<=1;}
    }}
}
// The input is an outer law, independent of the choice of display denominator.
pub type Law<U>=Seq<(U,nat)>;
pub open spec fn sum<U>(rows:Law<U>,term:spec_fn(U,nat)->nat)->nat decreases rows.len(){
    if rows.len()==0{0}else{sum(rows.drop_last(),term)+term(rows.last().0,rows.last().1)}
}
pub open spec fn weight<U>(rows:Law<U>)->nat{sum(rows,|_:U,w:nat|w)}
pub open spec fn copies(w:nat,common:nat,m:nat)->nat{if w==0{0}else{w*(common/m)}}
pub open spec fn mix<U>(rows:Law<U>,common:nat,get:spec_fn(U)->Counts,col:spec_fn(Counts)->nat)->nat{
    sum(rows,|u:U,w:nat|copies(w,common,get(u).tapes)*col(get(u)))
}
pub open spec fn divides(m:nat,common:nat)->bool{m>0 && (common/m)*m==common}
pub open spec fn balanced<U>(rows:Law<U>,get:spec_fn(U)->Counts,common:nat)->bool{
    common>0 && forall|j:int|0<=j<rows.len() && (#[trigger] rows[j]).1>0 ==> divides(get(rows[j].0).tapes,common)
}
pub open spec fn denominator<U>(rows:Law<U>,get:spec_fn(U)->Counts)->nat decreases rows.len(){
    if rows.len()==0{1}else{let (u,w)=rows.last();denominator(rows.drop_last(),get)*(if w==0{1nat}else{get(u).tapes})}
}
pub proof fn common_denominator<U>(rows:Law<U>,get:spec_fn(U)->Counts)
    requires forall|j:int|0<=j<rows.len() && (#[trigger] rows[j]).1>0 ==> get(rows[j].0).tapes>0,
    ensures balanced(rows,get,denominator(rows,get)),decreases rows.len(),
{
    if rows.len()>0{
        let p=rows.drop_last();let (u,w)=rows.last();let m=if w==0{1nat}else{get(u).tapes};
        assert forall|j:int|0<=j<p.len() && (#[trigger] p[j]).1>0 implies get(p[j].0).tapes>0 by{assert(p[j]==rows[j]);}
        common_denominator(p,get);
        let a=denominator(p,get);let b=denominator(rows,get);
        assert(rows[rows.len()-1]==rows.last());assert(m>0);assert(b>0) by(nonlinear_arith) requires a>0,m>0,b==a*m;
        assert forall|j:int|0<=j<rows.len() && (#[trigger] rows[j]).1>0 implies divides(get(rows[j].0).tapes,b) by{
            let n=get(rows[j].0).tapes;let f=if j<p.len(){(a/n)*m}else{a};
            if j<p.len(){assert(p[j]==rows[j]);assert(divides(n,a));
                assert(f*n==b) by(nonlinear_arith) requires (a/n)*n==a,f==(a/n)*m,b==a*m;
            }else{assert(rows[j]==rows.last());assert(f*n==b) by(nonlinear_arith) requires n==m,f==a,b==a*m;}
            assert(n>0);vstd::arithmetic::div_mod::lemma_div_multiples_vanish(f as int,n as int);
        }
    }
}
// Moving from worker rows to complete bounded-retry tapes preserves the old
// outer atom even when the two conditional populations have different sizes.
pub proof fn original_weight(x:roster::mixture::Case,tapes:nat,common:nat)
    requires divides(roster::mixture::mass(x),common),divides(tapes,common),
    ensures copies(x.weight,common,tapes)*tapes==roster::mixture::copies(x,common)*roster::mixture::mass(x),
        copies(x.weight,common,tapes)*tapes==x.weight*common,
{
    let m=roster::mixture::mass(x);
    assert(roster::mixture::copies(x,common)==x.weight*(common/m));
    if x.weight==0{assert(x.weight*(common/tapes)==0) by(nonlinear_arith) requires x.weight==0;}
    assert(copies(x.weight,common,tapes)==x.weight*(common/tapes));
    assert((x.weight*(common/m))*m==x.weight*common) by(nonlinear_arith) requires (common/m)*m==common;
    assert((x.weight*(common/tapes))*tapes==x.weight*common) by(nonlinear_arith) requires (common/tapes)*tapes==common;
}
pub proof fn marginal<U>(rows:Law<U>,get:spec_fn(U)->Counts,common:nat,event:spec_fn(U)->bool)
    requires balanced(rows,get,common),
    ensures sum(rows,|u:U,w:nat|if event(u){copies(w,common,get(u).tapes)*get(u).tapes}else{0})
        ==common*sum(rows,|u:U,w:nat|if event(u){w}else{0}),
    decreases rows.len(),
{
    let left=|u:U,w:nat|if event(u){copies(w,common,get(u).tapes)*get(u).tapes}else{0nat};
    let right=|u:U,w:nat|if event(u){w}else{0nat};
    if rows.len()>0{
        let p=rows.drop_last();let (u,w)=rows.last();let m=get(u).tapes;
        assert forall|j:int|0<=j<p.len() implies #[trigger] p[j]==rows[j] by{}
        marginal(p,get,common,event);assert(rows[rows.len()-1]==rows.last());
        if event(u){
            if w>0{assert(divides(m,common));assert(left(u,w)==(w*(common/m))*m && right(u,w)==w);}
            else{assert(copies(w,common,m)==0);assert(copies(w,common,m)*m==0) by(nonlinear_arith) requires copies(w,common,m)==0;}
        }else{assert(left(u,w)==0 && right(u,w)==0);}
        assert(left(u,w)==common*right(u,w)) by(nonlinear_arith)
            requires (left(u,w)==0 && right(u,w)==0) || (right(u,w)==w && left(u,w)==(w*(common/m))*m && (common/m)*m==common);
        assert(sum(rows,left)==common*sum(rows,right)) by(nonlinear_arith) requires
            sum(rows,left)==sum(p,left)+left(u,w),sum(rows,right)==sum(p,right)+right(u,w),
            sum(p,left)==common*sum(p,right),left(u,w)==common*right(u,w);
    }else{assert(common*sum(rows,right)==0) by(nonlinear_arith) requires sum(rows,right)==0;}
}
proof fn gather<U>(rows:Law<U>,get:spec_fn(U)->Counts,common:nat,d:nat)
    requires balanced(rows,get,common),
        forall|j:int|0<=j<rows.len() && (#[trigger] rows[j]).1>0 ==> {
            let c=get(rows[j].0);d*traffic::dist(c.real,c.ideal)<=c.fee},
    ensures mix(rows,common,get,|x:Counts|x.tapes)==common*weight(rows),
        d*traffic::dist(mix(rows,common,get,|x:Counts|x.real),mix(rows,common,get,|x:Counts|x.ideal))<=mix(rows,common,get,|x:Counts|x.fee),
    decreases rows.len(),
{
    let mass=|x:Counts|x.tapes;let deployed=|x:Counts|x.real;let ideal=|x:Counts|x.ideal;let fee=|x:Counts|x.fee;
    if rows.len()>0{
        let p=rows.drop_last();let (u,w)=rows.last();let c=get(u);let k=copies(w,common,c.tapes);
        assert forall|j:int|0<=j<p.len() implies #[trigger] p[j]==rows[j] by {}
        gather(p,get,common,d);
        assert(rows[rows.len()-1]==rows.last());
        if w>0{assert(divides(c.tapes,common));assert(d*traffic::dist(c.real,c.ideal)<=c.fee);}
        assert(k*c.tapes==w*common) by(nonlinear_arith) requires w==0 && k==0 || divides(c.tapes,common) && k==w*(common/c.tapes);
        let before=mix(p,common,get,mass);let after=mix(rows,common,get,mass);
        assert(after==before+k*c.tapes);
        assert(after==common*weight(rows)) by(nonlinear_arith)
            requires before==common*weight(p),after==before+k*c.tapes,k*c.tapes==w*common,weight(rows)==weight(p)+w;
        let l=mix(p,common,get,deployed);let r=mix(p,common,get,ideal);let cost=mix(p,common,get,fee);
        let local=traffic::dist(c.real,c.ideal);
        assert(d*k*local<=k*c.fee) by(nonlinear_arith) requires k==0 || d*local<=c.fee;
        roster::continuation::scaled(c.real,c.ideal,k);
        assert(traffic::dist(l+k*c.real,r+k*c.ideal)<=traffic::dist(l,r)+k*local);
        assert(d*traffic::dist(l+k*c.real,r+k*c.ideal)<=cost+k*c.fee) by(nonlinear_arith)
            requires traffic::dist(l+k*c.real,r+k*c.ideal)<=traffic::dist(l,r)+k*local,d*traffic::dist(l,r)<=cost,d*k*local<=k*c.fee;
        assert(mix(rows,common,get,deployed)==l+k*c.real && mix(rows,common,get,ideal)==r+k*c.ideal && mix(rows,common,get,fee)==cost+k*c.fee);
    }else{
        assert(mix(rows,common,get,mass)==0 && weight(rows)==0);
        assert(common*weight(rows)==0) by(nonlinear_arith) requires weight(rows)==0;
        assert(mix(rows,common,get,deployed)==0 && mix(rows,common,get,ideal)==0 && mix(rows,common,get,fee)==0);
        assert(d*traffic::dist(0,0)==0) by(nonlinear_arith) requires traffic::dist(0,0)==0;
    }
}
// One outer ticket selects one setup for both arms, including all jointly shared state.
pub proof fn application<N:noise::Primitives,D:Hash,U,S,K,T,L,BR,BI>(rows:Law<U>,setup:spec_fn(U)->Outcome<S,K,T,L,BR,BI>,d:nat,common:nat)
    requires d>0,balanced(rows,|u:U|counts::<N,D,_,_,_,_,_,_>(setup(u),d),common),
        forall|j:int|0<=j<rows.len() && (#[trigger] rows[j]).1>0 ==> qualified::<N,D,_,_,_,_,_,_>(setup(rows[j].0),d),
    ensures ({let get=|u:U|counts::<N,D,_,_,_,_,_,_>(setup(u),d);
        &&& mix(rows,common,get,|x:Counts|x.tapes)==common*weight(rows)
        &&& d*traffic::dist(mix(rows,common,get,|x:Counts|x.real),mix(rows,common,get,|x:Counts|x.ideal))<=mix(rows,common,get,|x:Counts|x.fee)
    }),
{
    let get=|u:U|counts::<N,D,_,_,_,_,_,_>(setup(u),d);
    assert forall|j:int|0<=j<rows.len() && (#[trigger] rows[j]).1>0 implies {
        let c=get(rows[j].0);d*traffic::dist(c.real,c.ideal)<=c.fee} by{conditional::<N,D,_,_,_,_,_,_>(setup(rows[j].0),d);}
    gather(rows,get,common,d);
}
proof fn positive_power(base:nat,n:nat)
    requires base>0,
    ensures law::power(base,n)>0,confined_boundary::challenge_sampling::power(base,n)>0,
    decreases n,
{
    if n>0{
        let k=(n-1) as nat;positive_power(base,k);
        assert(base*law::power(base,k)>0) by(nonlinear_arith) requires base>0,law::power(base,k)>0;
        assert(base*confined_boundary::challenge_sampling::power(base,k)>0) by(nonlinear_arith)
            requires base>0,confined_boundary::challenge_sampling::power(base,k)>0;
    }
}
proof fn tape_mass(ws:w::Workers,plan:law::Plans)
    ensures law::all(ws,plan)>0,decreases ws.len(),
{
    if ws.len()>0{
        let q=plan((ws.len()-1) as nat);let p=ws.drop_last();tape_mass(p,plan);
        positive_power(256,q.context.bytes);positive_power(256,q.key.bytes);
        positive_power(law::space(q.context),q.context.attempts);positive_power(law::space(q.key),q.key.attempts);
        assert(law::all(p,plan)*law::volume(q)>0) by(nonlinear_arith)
            requires law::all(p,plan)>0,law::total(q.context)>0,law::total(q.key)>0,law::volume(q)==law::total(q.context)*law::total(q.key);
    }
}
pub proof fn available<N:noise::Primitives,D:Hash,U,S,K,T,L,BR,BI>(rows:Law<U>,setup:spec_fn(U)->Outcome<S,K,T,L,BR,BI>,d:nat)
    ensures ({let get=|u:U|counts::<N,D,_,_,_,_,_,_>(setup(u),d);balanced(rows,get,denominator(rows,get))}),
{
    let get=|u:U|counts::<N,D,_,_,_,_,_,_>(setup(u),d);
    assert forall|j:int|0<=j<rows.len() && (#[trigger] rows[j]).1>0 implies get(rows[j].0).tapes>0 by{
        if let Outcome::Active(v)=setup(rows[j].0){tape_mass(h::laws(v.roster),v.plan);}
    }
    common_denominator(rows,get);
}

}
