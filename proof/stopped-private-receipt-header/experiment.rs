use vstd::prelude::*;
use joint_environment as joint;
use confined_boundary::{forward_bank as bank,forward_client as source,forwarded_receipt as origin,
    packet_events as cv,public_key_sampling as curve};
use crate::{law,menu,observer as obs,population as pop};

verus! {
#[verifier::reject_recursive_types(F)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(D)]
#[verifier::reject_recursive_types(L)]
pub struct Program<F,M,K,T,P,A,D,L> {
    pub propose:joint::Propose<M,A,T,D>,pub fun:joint::Functionality<F,origin::Bytes,A,D,K,L>,
    pub publish:joint::Publish<M,A,D,L,T,P>,pub host:joint::Host<P,A>,pub next:obs::Next<P>,
    pub bytes:spec_fn(P)->origin::Bytes,
}
#[verifier::reject_recursive_types(F)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(L)]
pub struct Fork<F,M,K,T,P,L>{
    pub state:F,pub sim:M,pub history:joint::History<P>,pub t:T,
    pub honest_coins:spec_fn(u8,u8)->K,pub tail:spec_fn(u8,u8)->Seq<(K,T)>,
    pub releases:Seq<L>,pub audit:spec_fn(u8,u8)->source::Trial,
}
#[verifier::reject_recursive_types(F)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(L)]
pub struct Before<F,M,K,T,P,L>{
    pub weight:nat,pub owner:origin::Owner,pub past:Seq<cv::Event>,
    pub at:spec_fn(nat)->Option<Fork<F,M,K,T,P,L>>,pub limit:nat,
}
pub open spec fn allowed<F,M,K,T,P,A,D,L>(p:Program<F,M,K,T,P,A,D,L>,f:Fork<F,M,K,T,P,L>)->bool {
    let action=(p.host)(joint::host_history(f.history),Seq::empty());
    let directive=(p.propose)(f.sim,action,f.t);
    obs::directed(f.history,p.bytes).len()==88 &&
    forall|x:u8,y:u8| #![trigger law::private_body(x,y)] x<32 ==>
        f.releases.contains((p.fun)(f.state,law::private_body(x,y),action,directive,(f.honest_coins)(x,y)).1)
}
pub open spec fn data<F,M,K,T,P,A,D,L>(p:Program<F,M,K,T,P,A,D,L>,f:Fork<F,M,K,T,P,L>,k:int)->pop::Reached{
    let w=joint::ideal(p.propose,p.fun,p.publish);
    pop::Reached{audit:f.audit,readings:|x:u8,y:u8|obs::reading(w,p.host,(f.state,f.sim),f.history,x,y,Seq::empty(),
        ((f.honest_coins)(x,y),f.t),(f.tail)(x,y),p.next,p.bytes,k)}
}
pub open spec fn row<F,M,K,T,P,A,D,L>(p:Program<F,M,K,T,P,A,D,L>,h:Before<F,M,K,T,P,L>,k:int)->pop::Stratum{
    pop::Stratum{weight:h.weight,owner:h.owner,past:h.past,header_limit:h.limit,
        at:|i:nat| match (h.at)(i) {Some(f)=>Some(data(p,f,k)),None=>None}}
}
pub open spec fn lawful<F,M,K,T,P,A,D,L>(p:Program<F,M,K,T,P,A,D,L>,h:Before<F,M,K,T,P,L>,k:int)->bool{
    forall|i:nat| i<curve::alphabet() && #[trigger] (h.at)(i) is Some ==> {
        let f=(h.at)(i).unwrap();
        allowed(p,f) && f.releases.len()*menu::cap(k)<=h.limit
    }
}
pub proof fn certify<F,M,K,T,P,A,D,L>(p:Program<F,M,K,T,P,A,D,L>,h:Before<F,M,K,T,P,L>,k:int)
    requires 0<=k<=4,lawful(p,h,k),
    ensures pop::qualified(row(p,h,k),k),
{
    let b=row(p,h,k);
    assert forall|i:nat| i<curve::alphabet() && #[trigger] (b.at)(i) is Some
        implies obs::bounded((b.at)(i).unwrap().readings,k,b.header_limit) by {
        let f=(h.at)(i).unwrap();
        assert(allowed(p,f));
        let history=|x:u8,y:u8|f.history;let state=|x:u8,y:u8|f.state;
        obs::ideal_cut(p.propose,p.fun,p.publish,p.host,history,Seq::empty(),state,f.honest_coins,
            f.sim,f.t,p.next,f.tail,p.bytes,k,f.releases);
        let w=joint::ideal(p.propose,p.fun,p.publish);
        assert(data(p,f,k).readings =~= |x:u8,y:u8| obs::reading(w,p.host,(state(x,y),f.sim),history(x,y),
            x,y,Seq::empty(),((f.honest_coins)(x,y),f.t),(f.tail)(x,y),p.next,p.bytes,k));
    }
}
pub struct RealStart<S,C,P>{
    pub state:S,pub history:joint::History<P>,pub coin:spec_fn(u8,u8)->C,pub suffix:spec_fn(u8,u8)->Seq<C>,
}
pub struct RealCase<S,C,P>{pub weight:nat,pub start:Option<RealStart<S,C,P>>}
pub open spec fn real_votes<S,C,P,A>(world:joint::World<S,C,P,origin::Bytes,A>,host:joint::Host<P,A>,
    next:obs::Next<P>,bytes:spec_fn(P)->origin::Bytes,r:RealCase<S,C,P>,k:int)->law::Replies {
    |x:u8,y:u8| match r.start {
        None=>None,
        Some(f)=>{
            let a=obs::reading(world,host,f.state,f.history,x,y,Seq::empty(),(f.coin)(x,y),(f.suffix)(x,y),next,bytes,k);
            if obs::threshold(crate::cuts::third(x,y) as nat,a.final_bytes){a.early}else{None}
        }
    }
}
pub proof fn real_same_vote<S,C,P,A>(world:joint::World<S,C,P,origin::Bytes,A>,host:joint::Host<P,A>,
    next:obs::Next<P>,bytes:spec_fn(P)->origin::Bytes,r:RealCase<S,C,P>,k:int,x:u8,y:u8)
    ensures crate::cuts::pass(x,y,k,real_votes(world,host,next,bytes,r,k)(x,y))==match r.start {
        None=>false,Some(f)=>obs::vote(x,y,k,obs::reading(world,host,f.state,f.history,x,y,Seq::empty(),
            (f.coin)(x,y),(f.suffix)(x,y),next,bytes,k))
    },
{}
pub open spec fn real_counts<S,C,P,A>(world:joint::World<S,C,P,origin::Bytes,A>,host:joint::Host<P,A>,
    next:obs::Next<P>,bytes:spec_fn(P)->origin::Bytes,rs:Seq<RealCase<S,C,P>>,k:int)->(nat,nat)
    decreases rs.len(),
{
    if rs.len()==0 {(0,0)} else {
        let (yes,total)=real_counts(world,host,next,bytes,rs.drop_last(),k);let r=rs.last();
        (yes+r.weight*law::hits(32,k,real_votes(world,host,next,bytes,r,k)),total+r.weight*8192)
    }
}
pub proof fn real_normalized<S,C,P,A>(world:joint::World<S,C,P,origin::Bytes,A>,host:joint::Host<P,A>,
    next:obs::Next<P>,bytes:spec_fn(P)->origin::Bytes,rs:Seq<RealCase<S,C,P>>,k:int)
    ensures ({let (yes,total)=real_counts(world,host,next,bytes,rs,k);yes<=total}),
    decreases rs.len(),
{
    if rs.len()>0 {
        real_normalized(world,host,next,bytes,rs.drop_last(),k);
        let r=rs.last();let vote=real_votes(world,host,next,bytes,r,k);pop::subset(32,k,vote,vote);
        let yes=law::hits(32,k,vote);
        assert(r.weight*yes<=r.weight*8192) by(nonlinear_arith) requires yes<=8192,r.weight>=0;
    }
}

// One private draw policy in both arms. Different prefix weights, stop
// probabilities, hidden states and total ticket denominators are permitted.
pub proof fn both_worlds<S,C,F,M,K,T,P,A,D,L>(world:joint::World<S,C,P,origin::Bytes,A>,
    p:Program<F,M,K,T,P,A,D,L>,before:Seq<Before<F,M,K,T,P,L>>,rs:Seq<RealCase<S,C,P>>,
    k:int,public:bank::Public,fd:bank::Public)
    requires 0<=k<=4,curve::standard_quotient(public),
        forall|j:int| 0<=j<before.len() ==> lawful(p,#[trigger] before[j],k),
        forall|j:int| 0<=j<rs.len() && (#[trigger] rs[j]).start.is_some() ==>
            obs::directed(rs[j].start.unwrap().history,p.bytes).len()==88,
        real_counts(world,p.host,p.next,p.bytes,rs,k).1>0,
        pop::law_total(before.map(|_:int,h:Before<F,M,K,T,P,L>|row(p,h,k)),k,public,fd).counts.mass>0,
    ensures ({
        let b=before.map(|_:int,h:Before<F,M,K,T,P,L>|row(p,h,k));
        let a=pop::law_total(b,k,public,fd);let c=a.counts;
        let (yes,total)=real_counts(world,p.host,p.next,p.bytes,rs,k);
        let upper=if c.headers<c.residual+c.bank_headers {c.headers}else{c.residual+c.bank_headers};
        &&& c.both<=c.headers<=c.reached<=c.mass && c.headers<=a.header_capacity && c.both<=c.residual+c.bank_headers && c.bank_headers<=a.bank_capacity
        &&& (yes*c.mass) as int-(total*c.both) as int >= (yes*c.mass) as int-(total*upper) as int
        &&& (yes*c.mass) as int-(total*c.both) as int >= (yes*c.mass) as int-(total*pop::priced(a)) as int
    }),
{
    let b=before.map(|_:int,h:Before<F,M,K,T,P,L>|row(p,h,k));
    assert forall|j:int| 0<=j<b.len() implies pop::qualified(#[trigger] b[j],k) by {certify(p,before[j],k);}
    pop::conditioned(b,k,public,fd);
    real_normalized(world,p.host,p.next,p.bytes,rs,k);
    let (yes,total)=real_counts(world,p.host,p.next,p.bytes,rs,k);
    pop::gap(b,k,public,fd,yes,total);
}
}
