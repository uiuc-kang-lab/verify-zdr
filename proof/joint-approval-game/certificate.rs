use vstd::prelude::*;
use crate::{fork_mass, fork_population::{self as pop,Prefix}, joint_charge::Context, joint_ceiling,
    nitro_client::{Authority,Initiator}};

verus! {

// Evaluate the smallest separation margin over every allocation of the one
// finite loss budget. All operands here are signed, including the slope.
pub open spec fn margin(u:int,t:int,a:int,b:int,d:int,loss:int)->int {
    (t-u)*(t-u)-a*(t-u)-b*(loss-d*u)
}
pub open spec fn certified(j:nat,imax:nat,i:nat,w:nat,m:nat,d:nat,cap:nat,loss:nat)->bool {
    let t=j+1;let b=w*m;let a=b*cap;
    let slope=2*(i as int)-2*(t as int)+(a as int)+(b*d) as int;
    &&& d>0 && imax*d<=loss && loss<(imax+1)*d
    &&& i<=imax && j>=imax
    &&& i>0 ==> slope<=1
    &&& i<imax ==> slope>= -1
    &&& margin(i as int,t as int,a as int,b as int,d as int,loss as int)>0
}
proof fn minimum(u:int,i:int,t:int,a:int,b:int,d:int,loss:int)
    requires u>i ==> 2*i-2*t+a+b*d>= -1, u<i ==> 2*i-2*t+a+b*d<=1,
    ensures margin(u,t,a,b,d,loss)>=margin(i,t,a,b,d,loss),
{
    let slope=2*i-2*t+a+b*d;let z=u-i;
    let bd=b*d;
    assert((t-u)*(t-u)-(t-i)*(t-i)==(u-i)*(u+i-2*t)) by(nonlinear_arith);
    assert(b*(loss-d*u)==b*loss-bd*u && b*(loss-d*i)==b*loss-bd*i) by(nonlinear_arith)
        requires bd==b*d;
    assert(z*(z+slope)==(u-i)*(u+i-2*t)+a*(u-i)+bd*(u-i)) by(nonlinear_arith)
        requires z==u-i,slope==2*i-2*t+a+bd;
    assert(a*(t-i)-a*(t-u)==a*(u-i) && bd*u-bd*i==bd*(u-i)) by(nonlinear_arith);
    assert(margin(u,t,a,b,d,loss)-margin(i,t,a,b,d,loss)==z*(z+slope));
    if z>0 {assert(z*(z+slope)>=0) by(nonlinear_arith) requires z>=1,slope>= -1;}
    if z<0 {assert(z*(z+slope)>=0) by(nonlinear_arith) requires z<= -1,slope<=1;}
}

pub proof fn bound<A:Authority,N:Initiator>(p:Seq<Prefix>,ctx:Seq<Context>,m:nat,d:nat,cap:nat,
    loss:nat,j:nat,imax:nat,i:nat)
    requires p.len()==ctx.len(),pop::admitted::<A,N>(p,m,d,cap),joint_ceiling::total::<N>(p,ctx)<=loss,
        fork_mass::outer(pop::forest(p))>0,
        certified(j,imax,i,fork_mass::outer(pop::forest(p)),m,d,cap,loss),
    ensures pop::votes(p)<=j,
{
    let w=fork_mass::outer(pop::forest(p));let b=w*m;let a=b*cap;let t=j+1;
    joint_ceiling::ceiling::<A,N>(p,ctx,m,d,cap,loss);
    let u=pop::residual(p);
    assert(u<=imax) by(nonlinear_arith) requires d>0,loss<(imax+1)*d,d*u<=loss;
    minimum(u as int,i as int,t as int,a as int,b as int,d as int,loss as int);
    let k=(t-u) as nat;let e=(loss-d*u) as nat;
    assert(k*k>w*m*(cap*k+e)) by(nonlinear_arith)
        requires k==t-u, e==loss-d*u, b==w*m,a==b*cap,margin(u as int,t as int,a as int,b as int,d as int,loss as int)>0;
    // Compare with an auxiliary integer law of total mass w*d and numerator
    // t. Its theorem is homogeneous and does not require its numerator <= total.
    assert(w*d>0) by(nonlinear_arith) requires w>0,d>0;
    assert((u+k)*(w*d)==t*(w*d)) by(nonlinear_arith) requires u+k==t;
    pop::exclude::<A,N>(p,m,d,cap,u,e,k,t,w*d,0,1);
    assert(pop::votes(p)<t) by(nonlinear_arith)
        requires t*(w*d)>pop::votes(p)*(w*d),w>0,d>0;
}
// Each member may have a different finite law, advice distribution, price,
// conditional nonce bound and refined denominator. The real test is fixed.
pub struct Candidate {
    pub prefixes:Seq<Prefix>,pub games:Seq<Context>,pub slots:nat,pub draws:nat,pub nonce_cap:nat,
    pub loss:nat,pub limit:nat,pub max_out:nat,pub index:nat,
}
pub open spec fn qualified<A:Authority,N:Initiator>(c:Candidate)->bool {
    let p=c.prefixes;let w=fork_mass::outer(pop::forest(p));
    &&& w>0 && p.len()==c.games.len() && pop::admitted::<A,N>(p,c.slots,c.draws,c.nonce_cap)
    &&& joint_ceiling::total::<N>(p,c.games)<=c.loss
    &&& certified(c.limit,c.max_out,c.index,w,c.slots,c.draws,c.nonce_cap,c.loss)
}
pub proof fn separates_class<Id,A:Authority,N:Initiator>(eligible:spec_fn(Id)->bool,
    witness:spec_fn(Id)->Candidate,real_yes:nat,real_total:nat,en:nat,ed:nat)
    requires real_total>0,real_yes<=real_total,ed>0,
        forall|id:Id| #[trigger]eligible(id) ==> {
            let c=witness(id);let n=fork_mass::outer(pop::forest(c.prefixes))*c.draws;
            &&& qualified::<A,N>(c)
            &&& real_yes*n*ed>c.limit*real_total*ed+en*real_total*n
        },
    ensures forall|id:Id| #[trigger]eligible(id) ==> {
        let c=witness(id);let n=fork_mass::outer(pop::forest(c.prefixes))*c.draws;
        real_yes*n*ed>pop::votes(c.prefixes)*real_total*ed+en*real_total*n
    },
{
    assert forall|id:Id| #[trigger]eligible(id) implies {
        let c=witness(id);let n=fork_mass::outer(pop::forest(c.prefixes))*c.draws;
        real_yes*n*ed>pop::votes(c.prefixes)*real_total*ed+en*real_total*n
    } by {
        let c=witness(id);let p=c.prefixes;
        bound::<A,N>(p,c.games,c.slots,c.draws,c.nonce_cap,c.loss,c.limit,c.max_out,c.index);
        assert(pop::votes(p)*real_total*ed<=c.limit*real_total*ed) by(nonlinear_arith)
            requires pop::votes(p)<=c.limit;
    }
}
}
