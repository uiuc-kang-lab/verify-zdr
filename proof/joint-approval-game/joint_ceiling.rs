use vstd::prelude::*;
use crate::{fork_game as pair, fork_mass as mass, fork_origin, fork_population::{self as pop,Prefix,Row},
    joint_charge::{self as charge, Context}, nitro_client::{Authority,Initiator}};

verus! {

pub open spec fn right<N:Initiator>(x:Row,ys:Seq<Row>,inv:Seq<Seq<u8>>,ctx:Context)->nat decreases ys.len() {
    if ys.len()==0 {0} else {let y=ys.last();right::<N>(x,ys.drop_last(),inv,ctx)+
        if charge::price::<N>(x,y,inv,ctx){y.weight}else{0}}
}

pub open spec fn pairs<N:Initiator>(xs:Seq<Row>,ys:Seq<Row>,inv:Seq<Seq<u8>>,ctx:Context)->nat decreases xs.len() {
    if xs.len()==0 {0} else {let x=xs.last();
        pairs::<N>(xs.drop_last(),ys,inv,ctx)+x.weight*right::<N>(x,ys,inv,ctx)}
}

pub open spec fn total<N:Initiator>(p:Seq<Prefix>,c:Seq<Context>)->nat decreases p.len() {
    if p.len()==0 {0} else {let h=p.last();total::<N>(p.drop_last(),c.drop_last())+
        h.weight*pairs::<N>(h.rows,h.rows,h.inventory,c.last())}
}

pub open spec fn kernels(p:Seq<Prefix>,c:Seq<Context>)->Seq<pair::Kernel> decreases p.len() {
    if p.len()==0 {Seq::empty()} else {
        kernels(p.drop_last(),c.drop_last()).push(charge::collision_kernel(p.last().inventory,c.last()))}
}

proof fn right_count<A:Authority,N:Initiator>(x:Row,ys:Seq<Row>,inv:Seq<Seq<u8>>,ctx:Context)
    requires x.outcome.is_some() ==> x.outcome.unwrap().sound::<A,N>(),pair::ok::<A,N>(ys),
    ensures (if fork_origin::outside(x,inv){pop::size(ys)}else{0})+
        pair::right::<N>(x,ys,inv,charge::collision_kernel(inv,ctx))<=right::<N>(x,ys,inv,ctx),
    decreases ys.len(),
{
    if ys.len()>0 {
        let rest=ys.drop_last();let y=ys.last();
        assert(forall|i:int|0<=i<rest.len() ==> #[trigger]rest[i]==ys[i]);
        right_count::<A,N>(x,rest,inv,ctx);charge::source_charge::<A,N>(x,y,inv,ctx);
    }
}

proof fn rows_count<A:Authority,N:Initiator>(xs:Seq<Row>,ys:Seq<Row>,inv:Seq<Seq<u8>>,ctx:Context)
    requires pair::ok::<A,N>(xs),pair::ok::<A,N>(ys),
    ensures pop::outside(xs,inv)*pop::size(ys)+pair::budget::<N>(xs,ys,inv,charge::collision_kernel(inv,ctx))
        <=pairs::<N>(xs,ys,inv,ctx),
    decreases xs.len(),
{
    if xs.len()>0 {
        let rest=xs.drop_last();let x=xs.last();let w=x.weight;
        assert(forall|i:int|0<=i<rest.len() ==> #[trigger]rest[i]==xs[i]);
        rows_count::<A,N>(rest,ys,inv,ctx);right_count::<A,N>(x,ys,inv,ctx);
        let add=if fork_origin::outside(x,inv){pop::size(ys)}else{0nat};
        let old=pop::outside(rest,inv);let d=pop::size(ys);
        let b=pair::right::<N>(x,ys,inv,charge::collision_kernel(inv,ctx));let j=right::<N>(x,ys,inv,ctx);
        assert(pop::outside(xs,inv)*d == old*d+w*add) by(nonlinear_arith)
            requires (fork_origin::outside(x,inv) && pop::outside(xs,inv)==old+w && add==d) ||
                     (!fork_origin::outside(x,inv) && pop::outside(xs,inv)==old && add==0);
        assert(w*add+w*b<=w*j) by(nonlinear_arith) requires add+b<=j;
        let k=charge::collision_kernel(inv,ctx);
        assert(pair::budget::<N>(xs,ys,inv,k)==pair::budget::<N>(rest,ys,inv,k)+w*b);
        assert(pairs::<N>(xs,ys,inv,ctx)==pairs::<N>(rest,ys,inv,ctx)+w*j);
        assert(pop::outside(xs,inv)*d+pair::budget::<N>(xs,ys,inv,k)<=pairs::<N>(xs,ys,inv,ctx));
    } else {
        assert(pop::outside(xs,inv)==0);
        assert(pop::outside(xs,inv)*pop::size(ys)==0) by(nonlinear_arith) requires pop::outside(xs,inv)==0;
    }
}

pub proof fn joint_budget<A:Authority,N:Initiator>(p:Seq<Prefix>,contexts:Seq<Context>,m:nat,d:nat,cap:nat)
    requires p.len()==contexts.len(),pop::admitted::<A,N>(p,m,d,cap),
    ensures kernels(p,contexts).len()==p.len(),
        d*pop::residual(p)+pair::total::<N>(p,kernels(p,contexts))<=total::<N>(p,contexts),
    decreases p.len(),
{
    if p.len()>0 {
        let old=p.drop_last();let h=p.last();let w=h.weight;let c=contexts.last();
        let before=contexts.drop_last();let ks=kernels(p,contexts);
        assert(forall|i:int|0<=i<old.len() ==> #[trigger]old[i]==p[i]);
        joint_budget::<A,N>(old,before,m,d,cap);
        assert(ks.drop_last() =~= kernels(old,before));
        let u=pop::outside(h.rows,h.inventory);
        let b=pair::budget::<N>(h.rows,h.rows,h.inventory,charge::collision_kernel(h.inventory,c));
        let t=pairs::<N>(h.rows,h.rows,h.inventory,c);
        if w>0 {assert(pair::ok::<A,N>(h.rows));rows_count::<A,N>(h.rows,h.rows,h.inventory,c);}
        assert(d*(pop::residual(old)+w*u)==d*pop::residual(old)+w*(u*d)) by(nonlinear_arith);
        assert(w*(u*d)+w*b<=w*t) by(nonlinear_arith) requires w==0 || u*d+b<=t;
        assert(ks.last()==charge::collision_kernel(h.inventory,c));
        assert(pop::residual(p)==pop::residual(old)+w*u);
        assert(pair::total::<N>(p,ks)==pair::total::<N>(old,kernels(old,before))+w*b);
        assert(total::<N>(p,contexts)==total::<N>(old,before)+w*t);
        assert(d*pop::residual(p)+pair::total::<N>(p,ks)<=total::<N>(p,contexts));
    } else {
        assert(pop::residual(p)==0);
        assert(d*pop::residual(p)==0) by(nonlinear_arith) requires pop::residual(p)==0;
    }
}

pub proof fn ceiling<A:Authority,N:Initiator>(p:Seq<Prefix>,ctx:Seq<Context>,m:nat,d:nat,cap:nat,loss:nat)
    requires p.len()==ctx.len(),pop::admitted::<A,N>(p,m,d,cap),total::<N>(p,ctx)<=loss,
    ensures d*pop::residual(p)+mass::alarms(pop::forest(p),m)<=loss,
{
    joint_budget::<A,N>(p,ctx,m,d,cap);
    pair::cap::<A,N>(p,kernels(p,ctx),m,d,cap);
}

// A proposed one-attempt approval upper bound is certified uniformly over every
// possible division of this ONE paid game population into disjoint categories.
pub proof fn excludes<A:Authority,N:Initiator>(p:Seq<Prefix>,ctx:Seq<Context>,m:nat,d:nat,cap:nat,loss:nat,
    real_yes:nat,real_total:nat,en:nat,ed:nat,cut:spec_fn(nat)->nat)
    requires p.len()==ctx.len(),pop::admitted::<A,N>(p,m,d,cap),total::<N>(p,ctx)<=loss,
        d>0,ed>0,real_total>0,mass::outer(pop::forest(p))>0,real_yes<=real_total,
        forall|u:nat| u*d<=loss ==> {
            let k=#[trigger] cut(u);let w=mass::outer(pop::forest(p));
            &&& k*k>w*m*(cap*k+(loss-u*d))
            &&& (u+k)*real_total*ed+en*real_total*(w*d)<=real_yes*(w*d)*ed
        },
    ensures real_yes*(mass::outer(pop::forest(p))*d)*ed >
        pop::votes(p)*real_total*ed+en*real_total*(mass::outer(pop::forest(p))*d),
{
    ceiling::<A,N>(p,ctx,m,d,cap,loss);
    let u=pop::residual(p);
    assert(u*d<=loss);
    pop::exclude::<A,N>(p,m,d,cap,u,(loss-u*d) as nat,cut(u),real_yes,real_total,en,ed);
}
}
