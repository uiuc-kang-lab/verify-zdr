use super::*;
use crate::application_prefix::branching::{support,partition_support};
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
use vstd::prelude::*;
verus! {
pub open spec fn raw(m:nat,l:nat,r:nat,le:nat,re:nat)->nat {
    if le*r<=re*l {m*le*r} else {m*re*l}
}
pub open spec fn quota(m:nat,l:nat,r:nat,le:nat,re:nat)->nat {
    if l==0 || r==0 {0} else {raw(m,l,r,le,re)/(l*r)}
}
pub proof fn largest(m:nat,l:nat,r:nat,le:nat,re:nat,q:nat)
    requires l>0,r>0,
    ensures ({let best=quota(m,l,r,le,re);let x=raw(m,l,r,le,re);let d=l*r;
        &&& fits(q,m,l,le) && fits(q,m,r,re) <==> q<=best
        &&& best*d <= x && x<=best*d+(d-1) as nat}),
{
    let x=raw(m,l,r,le,re);let d=l*r;let best=quota(m,l,r,le,re);
    assert(d>0) by(nonlinear_arith) requires l>0,r>0,d==l*r;
    lemma_fundamental_div_mod(x as int,d as int);
    assert(x==best*d+x%d && x%d<d) by(nonlinear_arith) requires x==(x/d)*d+x%d,best==x/d,x%d<d;
    assert((q<=best)==(q*d<=x)) by(nonlinear_arith) requires x==best*d+x%d,x%d<d,d>0;
    if le*r<=re*l{
        assert(m*le*r<=m*re*l) by(nonlinear_arith) requires le*r<=re*l;
    }else{
        assert(m*re*l<=m*le*r) by(nonlinear_arith) requires re*l<le*r;
    }
    assert((q*d<=m*le*r)==(q*l<=m*le)) by(nonlinear_arith) requires d==l*r,r>0;
    assert((q*d<=m*re*l)==(q*r<=m*re)) by(nonlinear_arith) requires d==l*r,l>0;
}
proof fn rounding_sum<T>(ks:Seq<T>,q:spec_fn(T)->nat,x:spec_fn(T)->nat,d:nat)
    requires d>0,forall|i:int|0<=i<ks.len() ==> q(ks[i])*d<=#[trigger]x(ks[i])<=q(ks[i])*d+(d-1) as nat,
    ensures sum(ks,q)*d<=sum(ks,x)<=sum(ks,q)*d+ks.len()*((d-1) as nat),decreases ks.len(),
{
    if ks.len()>0 {let p=ks.drop_last();let e=ks.last();
        assert forall|i:int|0<=i<p.len() implies q(p[i])*d<=#[trigger]x(p[i])<=q(p[i])*d+(d-1) as nat by {assert(ks[i]==p[i]);}
        rounding_sum(p,q,x,d);assert(e==ks[ks.len()-1]);
        assert(sum(ks,q)*d==sum(p,q)*d+q(e)*d && ks.len()*((d-1) as nat)==p.len()*((d-1) as nat)+(d-1) as nat)
            by(nonlinear_arith) requires sum(ks,q)==sum(p,q)+q(e),ks.len()==p.len()+1,d>=1;
    }else{assert(0nat*d==0 && 0nat*((d-1) as nat)==0) by(nonlinear_arith);}
}
// The genuine conditional discrepancy and the integer shortfall have separate numerators.
pub proof fn one_node<E>(l:Law<Word<E>>,r:Law<Word<E>>,h:Word<E>,m:nat)
    requires whole(l,h)>0,whole(r,h)>0,
    ensures ({let a=whole(l,h);let b=whole(r,h);let d=a*b;let ks=support(l,h);
        let x=|e:Edge<E>|raw(m,a,b,cell(l,h,e,any()),cell(r,h,e,any()));
        let q=|e:Edge<E>|quota(m,a,b,cell(l,h,e,any()),cell(r,h,e,any()));
        let exact=sum(ks,x);let kept=sum(ks,q);let discrepancy=(m*d-exact) as nat;
        &&& kept<=m && exact<=m*d
        &&& discrepancy <= (m-kept) as nat*d <= discrepancy+ks.len()*((d-1) as nat)
        &&& forall|i:int|0<=i<ks.len() ==> fits(q(ks[i]),m,a,cell(l,h,ks[i],any())) && fits(q(ks[i]),m,b,cell(r,h,ks[i],any()))
    }),
{
    let a=whole(l,h);let b=whole(r,h);let d=a*b;let ks=support(l,h);
    let le=|e:Edge<E>|cell(l,h,e,any());let re=|e:Edge<E>|cell(r,h,e,any());
    let x=|e:Edge<E>|raw(m,a,b,le(e),re(e));let q=|e:Edge<E>|quota(m,a,b,le(e),re(e));let cap=|e:Edge<E>|(m*b)*le(e);
    assert(d>0) by(nonlinear_arith) requires a>0,b>0,d==a*b;
    assert forall|i:int|0<=i<ks.len() implies {
        let e=#[trigger]ks[i]; &&& q(e)*d<=x(e)<=q(e)*d+(d-1) as nat &&& x(e)<=cap(e)
        &&& fits(q(e),m,a,le(e)) && fits(q(e),m,b,re(e))
    } by {
        let e=ks[i];largest(m,a,b,le(e),re(e),q(e));
        assert(m*le(e)*b==(m*b)*le(e)) by(nonlinear_arith);
        if re(e)*a<le(e)*b{assert(m*re(e)*a<=m*le(e)*b) by(nonlinear_arith) requires re(e)*a<le(e)*b;}
    }
    rounding_sum(ks,q,x,d);ordered(ks,x,cap);partition_support(l,h,any());branching::sum_multiple(ks,le,m*b);
    assert((m*b)*a==m*d) by(nonlinear_arith) requires d==a*b;
    assert(x =~= (|e:Edge<E>|raw(m,a,b,cell(l,h,e,any()),cell(r,h,e,any()))));
    assert(q =~= (|e:Edge<E>|quota(m,a,b,cell(l,h,e,any()),cell(r,h,e,any()))));
    let kept=sum(ks,q);let exact=sum(ks,x);assert(kept<=m) by(nonlinear_arith) requires kept*d<=exact,exact<=m*d,d>0;
    assert((m-kept) as nat*d==m*d-kept*d) by(nonlinear_arith) requires kept<=m;
    assert((m*d-exact) as nat<=(m-kept) as nat*d<=(m*d-exact) as nat+ks.len()*((d-1) as nat));
    assert forall|i:int|0<=i<ks.len() implies fits(q(ks[i]),m,a,cell(l,h,ks[i],any()))
        && fits(q(ks[i]),m,b,cell(r,h,ks[i],any())) by {let e=ks[i];assert(fits(q(e),m,a,le(e)));}

}
}
