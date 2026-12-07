// At one live history, diagonal reservations produce a complete causal coupling of
// the two *next*-item PMFs. The residual may match again and is charged conservatively.
pub mod prefix_flow {
use super::*;
use application_prefix::{sum,fits};
verus! {
proof fn linear<T>(ks:Seq<T>,a:spec_fn(T)->nat,b:spec_fn(T)->nat)
    ensures sum(ks,|x:T|a(x)+b(x))==sum(ks,a)+sum(ks,b), decreases ks.len(),
{if ks.len()>0{linear(ks.drop_last(),a,b);}}
proof fn scaled<T>(ks:Seq<T>,f:spec_fn(T)->nat,k:nat)
    ensures sum(ks,|x:T|k*f(x))==k*sum(ks,f),decreases ks.len(),
{
    if ks.len()>0{let p=ks.drop_last();scaled(p,f,k);
        assert(k*sum(ks,f)==k*sum(p,f)+k*f(ks.last())) by(nonlinear_arith)
            requires sum(ks,f)==sum(p,f)+f(ks.last());
    }else{assert(k*0nat==0) by(nonlinear_arith);}
}
proof fn diagonal<T>(ks:Seq<T>,i:T,v:nat)
    requires ks.no_duplicates(),
    ensures sum(ks,|j:T|if i==j{v}else{0nat})==(if ks.contains(i){v}else{0}),decreases ks.len(),
{
    if ks.len()>0{let p=ks.drop_last();let t=ks.last();diagonal(p,i,v);
        if p.contains(i){let j=p.index_of(i);assert(p[j]==ks[j]);assert(t==ks[ks.len()-1]);}
        if ks.contains(i){let j=ks.index_of(i);if j<p.len(){assert(p[j]==ks[j]);}else{assert(t==ks[j]);}}
        assert(t==ks[ks.len()-1]);
    }
}
pub open spec fn residual<T>(a:spec_fn(T)->nat,d:spec_fn(T)->nat)->spec_fn(T)->nat{
    |i:T|(a(i)-d(i)) as nat
}
pub open spec fn unit(z:nat)->nat {if z==0{1}else{z}}
pub open spec fn coupling<T>(a:spec_fn(T)->nat,b:spec_fn(T)->nat,d:spec_fn(T)->nat,z:nat,i:T,j:T)->nat {
    (if i==j{d(i)*unit(z)}else{0nat}) + residual(a,d)(i)*residual(b,d)(j)
}
pub proof fn local<T>(ks:Seq<T>,a:spec_fn(T)->nat,b:spec_fn(T)->nat,d:spec_fn(T)->nat,i:T)
    requires ks.no_duplicates(),ks.contains(i),sum(ks,a)==sum(ks,b),
        forall|j:T|ks.contains(j) ==> #[trigger]d(j)<=a(j) && d(j)<=b(j),
    ensures ({let z=(sum(ks,a)-sum(ks,d)) as nat;
        &&& sum(ks,|j:T|coupling(a,b,d,z,i,j))==a(i)*unit(z)
        &&& sum(ks,|j:T|coupling(a,b,d,z,j,i))==b(i)*unit(z)
        &&& coupling(a,b,d,z,i,i)>=d(i)*unit(z) && unit(z)>0}),
{
    let x=residual(a,d);let y=residual(b,d);
    remainder(ks,a,d);remainder(ks,b,d);let z=(sum(ks,a)-sum(ks,d)) as nat;
    let diag=|j:T|if i==j{d(i)*unit(z)}else{0nat};diagonal(ks,i,d(i)*unit(z));
    let row=|j:T|x(i)*y(j);let col=|j:T|y(i)*x(j);
    scaled(ks,y,x(i));scaled(ks,x,y(i));
    linear(ks,diag,row);linear(ks,diag,col);
    assert((|j:T|coupling(a,b,d,z,i,j)) =~= (|j:T|diag(j)+row(j)));
    assert((|j:T|coupling(a,b,d,z,j,i)) =~= (|j:T|diag(j)+col(j))) by {
        assert forall|j:T| #[trigger]coupling(a,b,d,z,j,i)==diag(j)+col(j) by {assert(x(j)*y(i)==y(i)*x(j)) by(nonlinear_arith);}
    }
    if z==0 {single_bound(ks,x,i);single_bound(ks,y,i);}
    assert(d(i)*unit(z)+x(i)*z==a(i)*unit(z) && d(i)*unit(z)+y(i)*z==b(i)*unit(z))
        by(nonlinear_arith) requires x(i)+d(i)==a(i),y(i)+d(i)==b(i),unit(z)==z || (z==0 && x(i)==0 && y(i)==0);
}
proof fn remainder<T>(ks:Seq<T>,a:spec_fn(T)->nat,d:spec_fn(T)->nat)
    requires forall|i:T|ks.contains(i) ==> #[trigger]d(i)<=a(i),
    ensures sum(ks,residual(a,d))+sum(ks,d)==sum(ks,a),decreases ks.len(),
{
    if ks.len()>0{let p=ks.drop_last();assert forall|i:T|p.contains(i) implies #[trigger]d(i)<=a(i) by {
        let j=p.index_of(i);assert(p[j]==ks[j]);}remainder(p,a,d);assert(ks.last()==ks[ks.len()-1]);}
}
proof fn single_bound<T>(ks:Seq<T>,f:spec_fn(T)->nat,i:T)
    requires ks.contains(i),ensures f(i)<=sum(ks,f),decreases ks.len(),
{
    if ks.len()>0{let p=ks.drop_last();if i!=ks.last(){let j=ks.index_of(i);
        assert(ks[ks.len()-1]==ks.last() && p[j]==ks[j]);single_bound(p,f,i);}}
}
// Supply these weights to local, including an 'other' bucket for unlisted positive events.
pub proof fn normalized(l:nat,r:nat,m:nat,li:nat,ri:nat,q:nat)
    requires fits(q,m,l,li),fits(q,m,r,ri),
    ensures q*l*r<=m*li*r && q*l*r<=m*ri*l,
{assert(q*l*r<=m*li*r && q*l*r<=m*ri*l) by(nonlinear_arith) requires q*l<=m*li,q*r<=m*ri;}
}
}
