use crate::joint::finite_oracle::{Law,expectation,weight};
use vstd::prelude::*;
verus! {
pub type Pick<R> = spec_fn(R)->int;
pub open spec fn hits<R>(xs:Law<R>,pick:Pick<R>,i:int)->nat {
    expectation(xs,|r:R|if pick(r)==i {1nat}else{0nat})
}
// A negative index omits a row from this particular (sub)measure.
pub open spec fn balances<R,X>(xs:Law<R>,pick:Pick<R>,ys:Law<X>,scale:nat)->bool {
    &&& forall|i:int|0<=i<ys.len() ==> hits(xs,pick,i)==scale*#[trigger] ys[i].1
    &&& forall|j:int|0<=j<xs.len() && (#[trigger] xs[j]).1>0 ==> pick(xs[j].0)<ys.len()
}
pub open spec fn partial<R,X>(xs:Law<R>,pick:Pick<R>,ys:Law<X>,f:spec_fn(X)->nat,k:nat)->nat {
    expectation(xs,|r:R|{let i=pick(r);if 0<=i<k{f(ys[i].0)}else{0nat}})
}
proof fn next<R,X>(xs:Law<R>,pick:Pick<R>,ys:Law<X>,f:spec_fn(X)->nat,k:nat)
    requires k<ys.len(),
    ensures partial(xs,pick,ys,f,k+1)==partial(xs,pick,ys,f,k)+hits(xs,pick,k as int)*f(ys[k as int].0),
    decreases xs.len(),
{
    reveal_with_fuel(expectation,2);
    if xs.len()>0 {
        next(xs.drop_last(),pick,ys,f,k);
        let (r,m)=xs.last();let i=pick(r);
        let a=if 0<=i<k{f(ys[i].0)}else{0nat};
        let b=if 0<=i<k+1{f(ys[i].0)}else{0nat};
        let z=if i==k{1nat}else{0nat};let t=f(ys[k as int].0);
        assert(b==a+z*t);
        assert(m*b==m*a+(m*z)*t) by(nonlinear_arith) requires b==a+z*t;
        let prior=hits(xs.drop_last(),pick,k as int);
        assert(partial(xs,pick,ys,f,k)==partial(xs.drop_last(),pick,ys,f,k)+m*a);
        assert(partial(xs,pick,ys,f,k+1)==partial(xs.drop_last(),pick,ys,f,k+1)+m*b);
        assert(hits(xs,pick,k as int)==prior+m*z);
        assert((prior+m*z)*t==prior*t+(m*z)*t) by(nonlinear_arith);
        assert(partial(xs,pick,ys,f,k+1)==partial(xs,pick,ys,f,k)+hits(xs,pick,k as int)*t);
    } else {
        let t=f(ys[k as int].0);assert(0nat*t==0) by(nonlinear_arith);
    }
}
proof fn zero<R,X>(xs:Law<R>,pick:Pick<R>,ys:Law<X>,f:spec_fn(X)->nat)
    ensures partial(xs,pick,ys,f,0)==0, decreases xs.len() {
    reveal_with_fuel(expectation,2);
    if xs.len()>0 {zero(xs.drop_last(),pick,ys,f);assert(partial(xs,pick,ys,f,0)==partial(xs.drop_last(),pick,ys,f,0)+xs.last().1*0nat);}
}
pub proof fn integrate<R,X>(xs:Law<R>,pick:Pick<R>,ys:Law<X>,scale:nat,f:spec_fn(X)->nat,k:nat)
    requires balances(xs,pick,ys,scale),k<=ys.len(),
    ensures partial(xs,pick,ys,f,k)==scale*expectation(ys.take(k as int),f),
    decreases k,
{
    reveal_with_fuel(expectation,2);
    if k==0 {zero(xs,pick,ys,f);assert(ys.take(0)=~=Seq::<(X,nat)>::empty());assert(scale*0nat==0) by(nonlinear_arith);}
    else{
        let i=(k-1) as nat;integrate(xs,pick,ys,scale,f,i);next(xs,pick,ys,f,i);
        let prefix=ys.take(k as int);
        assert(prefix.last()==ys[i as int]);assert(prefix.drop_last()=~=ys.take(i as int));
        let a=expectation(prefix.drop_last(),f);let b=ys[i as int].1;let v=f(ys[i as int].0);
        assert(hits(xs,pick,i as int)==scale*b);
        assert(expectation(prefix,f)==a+b*v);
        assert(scale*a+(scale*b)*v==scale*(a+b*v)) by(nonlinear_arith);
        assert(partial(xs,pick,ys,f,k)==scale*expectation(prefix,f));
    }
}
pub proof fn agree<X>(xs:Law<X>,f:spec_fn(X)->nat,g:spec_fn(X)->nat)
    requires forall|i:int|0<=i<xs.len() && (#[trigger] xs[i]).1>0 ==> f(xs[i].0)==g(xs[i].0),
    ensures expectation(xs,f)==expectation(xs,g), decreases xs.len() {
    reveal_with_fuel(expectation,2);
    if xs.len()>0 {
        assert forall|i:int|0<=i<xs.drop_last().len() && (#[trigger]xs.drop_last()[i]).1>0
            implies f(xs.drop_last()[i].0)==g(xs.drop_last()[i].0) by {assert(xs.drop_last()[i]==xs[i]);}
        agree(xs.drop_last(),f,g);
        let i=xs.len()-1;assert(xs[i]==xs.last());
        if xs[i].1>0 {assert(f(xs[i].0)==g(xs[i].0));}
        let m=xs[i].1;let a=f(xs[i].0);let b=g(xs[i].0);
        assert(m*a==m*b) by(nonlinear_arith) requires m==0 || a==b;
        assert(expectation(xs,f)==expectation(xs.drop_last(),f)+m*a);
        assert(expectation(xs,g)==expectation(xs.drop_last(),g)+m*b);
    }
}
pub proof fn projected<R,X>(xs:Law<R>,pick:Pick<R>,ys:Law<X>,scale:nat,f:spec_fn(X)->nat,g:spec_fn(R)->nat)
    requires balances(xs,pick,ys,scale),
        forall|j:int|0<=j<xs.len() && (#[trigger]xs[j]).1>0 ==> ({
            let r=xs[j].0;let id=pick(r);g(r)==if 0<=id{f(ys[id].0)}else{0nat}
        }),
    ensures expectation(xs,g)==scale*expectation(ys,f),
{
    integrate(xs,pick,ys,scale,f,ys.len());assert(ys.take(ys.len() as int)=~=ys);
    let h=|r:R|{let i=pick(r);if 0<=i<ys.len(){f(ys[i].0)}else{0nat}};
    agree(xs,g,h);
}
pub proof fn differences<R>(xs:Law<R>,a:spec_fn(R)->nat,b:spec_fn(R)->nat,u:spec_fn(R)->nat)
    requires forall|i:int|0<=i<xs.len() && (#[trigger] xs[i]).1>0 ==> ({
        let r=xs[i].0;a(r)<=b(r)+u(r) && b(r)<=a(r)+u(r)
    }),
    ensures expectation(xs,a)<=expectation(xs,b)+expectation(xs,u),
        expectation(xs,b)<=expectation(xs,a)+expectation(xs,u),
    decreases xs.len(),
{
    reveal_with_fuel(expectation,2);
    if xs.len()>0 {
        assert forall|i:int|0<=i<xs.drop_last().len() && (#[trigger]xs.drop_last()[i]).1>0 implies ({
            let r=xs.drop_last()[i].0;a(r)<=b(r)+u(r) && b(r)<=a(r)+u(r)}) by {assert(xs.drop_last()[i]==xs[i]);}
        differences(xs.drop_last(),a,b,u);
        let (r,m)=xs.last();let v=a(r);let z=b(r);let d=u(r);
        assert(m*v<=m*z+m*d && m*z<=m*v+m*d) by(nonlinear_arith)
            requires m==0 || (v<=z+d && z<=v+d);
    }
}
}
