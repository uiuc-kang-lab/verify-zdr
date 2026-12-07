//! Postprocess complete finite view laws with a common randomized vote.
use vstd::prelude::*;
use confined_boundary::{finite_oracle as f,receipt_public_law as tv};
use f::Law;
use crate::header_overlap as hist;
verus! {
pub open spec fn yes<X>(rows:Law<X>,vote:spec_fn(X)->bool)->nat{
    f::expectation(rows,tv::indicator(vote))
}
pub open spec fn gap(a:nat,b:nat)->nat{if a>=b{(a-b) as nat}else{(b-a) as nat}}
proof fn complement<V>(p:Law<V>,vote:spec_fn(V)->bool)
    ensures yes(p,vote)+yes(p,|v:V|!vote(v))==f::weight(p),decreases p.len(),
{if p.len()>0{complement(p.drop_last(),vote);}}
pub open spec fn kernel<V,C>(p:Law<V>,coins:Law<C>,vote:spec_fn(V,C)->bool)->nat{
    f::expectation(coins,|c:C|yes(p,|v:V|vote(v,c)))
}
pub proof fn data_processing<V,C>(p:Law<V>,q:Law<V>,coins:Law<C>,vote:spec_fn(V,C)->bool)
    ensures ({
        let a=f::weight(p);let b=f::weight(q);let left=kernel(p,coins,vote)*b;let right=kernel(q,coins,vote)*a;
        gap(left,right)<=f::weight(coins)*tv::excess_sum(p,q,p)
    }),decreases coins.len(),
{
    let a=f::weight(p);let b=f::weight(q);let e=tv::excess_sum(p,q,p);
    if coins.len()>0{
        let prior=coins.drop_last();let (c,w)=coins.last();let pass=|v:V|vote(v,c);let fail=|v:V|!pass(v);
        tv::test_gap(p,q,pass);tv::test_gap(p,q,fail);complement(p,pass);complement(q,pass);
        let l=yes(p,pass);let r=yes(q,pass);let lp=yes(p,fail);let rp=yes(q,fail);
        assert(r*a<=l*b+e) by(nonlinear_arith) requires l+lp==a,r+rp==b,lp*b<=rp*a+e;
        data_processing(p,q,prior,vote);
        let x=kernel(p,prior,vote);let y=kernel(q,prior,vote);let n=f::weight(prior);
        let left=kernel(p,coins,vote)*b;let right=kernel(q,coins,vote)*a;
        assert(left<=right+(n+w)*e && right<=left+(n+w)*e) by(nonlinear_arith) requires
            left==(x+w*l)*b,right==(y+w*r)*a,x*b<=y*a+n*e,y*a<=x*b+n*e,
            l*b<=r*a+e,r*a<=l*b+e;
    }else{
        assert(kernel(p,coins,vote)==0 && kernel(q,coins,vote)==0);
    }
}
proof fn projected<T,V>(rows:Law<T>,view:spec_fn(T)->V,pass:spec_fn(V)->bool)
    ensures f::weight(hist::project(rows,view))==f::weight(rows),
        yes(hist::project(rows,view),pass)==yes(rows,|t:T|pass(view(t))),decreases rows.len(),
{
    let projected_rows=hist::project(rows,view);
    if rows.len()>0{
        let pre=rows.drop_last();let last=rows.last();let h=hist::project(pre,view);
        projected(pre,view,pass);
        assert(projected_rows==h.push((view(last.0),last.1)));
        assert(projected_rows.drop_last() =~= h);
        assert(projected_rows.len()>0);
        assert(projected_rows.last()==(view(last.0),last.1));
    }else{assert(projected_rows.len()==0);}
}
pub open spec fn simulated<T,V,C>(rows:Law<T>,view:spec_fn(T)->V,coins:Law<C>,vote:spec_fn(V,C)->bool)->nat{
    f::expectation(coins,|c:C|yes(rows,|t:T|vote(view(t),c)))
}
proof fn simulate<T,V,C>(rows:Law<T>,view:spec_fn(T)->V,coins:Law<C>,vote:spec_fn(V,C)->bool)
    ensures kernel(hist::project(rows,view),coins,vote)==simulated(rows,view,coins,vote),
{
    let a=|c:C|yes(hist::project(rows,view),|v:V|vote(v,c));let b=|c:C|yes(rows,|t:T|vote(view(t),c));
    assert forall|c:C|#[trigger] a(c)==b(c) by{
        let g=|v:V|vote(v,c);projected(rows,view,g);
        assert((|t:T|g(view(t))) =~= (|t:T|vote(view(t),c)));
        assert(a(c)==yes(hist::project(rows,view),g));
    }
    f::agree(coins,a,b);
}
// No acceptance or reach conditioning: each real vote and simulated vote is scored on the original arm.
pub proof fn margins<L,R,V,C>(left:Law<L>,right:Law<R>,lv:spec_fn(L)->V,rv:spec_fn(R)->V,
    actual_l:spec_fn(L)->bool,actual_r:spec_fn(R)->bool,coins:Law<C>,program:spec_fn(V,C)->bool)
    ensures ({
        let a=f::weight(left);let b=f::weight(right);let n=f::weight(coins);
        let p=hist::project(left,lv);let q=hist::project(right,rv);
        let rl=yes(left,actual_l)*b*n;let rr=yes(right,actual_r)*a*n;
        let il=simulated(left,lv,coins,program)*b;let ir=simulated(right,rv,coins,program)*a;
        let el=gap(rl,il);let er=gap(rr,ir);let tv_cost=n*tv::excess_sum(p,q,p);
        &&& gap(rl,rr)<=el+er+tv_cost
        &&& gap(rl,rr)<=2*(if el>=er{el}else{er})+tv_cost
    }),
{
    let p=hist::project(left,lv);let q=hist::project(right,rv);
    projected(left,lv,|_:V|true);projected(right,rv,|_:V|true);
    simulate(left,lv,coins,program);simulate(right,rv,coins,program);
    data_processing(p,q,coins,program);
}
}
