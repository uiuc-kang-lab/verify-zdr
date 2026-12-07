//! Integrate a reached cost over each candidate's original participant law.
use vstd::prelude::*;
use roster::traffic;
use crate::designation as des;
verus! {
pub proof fn weighted<C>(rows:Seq<des::Law<C>>,prefix:Seq<C>,left:spec_fn(Seq<C>)->nat,right:spec_fn(Seq<C>)->nat,
    fee:spec_fn(Seq<C>)->nat,d:nat)
    requires des::supported(rows,prefix,|cs:Seq<C>|d*traffic::dist(left(cs),right(cs))<=fee(cs)),
    ensures d*traffic::dist(des::integrate(rows,prefix,left),des::integrate(rows,prefix,right))<=des::integrate(rows,prefix,fee),
    decreases rows.len(),if rows.len()==0{0nat}else{rows[0].len()},
{
    if rows.len()>0 && rows[0].len()>0{
        let row=rows[0];let(x,w)=row.last();let rest=rows.skip(1);let pre=rows.update(0,row.drop_last());let next=prefix.push(x);
        let ok=|cs:Seq<C>|d*traffic::dist(left(cs),right(cs))<=fee(cs);
        assert(pre.skip(1) =~= rest);
        assert forall|j:int|0<=j<pre[0].len() && #[trigger] pre[0][j].1>0 implies des::supported(rest,prefix.push(pre[0][j].0),ok) by{assert(row[j]==pre[0][j]);}
        weighted(pre,prefix,left,right,fee,d);
        if w>0{weighted(rest,next,left,right,fee,d);}
        let a=des::integrate(pre,prefix,left);let b=des::integrate(pre,prefix,right);let f=des::integrate(pre,prefix,fee);
        let l=des::integrate(rest,next,left);let r=des::integrate(rest,next,right);let g=des::integrate(rest,next,fee);
        roster::continuation::scaled(l,r,w);
        assert(traffic::dist(a+w*l,b+w*r)<=traffic::dist(a,b)+w*traffic::dist(l,r));
        assert(d*traffic::dist(a+w*l,b+w*r)<=f+w*g) by(nonlinear_arith) requires
            traffic::dist(a+w*l,b+w*r)<=traffic::dist(a,b)+w*traffic::dist(l,r),
            d*traffic::dist(a,b)<=f,w==0 || d*traffic::dist(l,r)<=g;
        assert(des::integrate(rows,prefix,left)==a+w*l);
        assert(des::integrate(rows,prefix,right)==b+w*r);
        assert(des::integrate(rows,prefix,fee)==f+w*g);
    }else if rows.len()==0{
        assert(d*traffic::dist(left(prefix),right(prefix))<=fee(prefix));
        assert(des::integrate(rows,prefix,left)==left(prefix));
        assert(des::integrate(rows,prefix,right)==right(prefix));
        assert(des::integrate(rows,prefix,fee)==fee(prefix));
    }else{
        assert(des::integrate(rows,prefix,left)==0 && des::integrate(rows,prefix,right)==0);
        assert(traffic::dist(0,0)==0);
        assert(d*traffic::dist(0,0)==0) by(nonlinear_arith) requires traffic::dist(0,0)==0;
    }
}
}
