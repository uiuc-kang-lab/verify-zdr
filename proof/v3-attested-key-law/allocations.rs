//! Common submass constructed before the vote from exact full-view matches.
use vstd::prelude::*;
use crate::{source_mass as src,probability::Population,finite as f,key_law::tickets as bank,
    split_law as s,traffic as t,physical_arm as arm};
verus! {
pub type Table=src::Table;
pub type Law<V>=Seq<(V,nat)>;
pub type Allocate=spec_fn(nat)->Table;
pub open spec fn zero()->Table {|i:nat,j:nat|0nat}
pub open spec fn add(x:Table,y:Table)->Table {|i:nat,j:nat|x(i,j)+y(i,j)}
pub open spec fn col(rows:nat,z:Allocate)->Table decreases rows {
    if rows==0 {zero()} else {let p=(rows-1) as nat;add(col(p,z),z(p))}
}
pub open spec fn units<V>(rows:Law<V>)->nat decreases rows.len(){
    if rows.len()==0 {0} else {units(rows.drop_last())+rows.last().1}
}
pub open spec fn ballots<V>(rows:Law<V>,test:spec_fn(V)->bool)->nat decreases rows.len(){
    if rows.len()==0 {0} else {ballots(rows.drop_last(),test)+rows.last().1*t::vote(test(rows.last().0))}
}
pub open spec fn capacity(a:Population,b:Population)->nat {arm::base(a,b)}
pub open spec fn extra<V>(a:Population,b:Population,rows:Law<V>,z:Allocate,test:spec_fn(V)->bool)->nat decreases rows.len(){
    if rows.len()==0 {0} else {let prev=rows.drop_last();let (v,w)=rows.last();
        extra(a,b,prev,z,test)+((capacity(a,b)*w-src::total(a,b,z(prev.len()))) as nat)*t::vote(test(v))}
}
pub open spec fn good<V>(a:Population,b:Population,rows:Law<V>,z:Allocate,view:spec_fn(nat,nat)->V)->bool {
    &&& forall|h:nat|h<rows.len() ==> src::total(a,b,#[trigger] z(h))<=capacity(a,b)*rows[h as int].1
    &&& forall|h:nat,i:nat,j:nat|h<rows.len() && i<bank::size(a) && j<bank::size(b) &&
        #[trigger] z(h)(i,j)>0 ==> view(i,j)==rows[h as int].0
}
pub proof fn ext(a:Population,b:Population,x:Table,y:Table)
    requires forall|i:nat,j:nat|i<bank::size(a) && j<bank::size(b) ==> #[trigger] x(i,j)==y(i,j),
    ensures src::total(a,b,x)==src::total(a,b,y),
{
    hide(f::sum);let n=bank::size(a);let m=bank::size(b);
    let l=|i:nat|f::sum(m,|j:nat|x(i,j));let r=|i:nat|f::sum(m,|j:nat|y(i,j));
    assert forall|i:nat|i<n implies #[trigger] l(i)==r(i) by {s::ext(m,|j:nat|x(i,j),|j:nat|y(i,j));}
    s::ext(n,l,r);
}
pub proof fn plus(a:Population,b:Population,x:Table,y:Table)
    ensures src::total(a,b,add(x,y))==src::total(a,b,x)+src::total(a,b,y),
{
    hide(f::sum);let n=bank::size(a);let m=bank::size(b);
    let l=|i:nat|f::sum(m,|j:nat|x(i,j));let r=|i:nat|f::sum(m,|j:nat|y(i,j));
    let p=|i:nat|f::sum(m,|j:nat|add(x,y)(i,j));
    assert forall|i:nat|i<n implies #[trigger] p(i)==l(i)+r(i) by {
        let u=|j:nat|x(i,j);let v=|j:nat|y(i,j);
        assert((|j:nat|add(x,y)(i,j)) =~= (|j:nat|u(j)+v(j)));src::jadd(m,u,v);
    }
    s::ext(n,p,|i:nat|l(i)+r(i));src::jadd(n,l,r);
}
pub proof fn empty(a:Population,b:Population,x:Table)
    requires forall|i:nat,j:nat|i<bank::size(a) && j<bank::size(b) ==> #[trigger] x(i,j)==0,
    ensures src::total(a,b,x)==0,
{
    let n=bank::size(a);let m=bank::size(b);let k=|i:nat|f::sum(m,|j:nat|x(i,j));
    assert forall|i:nat|i<n implies #[trigger] k(i)==0 by {
        s::ext(m,|j:nat|x(i,j),|_:nat|0nat);s::constant(m,0);
    }
    s::ext(n,k,|_:nat|0nat);s::constant(n,0);
}
pub proof fn audit<V>(a:Population,b:Population,rows:Law<V>,z:Allocate,view:spec_fn(nat,nat)->V,test:spec_fn(V)->bool)
    requires good(a,b,rows,z,view),
    ensures ({
        let k=col(rows.len(),z);let v=|i:nat,j:nat|t::vote(test(view(i,j)));
        let m=capacity(a,b);let unmatched=extra(a,b,rows,z,test);
        &&& src::total(a,b,k)+unmatched<=m*units(rows)
        &&& m*ballots(rows,test)==src::accepted(a,b,k,v)+unmatched
    }),decreases rows.len(),
{
    hide(f::sum);hide(capacity);let m=capacity(a,b);let v=|i:nat,j:nat|t::vote(test(view(i,j)));
    if rows.len()==0 {
        let k=col(rows.len(),z);assert(k==zero());
        empty(a,b,k);let u=|i:nat,j:nat|k(i,j)*v(i,j);empty(a,b,u);
        assert(src::accepted(a,b,k,v)==src::total(a,b,u));assert(extra(a,b,rows,z,test)==0);
        assert(src::total(a,b,u)==0);assert(src::accepted(a,b,k,v)==0);assert(ballots(rows,test)==0);
        assert(m*ballots(rows,test)==0) by(nonlinear_arith) requires ballots(rows,test)==0;
        assert(src::total(a,b,k)+extra(a,b,rows,z,test)<=m*units(rows));
        assert(m*ballots(rows,test)==src::accepted(a,b,k,v)+extra(a,b,rows,z,test));
    }else{
        let prev=rows.drop_last();let idx=prev.len();assert(idx<rows.len());let (value,w)=rows.last();let flag=t::vote(test(value));
        assert(good(a,b,prev,z,view));audit(a,b,prev,z,view,test);
        let p=col(idx,z);let q=z(idx);let all=add(p,q);assert(col(rows.len(),z)==all);
        let pv=|i:nat,j:nat|p(i,j)*v(i,j);let qv=|i:nat,j:nat|q(i,j)*v(i,j);
        plus(a,b,p,q);plus(a,b,pv,qv);
        assert((|i:nat,j:nat|all(i,j)*v(i,j)) =~= add(pv,qv)) by {
            assert forall|i:nat,j:nat|all(i,j)*v(i,j)==#[trigger] add(pv,qv)(i,j) by {
                assert((p(i,j)+q(i,j))*v(i,j)==pv(i,j)+qv(i,j)) by(nonlinear_arith) requires pv(i,j)==p(i,j)*v(i,j),qv(i,j)==q(i,j)*v(i,j);
            }
        }
        assert forall|i:nat,j:nat|i<bank::size(a) && j<bank::size(b) implies #[trigger] qv(i,j)==q(i,j)*flag by {
            if q(i,j)>0 {assert(view(i,j)==rows[idx as int].0);}
        }
        let aq=src::accepted(a,b,q,v);
        assert(src::accepted(a,b,all,v)==src::accepted(a,b,p,v)+aq);
        if test(value){ext(a,b,qv,q);assert(aq==src::total(a,b,q));}else{empty(a,b,qv);assert(aq==0);}
        assert(rows[idx as int]==rows.last());let hit=src::total(a,b,q);let unused=(m*w-hit) as nat;
        assert(hit<=m*w);assert(hit+unused==m*w);
        assert(m*units(rows)==m*units(prev)+m*w) by(nonlinear_arith) requires units(rows)==units(prev)+w;
        assert(m*ballots(rows,test)==m*ballots(prev,test)+(m*w)*flag) by(nonlinear_arith) requires ballots(rows,test)==ballots(prev,test)+w*flag;
        let before=extra(a,b,prev,z,test);
        assert(extra(a,b,rows,z,test)==before+unused*flag);
        assert(src::total(a,b,col(rows.len(),z))+extra(a,b,rows,z,test)<=m*units(rows));
        assert(m*ballots(rows,test)==src::accepted(a,b,col(rows.len(),z),v)+extra(a,b,rows,z,test));
    }
}
pub proof fn full(a:Population,b:Population,q:nat)
    ensures src::total(a,b,src::copies(src::mass(a,b),q))==q*capacity(a,b),
{
    let one=|_:nat,_:nat|1nat;let base=src::mass(a,b);let copies=src::copies(base,q);
    assert((|i:nat,j:nat|base(i,j)*one(i,j)) =~= base);
    assert((|i:nat,j:nat|copies(i,j)*one(i,j)) =~= copies);
    src::expand(a,b,base,one,q);
}
pub proof fn certify<P:crate::noise::Primitives,S,Q,R>(a:Population,b:Population,rows:Law<crate::application::transfer::View<R>>,
    z:Allocate,side:arm::Arm<S,Q,R>,e:crate::application::transfer::Experiment<R>)
    requires crate::shared_issuer::admitted::<P,S,Q>(a,b,side.start),
        good(a,b,rows,z,|i:nat,j:nat|arm::stopped::<P,S,Q,R>(a,b,side,i,j,true)),
        side.known==col(rows.len(),z),side.other==extra(a,b,rows,z,e.test),
        forall|i:nat,j:nat|i<bank::size(a) && j<bank::size(b) ==>
            #[trigger] (side.known)(i,j)<=src::copies(src::mass(a,b),units(rows))(i,j),
    ensures arm::certified::<P,S,Q,R>(a,b,side,e,ballots(rows,e.test),units(rows)),
{
    hide(arm::stopped);let m=units(rows);let k=side.known;
    let view=|i:nat,j:nat|arm::stopped::<P,S,Q,R>(a,b,side,i,j,true);
    audit(a,b,rows,z,view,e.test);full(a,b,m);
    let scores=crate::shared_issuer::score::<P,S,Q>(a,b,side.start,arm::vote(side,e),true,true);
    assert(scores =~= (|i:nat,j:nat|t::vote((e.test)(view(i,j))))) by {reveal(arm::stopped);}
    assert(m*capacity(a,b)==capacity(a,b)*m) by(nonlinear_arith);
}
}
