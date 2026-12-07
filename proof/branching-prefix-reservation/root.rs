// A full root already has the original ticket unit, even for branching laws.
pub mod branching_root {
use super::*;
use application_prefix::{self as ap,Word,TestCut};
use ap::branching::{allocation,attachment,enough,scale,shared_next};
use stopped_public_observer::{Rule,Cut};
verus! {
pub open spec fn longest<E>(rows:Law<Word<E>>)->nat decreases rows.len(){
    if rows.len()==0 {0} else {let p=longest(rows.drop_last());let (x,w)=rows.last();
        if w>0 && x.len()>p {x.len()} else {p}}
}
pub proof fn sufficient<E>(rows:Law<Word<E>>)
    ensures enough(rows,Seq::empty(),longest(rows)+1),decreases rows.len(),
{
    if rows.len()>0 {
        let p=rows.drop_last();sufficient(p);assert(rows.last()==rows[rows.len()-1]);
        assert forall|i:int|0<=i<rows.len() && (#[trigger]rows[i]).1>0 && Seq::empty().is_prefix_of(rows[i].0)
            implies rows[i].0.len()<longest(rows)+1 by {
            if i<p.len(){assert(p[i]==rows[i]);assert(Seq::empty().is_prefix_of(p[i].0));}
        }
    }
}
proof fn unit<T>(xs:Law<T>)
    ensures scale(xs,1)==xs,decreases xs.len(),
{
    if xs.len()>0 {unit(xs.drop_last());assert(xs.drop_last().push(xs.last()) =~=xs);}
}
pub proof fn at_depth<K,E>(l:Law<Word<E>>,r:Law<Word<E>>,s:K,rule:Rule<K,E>,test:TestCut<E>,d:nat)
    requires weight(l)==weight(r),enough(l,Seq::empty(),d),shared_next(l,r,s,rule,Seq::empty(),d),
    ensures ({let h=Seq::empty();let w=weight(l);let tree=allocation(l,1);
        &&& prefix_application::cert(tree,l,r,s,rule,d)
        &&& prefix_application::lost(tree,s,rule,w,d)==0
        &&& ap::credited(tree,s,rule,h,w,d,test)==ap::left_vote(l,s,rule,h,test)
        &&& ap::left_vote(l,s,rule,h,test)==ap::left_vote(r,s,rule,h,test)}),
{
    let h=Seq::empty();let w=weight(l);let t=allocation(l,1);
    ap::root_votes(l,ap::any());ap::root_votes(r,ap::any());unit(l);unit(r);
    attachment(l,r,h,s,rule,w,1,1,d,test);ap::compare(t,l,r,s,rule,d,test);
    let see=|x:Word<E>|stopped_public_observer::cut(s,rule,x);let yes=|x:Word<E>|test(stopped_public_observer::cut(s,rule,x));
    assert(yes =~= (|x:Word<E>|test(see(x))));ap::root_votes(l,yes);ap::root_votes(r,yes);
    stopped_public_law::test(l,see,test);stopped_public_law::test(r,see,test);
}
pub proof fn certificate<K,E>(l:Law<Word<E>>,r:Law<Word<E>>,s:K,rule:Rule<K,E>,test:TestCut<E>)
    requires weight(l)==weight(r),shared_next(l,r,s,rule,Seq::empty(),longest(l)+1),
    ensures ({let h=Seq::empty();let d=longest(l)+1;let w=weight(l);let tree=allocation(l,1);
        &&& prefix_application::cert(tree,l,r,s,rule,d)
        &&& prefix_application::lost(tree,s,rule,w,d)==0
        &&& ap::credited(tree,s,rule,h,w,d,test)==ap::left_vote(l,s,rule,h,test)
        &&& ap::left_vote(l,s,rule,h,test)==ap::left_vote(r,s,rule,h,test)}),
{sufficient(l);at_depth(l,r,s,rule,test,longest(l)+1);}
pub proof fn normalize<K,E>(l:Law<Word<E>>,r:Law<Word<E>>,s:K,rule:Rule<K,E>,test:TestCut<E>)
    requires weight(l)>0,weight(r)>0,shared_next(l,r,s,rule,Seq::empty(),longest(l)+1),
    ensures ({let a=weight(r);let b=weight(l);let ll=scale(l,a);let rr=scale(r,b);
        let tree=allocation(ll,1);let d=longest(l)+1;let h=Seq::empty();
        &&& weight(ll)==a*b && weight(rr)==a*b && prefix_application::cert(tree,ll,rr,s,rule,d)
        &&& prefix_application::lost(tree,s,rule,a*b,d)==0
        &&& a*ap::left_vote(l,s,rule,h,test)==b*ap::left_vote(r,s,rule,h,test)}),
{
    let a=weight(r);let b=weight(l);let ll=scale(l,a);let rr=scale(r,b);let h=Seq::empty();let d=longest(l)+1;
    let pred=|x:Word<E>|test(stopped_public_observer::cut(s,rule,x));let vote=|x:Word<E>|if pred(x){1nat}else{0nat};
    ap::branching::scaled(l,a,vote);ap::branching::scaled(r,b,vote);assert(a*b==b*a) by(nonlinear_arith);
    sufficient(l);ap::branching::shape_scaled(l,h,d,a);ap::branching::same_rates_after_scaling(l,r,s,rule,h,d,a,b);
    at_depth(ll,rr,s,rule,test,d);
    ap::root_votes(l,pred);ap::root_votes(r,pred);ap::root_votes(ll,pred);ap::root_votes(rr,pred);
    assert(stopped_public_law::yes(l,pred)==expectation(l,vote) && stopped_public_law::yes(ll,pred)==expectation(ll,vote));
    assert(stopped_public_law::yes(r,pred)==expectation(r,vote) && stopped_public_law::yes(rr,pred)==expectation(rr,vote));
}

}
}
