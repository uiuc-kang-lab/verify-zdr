pub mod paired_policy {
use super::*;
use application_prefix::{self as ap,Word,TestCut};
use stopped_public_observer::{cut,Cut,Rule};
use ap::branching::{shared_next,allocation,support};
verus! {
pub struct Paths<E>{pub header:Word<E>,pub receipt:Word<E>,pub eof:Word<E>}
pub struct Weights{pub header:nat,pub receipt:nat,pub eof:nat}
pub open spec fn total(q:Weights)->nat {q.header+q.receipt+q.eof}
pub open spec fn rows<E>(p:Paths<E>,q:Weights)->Law<Word<E>> {
    seq![(p.header,q.header),(p.receipt,q.receipt),(p.eof,q.eof)]
}
pub open spec fn separates<E>(p:Paths<E>,h:Word<E>)->bool{
    let k=h.len() as int;
    &&& h.is_prefix_of(p.header) && h.is_prefix_of(p.receipt) && h.is_prefix_of(p.eof)
    &&& k<p.header.len() && k<p.receipt.len() && k<p.eof.len()
    &&& p.header[k]!=p.receipt[k] && p.header[k]!=p.eof[k] && p.receipt[k]!=p.eof[k]
}
pub open spec fn represented<E>(l:Paths<E>,r:Paths<E>)->bool{
    l.header==r.header && l.receipt==r.receipt && l.eof==r.eof
}
pub open spec fn delta(x:nat,y:nat,l:Weights,r:Weights)->int{(x*total(r)) as int-(y*total(l)) as int}
pub open spec fn pos(x:int)->int{if x>0{x}else{0}}
pub open spec fn variation(l:Weights,r:Weights)->int{
    pos(delta(l.header,r.header,l,r))+pos(delta(l.receipt,r.receipt,l,r))+pos(delta(l.eof,r.eof,l,r))
}
pub open spec fn take(flag:bool,x:int)->int{if flag{x}else{0}}
pub open spec fn witness<E>(p:Paths<E>,k:nat,l:Weights,r:Weights)->TestCut<E>{
    |c:Cut<E>| c.seen.len()>k && (
        (c.seen[k as int]==p.header[k as int] && delta(l.header,r.header,l,r)>0) ||
        (c.seen[k as int]==p.receipt[k as int] && delta(l.receipt,r.receipt,l,r)>0) ||
        (c.seen[k as int]==p.eof[k as int] && delta(l.eof,r.eof,l,r)>0))
}
pub open spec fn gap<K,E>(a:Paths<E>,b:Paths<E>,l:Weights,r:Weights,s:K,rule:Rule<K,E>,f:TestCut<E>)->int{
    let h=Seq::empty();
    (ap::left_vote(rows(a,l),s,rule,h,f)*total(r)) as int -
    (ap::left_vote(rows(b,r),s,rule,h,f)*total(l)) as int
}
proof fn sum_zero(l:Weights,r:Weights)
    ensures delta(l.header,r.header,l,r)+delta(l.receipt,r.receipt,l,r)+delta(l.eof,r.eof,l,r)==0,
{
    assert(l.header*total(r)+l.receipt*total(r)+l.eof*total(r)==total(l)*total(r))
        by(nonlinear_arith) requires total(l)==l.header+l.receipt+l.eof;
    assert(r.header*total(l)+r.receipt*total(l)+r.eof*total(l)==total(l)*total(r))
        by(nonlinear_arith) requires total(r)==r.header+r.receipt+r.eof;
}
proof fn constituent<K,E>(p:Paths<E>,q:Weights,s:K,rule:Rule<K,E>,f:TestCut<E>)
    ensures ap::left_vote(rows(p,q),s,rule,Seq::empty(),f) ==
        (if f(cut(s,rule,p.header)){q.header}else{0nat})+
        (if f(cut(s,rule,p.receipt)){q.receipt}else{0nat})+
        (if f(cut(s,rule,p.eof)){q.eof}else{0nat}),
{
    let xs=rows(p,q);let obs=|x:Word<E>|f(cut(s,rule,x));
    ap::root_votes(xs,obs);
    reveal_with_fuel(finite_oracle::expectation,4);
    assert(xs.drop_last() =~= seq![(p.header,q.header),(p.receipt,q.receipt)]);
    assert(xs.drop_last().drop_last() =~= seq![(p.header,q.header)]);
    assert(xs.drop_last().drop_last().drop_last() =~= Seq::empty());
    assert(xs.last()==(p.eof,q.eof));
    assert(xs.drop_last().last()==(p.receipt,q.receipt));
    assert(xs.drop_last().drop_last().last()==(p.header,q.header));
}
proof fn shared_cut<K,E>(w:Word<E>,h:Word<E>,s:K,rule:Rule<K,E>)
    requires h.is_prefix_of(w),h.len()<w.len(),
    ensures ({let early=cut(s,rule,h);let c=cut(s,rule,w);
         &&& early.done() ==> early==c
         &&& !early.done() ==> c.seen.len()>h.len() && c.seen[h.len() as int]==w[h.len() as int]}),
{
    let k=h.len() as int;let c=cut(s,rule,w);
    assert(w.take(k) =~= h);
    stopped_public_observer::prefix(s,rule,w,k);
    stopped_public_observer::shape(s,rule,w);
    if !cut(s,rule,h).done() && c.seen.len()==h.len() {assert(c.seen==h);}
}
pub proof fn tested<K,E>(a:Paths<E>,b:Paths<E>,h:Word<E>,l:Weights,r:Weights,s:K,rule:Rule<K,E>,f:TestCut<E>)
    requires separates(a,h),represented(a,b),total(l)>0,total(r)>0,
    ensures ({let v=if cut(s,rule,h).done(){0int}else{variation(l,r)};
        let observed=gap(a,b,l,r,s,rule,f);
        &&& -v<=observed<=v
        &&& observed==take(f(cut(s,rule,a.header)),delta(l.header,r.header,l,r))
            +take(f(cut(s,rule,a.receipt)),delta(l.receipt,r.receipt,l,r))
            +take(f(cut(s,rule,a.eof)),delta(l.eof,r.eof,l,r))}),
{
    constituent(a,l,s,rule,f);constituent(b,r,s,rule,f);
    sum_zero(l,r);
    let hyes=f(cut(s,rule,a.header));let ryes=f(cut(s,rule,a.receipt));let eyes=f(cut(s,rule,a.eof));
    let dh=delta(l.header,r.header,l,r);let dr=delta(l.receipt,r.receipt,l,r);let de=delta(l.eof,r.eof,l,r);
    let answer=take(hyes,dh)+take(ryes,dr)+take(eyes,de);
    let h0=if hyes{l.header}else{0nat};let h1=if hyes{r.header}else{0nat};
    let r0=if ryes{l.receipt}else{0nat};let r1=if ryes{r.receipt}else{0nat};
    let e0=if eyes{l.eof}else{0nat};let e1=if eyes{r.eof}else{0nat};
    assert((h0+r0+e0)*total(r)==h0*total(r)+r0*total(r)+e0*total(r)) by(nonlinear_arith);
    assert((h1+r1+e1)*total(l)==h1*total(l)+r1*total(l)+e1*total(l)) by(nonlinear_arith);
    assert(take(hyes,dh)==h0*total(r)-h1*total(l));
    assert(take(ryes,dr)==r0*total(r)-r1*total(l));
    assert(take(eyes,de)==e0*total(r)-e1*total(l));
    assert(answer==gap(a,b,l,r,s,rule,f));
    if cut(s,rule,h).done(){
        shared_cut(a.header,h,s,rule);shared_cut(a.receipt,h,s,rule);shared_cut(a.eof,h,s,rule);
        assert(hyes==ryes && ryes==eyes);
    }else{
        assert(-variation(l,r)<=answer<=variation(l,r));
    }
}
pub proof fn attained<K,E>(a:Paths<E>,b:Paths<E>,h:Word<E>,l:Weights,r:Weights,s:K,rule:Rule<K,E>)
    requires separates(a,h),represented(a,b),total(l)>0,total(r)>0,
    ensures gap(a,b,l,r,s,rule,witness(a,h.len(),l,r))==
        if cut(s,rule,h).done(){0int}else{variation(l,r)},
{
    let f=witness(a,h.len(),l,r);tested(a,b,h,l,r,s,rule,f);
    if !cut(s,rule,h).done(){
        shared_cut(a.header,h,s,rule);shared_cut(a.receipt,h,s,rule);shared_cut(a.eof,h,s,rule);
        assert(f(cut(s,rule,a.header))==(delta(l.header,r.header,l,r)>0));
        assert(f(cut(s,rule,a.receipt))==(delta(l.receipt,r.receipt,l,r)>0));
        assert(f(cut(s,rule,a.eof))==(delta(l.eof,r.eof,l,r)>0));
    }
}

proof fn self_rates<K,E>(xs:Law<Word<E>>,s:K,rule:Rule<K,E>,h:Word<E>,n:nat)
    ensures shared_next(xs,xs,s,rule,h,n),decreases n,
{
    if n>0 && ap::whole(xs,h)>0 && !cut(s,rule,h).done(){
        let ks=support(xs,h);
        assert forall|i:int|0<=i<ks.len() implies
            match #[trigger]ks[i]{Some(t)=>shared_next(xs,xs,s,rule,h.push(t),(n-1) as nat),None=>true} by {
                if let Some(t)=ks[i]{self_rates(xs,s,rule,h.push(t),(n-1) as nat);}
        }
    }
}
pub proof fn common<K,E>(a:Paths<E>,b:Paths<E>,q:Weights,s:K,rule:Rule<K,E>,f:TestCut<E>)
    requires represented(a,b),
    ensures ({let l=rows(a,q);let r=rows(b,q);let d=branching_root::longest(l)+1;let t=allocation(l,1);
        &&& prefix_application::cert(t,l,r,s,rule,d)
        &&& prefix_application::lost(t,s,rule,weight(l),d)==0
        &&& ap::credited(t,s,rule,Seq::empty(),weight(l),d,f)==ap::left_vote(r,s,rule,Seq::empty(),f)}),
{
    let l=rows(a,q);let r=rows(b,q);assert(l =~= r);
    let d=branching_root::longest(l)+1;self_rates(l,s,rule,Seq::empty(),d);
    branching_root::certificate(l,r,s,rule,f);
}
pub open spec fn smaller(x:nat,y:nat)->nat{if x<y{x}else{y}}
pub open spec fn overlap(l:Weights,r:Weights)->Weights{
    Weights{header:smaller(l.header*total(r),r.header*total(l)),
        receipt:smaller(l.receipt*total(r),r.receipt*total(l)),
        eof:smaller(l.eof*total(r),r.eof*total(l))}
}
// This certificate belongs to the common subpopulation of normalized rows.
pub proof fn overlap_certificate<K,E>(a:Paths<E>,b:Paths<E>,l:Weights,r:Weights,s:K,rule:Rule<K,E>,f:TestCut<E>)
    requires represented(a,b),
    ensures ({let q=overlap(l,r);let x=rows(a,q);let y=rows(b,q);
        let d=branching_root::longest(x)+1;let t=allocation(x,1);
        &&& total(q)+variation(l,r)==total(l)*total(r)
        &&& weight(x)==total(q)
        &&& prefix_application::cert(t,x,y,s,rule,d)
        &&& prefix_application::lost(t,s,rule,total(q),d)==0}),
{
    let q=overlap(l,r);let x=rows(a,q);
    assert(x.drop_last() =~= seq![(a.header,q.header),(a.receipt,q.receipt)]);
    assert(x.drop_last().drop_last() =~= seq![(a.header,q.header)]);
    assert(x.drop_last().drop_last().drop_last() =~= Seq::empty());
    assert(x.last()==(a.eof,q.eof) && x.drop_last().last()==(a.receipt,q.receipt));
    assert(x.drop_last().drop_last().last()==(a.header,q.header));
    reveal_with_fuel(finite_oracle::weight,4);
    assert(total(l)*total(r)==l.header*total(r)+l.receipt*total(r)+l.eof*total(r))
        by(nonlinear_arith) requires total(l)==l.header+l.receipt+l.eof;
    common(a,b,q,s,rule,f);
}

pub enum Labeled<E>{Chosen(u8),Socket(E)}
pub open spec fn announced<E>(w:Word<E>,policy:u8)->Word<Labeled<E>>{
    seq![stopped_public_observer::Item{token:Labeled::Chosen(policy),terminal:false}] +
    w.map(|_i:int,x:stopped_public_observer::Item<E>|stopped_public_observer::Item{
        token:Labeled::Socket(x.token),terminal:x.terminal})
}
pub open spec fn tagged<E>(p:Paths<E>)->Paths<Labeled<E>>{
    Paths{header:announced(p.header,0),receipt:announced(p.receipt,1),eof:announced(p.eof,2)}
}
pub open spec fn first<E>()->Rule<(),E>{|_:(),h:Word<E>|h.len()>=1}
pub open spec fn saw_header_policy<E>()->TestCut<Labeled<E>>{
    |c:Cut<Labeled<E>>|c.seen.len()>0 && c.seen[0].token==Labeled::<E>::Chosen(0)
}
proof fn first_item<E>(w:Word<E>) requires w.len()>0,
    ensures cut((),first(),w).done(),cut((),first(),w).seen==w.take(1),
{
    let one=w.take(1);assert(one.drop_last() =~= Seq::empty());
    assert(one.last()==w[0]);assert(one =~= seq![w[0]]);
    reveal_with_fuel(stopped_public_observer::cut,2);
    stopped_public_observer::prefix((),first(),w,1);
}
// Contrast only: publish the selected policy before any genuine socket item.
pub proof fn announcement<E>(a:Paths<E>,b:Paths<E>,h:Word<E>,l:Weights,r:Weights,f:TestCut<E>)
    requires separates(a,h),represented(a,b),h.len()>0,total(l)>0,total(r)>0,
    ensures gap(a,b,l,r,(),first(),f)==0,
        gap(tagged(a),tagged(b),l,r,(),first(),saw_header_policy())==delta(l.header,r.header,l,r),
{
    first_item(h);tested(a,b,h,l,r,(),first(),f);
    let x=tagged(a);let y=tagged(b);let test=saw_header_policy();
    first_item(x.header);first_item(x.receipt);first_item(x.eof);
    assert(test(cut((),first(),x.header)) && !test(cut((),first(),x.receipt)) && !test(cut((),first(),x.eof)));
    constituent(x,l,(),first(),test);constituent(y,r,(),first(),test);
}

}
}
