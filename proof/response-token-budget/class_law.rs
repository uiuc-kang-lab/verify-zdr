//! Exact stopped observation laws under a common classification of private successors.
use crate::{adaptive_law::{self as law,Ticket,Tickets,Test,Missing,sum}, ticket_pairing as pairing};
use vstd::prelude::*;

verus! {

// A censored ticket has no next returned row. Its final Boolean outcome is
// relevant if known; the general bound can charge the entire unresolved mass.
pub enum Label<T,K> { Returned(T,K), Unresolved(bool) }

pub open spec fn label<S,T,K>(class:spec_fn(S)->K,missing:Missing<S,T>,h:Seq<T>)
    ->spec_fn(Ticket<S,T>)->Label<T,K>
{
    |s:Ticket<S,T>|match s.1 {
        Some(row)=>Label::Returned(row,class(s.0)),None=>Label::Unresolved(missing(s.0,h)),
    }
}

proof fn strictly_greater<A>(s:Seq<A>,f:spec_fn(A)->nat,g:spec_fn(A)->nat,i:int)
    requires 0<=i<s.len(),f(s[i])>g(s[i]),
        forall|v:A| #[trigger] f(v)>=g(v),
    ensures sum(s,f)>sum(s,g),
    decreases s.len(),
{
    if i<s.len()-1 {
        assert(s.drop_last()[i]==s[i]); strictly_greater(s.drop_last(),f,g,i);
    } else {
        assert(s.last()==s[i]);ordered(s.drop_last(),f,g);
    }
}

proof fn ordered<A>(s:Seq<A>,f:spec_fn(A)->nat,g:spec_fn(A)->nat)
    requires forall|v:A| #[trigger] f(v)>=g(v),
    ensures sum(s,f)>=sum(s,g),
    decreases s.len(),
{ if s.len()>0 {ordered(s.drop_last(),f,g);} }

proof fn complete_pairs<A,B,K>(l:Seq<A>,r:Seq<B>,a:spec_fn(A)->K,b:spec_fn(B)->K,i:int)
    requires l.len()==r.len(), 0<=i<pairing::by_key(l,r,a,b).len(),
        forall|k:K| #[trigger] pairing::count(l,a,k)==pairing::count(r,b,k),
    ensures ({
        let v=pairing::by_key(l,r,a,b)[i];a(v.0)==b(v.1)
    }),
{
    let p=pairing::by_key(l,r,a,b);let k=a(p[i].0);
    let f=|x:A|if a(x)==k{1nat}else{0nat};
    let hits=|v:(A,B)|if a(v.0)==k && b(v.1)==k{1nat}else{0nat};
    let left=|v:(A,B)|f(v.0);
    pairing::by_key_marginals(l,r,a,b,f,|_:B|0nat);
    pairing::maximal(l,r,a,b,k);
    if a(p[i].0)!=b(p[i].1) { strictly_greater(p,left,hits,i); }
}

proof fn equal_sum<A>(s:Seq<A>,f:spec_fn(A)->nat,g:spec_fn(A)->nat)
    requires forall|i:int| 0<=i<s.len() ==> #[trigger] f(s[i])==g(s[i]),
    ensures sum(s,f)==sum(s,g),
    decreases s.len(),
{
    if s.len()>0 {
        let p=s.drop_last();assert(s.last()==s[s.len()-1]);
        assert forall|i:int|0<=i<p.len() implies #[trigger] f(p[i])==g(p[i]) by {assert(p[i]==s[i]);}
        equal_sum(p,f,g);
    }
}

pub open spec fn aligned<L,R,T,K>(l:Tickets<L,T>,r:Tickets<R,T>,x:L,y:R,h:Seq<T>,
    a:spec_fn(L)->K,b:spec_fn(R)->K,lm:Missing<L,T>,rm:Missing<R,T>)->bool
{
    forall|k:Label<T,K>| #[trigger] pairing::count(l(x,h),label(a,lm,h),k)==pairing::count(r(y,h),label(b,rm,h),k)
}

/// The class is proof-only. The online chooser still acts on its authorized data.
/// A censored transition can be included only if the two unknown ballots agree
/// across its successor class; otherwise the first-loss theorem charges it.
pub proof fn identical<L,R,T,K>(l:Tickets<L,T>,r:Tickets<R,T>,left:L,right:R,h:Seq<T>,
    a:spec_fn(L)->K,b:spec_fn(R)->K,stop:Test<T>,test:Test<T>,lm:Missing<L,T>,rm:Missing<R,T>,n:nat,d:nat)
    requires a(left)==b(right),n>0,
        forall|x:L,s:Seq<T>| #[trigger] l(x,s).len()==n,
        forall|y:R,s:Seq<T>| #[trigger] r(y,s).len()==n,
        forall|x:L,y:R,s:Seq<T>| a(x)==b(y) && !stop(s) ==> #[trigger] aligned(l,r,x,y,s,a,b,lm,rm),
    ensures law::votes(l,left,stop,test,lm,h,n,d)==law::votes(r,right,stop,test,rm,h,n,d),
    decreases d,
{
    reveal(law::votes);reveal(law::ballot);
    if d>0 && !stop(h) {
        let k=(d-1) as nat;
        let ll=l(left,h);let rr=r(right,h);let lk=label(a,lm,h);let rk=label(b,rm,h);
        let p=pairing::by_key(ll,rr,lk,rk);
        let f=law::ballot(l,stop,test,lm,h,n,k);let g=law::ballot(r,stop,test,rm,h,n,k);
        let first=|v:(Ticket<L,T>,Ticket<R,T>)|f(v.0);
        let second=|v:(Ticket<L,T>,Ticket<R,T>)|g(v.1);
        pairing::by_key_marginals(ll,rr,lk,rk,f,g);
        assert(aligned(l,r,left,right,h,a,b,lm,rm));
        assert forall|i:int|0<=i<p.len() implies #[trigger] first(p[i])==second(p[i]) by {
            complete_pairs(ll,rr,lk,rk,i);
            let v=p[i];assert(lk(v.0)==rk(v.1));
            if let Some(row)=v.0.1 {
                identical(l,r,v.0.0,v.1.0,h.push(row),a,b,stop,test,lm,rm,n,k);
            }
        }
        equal_sum(p,first,second);
    }
}

}
