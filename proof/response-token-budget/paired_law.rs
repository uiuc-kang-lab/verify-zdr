//! Couple each reached pair of histories by their next observed return only.
use crate::adaptive_law::{self as law,Ticket,Tickets,Pair,Pairs,Test,Missing,sum};
use crate::ticket_pairing as pairing;
use vstd::prelude::*;

verus! {

pub open spec fn key<S,T>()->spec_fn(Ticket<S,T>)->Option<T>{
    |x:Ticket<S,T>|x.1
}

pub open spec fn couple<L,R,T>(l:Tickets<L,T>,r:Tickets<R,T>)->Pairs<L,R,T>{
    |a:L,b:R,h:Seq<T>|pairing::by_key(l(a,h),r(b,h),key::<L,T>(),key::<R,T>())
}

/// Each side retains its own actual successor even when the same row appears
/// many times. The matched mass for a complete row attains its local overlap.
pub proof fn at<L,R,T>(l:Seq<Ticket<L,T>>,r:Seq<Ticket<R,T>>,n:nat,row:T)
    requires l.len()==n && r.len()==n,
    ensures ({
        let a=key::<L,T>();let b=key::<R,T>();let p=pairing::by_key(l,r,a,b);
        let x=pairing::count(l,a,Some(row));let y=pairing::count(r,b,Some(row));
        &&& law::columns(l,r,p,n)
        &&& pairing::matches(p,a,b,Some(row))==if x<=y{x}else{y}
    }),
{
    let a=key::<L,T>();let b=key::<R,T>();let p=pairing::by_key(l,r,a,b);
    pairing::by_key_marginals(l,r,a,b,|_:Ticket<L,T>|0nat,|_:Ticket<R,T>|0nat);
    assert forall|f:spec_fn(Ticket<L,T>)->nat| #[trigger] sum(l,f)==sum(p,|v:Pair<L,R,T>|f(v.0)) by {
        pairing::by_key_marginals(l,r,a,b,f,|_:Ticket<R,T>|0nat);
    }
    assert forall|f:spec_fn(Ticket<R,T>)->nat| #[trigger] sum(r,f)==sum(p,|v:Pair<L,R,T>|f(v.1)) by {
        pairing::by_key_marginals(l,r,a,b,|_:Ticket<L,T>|0nat,f);
    }
    pairing::maximal(l,r,a,b,Some(row));
}

/// The only distribution premise is a common positive ticket denominator for
/// the two specified kernels. Deployment correspondence is a separate claim.
pub proof fn compare<L,R,T>(l:Tickets<L,T>,r:Tickets<R,T>,left:L,right:R,stop:Test<T>,
    test:Test<T>,lm:Missing<L,T>,rm:Missing<R,T>,h:Seq<T>,n:nat,d:nat)
    requires n>0,forall|a:L,s:Seq<T>| #[trigger] l(a,s).len()==n,
        forall|b:R,s:Seq<T>| #[trigger] r(b,s).len()==n,
    ensures ({
        let x=law::votes(l,left,stop,test,lm,h,n,d);let y=law::votes(r,right,stop,test,rm,h,n,d);
        let z=law::charge(couple(l,r),left,right,stop,h,n,d);
        &&& x<=y+z && y<=x+z && z<=law::volume(n,d)
    }),
{
    let p=couple(l,r);
    assert forall|a:L,b:R,s:Seq<T>| #[trigger] law::columns(l(a,s),r(b,s),p(a,b,s),n) by {
        at(l(a,s),r(b,s),n,arbitrary::<T>());
    }
    law::stopped(l,r,p,left,right,stop,test,lm,rm,h,n,d);
}

}
