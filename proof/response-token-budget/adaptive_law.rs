//! Stopped tests on separate conditional laws of the complete returned rounds.
use vstd::prelude::*;

verus! {

/// None denotes an unresolved invocation at the evidence boundary. A returned
/// empty wire vector (with or without a private delivery) is still Some(row).
pub type Ticket<S,T> = (S,Option<T>);
pub type Tickets<S,T> = spec_fn(S,Seq<T>)->Seq<Ticket<S,T>>;
pub type Pair<L,R,T> = (Ticket<L,T>,Ticket<R,T>);
pub type Pairs<L,R,T> = spec_fn(L,R,Seq<T>)->Seq<Pair<L,R,T>>;
pub type Missing<S,T> = spec_fn(S,Seq<T>)->bool;
pub type Test<T> = spec_fn(Seq<T>)->bool;

pub open spec fn sum<T>(xs:Seq<T>,f:spec_fn(T)->nat)->nat
    decreases xs.len(),
{
    if xs.len()==0 {0} else {sum(xs.drop_last(),f)+f(xs.last())}
}

pub open spec fn volume(width:nat,depth:nat)->nat
    decreases depth,
{
    if depth==0 {1} else {width*volume(width,(depth-1) as nat)}
}

pub open spec fn votes<S,T>(a:Tickets<S,T>,state:S,stop:Test<T>,test:Test<T>,missing:Missing<S,T>,
    h:Seq<T>,width:nat,depth:nat)->nat
    decreases depth,0nat,
{
    if depth==0 || stop(h) {
        if test(h) {volume(width,depth)} else {0}
    } else {sum(a(state,h),ballot(a,stop,test,missing,h,width,(depth-1) as nat))}
}

pub open spec fn ballot<S,T>(a:Tickets<S,T>,stop:Test<T>,test:Test<T>,missing:Missing<S,T>,
    h:Seq<T>,n:nat,k:nat)->spec_fn(Ticket<S,T>)->nat
    decreases k,1nat,
{
    |x:Ticket<S,T>| match x.1 {
        Some(row)=>votes(a,x.0,stop,test,missing,h.push(row),n,k),
        None=>if missing(x.0,h){volume(n,k)}else{0nat},
    }
}

pub open spec fn charge<L,R,T>(pairs:Pairs<L,R,T>,left:L,right:R,stop:Test<T>,h:Seq<T>,width:nat,depth:nat)->nat
    decreases depth,0nat,
{
    if depth==0 || stop(h) {0}
    else {sum(pairs(left,right,h),edge(pairs,stop,h,width,(depth-1) as nat))}
}

pub open spec fn edge<L,R,T>(pairs:Pairs<L,R,T>,stop:Test<T>,h:Seq<T>,width:nat,k:nat)
    ->spec_fn(Pair<L,R,T>)->nat
    decreases k,1nat,
{
    |p:Pair<L,R,T>| match (p.0.1,p.1.1) {
        (Some(l),Some(r)) if l==r=>charge(pairs,p.0.0,p.1.0,stop,h.push(l),width,k),
        _=>volume(width,k),
    }
}

/// Both columns include the arm's own successor state as well as its output.
/// The proof coupling has access to both columns. The online strategy does not.
pub open spec fn columns<A,B>(l:Seq<A>,r:Seq<B>,p:Seq<(A,B)>,n:nat)->bool {
    &&& l.len()==n && r.len()==n && p.len()==n
    &&& forall|f:spec_fn(A)->nat| #[trigger] sum(l,f)==sum(p,|x:(A,B)|f(x.0))
    &&& forall|f:spec_fn(B)->nat| #[trigger] sum(r,f)==sum(p,|x:(A,B)|f(x.1))
}

proof fn ceiling<T>(xs:Seq<T>,f:spec_fn(T)->nat,m:nat)
    requires forall|x:T| #[trigger] f(x)<=m,
    ensures sum(xs,f)<=xs.len()*m,
    decreases xs.len(),
{
    if xs.len()>0 {ceiling(xs.drop_last(),f,m);
        assert(xs.len()*m==xs.drop_last().len()*m+m) by(nonlinear_arith)
            requires xs.len()==xs.drop_last().len()+1;
    } else { assert(xs.len()*m==0) by(nonlinear_arith) requires xs.len()==0; }
}

proof fn triangle<T>(xs:Seq<T>,f:spec_fn(T)->nat,g:spec_fn(T)->nat,c:spec_fn(T)->nat)
    requires forall|x:T| #[trigger] f(x)<=g(x)+c(x),
    ensures sum(xs,f)<=sum(xs,g)+sum(xs,c),
    decreases xs.len(),
{
    if xs.len()>0 {triangle(xs.drop_last(),f,g,c);}
}

pub proof fn bounded_vote<S,T>(a:Tickets<S,T>,state:S,stop:Test<T>,test:Test<T>,missing:Missing<S,T>,
    h:Seq<T>,n:nat,d:nat)
    requires forall|s:S,t:Seq<T>| #[trigger] a(s,t).len()==n,
    ensures votes(a,state,stop,test,missing,h,n,d)<=volume(n,d),
    decreases d,
{
    reveal(votes); reveal(volume);
    if d>0 && !stop(h) {
        let k=(d-1) as nat; let unit=volume(n,k);
        let f=ballot(a,stop,test,missing,h,n,k); reveal(ballot);
        assert forall|x:Ticket<S,T>| #[trigger] f(x)<=unit by {
            if let Some(row)=x.1 {bounded_vote(a,x.0,stop,test,missing,h.push(row),n,k);}
        }
        ceiling(a(state,h),f,unit);
    }
}

/// At the first different or unresolved row all later draws are charged once.
/// After equal returns each arm continues from its own actual successor.
pub proof fn stopped<L,R,T>(l:Tickets<L,T>,r:Tickets<R,T>,p:Pairs<L,R,T>,left:L,right:R,
    stop:Test<T>,test:Test<T>,lm:Missing<L,T>,rm:Missing<R,T>,h:Seq<T>,n:nat,d:nat)
    requires n>0,forall|x:L,y:R,s:Seq<T>| #[trigger] columns(l(x,s),r(y,s),p(x,y,s),n),
    ensures ({
        let a=votes(l,left,stop,test,lm,h,n,d);
        let b=votes(r,right,stop,test,rm,h,n,d);
        let loss=charge(p,left,right,stop,h,n,d);
        &&& a<=b+loss && b<=a+loss && loss<=volume(n,d)
    }),
    decreases d,
{
    reveal(votes); reveal(charge); reveal(volume);
    if d>0 && !stop(h) {
        let k=(d-1) as nat;let unit=volume(n,k);
        let f=ballot(l,stop,test,lm,h,n,k);let g=ballot(r,stop,test,rm,h,n,k);
        let a=|x:Pair<L,R,T>|f(x.0);let b=|x:Pair<L,R,T>|g(x.1);
        let c=edge(p,stop,h,n,k);
        reveal(ballot);reveal(edge);
        assert forall|x:L,s:Seq<T>| #[trigger] l(x,s).len()==n by {assert(columns(l(x,s),r(right,s),p(x,right,s),n));}
        assert forall|y:R,s:Seq<T>| #[trigger] r(y,s).len()==n by {assert(columns(l(left,s),r(y,s),p(left,y,s),n));}
        assert forall|x:Pair<L,R,T>| #[trigger] c(x)<=unit
            && a(x)<=b(x)+c(x) && b(x)<=a(x)+c(x) by {
            if x.0.1.is_some() && x.0.1==x.1.1 {
                stopped(l,r,p,x.0.0,x.1.0,stop,test,lm,rm,h.push(x.0.1.unwrap()),n,k);
            } else {
                if let Some(v)=x.0.1 {bounded_vote(l,x.0.0,stop,test,lm,h.push(v),n,k);}
                if let Some(v)=x.1.1 {bounded_vote(r,x.1.0,stop,test,rm,h.push(v),n,k);}
            }
        }
        let pairs=p(left,right,h);
        assert(columns(l(left,h),r(right,h),pairs,n));
        assert(sum(l(left,h),f)==sum(pairs,a)); assert(sum(r(right,h),g)==sum(pairs,b));
        triangle(pairs,a,b,c);triangle(pairs,b,a,c);ceiling(pairs,c,unit);
    }
}
}
