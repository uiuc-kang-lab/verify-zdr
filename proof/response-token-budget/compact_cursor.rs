//! Equal full-history laws for eager rounds and an independent bounded submission cursor.
use super::{Ballot,Tape,branches,slots,tally};
use crate::adaptive_law::{sum,volume};
use vstd::prelude::*;

verus! {

pub enum Next<S,T> { Stop, Wire(S,T), Draw(spec_fn(nat)->(S,T)) }
pub enum End { Horizon,Stopped,Exhausted }
pub type Step<S,T> = spec_fn(S,Seq<T>)->Next<S,T>;
pub type Outcome<S,T> = (S,Seq<T>,End);
pub type Vote<S,T> = spec_fn(Outcome<S,T>)->bool;

pub open spec fn front(t:Tape,q:nat)->Tape {t.take(if q<t.len(){q as int}else{t.len() as int})}

/// Wire moves never inspect the tape; insufficient words stop before the submission.
pub open spec fn compact<S,T>(step:Step<S,T>,s:S,h:Seq<T>,d:nat,t:Tape)->Outcome<S,T>
    decreases d,
{
    if d==0 {(s,h,End::Horizon)} else {let k=(d-1) as nat;
        match step(s,h) {
            Next::Stop=>(s,h,End::Stopped),
            Next::Wire(next,row)=>compact(step,next,h.push(row),k,t),
            Next::Draw(issue)=>if t.len()==0 {(s,h,End::Exhausted)} else {
                let (next,row)=issue(t[0]);compact(step,next,h.push(row),k,t.skip(1))
            },
        }
    }
}

pub open spec fn eager<S,T>(step:Step<S,T>,s:S,h:Seq<T>,budget:nat,t:Tape)->Outcome<S,T>
    decreases t.len(),
{
    if t.len()==0 {(s,h,End::Horizon)} else {
        match step(s,h) {
            Next::Stop=>(s,h,End::Stopped),
            Next::Wire(next,row)=>eager(step,next,h.push(row),budget,t.skip(1)),
            Next::Draw(issue)=>if budget==0 {(s,h,End::Exhausted)} else {
                let (next,row)=issue(t[0]);eager(step,next,h.push(row),(budget-1) as nat,t.skip(1))
            },
        }
    }
}

/// Removing a finite cap can alter the observation only after exhaustion.
pub proof fn until_exhausted<S,T>(step:Step<S,T>,s:S,h:Seq<T>,b:nat,ample:nat,t:Tape)
    requires t.len()<=ample,
    ensures eager(step,s,h,b,t).2!=End::Exhausted ==> eager(step,s,h,b,t)==eager(step,s,h,ample,t),
    decreases t.len(),
{
    reveal(eager);
    if t.len()>0 {match step(s,h) {
        Next::Stop=>{},
        Next::Wire(next,row)=>until_exhausted(step,next,h.push(row),b,ample,t.skip(1)),
        Next::Draw(issue)=>if b>0 {
            let (next,row)=issue(t[0]);
            until_exhausted(step,next,h.push(row),(b-1) as nat,(ample-1) as nat,t.skip(1));
        },
    }}
}

/// Even an adaptive path of d rounds can use at most d prefix words.
pub proof fn needed<S,T>(step:Step<S,T>,s:S,h:Seq<T>,d:nat,t:Tape,u:Tape)
    requires front(t,d)==front(u,d),
    ensures compact(step,s,h,d,t)==compact(step,s,h,d,u),
    decreases d,
{
    if d>0 {let k=(d-1) as nat;
        match step(s,h) {
            Next::Stop=>{},
            Next::Wire(next,row)=>{
                assert(front(t,k) =~= front(front(t,d),k));assert(front(u,k) =~= front(front(u,d),k));
                needed(step,next,h.push(row),k,t,u);
            },
            Next::Draw(issue)=>if t.len()>0 {
                assert(front(t,d)[0]==t[0] && front(u,d)[0]==u[0]);
                assert(front(t.skip(1),k) =~= front(t,d).skip(1));
                assert(front(u.skip(1),k) =~= front(u,d).skip(1));
                let (next,row)=issue(t[0]);needed(step,next,h.push(row),k,t.skip(1),u.skip(1));
            },
        }
    }
}

proof fn sums_match<X>(xs:Seq<X>,f:spec_fn(X)->nat,g:spec_fn(X)->nat,m:nat)
    requires forall|i:int|0<=i<xs.len() ==> f(#[trigger] xs[i])==m*g(xs[i]),
    ensures sum(xs,f)==m*sum(xs,g),
    decreases xs.len(),
{
    if xs.len()>0 {
        let p=xs.drop_last();
        assert forall|i:int|0<=i<p.len() implies f(#[trigger] p[i])==m*g(p[i]) by {assert(p[i]==xs[i]);}
        sums_match(p,f,g,m);
        assert(xs.last()==xs[xs.len()-1]);
        assert(m*(sum(p,g)+g(xs.last()))==m*sum(p,g)+m*g(xs.last())) by(nonlinear_arith);
    } else {assert(m*0nat==0);}
}

// All tapes counted by a tally have just this length.
pub proof fn agreed(n:nat,d:nat,f:Ballot,g:Ballot)
    requires forall|t:Tape| t.len()==d ==> #[trigger] f(t)==g(t),
    ensures tally(n,d,f)==tally(n,d,g),
    decreases d,
{
    reveal(tally);reveal(branches);
    if d>0 {let k=(d-1) as nat;let a=branches(n,k,f);let b=branches(n,k,g);
        assert forall|j:int|0<=j<slots(n).len() implies a(#[trigger] slots(n)[j])==1nat*b(slots(n)[j]) by {
            let i=slots(n)[j];let left=|rest:Tape|f(seq![i]+rest);let right=|rest:Tape|g(seq![i]+rest);
            assert forall|t:Tape|t.len()==k implies #[trigger] left(t)==right(t) by {assert((seq![i]+t).len()==d);}
            agreed(n,k,left,right);
        }
        sums_match(slots(n),a,b,1);
    }
}

proof fn pad_one(n:nat,k:nat,f:Ballot)
    ensures tally(n,k+1,|t:Tape|f(front(t,k)))==n*tally(n,k,f),
    decreases k,
{
    let full=|t:Tape|f(front(t,k));reveal(tally);reveal(branches);
    if k==0 {
        let c=|_:Tape|f(Seq::empty());assert(full =~= c) by {
            assert forall|t:Tape| #[trigger] full(t)==c(t) by {assert(front(t,0) =~= Seq::<nat>::empty());}
        }
        super::constant(n,1,f(Seq::empty()));
        reveal_with_fuel(volume,2);
        assert(tally(n,k+1,full)==if f(Seq::empty()){n}else{0});
        if f(Seq::empty()) {} else { assert(n*0nat==0); }
        assert(tally(n,k+1,full)==n*tally(n,k,f));
    } else {
        let prev=(k-1) as nat;let a=branches(n,k,full);let b=branches(n,prev,f);
        assert forall|j:int|0<=j<slots(n).len() implies a(#[trigger] slots(n)[j])==n*b(slots(n)[j]) by {
            let i=slots(n)[j];let g=|rest:Tape|f(seq![i]+rest);
            let u=|rest:Tape|full(seq![i]+rest);let v=|rest:Tape|g(front(rest,prev));
            assert forall|t:Tape|t.len()==k implies #[trigger] u(t)==v(t) by {
                assert(front(seq![i]+t,k) =~= seq![i]+front(t,prev));
            }
            agreed(n,k,u,v);pad_one(n,prev,g);
        }
        sums_match(slots(n),a,b,n);
        assert(tally(n,k+1,full)==sum(slots(n),a));
        assert(tally(n,k,f)==sum(slots(n),b));
    }
}

pub proof fn padding(n:nat,k:nat,extra:nat,f:Ballot)
    ensures tally(n,k+extra,|t:Tape|f(front(t,k)))==volume(n,extra)*tally(n,k,f),
    decreases extra,
{
    let g=|t:Tape|f(front(t,k));
    if extra>0 {let e=(extra-1) as nat;let d=k+e;let v=|t:Tape|g(front(t,d));
        assert forall|t:Tape|t.len()==d+1 implies #[trigger] g(t)==v(t) by {assert(front(front(t,d),k) =~= front(t,k));}
        agreed(n,d+1,g,v);pad_one(n,d,g);padding(n,k,e,f);
        assert(v =~= (|t:Tape|g(front(t,d))));
        assert(tally(n,d+1,v)==n*tally(n,d,g));
        assert(volume(n,extra)==n*volume(n,e));
        assert(tally(n,d,g)==volume(n,e)*tally(n,k,f));
        assert(k+extra==d+1);
        assert(n*(volume(n,e)*tally(n,k,f))==(n*volume(n,e))*tally(n,k,f)) by(nonlinear_arith);
        assert(tally(n,k+extra,g)==volume(n,extra)*tally(n,k,f));
    } else {
        assert forall|t:Tape|t.len()==k implies #[trigger] g(t)==f(t) by {assert(front(t,k) =~= t);}
        agreed(n,k,g,f);
        assert(volume(n,extra)==1);
        assert(tally(n,k+extra,g)==volume(n,extra)*tally(n,k,f));
    }
}

pub open spec fn left<S,T>(step:Step<S,T>,s:S,h:Seq<T>,d:nat,b:nat,v:Vote<S,T>)->Ballot {
    |t:Tape|v(compact(step,s,h,d,front(t,b)))
}
pub open spec fn right<S,T>(step:Step<S,T>,s:S,h:Seq<T>,b:nat,v:Vote<S,T>)->Ballot {
    |t:Tape|v(eager(step,s,h,b,t))
}

/// The coupling is distributional; the two deterministic runs can read
/// different words of the same physical tape after a wire operation.
pub proof fn aligned<S,T>(step:Step<S,T>,s:S,h:Seq<T>,n:nat,d:nat,b:nat,v:Vote<S,T>)
    ensures tally(n,d,left(step,s,h,d,b,v))==tally(n,d,right(step,s,h,b,v)),
    decreases d,
{
    let f=left(step,s,h,d,b,v);let g=right(step,s,h,b,v);let k=(d-1) as nat;
    reveal(tally);reveal(branches);reveal(compact);reveal(eager);
    if d==0 {
    } else {match step(s,h) {
        Next::Stop=>{assert forall|t:Tape|t.len()==d implies #[trigger] f(t)==g(t) by {} agreed(n,d,f,g);}
        Next::Draw(issue)=>if b==0 {
            assert forall|t:Tape|t.len()==d implies #[trigger] f(t)==g(t) by {}
            agreed(n,d,f,g);
        } else {
            let a=branches(n,k,f);let c=branches(n,k,g);
            assert forall|j:int|0<=j<slots(n).len() implies a(#[trigger] slots(n)[j])==1nat*c(slots(n)[j]) by {
                let i=slots(n)[j];let (next,row)=issue(i);let p=h.push(row);let rem=(b-1) as nat;
                let lf=|t:Tape|f(seq![i]+t);let rg=|t:Tape|g(seq![i]+t);
                let u=left(step,next,p,k,rem,v);let w=right(step,next,p,rem,v);
                assert forall|t:Tape|t.len()==k implies #[trigger] lf(t)==u(t) by {
                    assert(front(seq![i]+t,b).skip(1) =~= front(t,rem));assert(front(seq![i]+t,b)[0]==i);
                }
                assert forall|t:Tape|t.len()==k implies #[trigger] rg(t)==w(t) by {assert((seq![i]+t).skip(1) =~= t);}
                agreed(n,k,lf,u);agreed(n,k,rg,w);aligned(step,next,p,n,k,rem,v);
            }
            sums_match(slots(n),a,c,1);
        },
        Next::Wire(next,row)=>{
            let p=h.push(row);let lf=left(step,next,p,k,b,v);let rg=right(step,next,p,b,v);
            let padded=|t:Tape|lf(front(t,k));
            assert forall|t:Tape|t.len()==d implies #[trigger] f(t)==padded(t) by {
                assert(front(front(t,b),k) =~= front(front(front(t,k),b),k));
                needed(step,next,p,k,front(t,b),front(front(t,k),b));
            }
            agreed(n,d,f,padded);pad_one(n,k,lf);aligned(step,next,p,n,k,b,v);
            let c=branches(n,k,g);let z=tally(n,k,rg);
            assert forall|i:nat| #[trigger] c(i)==z by {
                let part=|t:Tape|g(seq![i]+t);
                assert forall|t:Tape|t.len()==k implies #[trigger] part(t)==rg(t) by {assert((seq![i]+t).skip(1) =~= t);}
                agreed(n,k,part,rg);
            }
            assert(c =~= (|_:nat|z));super::sum_const(slots(n),z);
        },
    }}
}

/// Unnormalized equality on the larger of the two denominators. The compact
/// side receives exactly b words, including surplus words when b exceeds d.
pub proof fn finite_cursor<S,T>(step:Step<S,T>,s:S,h:Seq<T>,n:nat,d:nat,b:nat,v:Vote<S,T>)
    ensures ({
        let m=if d>=b{d}else{b};
        let a=tally(n,b,|t:Tape|v(compact(step,s,h,d,t)));let c=tally(n,d,right(step,s,h,b,v));
        volume(n,(m-b) as nat)*a==volume(n,(m-d) as nat)*c
    }),
{
    let f=|t:Tape|v(compact(step,s,h,d,t));let g=left(step,s,h,d,b,v);
    aligned(step,s,h,n,d,b,v);
    let m=if d>=b{d}else{b};let a=tally(n,b,f);let c=tally(n,d,right(step,s,h,b,v));
    assert(volume(n,0)==1);
    assert(c==tally(n,d,g));
    if b<=d {
        padding(n,b,(d-b) as nat,f);
        assert(g =~= (|t:Tape|f(front(t,b))));
        assert(tally(n,d,g)==volume(n,(d-b) as nat)*tally(n,b,f));
        assert(m==d && (m-d) as nat==0 && (m-b) as nat==(d-b) as nat);
        assert(c==volume(n,(m-b) as nat)*a);
        assert(volume(n,(m-d) as nat)*c==c) by(nonlinear_arith) requires volume(n,(m-d) as nat)==1;
        assert(volume(n,(m-b) as nat)*a==volume(n,(m-d) as nat)*c);
    } else {
        let trim=|t:Tape|f(front(t,d));
        assert forall|t:Tape|t.len()==b implies #[trigger] f(t)==trim(t) by {
            assert(front(front(t,d),d) =~= front(t,d));needed(step,s,h,d,t,front(t,d));
        }
        agreed(n,b,f,trim);padding(n,d,(b-d) as nat,f);
        assert forall|t:Tape|t.len()==d implies #[trigger] g(t)==f(t) by {assert(front(t,b) =~= t);}
        agreed(n,d,g,f);
        assert(trim =~= (|t:Tape|f(front(t,d))));
        assert(tally(n,b,trim)==volume(n,(b-d) as nat)*tally(n,d,f));
        assert(tally(n,b,f)==volume(n,(b-d) as nat)*tally(n,d,right(step,s,h,b,v)));
        assert(m==b && (m-b) as nat==0 && (m-d) as nat==(b-d) as nat);
        assert(a==volume(n,(m-d) as nat)*c);
        assert(volume(n,(m-b) as nat)*a==a) by(nonlinear_arith) requires volume(n,(m-b) as nat)==1;
        assert(volume(n,(m-b) as nat)*a==volume(n,(m-d) as nat)*c);
    }
}
}
