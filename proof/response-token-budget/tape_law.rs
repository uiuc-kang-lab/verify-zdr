//! Interpret each marginal as all fresh bounded tapes run against that arm alone.
use crate::adaptive_law::{self as law,Tickets,Ticket,Test,Missing,sum,volume};
use vstd::prelude::*;

verus! {

pub type Tape = Seq<nat>;
pub type Ballot = spec_fn(Tape)->bool;

pub open spec fn run<S,T>(world:Tickets<S,T>,state:S,h:Seq<T>,stop:Test<T>,test:Test<T>,
    missing:Missing<S,T>,tape:Tape)->bool
    decreases tape.len(),
{
    if tape.len()==0 || stop(h) {test(h)} else {
        let step=world(state,h)[tape[0] as int];
        match step.1 {
            Some(row)=>run(world,step.0,h.push(row),stop,test,missing,tape.skip(1)),
            None=>missing(step.0,h),
        }
    }
}

pub open spec fn slots(n:nat)->Seq<nat> {Seq::new(n,|i:int|i as nat)}

pub open spec fn tally(n:nat,d:nat,f:Ballot)->nat
    decreases d,0nat,
{
    if d==0 {if f(Seq::empty()){1nat}else{0nat}}
    else {sum(slots(n),branches(n,(d-1) as nat,f))}
}

pub open spec fn branches(n:nat,k:nat,f:Ballot)->spec_fn(nat)->nat
    decreases k,1nat,
{
    |i:nat|tally(n,k,|rest:Tape|f(seq![i]+rest))
}

proof fn sum_const<X>(s:Seq<X>,m:nat)
    ensures sum(s,|_:X|m)==s.len()*m,
    decreases s.len(),
{
    if s.len()>0 {sum_const(s.drop_last(),m);
        assert(s.len()*m==s.drop_last().len()*m+m) by(nonlinear_arith)
            requires s.len()==s.drop_last().len()+1;
    } else {assert(s.len()*m==0) by(nonlinear_arith) requires s.len()==0;}
}

pub proof fn constant(n:nat,d:nat,b:bool)
    ensures tally(n,d,|_:Tape|b)==if b{volume(n,d)}else{0},
    decreases d,
{
    reveal(tally);reveal(branches);reveal(volume);
    if d>0 {
        let k=(d-1) as nat;let v=if b{volume(n,k)}else{0nat};
        constant(n,k,b);
        let f=|_:Tape|b;
        assert forall|i:nat| #[trigger] branches(n,k,f)(i)==v by {
            assert((|rest:Tape|f(seq![i]+rest)) =~= f);
            assert(branches(n,k,f)(i)==tally(n,k,|rest:Tape|f(seq![i]+rest)));
        }
        assert(branches(n,k,f) =~= (|_:nat|v));
        sum_const(slots(n),v);
    }
}

proof fn index_sum<X>(s:Seq<X>,f:spec_fn(X)->nat,g:spec_fn(nat)->nat)
    requires forall|i:nat| i<s.len() ==> #[trigger] g(i)==f(s[i as int]),
    ensures sum(slots(s.len()),g)==sum(s,f),
    decreases s.len(),
{
    if s.len()>0 {
        let p=s.drop_last();
        assert forall|i:nat|i<p.len() implies #[trigger] g(i)==f(p[i as int]) by {assert(p[i as int]==s[i as int]);}
        index_sum(p,f,g);
        assert(slots(s.len()).drop_last() =~= slots(p.len()));
        assert(slots(s.len()).last()==p.len());
        assert(s.last()==s[p.len() as int]);
    }
}

/// No coupling, simulator state or opposing arm is an input to this run or its tally.
pub proof fn independent<S,T>(world:Tickets<S,T>,state:S,h:Seq<T>,stop:Test<T>,test:Test<T>,
    missing:Missing<S,T>,n:nat,d:nat)
    requires forall|s:S,p:Seq<T>| #[trigger] world(s,p).len()==n,
    ensures tally(n,d,|t:Tape|run(world,state,h,stop,test,missing,t))==
        law::votes(world,state,stop,test,missing,h,n,d),
    decreases d,
{
    let f=|t:Tape|run(world,state,h,stop,test,missing,t);
    reveal(tally);reveal(branches);reveal(run);reveal(law::votes);reveal(law::ballot);
    if stop(h) {
        assert(f =~= (|_:Tape|test(h)));
        constant(n,d,test(h));
    } else if d>0 {
        let k=(d-1) as nat;
        let xs=world(state,h);let g=branches(n,k,f);let score=law::ballot(world,stop,test,missing,h,n,k);
        assert forall|i:nat|i<xs.len() implies #[trigger] g(i)==score(xs[i as int]) by {
            let ticket=xs[i as int];
            if let Some(row)=ticket.1 {
                let next=|rest:Tape|run(world,ticket.0,h.push(row),stop,test,missing,rest);
                assert((|rest:Tape|f(seq![i]+rest)) =~= next) by {
                    assert forall|rest:Tape| #[trigger] f(seq![i]+rest)==next(rest) by {
                        assert((seq![i]+rest).skip(1) =~= rest);
                    }
                }
                independent(world,ticket.0,h.push(row),stop,test,missing,n,k);
            } else {
                let b=missing(ticket.0,h);
                assert((|rest:Tape|f(seq![i]+rest)) =~= (|_:Tape|b));
                constant(n,k,b);
            }
        }
        index_sum(xs,score,g);
    }
}
}

verus! {

pub proof fn separate_tapes<L,R,T>(left:Tickets<L,T>,right:Tickets<R,T>,x:L,y:R,h:Seq<T>,
    stop:Test<T>,test:Test<T>,ml:Missing<L,T>,mr:Missing<R,T>,n:nat,d:nat)
    requires n>0,forall|s:L,p:Seq<T>| #[trigger] left(s,p).len()==n,
        forall|s:R,p:Seq<T>| #[trigger] right(s,p).len()==n,
    ensures ({
        let a=tally(n,d,|t:Tape|run(left,x,h,stop,test,ml,t));
        let b=tally(n,d,|t:Tape|run(right,y,h,stop,test,mr,t));
        let c=law::charge(crate::paired_law::couple(left,right),x,y,stop,h,n,d);
        &&& a<=b+c && b<=a+c && c<=volume(n,d)
    }),
{
    independent(left,x,h,stop,test,ml,n,d);
    independent(right,y,h,stop,test,mr,n,d);
    crate::paired_law::compare(left,right,x,y,stop,test,ml,mr,h,n,d);
}

}
