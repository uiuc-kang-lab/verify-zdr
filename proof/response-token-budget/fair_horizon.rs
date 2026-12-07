//! Unnormalized votes of stopped word-ticket applications on the V2 fair-bit law.
use super::{decode,digits,encode,sixteen,value};
use crate::{adaptive_law as law, horizon, prefix_horizon as prefix, round_law::Row, tape_law as tape};
#[cfg(verus_keep_ghost)]
use crate::causal_coin_tree;
#[cfg(verus_keep_ghost)]
use confined_boundary::finite_oracle::{self,expectation,Law};
use vstd::prelude::*;

verus! {

/// At an exact horizon this decodes disjoint, consecutive public 16-bit blocks.
pub open spec fn words(s:Seq<bool>,d:nat)->tape::Tape
    decreases d,
{
    if d==0 {Seq::empty()} else {
        seq![value(s.take(16))]+words(s.skip(16),(d-1) as nat)
    }
}

pub proof fn next_block(head:Seq<bool>,rest:Seq<bool>,k:nat)
    requires head.len()==16,
    ensures words(head+rest,k+1)==seq![value(head)]+words(rest,k),
{
    assert((head+rest).take(16) =~= head);
    assert((head+rest).skip(16) =~= rest);
}

pub open spec fn compatible(raw:Seq<bool>,p:Seq<bool>,d:nat)->bool {
    raw.len()==p.len()+16*d && raw.take(p.len() as int)==p
}

pub open spec fn score(p:Seq<bool>,d:nat,f:tape::Ballot)->spec_fn(Seq<bool>)->nat {
    |raw:Seq<bool>|if compatible(raw,p,d) && f(words(raw.skip(p.len() as int),d)){1nat}else{0nat}
}

// Partial sum over the first n possible words of the next fresh block.
spec fn portion(p:Seq<bool>,k:nat,f:tape::Ballot,n:nat)->spec_fn(Seq<bool>)->nat {
    |raw:Seq<bool>|if value(raw.skip(p.len() as int).take(16))<n {score(p,k+1,f)(raw)}else{0nat}
}

proof fn additive<X>(dist:Law<X>,a:spec_fn(X)->nat,b:spec_fn(X)->nat,c:spec_fn(X)->nat)
    requires forall|x:X| #[trigger] c(x)==a(x)+b(x),
    ensures expectation(dist,c)==expectation(dist,a)+expectation(dist,b),
    decreases dist.len(),
{
    if dist.len()>0 {
        additive(dist.drop_last(),a,b,c);
        let (x,w)=dist.last();
        assert(w*c(x)==w*a(x)+w*b(x)) by(nonlinear_arith) requires c(x)==a(x)+b(x);
    }
}

/// Prepending one word changes only this conditional branch's ballot.
proof fn extend(p:Seq<bool>,k:nat,f:tape::Ballot,j:nat,raw:Seq<bool>)
    requires j<65536,
    ensures ({
        let g=|t:tape::Tape|f(seq![j]+t);
        portion(p,k,f,j+1)(raw)==portion(p,k,f,j)(raw)+score(p+digits(16,j),k,g)(raw)
    }),
{
    sixteen();decode(16,j);
    let part=digits(16,j);
    let extended=p+part;
    if compatible(raw,extended,k) {
        assert(raw.take(p.len() as int) =~= p);
        let start=p.len() as int;
        let head=raw.skip(start).take(16);
        assert forall|i:int|0<=i<16 implies #[trigger] head[i]==part[i] by {
            assert(raw.take(extended.len() as int)[start+i]==extended[start+i]);
            assert(extended[start+i]==part[i]);
        }
        assert(head =~= part);
    }
    if compatible(raw,p,k+1) {
        let tail=raw.skip(p.len() as int);
        let head=tail.take(16);
        let rest=tail.skip(16);
        assert(head+rest =~= tail);
        assert(raw.skip(extended.len() as int) =~= rest);
        if value(head)==j {
            encode(head);
            assert(raw.take(extended.len() as int) =~= p+head);
            next_block(head,rest,k);
        }
    }
}

/// Each fixed past is kept in the original larger fair tree. A vote is
/// counted only on extensions of that very past.
pub proof fn marginal(p:Seq<bool>,d:nat,f:tape::Ballot)
    ensures expectation(causal_coin_tree::fair(p.len()+16*d),score(p,d,f))==tape::tally(65536,d,f),
    decreases d,1nat,0nat,
{
    let dist=causal_coin_tree::fair(p.len()+16*d);
    let v=score(p,d,f);
    if d==0 {
        if f(Seq::empty()) {
            let atom=finite_oracle::atom(p);
            assert forall|raw:Seq<bool>| #[trigger] v(raw)==atom(raw) by {
                if raw.len()==p.len() {assert(raw.take(p.len() as int) =~= raw);}
            }
            finite_oracle::agree(dist,v,atom);causal_coin_tree::fair_atom(p.len(),p);
        } else {
            assert forall|raw:Seq<bool>| #[trigger] v(raw)==0 by {}
            finite_oracle::constant(dist,v,0);
        }
    } else {
        let k=(d-1) as nat;
        let partial=portion(p,k,f,65536);
        assert forall|raw:Seq<bool>| #[trigger] v(raw)==partial(raw) by {
            if compatible(raw,p,d) {
                let head=raw.skip(p.len() as int).take(16);
                assert(head.len()==16);encode(head);sixteen();
            }
        }
        finite_oracle::agree(dist,v,partial);
        first_words(p,k,f,65536);
    }
}

proof fn first_words(p:Seq<bool>,k:nat,f:tape::Ballot,n:nat)
    requires n<=65536,
    ensures expectation(causal_coin_tree::fair(p.len()+16*(k+1)),portion(p,k,f,n))==
        law::sum(tape::slots(n),tape::branches(65536,k,f)),
    decreases k,2nat,n,
{
    let dist=causal_coin_tree::fair(p.len()+16*(k+1));
    let full=portion(p,k,f,n);
    if n>0 {
        let j=(n-1) as nat;let prev=portion(p,k,f,j);
        let g=|t:tape::Tape|f(seq![j]+t);
        let next=p+digits(16,j);let one=score(next,k,g);
        assert forall|raw:Seq<bool>| #[trigger] full(raw)==prev(raw)+one(raw) by {
            extend(p,k,f,j,raw);
        }
        additive(dist,prev,one,full);
        sixteen();decode(16,j);
        marginal(next,k,g);
        first_words(p,k,f,j);
        assert(tape::slots(n).drop_last() =~= tape::slots(j));
        assert(tape::slots(n).last()==j);
    } else {
        assert forall|raw:Seq<bool>| #[trigger] full(raw)==0 by {}
        finite_oracle::constant(dist,full,0);
    }
}

/// Total extension mass is the same at all frozen prefixes, even of different lengths.
pub proof fn normalization(p:Seq<bool>,d:nat)
    ensures expectation(causal_coin_tree::fair(p.len()+16*d),score(p,d,|_:tape::Tape|true))
        ==law::volume(65536,d),
{
    let always=|_:Seq<()>|true;
    let world=|_:(),_:Seq<()>|Seq::new(65536,|_:int|((),None::<()>));
    let missing=|_:(),_:Seq<()>|true;
    let h=Seq::<()>::empty();
    let f=|t:tape::Tape|tape::run(world,(),h,always,always,missing,t);
    assert(f =~= (|_:tape::Tape|true));
    tape::independent(world,(),h,always,always,missing,65536,d);
    marginal(p,d,f);
}

pub proof fn stopped<L,R>(l:law::Tickets<L,Row>,r:law::Tickets<R,Row>,x:L,y:R,h:Seq<Row>,
    stop:law::Test<Row>,test:law::Test<Row>,ml:law::Missing<L,Row>,mr:law::Missing<R,Row>,
    lp:Seq<bool>,rp:Seq<bool>,wire:spec_fn(nat)->nat,other:spec_fn(nat)->nat,d:nat)
    requires forall|s:L,t:Seq<Row>| #[trigger] l(s,t).len()==65536,
        forall|s:R,t:Seq<Row>| #[trigger] r(s,t).len()==65536,
        forall|k:nat|0<k<=d ==> #[trigger] wire(k)<=65536,
        prefix::certified(prefix::couple(l,r),x,y,h,stop,65536,wire,other,d),
    ensures ({
        let f=|t:tape::Tape|tape::run(l,x,h,stop,test,ml,t);
        let g=|t:tape::Tape|tape::run(r,y,h,stop,test,mr,t);
        let a=expectation(causal_coin_tree::fair(lp.len()+16*d),score(lp,d,f));
        let b=expectation(causal_coin_tree::fair(rp.len()+16*d),score(rp,d,g));
        let saved=horizon::product(prefix::keep(wire,other),d);
        &&& expectation(causal_coin_tree::fair(lp.len()+16*d),score(lp,d,|_:tape::Tape|true))==law::volume(65536,d)
        &&& expectation(causal_coin_tree::fair(rp.len()+16*d),score(rp,d,|_:tape::Tape|true))==law::volume(65536,d)
        &&& a+saved<=b+law::volume(65536,d)
        &&& b+saved<=a+law::volume(65536,d)
    }),
{
    normalization(lp,d);normalization(rp,d);
    marginal(lp,d,|t:tape::Tape|tape::run(l,x,h,stop,test,ml,t));
    marginal(rp,d,|t:tape::Tape|tape::run(r,y,h,stop,test,mr,t));
    prefix::stopped_tapes(l,r,x,y,h,stop,test,ml,mr,65536,wire,other,d);
}

}
