//! One public initial salt, two exponent tickets, one caller ticket, four deck words.
use vstd::prelude::*;
use crate::{experiment as e,reduction as k,probability::Population,finite};
use e::{Point,Salt,Command,Reply,Transcript};
use k::{Bytes,Pair,Game};
verus! {
pub type Powers=(Point,Point);
pub type Vote=spec_fn(nat,Powers,Pair)->bool;
pub open spec fn initial()->Salt {[78,111,105,115,101,95,78,75,95,50,53,53,49,57,95,67,104,97,67,104,97,80,111,108,121,95,83,72,65,50,53,54]}
pub proof fn protocol() ensures initial()@==crate::protocol::protocol_model(), {assert(initial()@ =~= crate::protocol::protocol_model()) by(compute);}
pub open spec fn policy(_:nat)->e::Policy {
    |_:Powers,tr:Transcript|if tr.len()==0 {Some(Command::Target(initial()))}else{None}
}
pub open spec fn observer(i:nat,v:Vote)->e::Observer {
    |names:Powers,tr:Transcript|tr.len()==1 && tr[0].0==Command::Target(initial()) &&
        match tr[0].1 {Reply::Answer(pair)=>v(i,names,pair),Reply::Filtered=>false}
}
pub open spec fn experiment(base:Population,v:Vote)->Population {
    Population{t:1,s:0,p:|i:nat|policy(i),test:|i:nat|observer(i,v),mode:e::Mode::Primitive,..base}
}
pub open spec fn honest(p:Population,u:nat)->Pair {
    let setup=p.setup(u);let shared=(setup.group.encode)(setup.group.shared(setup.keys));
    e::full(p.h,initial(),shared)
}
pub open spec fn words(d:nat)->Pair {k::pair(k::deck(1,d),0)}
pub open spec fn mark(p:Population,v:Vote,is_real:bool,i:nat,u:nat,d:nat)->nat {
    let names=p.setup(u).public().names;let pair=if is_real{honest(p,u)}else{words(d)};
    if v(i,names,pair) {(p.weight)(i)}else{0}
}
pub open spec fn by_key(p:Population,v:Vote,is_real:bool,i:nat)->nat {
    finite::sum(p.samples*p.samples,|u:nat|finite::sum(k::space(1),|d:nat|mark(p,v,is_real,i,u,d)))
}
pub open spec fn count(p:Population,v:Vote,is_real:bool)->nat {
    finite::sum(p.contexts,|i:nat|by_key(p,v,is_real,i))
}
pub proof fn point(base:Population,v:Vote,i:nat,u:nat,d:nat,is_real:bool)
    ensures ({
        let p=experiment(base,v);let w=if is_real{Game::Real}else{Game::Ideal};
        &&& p.mark(i,u,w,d)==mark(p,v,is_real,i,u,d)
    })
{
    let p=experiment(base,v);let s=p.setup(u);
    let g=if is_real{Game::Real}else{Game::Ideal};
    let deck=k::deck(1,d);let result=if is_real{honest(p,u)}else{words(d)};
    reveal_with_fuel(e::PublicGame::run,2);
    assert(s.transcript(p.h,deck,g,policy(i)) =~= seq![(Command::Target(initial()),Reply::Answer(result))]);
}
pub proof fn equal(n:nat,f:spec_fn(nat)->nat,g:spec_fn(nat)->nat)
    requires forall|i:nat|i<n ==> #[trigger] f(i)==g(i),
    ensures finite::sum(n,f)==finite::sum(n,g),decreases n,
{if n>0 {equal((n-1) as nat,f,g);assert(f((n-1) as nat)==g((n-1) as nat));}}
pub proof fn endpoint(base:Population,v:Vote,is_real:bool)
    ensures ({
        let p=experiment(base,v);p.votes(if is_real{Game::Real}else{Game::Ideal})==count(p,v,is_real)
    })
{
    let p=experiment(base,v);let g=if is_real{Game::Real}else{Game::Ideal};
    let a=|i:nat|p.by_key(i,g);let b=|i:nat|by_key(p,v,is_real,i);
    assert forall|i:nat|i<p.contexts implies #[trigger] a(i)==b(i) by {
        let left=|u:nat|finite::sum(k::space(1),|d:nat|p.mark(i,u,g,d));
        let right=|u:nat|finite::sum(k::space(1),|d:nat|mark(p,v,is_real,i,u,d));
        assert forall|u:nat|u<p.samples*p.samples implies #[trigger] left(u)==right(u) by {
            assert forall|d:nat|d<k::space(1) implies #[trigger] p.mark(i,u,g,d)==mark(p,v,is_real,i,u,d)
                by {point(base,v,i,u,d,is_real);}
            equal(k::space(1),|d:nat|p.mark(i,u,g,d),|d:nat|mark(p,v,is_real,i,u,d));
        }
        equal(p.samples*p.samples,left,right);
    }
    equal(p.contexts,a,b);
}
// Invertible coordinates of the ideal tape: every prescribed pair has exactly
// one ticket for each assignment of the two unused words, for any public powers.
pub open spec fn coords(d:nat)->Seq<Bytes> {
    Seq::new(4,|i:int|k::word(k::deck(1,d),i as nat))
}
pub open spec fn encode(words:Seq<Bytes>)->nat {finite::rank(k::joined(words))}
pub proof fn ticket(d:nat)
    requires d<k::space(1),
    ensures encode(coords(d))==d,words(d)==(coords(d)[2],coords(d)[3]),
        forall|i:int|0<=i<4 ==> (#[trigger] coords(d)[i]).len()==32,
{
    finite::rank_roundtrip(d,128);k::reverse_coordinates(k::deck(1,d),4);
}
pub proof fn coordinates(xs:Seq<Bytes>)
    requires xs.len()==4,forall|i:int|0<=i<4 ==> (#[trigger] xs[i]).len()==32,
    ensures encode(xs)<k::space(1),coords(encode(xs))==xs,words(encode(xs))==(xs[2],xs[3]),
{
    finite::byte_roundtrip(k::joined(xs));
    assert(coords(encode(xs)) =~= xs) by {
        assert forall|i:int|0<=i<4 implies #[trigger] coords(encode(xs))[i]==xs[i] by {k::coordinates(xs,i as nat);}
    }
}
pub proof fn reduction(base:Population,v:Vote)
    requires experiment(base,v).represented(),
    ensures ({
        let p=experiment(base,v);
        k::gap(count(p,v,true),count(p,v,false))<=p.residual()
            +k::gap(p.votes(Game::ExpandReal(0)),p.votes(Game::ExpandRF(0)))
    })
{
    hide(Population::votes);hide(count);
    let p=experiment(base,v);endpoint(base,v,true);endpoint(base,v,false);p.complete();
    reveal_with_fuel(finite::sum,2);
}
pub proof fn noise<P:crate::noise::Primitives>(p:Population,u:nat)
    requires p.h==(|k:Bytes,x:Bytes|crate::noise::hmac_model::<P>(k,x)),
    ensures ({
        let setup=p.setup(u);let z=(setup.group.encode)(setup.group.shared(setup.keys));
        honest(p,u)==(crate::noise::hkdf_first::<P>(initial()@,z),crate::noise::hkdf_second::<P>(initial()@,z))
    }),
{e::source::<P>(initial(),(p.group.encode)(p.group.shared(p.setup(u).keys)),Seq::empty());}
}
