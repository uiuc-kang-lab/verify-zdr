use vstd::prelude::*;
use crate::{finite,noise};
use crate::noise::Secret;
verus! {
pub type Bytes = Seq<u8>;
pub type Pair = (Bytes,Bytes);
pub type Hmac = spec_fn(Bytes,Bytes)->Bytes;
pub type Oracle = spec_fn(Bytes)->Bytes;
pub type Salt = spec_fn(nat,Bytes)->Bytes;
pub type Fresh = spec_fn(nat,Bytes)->Pair;
pub type History = Seq<(Bytes,Pair)>;
pub type Policy = spec_fn(History)->Option<Bytes>;
pub type Choose = spec_fn(nat)->Policy;
pub type Test = spec_fn(nat,History)->bool;

pub open spec fn one()->Bytes {seq![1u8]}
pub open spec fn expand(h:Oracle)->Pair {
    let first=h(one());(first,h(first.push(2u8)))
}
pub open spec fn keyed(h:Hmac,k:Bytes)->Oracle {|m:Bytes| h(k,m)}
pub open spec fn extract(h:Hmac,oracle:Salt)->Fresh {
    |i:nat,x:Bytes|expand(keyed(h,oracle(i,x)))
}
pub proof fn source<P:noise::Primitives>(ck:Bytes,x:Bytes)
    ensures ({
        let h=|k:Bytes,m:Bytes|noise::hmac_model::<P>(k,m);
        extract(h,|_i:nat,m:Bytes|h(ck,m))(0,x)==(noise::hkdf_first::<P>(ck,x),noise::hkdf_second::<P>(ck,x))
    }),
{}
pub fn source_call<P:noise::Primitives>(p:&mut P,ck:&P::Secret,input:&[u8])->(out:(P::Secret,P::Secret))
    ensures ({
        let h=|k:Bytes,m:Bytes|noise::hmac_model::<P>(k,m);
        let v=extract(h,|_:nat,x:Bytes|h(ck.view(),x))(0,input@);
        &&& out.0.view()==v.0 && out.1.view()==v.1
        &&& out.0.view().len()==32 && out.1.view().len()==32
    })
{
    let out=noise::hkdf(p,ck,input);
    proof {source::<P>(ck.view(),input@);} out
}
// Reuse an answered result on an identical input. The counter passed to fresh
// is the number of *distinct*, previously answered inputs in this local game.
pub open spec fn lookup(cache:History,x:Bytes)->Option<Pair> decreases cache.len() {
    if cache.len()==0 {None} else if cache.last().0==x {Some(cache.last().1)} else {lookup(cache.drop_last(),x)}
}
pub open spec fn run(p:Policy,f:Fresh,h:History,cache:History,n:nat)->History decreases n {
    if n==0 {h} else {match p(h) {
        None=>h,Some(x)=>match lookup(cache,x) {
            Some(r)=>run(p,f,h.push((x,r)),cache,(n-1) as nat),
            None=>{let r=f(cache.len(),x);run(p,f,h.push((x,r)),cache.push((x,r)),(n-1) as nat)}
        }
    }}
}
pub proof fn repeat(p:Policy,f:Fresh,h:History,c:History,x:Bytes,r:Pair)
    requires p(h)==Some(x),lookup(c,x)==Some(r),
    ensures run(p,f,h,c,1)==h.push((x,r))
{reveal_with_fuel(run,2);}
pub proof fn agrees(p:Policy,f:Fresh,g:Fresh,h:History,c:History,n:nat,q:nat)
    requires c.len()+n<=q, forall|i:nat,x:Bytes| i<q ==> #[trigger] f(i,x)==g(i,x),
    ensures run(p,f,h,c,n)==run(p,g,h,c,n), decreases n,
{
    if n>0 {if let Some(x)=p(h) {
        match lookup(c,x) {
            Some(r)=>agrees(p,f,g,h.push((x,r)),c,(n-1) as nat,q),
            None=>{let r=f(c.len(),x);agrees(p,f,g,h.push((x,r)),c.push((x,r)),(n-1) as nat,q);}
        }
    }}
}
// A ticket is one complete independent uniform byte string. Slot i uses
// disjoint 32-byte words for its extract reply, first output and second output.
pub open spec fn bytes_needed(q:nat)->nat {32*(1+3*q)}
pub open spec fn space(q:nat)->nat {finite::power(256,bytes_needed(q))}
pub open spec fn deck(q:nat,t:nat)->Bytes {finite::bytes(t,bytes_needed(q))}
pub open spec fn word(d:Bytes,i:nat)->Bytes {d.subrange((32*i) as int,(32*(i+1)) as int)}
pub open spec fn salt(d:Bytes,i:nat)->Bytes {word(d,1+3*i)}
pub open spec fn pair(d:Bytes,i:nat)->Pair {(word(d,2+3*i),word(d,3+3*i))}
pub proof fn ticket(q:nat,t:nat,d:Bytes)
    requires t<space(q),d.len()==bytes_needed(q),
    ensures deck(q,t).len()==bytes_needed(q),finite::rank(deck(q,t))==t,
            finite::rank(d)<space(q),deck(q,finite::rank(d))==d
{
    finite::rank_roundtrip(t,bytes_needed(q));finite::byte_roundtrip(d);
}
// Any assignment of 32-byte words to the slots has a unique table ticket.
pub open spec fn joined(ds:Seq<Bytes>)->Bytes {
    Seq::new(32*ds.len(),|j:int|ds[j/32][j%32])
}
pub proof fn coordinates(ds:Seq<Bytes>,i:nat)
    requires i<ds.len(),forall|j:int|0<=j<ds.len() ==> (#[trigger] ds[j]).len()==32,
    ensures word(joined(ds),i)==ds[i as int]
{
    assert(word(joined(ds),i)=~=ds[i as int]) by {
        assert forall|k:int|0<=k<32 implies word(joined(ds),i)[k]==#[trigger] ds[i as int][k] by {
            assert((32*i+k)/32==i && (32*i+k)%32==k) by(nonlinear_arith) requires 0<=k<32;
        }
    }
}
pub proof fn reverse_coordinates(d:Bytes,n:nat)
    requires d.len()==32*n,
    ensures joined(Seq::new(n,|i:int|word(d,i as nat)))==d
{
    let ds=Seq::new(n,|i:int|word(d,i as nat));
    assert(joined(ds)=~=d) by {
        assert forall|i:int|0<=i<d.len() implies #[trigger] joined(ds)[i]==d[i] by {
            assert(0<=i/32<n && i==32*(i/32)+i%32 && 0<=i%32<32) by(nonlinear_arith)
                requires 0<=i<32*n;
        }
    }
}
pub open spec fn local(h:Hmac,d:Bytes,i:nat)->Pair {expand(keyed(h,salt(d,i)))}
pub open spec fn hybrid(h:Hmac,d:Bytes,k:nat)->Fresh {
    |i:nat,_:Bytes|if i<k {pair(d,i)} else {local(h,d,i)}
}
// The challenge is available only at slot k. Its key is never supplied
// to the tester. Earlier slots use the random pairs; later slots use fresh PRKs.
pub open spec fn expand_tester(h:Hmac,d:Bytes,k:nat,o:Oracle)->Fresh {
    |i:nat,_:Bytes|if i<k {pair(d,i)} else if i==k {expand(o)} else {local(h,d,i)}
}
pub open spec fn ideal_challenge(u:Pair)->Oracle {
    |m:Bytes|if m==one() {u.0} else if m==u.0.push(2u8) {u.1} else {Seq::empty()}
}
pub proof fn two_distinct(u:Pair)
    requires u.0.len()==32,
    ensures one()!=u.0.push(2u8),expand(ideal_challenge(u))==u,
{
    assert(one().len()==1 && u.0.push(2u8).len()==33);
}
pub enum Game { Real, ExtractReal, ExtractRF, Hybrid(nat), ExpandReal(nat), ExpandRF(nat), Ideal }
pub open spec fn command(h:Hmac,d:Bytes,g:Game)->Fresh {
    match g {
        Game::Real=>|_:nat,x:Bytes|expand(keyed(h,h(word(d,0),x))),
        Game::ExtractReal=>extract(h,|_:nat,x:Bytes|h(word(d,0),x)),
        Game::ExtractRF=>extract(h,|i:nat,_:Bytes|salt(d,i)),
        Game::Hybrid(k)=>hybrid(h,d,k),
        Game::ExpandReal(k)=>expand_tester(h,d,k,keyed(h,salt(d,k))),
        Game::ExpandRF(k)=>expand_tester(h,d,k,ideal_challenge(pair(d,k))),
        Game::Ideal=>|i:nat,_:Bytes|pair(d,i),
    }
}
pub open spec fn view(h:Hmac,d:Bytes,g:Game,p:Policy,q:nat)->History {
    run(p,command(h,d,g),Seq::empty(),Seq::empty(),q)
}
pub proof fn coupling(h:Hmac,d:Bytes,p:Policy,q:nat,k:nat)
    requires d.len()==bytes_needed(q),
    ensures view(h,d,Game::Real,p,q)==view(h,d,Game::ExtractReal,p,q),
            view(h,d,Game::ExtractRF,p,q)==view(h,d,Game::Hybrid(0),p,q),
            view(h,d,Game::Hybrid(q),p,q)==view(h,d,Game::Ideal,p,q),
            k<q ==> view(h,d,Game::ExpandReal(k),p,q)==view(h,d,Game::Hybrid(k),p,q),
            k<q ==> view(h,d,Game::ExpandRF(k),p,q)==view(h,d,Game::Hybrid(k+1),p,q),
{
    let e=Seq::empty(); let g=|s:Game|command(h,d,s);
    agrees(p,g(Game::Real),g(Game::ExtractReal),e,e,q,q);
    agrees(p,g(Game::ExtractRF),g(Game::Hybrid(0)),e,e,q,q);
    agrees(p,g(Game::Ideal),g(Game::Hybrid(q)),e,e,q,q);
    if k<q {
        let u=pair(d,k);assert(u.0.len()==32);two_distinct(u);
        agrees(p,g(Game::ExpandReal(k)),g(Game::Hybrid(k)),e,e,q,q);
        agrees(p,g(Game::ExpandRF(k)),g(Game::Hybrid(k+1)),e,e,q,q);
    }
}
pub enum Edge { Outer, ExtractEnd, IdealEnd, ExpandStart(nat), ExpandEnd(nat) }
pub open spec fn ends(e:Edge,q:nat)->(Game,Game) {
    match e {
        Edge::Outer=>(Game::Real,Game::ExtractReal),
        Edge::ExtractEnd=>(Game::ExtractRF,Game::Hybrid(0)),
        Edge::IdealEnd=>(Game::Hybrid(q),Game::Ideal),
        Edge::ExpandStart(k)=>(Game::ExpandReal(k),Game::Hybrid(k)),
        Edge::ExpandEnd(k)=>(Game::ExpandRF(k),Game::Hybrid(k+1)),
    }
}
pub open spec fn proper(e:Edge,q:nat)->bool {
    match e {Edge::ExpandStart(k)|Edge::ExpandEnd(k)=>k<q,_=>true}
}
pub open spec fn mark(q:nat,h:Hmac,p:Choose,test:Test,g:Game,c:nat,t:nat)->nat {
    if test(c,view(h,deck(q,t),g,p(c),q)) {1nat} else {0nat}
}
pub open spec fn inside(q:nat,h:Hmac,p:Choose,test:Test,g:Game,c:nat)->nat {
    finite::sum(space(q),|t:nat|mark(q,h,p,test,g,c,t))
}
pub open spec fn votes(q:nat,h:Hmac,p:Choose,test:Test,contexts:nat,g:Game)->nat {
    finite::sum(contexts,|c:nat|inside(q,h,p,test,g,c))
}
proof fn sum_equal(n:nat,f:spec_fn(nat)->nat,g:spec_fn(nat)->nat)
    requires forall|i:nat|i<n ==> #[trigger] f(i)==g(i),
    ensures finite::sum(n,f)==finite::sum(n,g), decreases n,
{
    if n>0 {sum_equal((n-1) as nat,f,g);assert(f((n-1) as nat)==g((n-1) as nat));}
}
pub proof fn lift(q:nat,h:Hmac,p:Choose,test:Test,cnt:nat,e:Edge)
    requires proper(e,q),
    ensures votes(q,h,p,test,cnt,ends(e,q).0)==votes(q,h,p,test,cnt,ends(e,q).1)
{
    hide(view);hide(finite::sum);hide(deck);
    let (a,b)=ends(e,q);
    let fa=|c:nat|inside(q,h,p,test,a,c); let fb=|c:nat|inside(q,h,p,test,b,c);
    assert forall|c:nat|c<cnt implies #[trigger] fa(c)==fb(c) by {
        let f=|t:nat|mark(q,h,p,test,a,c,t);let g=|t:nat|mark(q,h,p,test,b,c,t);
        assert forall|t:nat|t<space(q) implies #[trigger] f(t)==g(t) by {
            reveal(deck);finite::rank_roundtrip(t,bytes_needed(q));
            let k=match e {Edge::ExpandStart(k)|Edge::ExpandEnd(k)=>k,_=>0nat};
            coupling(h,deck(q,t),p(c),q,k);
        }
        sum_equal(space(q),f,g);
    }
    sum_equal(cnt,fa,fb);
}
pub open spec fn gap(a:nat,b:nat)->nat {if a>=b {(a-b) as nat} else {(b-a) as nat}}
pub open spec fn expansions(s:spec_fn(Game)->nat,j:nat)->nat {
    finite::sum(j,|k:nat|gap(s(Game::ExpandReal(k)),s(Game::ExpandRF(k))))
}
proof fn chain(q:nat,h:Hmac,p:Choose,test:Test,cnt:nat,j:nat)
    requires j<=q,
    ensures ({let s=|g:Game|votes(q,h,p,test,cnt,g);
        gap(s(Game::Hybrid(0)),s(Game::Hybrid(j)))<=expansions(s,j)}),
    decreases j,
{
    hide(votes);
    if j>0 {
        let k=(j-1) as nat;chain(q,h,p,test,cnt,k);
        lift(q,h,p,test,cnt,Edge::ExpandStart(k));lift(q,h,p,test,cnt,Edge::ExpandEnd(k));
    }
}
pub proof fn complete(q:nat,h:Hmac,p:Choose,test:Test,cnt:nat)
    ensures ({let s=|g:Game|votes(q,h,p,test,cnt,g);
        gap(s(Game::Real),s(Game::Ideal))<=gap(s(Game::ExtractReal),s(Game::ExtractRF))+expansions(s,q)}),
{
    hide(votes);
    lift(q,h,p,test,cnt,Edge::Outer);lift(q,h,p,test,cnt,Edge::ExtractEnd);
    lift(q,h,p,test,cnt,Edge::IdealEnd);chain(q,h,p,test,cnt,q);
}
}
