use vstd::prelude::*;
use crate::blind::*;
use crate::reduction::*;
use crate::wire_source as src;
use crate::wire::{modulus,pad,offset};
verus! {

pub open spec fn fill(n:nat)->Seq<u8> { Seq::new(((16-n%16)%16) as nat,|_:int|0u8) }
pub open spec fn input(c:Candidate)->Seq<u8> {
    c.ad+fill(c.ad.len())+c.text+fill(c.text.len())+src::digits(c.ad.len(),8)+src::digits(c.text.len(),8)
}
pub open spec fn mac(c:Candidate,r:nat)->nat {
    let bytes=input(c); let clamped=(r as u128) & 0x0ffffffc0ffffffc0ffffffc0fffffffu128;
    src::accumulator(clamped as nat,bytes,bytes.len()/16)
}
pub proof fn chunks(c:Candidate)
    ensures input(c).len()==16*((c.ad.len()+15)/16+(c.text.len()+15)/16+1) {
    src::size_of_digits(c.ad.len(),8); src::size_of_digits(c.text.len(),8);
    assert(c.ad.len()+fill(c.ad.len()).len()==16*((c.ad.len()+15)/16)) by(nonlinear_arith)
        requires fill(c.ad.len()).len()==(16-c.ad.len()%16)%16;
    assert(c.text.len()+fill(c.text.len()).len()==16*((c.text.len()+15)/16)) by(nonlinear_arith)
        requires fill(c.text.len()).len()==(16-c.text.len()%16)%16;
}
pub proof fn agrees(key:Seq<u8>,c:Candidate)
    requires c.ad.len()==0,
    ensures mac(c,src::le(src::block(key,0).take(16)))==offset(key,c.text) {
    assert(c.ad=~=Seq::<u8>::empty());
    assert(fill(0)=~=Seq::<u8>::empty());
    assert(src::digits(0,8)==seq![0u8,0,0,0,0,0,0,0]) by(compute_only);
    assert(src::digits(0,8)=~=Seq::new(8,|_:int|0u8));
    assert(input(c)=~=src::mac_input(c.text));
}

// Only the active nonce's two halves enter a test. The observer is initialized
// once from independent coins, identically in both oracle experiments.
pub struct Block {pub r:nat,pub s:nat}
pub type Blocks=spec_fn(nat,nat)->Block;
pub struct Public {pub observer:Observer,pub terminal:End}
pub type Setup=spec_fn(nat)->Public;
pub type Suffix=spec_fn(nat,nat,Seq<nat>,Seq<bool>,Candidate)->bool;
pub open spec fn keyed(n:nat,kcount:nat,i:nat,setup:Setup,blocks:Blocks,suffix:Suffix)->Instance {
    let k=i%kcount; let coins=i/kcount; let pub_state=setup(coins);
    Instance{observer:pub_state.observer,history:Seq::empty(),
        offset:|c:Candidate|mac(c,blocks(k,c.nonce).r),
        pads:Seq::new(n,|j:int|blocks(k,j as nat).s),
        after:|s:Seq<nat>,history:Seq<bool>,c:Candidate|suffix(coins,k,s,history,c),
        terminal:pub_state.terminal}
}
pub open spec fn random(rcount:nat,i:nat,setup:Setup,first:spec_fn(nat,nat)->nat)->Frozen {
    let r=i%rcount; let coins=i/rcount;
    Frozen{observer:setup(coins).observer,history:Seq::empty(),h:|c:Candidate|mac(c,first(r,c.nonce))}
}
pub open spec fn ideal_test(n:nat,q:nat,z:Frozen)->nat {
    let test=|s:Seq<nat>| if run(modulus(),s,z.h,z.observer,z.history,q).0 { 1nat } else { 0nat };
    mass(modulus(),n,Seq::empty(),test)
}
pub proof fn same_tester(n:nat,q:nat,z:Frozen)
    ensures ideal_test(n,q,z)==branch_hits(modulus(),n,q,z) {
    let a=|s:Seq<nat>| if run(modulus(),s,z.h,z.observer,z.history,q).0 { 1nat } else { 0nat };
    let b=changed(modulus(),z.h,z.observer,z.history,q,|_,_,_|true,|_|false);
    assert(a=~=b) by {
        assert forall|s:Seq<nat>| #[trigger] a(s)==b(s) by {
            first_success(modulus(),s,z.h,z.observer,z.history,q,|_,_,_|true,|_|false);
        }
    }
}

// first enumerates uniform first halves for an ideal random function, one
// row per whole table. Every fixed first-half law enjoys the pad bound.
// Keyed blocks are actual ChaCha block zero when applying this specialization.
pub proof fn packet(n:nat,q:nat,coins:nat,kcount:nat,rcount:nat,setup:Setup,blocks:Blocks,
    first:spec_fn(nat,nat)->nat,suffix:Suffix,t:nat,den:nat)
    requires coins>0,kcount>0,rcount>0,den>0,
        ({
            let K=coins*kcount; let I=coins*rcount*size(modulus(),n);
            let kh=sum(K,|i:nat|successful(modulus(),q,keyed(n,kcount,i,setup,blocks,suffix)));
            let ih=sum(coins*rcount,|i:nat|ideal_test(n,q,random(rcount,i,setup,first)));
            den*I*kh <= den*K*ih + t*K*I
        }),
    ensures ({
        let K=coins*kcount;
        let a=sum(K,|i:nat|local_vote(modulus(),q,keyed(n,kcount,i,setup,blocks,suffix),true));
        let b=sum(K,|i:nat|local_vote(modulus(),q,keyed(n,kcount,i,setup,blocks,suffix),false));
        den*modulus()*a <= den*modulus()*b+(modulus()*t+den*q)*K &&
        den*modulus()*b <= den*modulus()*a+(modulus()*t+den*q)*K
    }) {
    let ks=|i:nat|keyed(n,kcount,i,setup,blocks,suffix);
    let zs=|i:nat|random(rcount,i,setup,first);
    let a=|i:nat|ideal_test(n,q,zs(i));
    let b=|i:nat|branch_hits(modulus(),n,q,zs(i));
    assert(a=~=b) by { assert forall|i:nat| #[trigger] a(i)==b(i) by {same_tester(n,q,zs(i));} }
    assert(coins*kcount>0 && coins*rcount>0) by(nonlinear_arith) requires coins>0,kcount>0,rcount>0;
    assert((|i:nat|successful(modulus(),q,ks(i)))=~=(|i:nat|successful(modulus(),q,keyed(n,kcount,i,setup,blocks,suffix))));
    assert(a=~=(|i:nat|ideal_test(n,q,random(rcount,i,setup,first))));
    assert((|i:nat|local_vote(modulus(),q,ks(i),true))=~=(|i:nat|local_vote(modulus(),q,keyed(n,kcount,i,setup,blocks,suffix),true)));
    assert((|i:nat|local_vote(modulus(),q,ks(i),false))=~=(|i:nat|local_vote(modulus(),q,keyed(n,kcount,i,setup,blocks,suffix),false)));
    transfer(modulus(),n,q,coins*kcount,coins*rcount,ks,zs,t,den);
}

pub open spec fn scalar_space()->nat { 4294967296 }
pub open spec fn nonces()->nat { 79228162514264337593543950336 }
pub open spec fn keys()->nat { modulus()*modulus() }
pub open spec fn initial(key:Seq<u8>,nonce:nat)->Seq<u32> {
    let u=scalar_space();
    src::initial(key,0).take(13)+seq![(nonce%u) as u32,((nonce/u)%u) as u32,((nonce/u/u)%u) as u32]
}
pub proof fn nonce_binding(key:Seq<u8>,nonce:nat)
    requires nonce<nonces(),
    ensures initial(key,nonce)[12]==0,
        initial(key,nonce)[13] as nat+scalar_space()*initial(key,nonce)[14] as nat
            +scalar_space()*scalar_space()*initial(key,nonce)[15] as nat==nonce {
    let u=scalar_space();
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(nonce as int,u as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod((nonce/u) as int,u as int);
    assert(nonce/u/u<u) by(nonlinear_arith) requires nonce<nonces(), nonces()==u*u*u, u==4294967296;
    vstd::arithmetic::div_mod::lemma_small_mod(nonce/u/u,u);
}
pub open spec fn chacha(key:Seq<u8>,nonce:nat)->Seq<u8> {
    let start=initial(key,nonce);
    let permuted=src::rounds(start,10);
    Seq::new(64,|i:int|{
        let w=permuted[i/4].wrapping_add(start[i/4]);
        (w>>(8*(i%4)) as u32) as u8
    })
}
pub open spec fn parts(key:nat,nonce:nat)->Block {
    let bytes=chacha(src::digits(key,32),nonce);
    Block{r:src::le(bytes.take(16)),s:src::le(bytes.subrange(16,32))}
}
pub open spec fn ideal_word(ticket:nat,nonce:nat)->nat {
    crate::radix::digit(modulus(),ticket,nonce)
}
pub open spec fn keyed_blocks()->Blocks { |k:nat,n:nat|parts(k,n) }
pub open spec fn ideal_first()->spec_fn(nat,nat)->nat { |t:nat,n:nat|ideal_word(t,n) }
pub proof fn zero(key:Seq<u8>)
    ensures chacha(key,0)==src::block(key,0) {
    src::block_zero_equation(key);
    let start=src::initial(key,0);
    assert(start.take(13)+seq![0u32,0,0]=~=start);
    assert(chacha(key,0)=~=src::block(key,0));
}

pub proof fn key_domain(k:nat,key:Seq<u8>)
    requires k<keys(),key.len()==32,
    ensures src::le(src::digits(k,32))==k,src::le(key)<keys(),src::digits(src::le(key),32)==key,
        parts(k,0).s==pad(src::digits(k,32)) {
    assert(size(256,32)==keys()) by(compute_only);
    vstd::arithmetic::div_mod::lemma_small_mod(k,keys());
    crate::wire::value(k,32); crate::wire::canonical(key); zero(src::digits(k,32));
}
// The single remaining advantage is the difference in the acceptance of the
// same stopped tester between a uniform 32-byte key and an ideal random
// 32-byte block-zero prefix at each of the 2^96 nonce points. An ideal table
// draws the first halves by radix enumeration and the second halves by mass.
pub proof fn chacha_packet(q:nat,coins:nat,setup:Setup,suffix:Suffix,t:nat,den:nat)
    requires coins>0,den>0,
        ({
            let n=nonces(); let rcount=size(modulus(),n);
            let K=coins*keys(); let I=coins*rcount*rcount;
            let kh=sum(K,|i:nat|successful(modulus(),q,keyed(n,keys(),i,setup,keyed_blocks(),suffix)));
            let ih=sum(coins*rcount,|i:nat|ideal_test(n,q,random(rcount,i,setup,ideal_first())));
            den*I*kh<=den*K*ih+t*K*I
        }),
    ensures ({
        let K=coins*keys(); let n=nonces();
        let a=sum(K,|i:nat|local_vote(modulus(),q,keyed(n,keys(),i,setup,keyed_blocks(),suffix),true));
        let b=sum(K,|i:nat|local_vote(modulus(),q,keyed(n,keys(),i,setup,keyed_blocks(),suffix),false));
        den*modulus()*a <= den*modulus()*b+(modulus()*t+den*q)*K &&
        den*modulus()*b <= den*modulus()*a+(modulus()*t+den*q)*K
    }) {
    positive(modulus(),nonces());
    packet(nonces(),q,coins,keys(),size(modulus(),nonces()),setup,keyed_blocks(),ideal_first(),suffix,t,den);
}

// A direct specialization of the numerical transport open to this same tester.
pub proof fn ordinary(key:Seq<u8>,wire:Seq<u8>)
    ensures src::open(key,wire).is_some()==accepts(modulus(),seq![pad(key)],
        |c:Candidate|mac(c,src::le(src::block(key,0).take(16))),crate::wire::parsed(0,Seq::empty(),wire)) {
    let c=crate::wire::parsed(0,Seq::empty(),wire);
    crate::wire::source_open(key,wire); agrees(key,c);
}
}
