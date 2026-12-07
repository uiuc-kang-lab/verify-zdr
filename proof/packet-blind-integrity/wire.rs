use vstd::prelude::*;
use crate::blind::{Candidate,size};
use crate::wire_source as src;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod,lemma_fundamental_div_mod_converse_mod};

verus! {

pub open spec fn modulus()->nat { 18446744073709551616nat*18446744073709551616nat }
pub proof fn width() ensures size(256,16)==modulus() {
    assert(size(256,16)==18446744073709551616nat*18446744073709551616nat) by(compute_only);
}

pub proof fn base_positive(n:nat) ensures size(256,n)>0 decreases n {
    if n>0 { base_positive((n-1) as nat); }
}

pub proof fn value(x:nat,n:nat)
    ensures src::le(src::digits(x,n))==x%size(256,n), decreases n {
    if n>0 {
        let tail=(n-1) as nat;
        let k=size(256,tail);
        base_positive(tail);
        let digits=src::digits(x,n);
        assert(digits.skip(1)=~=src::digits(x/256,tail));
        assert(digits.first()==(x%256) as u8);
        value(x/256,tail);
        let b=x%256; let j=x/256; let r=j%k; let q=j/k;
        lemma_fundamental_div_mod(x as int,256); lemma_fundamental_div_mod(j as int,k as int);
        assert(x==(256*k)*q+(256*r+b) && 256*r+b<256*k)
            by(nonlinear_arith) requires x==256*j+b,j==k*q+r,b<256,r<k;
        lemma_fundamental_div_mod_converse_mod(x as int,(256*k) as int,q as int,(256*r+b) as int);
    }
}

pub proof fn inject(a:Seq<u8>,b:Seq<u8>)
    requires a.len()==b.len(),src::le(a)==src::le(b),
    ensures a==b, decreases a.len() {
    if a.len()>0 {
        let x=a.first() as nat; let y=b.first() as nat;
        let u=src::le(a.skip(1)); let v=src::le(b.skip(1));
        assert(x+256*u==y+256*v);
        assert(x==y && u==v) by(nonlinear_arith) requires x<256,y<256,x+256*u==y+256*v;
        inject(a.skip(1),b.skip(1));
        assert(seq![a.first()]+a.skip(1)=~=a); assert(seq![b.first()]+b.skip(1)=~=b);
    } else { assert(a=~=b); }
}

pub proof fn canonical(s:Seq<u8>)
    ensures src::le(s)<size(256,s.len()),src::digits(src::le(s),s.len())==s,
    decreases s.len() {
    if s.len()>0 {
        let t=s.skip(1);canonical(t);
        assert(src::le(s)<256*size(256,t.len())) by(nonlinear_arith)
            requires src::le(t)<size(256,t.len()),src::le(s)==256*src::le(t)+s.first() as nat;
    }
    value(src::le(s),s.len());src::size_of_digits(src::le(s),s.len());
    base_positive(s.len());
    vstd::arithmetic::div_mod::lemma_small_mod(src::le(s),size(256,s.len()));
    inject(src::digits(src::le(s),s.len()),s);
}

pub open spec fn parsed(nonce:nat,ad:Seq<u8>,wire:Seq<u8>)->Candidate {
    let cut=wire.len() as int-16;
    if wire.len()<16 { Candidate{nonce,text:Seq::empty(),ad,tag:None} }
    else { Candidate{nonce,text:wire.take(cut),ad,tag:Some(src::le(wire.skip(cut)))} }
}

pub open spec fn offset(key:Seq<u8>,body:Seq<u8>)->nat {
    let first=src::block(key,0);
    let r=(src::le(first.take(16)) as u128) & 0x0ffffffc0ffffffc0ffffffc0fffffffu128;
    let input=src::mac_input(body);
    src::accumulator(r as nat,input,input.len()/16)
}
pub open spec fn pad(key:Seq<u8>)->nat {
    src::le(src::block(key,0).subrange(16,32))
}

// Join directly to the frozen numerical first-transport open on complete wires.
// It uses nonce zero and empty AD; generic handshake offsets come from RFC 8439.
pub proof fn source_open(key:Seq<u8>,wire:Seq<u8>)
    ensures src::open(key,wire).is_some()==crate::blind::accepts(modulus(),seq![pad(key)],
        |c:Candidate|offset(key,c.text),parsed(0,Seq::empty(),wire)) {
    if wire.len()>=16 {
        let cut=wire.len() as int-16; let body=wire.take(cut); let tag=wire.skip(cut);
        let x=offset(key,body)+pad(key);
        let expected=src::digits(x,16);
        reveal(src::tag);
        assert(src::tag(key,body)==expected);
        src::size_of_digits(x,16); width(); value(x,16);
        if src::le(tag)==src::le(expected) { inject(tag,expected); }
    }
}
}
