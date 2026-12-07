use vstd::prelude::*;
use crate::{observer as o,wire_source as src};
use crate::blind::Candidate;
verus! {
// One table supplies both authentication and payload blocks for this local key.
pub type Table=spec_fn(nat,u32)->[u8;64];
pub type Point=(nat,u32);
pub open spec fn blocks64(n:nat)->nat {(n+63)/64}
pub open spec fn provider_max()->nat {274877906879}
pub open spec fn points(nonce:nat,n:nat)->Seq<Point> {
    Seq::new(blocks64(n),|i:int| (nonce,(1+i) as u32))
}
pub open spec fn cipher(b:Table,x:o::Query)->Seq<u8> {
    Seq::new(x.plaintext.len(),|i:int| x.plaintext[i]^b(x.nonce,(1+i/64) as u32)[i%64])
}
pub open spec fn auth(b:Table,n:nat,a:Seq<u8>,c:Seq<u8>)->nat {
    let key=b(n,0)@; let r=src::le(key.take(16)); let s=src::le(key.subrange(16,32));
    (crate::primitive::mac(Candidate{nonce:n,ad:a,text:c,tag:None},r)+s)%crate::wire::modulus()
}
pub open spec fn stream(b:Table)->o::Stream {|x:o::Query|cipher(b,x)}
pub open spec fn tag(b:Table)->o::Tag {|n:nat,a:Seq<u8>,c:Seq<u8>|auth(b,n,a,c)}
#[verifier::opaque]
pub open spec fn real_block(key:Seq<u8>,nonce:nat,counter:u32)->Seq<u8> {
    let s=crate::primitive::initial(key,nonce).update(12,counter);
    let f=src::rounds(s,10);
    Seq::new(64,|i:int| {
        let w=f[i/4].wrapping_add(s[i/4]);(w>>(8*(i%4)) as u32) as u8
    })
}
pub proof fn counter_zero(key:Seq<u8>,nonce:nat)
    ensures real_block(key,nonce,0)==crate::primitive::chacha(key,nonce) {
    reveal(real_block);let s=crate::primitive::initial(key,nonce);
    assert(s[12]==0);
    assert(s.update(12,0)=~=s);
    assert(real_block(key,nonce,0)=~=crate::primitive::chacha(key,nonce));
}
pub trait Oracle {
    spec fn table(&self)->Table;
    spec fn calls(&self)->Seq<Point>;
    fn fetch(&mut self,nonce:u128,counter:u32)->(block:[u8;64])
        requires (nonce as nat)<crate::primitive::nonces(),
        ensures final(self).table()==old(self).table(),final(self).calls()==old(self).calls().push((nonce as nat,counter)),
            block==old(self).table()(nonce as nat,counter);
}
// A real executable adapter. Each ordinary block is requested once and used
// for at most 64 XORs, including a final partial block. It consumes no pad.
#[verifier::loop_isolation(false)]
pub fn payload<B:Oracle>(b:&mut B,nonce:u128,plain:&[u8])->(out:Vec<u8>)
    requires (nonce as nat)<crate::primitive::nonces(),plain.len()<=provider_max(),
    ensures final(b).table()==old(b).table(),final(b).calls()==old(b).calls()+points(nonce as nat,plain.len() as nat),
        out@==cipher(old(b).table(),o::Query{nonce:nonce as nat,ad:Seq::empty(),plaintext:plain@}) {
    let mut out=Vec::<u8>::new();let mut i:usize=0;
    let ghost initial=b.calls();let ghost tab=b.table();
    let ghost input=o::Query{nonce:nonce as nat,ad:Seq::empty(),plaintext:plain@};
    assert(initial+Seq::<Point>::empty()=~=initial);
    assert(points(nonce as nat,0)=~=Seq::<Point>::empty());
    while i<plain.len()
        invariant i<=plain.len(),out.len()==i,b.table()==tab,
            (i==plain.len() || i%64==0),b.calls()==initial+points(nonce as nat,i as nat),
            forall|k:int| 0<=k<i ==> #[trigger] out@[k]==cipher(tab,input)[k],
        decreases plain.len()-i,
    {
        let start=i;let ctr=1+i/64;
        assert(ctr<=4294967295) by(nonlinear_arith) requires
            plain.len()<=274877906879nat,i<plain.len(),ctr==1+i/64;
        let block=b.fetch(nonce,ctr as u32);
        assert(block==tab(nonce as nat,ctr as u32));
        let mut j:usize=0;
        while j<64 && i<plain.len()
            invariant start%64==0,j<=64,start+j==i,i<=plain.len(),out.len()==i,
                b.table()==tab,b.calls()==(initial+points(nonce as nat,start as nat)).push((nonce as nat,ctr as u32)),
                forall|k:int| 0<=k<i ==> #[trigger] out@[k]==cipher(tab,input)[k],
            decreases 64-j,
        {
            assert(i/64==start/64 && i%64==j) by(nonlinear_arith) requires start%64==0,i==start+j,j<64;
            let v=plain[i]^block[j];
            assert(v==cipher(tab,input)[i as int]);
            let ghost oldout=out@;out.push(v);
            assert forall|k:int| 0<=k<=i implies #[trigger] out@[k]==cipher(tab,input)[k] by {
                if k<i {assert(out@[k]==oldout[k]);}
            }
            i+=1;j+=1;
        }
        assert(i>start && i<=start+64);
        assert(blocks64(i as nat)==blocks64(start as nat)+1 && blocks64(start as nat)==start/64)
            by(nonlinear_arith) requires start%64==0,start<i<=start+64;
        assert(points(nonce as nat,i as nat)=~=points(nonce as nat,start as nat).push((nonce as nat,ctr as u32)));
        assert((initial+points(nonce as nat,start as nat)).push((nonce as nat,ctr as u32))=~=initial+points(nonce as nat,i as nat));
    }
    assert(out@=~=cipher(tab,input));out
}
#[verifier::loop_isolation(false)]
pub fn key_block<B:Oracle>(b:&mut B,nonce:u128)->(parts:([u8;16],[u8;16]))
    requires (nonce as nat)<crate::primitive::nonces(),
    ensures final(b).table()==old(b).table(),final(b).calls()==old(b).calls().push((nonce as nat,0u32)),
        parts.0@==old(b).table()(nonce as nat,0)@.take(16),
        parts.1@==old(b).table()(nonce as nat,0)@.subrange(16,32) {
    let v=b.fetch(nonce,0);let mut r=[0u8;16];let mut s=[0u8;16];let mut i:usize=0;
    while i<16
        invariant i<=16,forall|j:int| 0<=j<i ==> #[trigger] r@[j]==v@[j],
            forall|j:int| 0<=j<i ==> #[trigger] s@[j]==v@[j+16],
        decreases 16-i,
    {let ghost x=r@;let ghost y=s@;r[i]=v[i];s[i]=v[i+16];
     assert forall|j:int| 0<=j<=i implies #[trigger] r@[j]==v@[j] by {if j<i {assert(r@[j]==x[j]);}}
     assert forall|j:int| 0<=j<=i implies #[trigger] s@[j]==v@[j+16] by {if j<i {assert(s@[j]==y[j]);}}
     i+=1;}
    assert(r@=~=v@.take(16));assert(s@=~=v@.subrange(16,32));(r,s)
}
// Private material for a single encryption. Only the completed ciphertext/tag is
// passed to the calling policy by the stopped tester.
pub fn seal_blocks<B:Oracle>(oracle:&mut B,nonce:u128,plain:&[u8])
    ->(result:(([u8;16],[u8;16]),Vec<u8>))
    requires (nonce as nat)<crate::primitive::nonces(),plain.len()<=provider_max(),
    ensures ({
        let n=nonce as nat;let b=old(oracle).table();let q=o::Query{nonce:n,ad:Seq::empty(),plaintext:plain@};
        &&& final(oracle).table()==b
        &&& final(oracle).calls()==old(oracle).calls()+crate::work::calls(crate::work::Op::Seal(q))
        &&& result.0.0@==b(n,0)@.take(16) && result.0.1@==b(n,0)@.subrange(16,32)
        &&& result.1@==cipher(b,q)
    }) {
    let ghost before=oracle.calls();
    let material=key_block(oracle,nonce);
    let out=payload(oracle,nonce,plain);
    let ghost key=(nonce as nat,0u32);let ghost tail=points(nonce as nat,plain.len() as nat);
    assert(before.push(key)+tail=~=before+(seq![key]+tail));
    (material,out)
}
proof fn stream_agrees(b:Table,key:Seq<u8>,x:o::Query)
    requires x.nonce==0,forall|ctr:u32| (#[trigger] b(0,ctr))@==real_block(key,0,ctr),
    ensures cipher(b,x)==src::stream(key,x.plaintext) {
    assert(cipher(b,x)=~=src::stream(key,x.plaintext)) by {
        assert forall|i:int| 0<=i<x.plaintext.len() implies cipher(b,x)[i]==#[trigger] src::stream(key,x.plaintext)[i] by {
            let j=(1+i/64) as u32;src::all_counters(key,j);assert(b(0,j)@==src::block(key,j));
        }
    }
}
proof fn low_bytes(total:nat)
    ensures src::digits(total,16)==src::digits(total%crate::wire::modulus(),16) {
    let m=crate::wire::modulus();
    crate::wire::width();src::size_of_digits(total,16);src::size_of_digits(total%m,16);
    crate::wire::value(total,16);crate::wire::value(total%m,16);
    vstd::arithmetic::div_mod::lemma_small_mod(total%m,m);
    assert(src::le(src::digits(total,16))==total%m);
    assert(src::le(src::digits(total%m,16))==total%m);
    crate::wire::inject(src::digits(total,16),src::digits(total%m,16));
}
proof fn auth_agrees(b:Table,key:Seq<u8>,body:Seq<u8>)
    requires b(0,0)@==src::block(key,0),
    ensures src::digits(auth(b,0,Seq::empty(),body),16)==src::tag(key,body) {
    hide(crate::primitive::mac);hide(crate::wire::offset);hide(src::digits);hide(src::le);hide(src::accumulator);
    let z=Candidate{nonce:0,ad:Seq::empty(),text:body,tag:None};
    crate::primitive::agrees(key,z);
    src::tag_bytes(key,body);low_bytes(crate::wire::offset(key,body)+crate::wire::pad(key));
}
pub proof fn ordinary(b:Table,key:Seq<u8>,x:o::Query)
    requires x.nonce==0,x.ad.len()==0,
        forall|ctr:u32| (#[trigger] b(0,ctr))@==real_block(key,0,ctr),
    ensures ({
        let record=o::issued(x,stream(b),tag(b)); let cp=record.output;
        cp.text==src::stream(key,x.plaintext) && cp.text+src::digits(cp.tag.unwrap(),16)==src::seal(key,x.plaintext)
    }) {
    hide(auth);hide(cipher);hide(src::stream);hide(src::digits);
    stream_agrees(b,key,x);src::all_counters(key,0);assert(b(0,0)@==src::block(key,0));
    assert(x.ad=~=Seq::<u8>::empty());auth_agrees(b,key,cipher(b,x));
}
}
