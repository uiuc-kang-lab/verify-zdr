//! Refinement at the private helper's complete 65-byte input boundary.
use confined_inference::{v3_prompt, v3_wire};
use confined_inference::tokenizer::TokenizerError;
#[cfg(verus_keep_ghost)]
use confined_inference::tokenizer;
#[path="fixed_utf8.rs"] mod fixed_utf8;
#[path="rejection_padding.rs"] mod rejection_padding;
#[path="canonical_input.rs"] mod canonical_input;
use vstd::prelude::*;

verus! {
pub open spec fn input_model(record: Seq<u8>) -> Result<Seq<u32>,tokenizer::TokenizerError>
    recommends record.len()==65,
{
    let n=record[0] as int;
    if n>64 { Err(tokenizer::TokenizerError::OutputTooSmall) }
    else {
        let user=record.subrange(1,1+n);
        if !vstd::utf8::valid_utf8(user) { Err(tokenizer::TokenizerError::InvalidToken) }
        else { v3_prompt::prepared_model(user) }
    }
}

pub open spec fn canonical_user(record:Seq<u8>)->Seq<u8>
    recommends record.len()==65,
{
    if record[0]<=64 {
        let bytes=record.subrange(1,1+record[0] as int);
        if vstd::utf8::valid_utf8(bytes) {bytes} else {Seq::empty()}
    } else {Seq::empty()}
}

pub open spec fn encoded(body:Seq<u8>, model:Result<Seq<u32>,tokenizer::TokenizerError>)->bool {
    body.len()==v3_wire::REQUEST_BYTES && match model {
        Ok(tokens) => {
            &&& v3_wire::word_at(body,0)==v3_wire::QUERY
            &&& v3_wire::word_at(body,4)==tokens.len()
            &&& forall|i:int| 0<=i<v3_prompt::PREFILL_SLOTS ==>
                #[trigger] v3_wire::word_at(body,8+4*i)==if i<tokens.len() {tokens[i]} else {0u32}
        }
        Err(_) => forall|i:int| 0<=i<v3_wire::REQUEST_BYTES ==> #[trigger] body[i]==0,
    }
}

pub proof fn same_prompt(a:Seq<u8>,b:Seq<u8>)
    requires a.len()==65,b.len()==65,a[0]==b[0],
        forall|i:int| 0<=i<64 && i<a[0] ==> #[trigger] a[1+i]==b[1+i],
    ensures input_model(a)==input_model(b),
{
    if a[0]<=64 {
        let n=a[0] as int;
        assert forall|i:int| 0<=i<n implies #[trigger] a.subrange(1,1+n)[i]==b.subrange(1,1+n)[i] by {
            assert(a[1+i]==b[1+i]);
        }
        assert(a.subrange(1,1+n) =~= b.subrange(1,1+n));
    }
}

proof fn word_bytes(a:Seq<u8>, b:Seq<u8>, j:int)
    requires 0<=j,j+4<=a.len(),j+4<=b.len(),v3_wire::word_at(a,j)==v3_wire::word_at(b,j),
    ensures forall|k:int| 0<=k<4 ==> #[trigger] a[j+k]==b[j+k],
{
    let (x,y,z,w)=(a[j],a[j+1],a[j+2],a[j+3]);
    let (p,q,r,s)=(b[j],b[j+1],b[j+2],b[j+3]);
    assert(x==p && y==q && z==r && w==s) by(bit_vector)
        requires (((x as u32)<<24)|((y as u32)<<16)|((z as u32)<<8)|(w as u32)) ==
            (((p as u32)<<24)|((q as u32)<<16)|((r as u32)<<8)|(s as u32));
    assert forall|k:int| 0<=k<4 implies #[trigger] a[j+k]==b[j+k] by {
        assert(k==0 || k==1 || k==2 || k==3);
    }
}

pub proof fn unique_request(a:Seq<u8>,b:Seq<u8>,model:Result<Seq<u32>,tokenizer::TokenizerError>)
    requires encoded(a,model),encoded(b,model),
    ensures a==b,
{
    assert forall|k:int| 0<=k<a.len() implies #[trigger] a[k]==b[k] by {
        if model.is_ok() {
            let j=k/4;
            assert(v3_wire::word_at(a,4*j)==v3_wire::word_at(b,4*j)) by {
                if j>=2 {
                    assert(8+4*(j-2)==4*j);
                    assert(v3_wire::word_at(a,8+4*(j-2))==v3_wire::word_at(b,8+4*(j-2)));
                }
            }
            word_bytes(a,b,4*j);
            assert(4*j+k%4==k);
            assert(a[4*j+k%4]==b[4*j+k%4]);
        }
    }
    assert(a =~= b);
}

/// The request observed at this boundary is independent of inactive input
/// bytes. Every pair of semantic refusals produces the same wire bytes.
pub proof fn request_equivalence(a:Seq<u8>,b:Seq<u8>,left:Seq<u8>,right:Seq<u8>)
    requires a.len()==65,b.len()==65,encoded(left,input_model(a)),encoded(right,input_model(b)),
        (input_model(a).is_err() && input_model(b).is_err()) ||
            (a[0]==b[0] && forall|i:int| 0<=i<64 && i<a[0] ==> #[trigger] a[1+i]==b[1+i]),
    ensures left==right,
{
    if input_model(a).is_err() && input_model(b).is_err() {
        assert(left =~= right);
    } else {
        same_prompt(a,b);
        unique_request(left,right,input_model(a));
    }
}

#[inline(never)]
pub fn prepare(record:&[u8;65], body:&mut [u8;v3_wire::REQUEST_BYTES],
    template:&mut [u8;136], ids:&mut [u32;v3_prompt::PREFILL_SLOTS])->(tokenized:bool)
    ensures encoded(final(body)@,input_model(record@)),
        tokenized==v3_prompt::prepared_model(canonical_user(record@)).is_ok(),
{
    let mut i=0usize;
    while i<64
        invariant i<=64, forall|j:int| 0<=j<i ==> #[trigger] template@[17+j]==record@[1+j],
        decreases 64-i,
    { template[17+i]=record[1+i]; i+=1; }
    let len=record[0] as usize;
    let bounded=len<=64;
    let selected=if bounded {len} else {0};
    if bounded {
        assert forall|j:int| 0<=j<len implies #[trigger] template@.subrange(17,17+len as int)[j]
            == record@.subrange(1,1+len as int)[j] by {
            assert(template@[17+j]==record@[1+j]);
        }
        assert(template@.subrange(17,17+len as int) =~= record@.subrange(1,1+len as int));
        assert(v3_prompt::read_model(template@,selected)==input_model(record@));
    }
    let (used_len,valid)=canonical_input::select(template,selected);
    proof {
        if !bounded || !valid { assert(template@.subrange(17,17) =~= Seq::<u8>::empty()); }
        assert(template@.subrange(17,17+used_len as int) =~= canonical_user(record@));
        assert(vstd::utf8::valid_utf8(canonical_user(record@)));
    }
    let result=v3_prompt::prepare_read(template,used_len,ids);
    let used=match result { Ok(n)=>n, Err(_)=>0 };
    let accepted=bounded & valid & result.is_ok();
    v3_wire::encode_request(ids,used as u32,body);
    let ghost encoded=body@;
    let mask=core::hint::black_box(0u8.wrapping_sub(accepted as u8));
    let mut j=0usize;
    while j<v3_wire::REQUEST_BYTES
        invariant j<=v3_wire::REQUEST_BYTES, encoded.len()==v3_wire::REQUEST_BYTES,
            mask==0u8.wrapping_sub(accepted as u8),
            forall|k:int| 0<=k<j ==> #[trigger] body@[k]==if accepted {encoded[k]} else {0u8},
            forall|k:int| j<=k<v3_wire::REQUEST_BYTES ==> #[trigger] body@[k]==encoded[k],
        decreases v3_wire::REQUEST_BYTES-j,
    {
        let byte=body[j];
        assert(byte & mask == if accepted {byte} else {0u8}) by(bit_vector)
            requires mask==0u8.wrapping_sub(accepted as u8);
        body[j]=byte & mask;
        j+=1;
    }
    proof {
        if accepted {
            assert(body@ =~= encoded);
            let tokens=input_model(record@).unwrap();
            assert forall|i:int| 0<=i<v3_prompt::PREFILL_SLOTS implies
                #[trigger] v3_wire::word_at(body@,8+4*i)==if i<tokens.len() {tokens[i]} else {0u32} by {
                if i<used {
                    assert(ids@.take(used as int)[i]==ids@[i]);
                } else {
                    assert(ids@.skip(used as int)[i-used]==ids@[i]);
                }
            }
        }
    }
    result.is_ok()
}
}
