//! Match the public added-token vocabulary against a bounded private substring.
use crate::tokenizer::{BASE_VOCABULARY,VOCABULARY,verified_tables::token_bytes};
#[cfg(verus_keep_ghost)]
use crate::tokenizer::verified_encode::{prefix,added_model,added_search};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::*;

verus! {
#[inline(never)]
fn window(bytes:&[u8],off:usize,out:&mut [u8;262])
    requires bytes.len()==261,off<=261,
    ensures forall|i:int| 0<=i<262 ==> #[trigger] final(out)@[i]==
        if i+off<261 {bytes@[i+off]} else {0u8},
{
    out[..261].copy_from_slice(bytes);
    out[261]=0;
    let mut step=1usize;
    let ghost mut shifted=0usize;
    assert(1usize & 0usize==0 && off & 0usize==0) by(bit_vector);
    while step<=256
        invariant 1<=step<=512, shifted<=261, off<=261, bytes.len()==261, step>256 ==> step==512,
            step & ((step-1) as usize)==0, shifted==off & ((step-1) as usize),
            forall|i:int| 0<=i<262 ==> #[trigger] out@[i]==
                if i+shifted<261 {bytes@[i+shifted]} else {0u8},
        decreases 512-step,
    {
        let use_shift=(off & step)!=0;
        let mask=core::hint::black_box(0u8.wrapping_sub(use_shift as u8));
        let ghost next=if use_shift {(shifted+step) as usize} else {shifted};
        assert((off & ((2*step-1) as usize))==next &&
            ((2*step) as usize & ((2*step-1) as usize))==0 &&
            (step*2>256 ==> step*2==512)) by(bit_vector)
            requires 1<=step<=256,step & ((step-1) as usize)==0,
                shifted==off & ((step-1) as usize),use_shift==(off & step!=0),
                next==if use_shift {(shifted+step) as usize} else {shifted};
        assert(next<=off) by(bit_vector) requires next==off & ((2*step-1) as usize);
        let ghost before=out@;
        let mut i=0usize;
        while i<262
            invariant i<=262,1<=step<=256,bytes.len()==261,
                next==if use_shift {shifted+step} else {shifted as int},mask==if use_shift {255u8} else {0u8},
                forall|j:int| i<=j<262 ==> #[trigger] out@[j]==before[j],
                forall|j:int| 0<=j<262 ==> #[trigger] before[j]==
                    if j+shifted<261 {bytes@[j+shifted]} else {0u8},
                forall|j:int| 0<=j<i ==> #[trigger] out@[j]==
                    if j+next<261 {bytes@[j+next]} else {0u8},
            decreases 262-i,
        {
            let a=out[i];
            let b=if i+step<262 {out[i+step]} else {0};
            let selected=a ^ ((a ^ b) & mask);
            assert(selected==if use_shift {b} else {a}) by(bit_vector)
                requires mask==if use_shift {255u8} else {0u8},selected==a ^ ((a ^ b) & mask);
            out[i]=selected;
            i+=1;
        }
        proof {shifted=next;}
        step*=2;
    }
    assert(off & 511usize==off) by(bit_vector) requires off<=261;
}

#[inline(never)]
fn matches(bytes:&[u8;262],n:usize,wanted:&[u8])->(ok:bool)
    requires n<=261,valid_utf8(bytes@.take(n as int)),
    ensures ({
        let b=bytes@.take(n as int);
        ok==(wanted.len()>0 && prefix(b,wanted@) && is_char_boundary(b,wanted.len() as int))
    }),
{
    if wanted.len()>261 || wanted.len()==0 {return false;}
    let ghost b=bytes@.take(n as int);
    let mut same=true;
    let mut j=0usize;
    while j<wanted.len()
        invariant j<=wanted.len()<=261,n<=261,
            b==bytes@.take(n as int),valid_utf8(b),
            j<=n ==> (same==(forall|k:int| 0<=k<j ==> #[trigger] b[k]==wanted@[k])),
        decreases wanted.len()-j,
    {
        let byte=bytes[j];
        proof {
            if j<n {
                assert(byte==b[j as int]);
                assert((forall|k:int| 0<=k<j+1 ==> #[trigger] b[k]==wanted@[k])
                    ==(same && byte==wanted@[j as int])) by {
                    if forall|k:int| 0<=k<j+1 ==> #[trigger] b[k]==wanted@[k] {
                        assert(b[j as int]==wanted@[j as int]);
                    }
                }
            }
        }
        same=same & (byte==wanted[j]);
        j+=1;
    }
    let following=bytes[j];
    proof {
        if j<=n {
            assert(b.take(j as int)==wanted@ <==>
                (forall|k:int| 0<=k<j ==> #[trigger] b[k]==wanted@[k])) by {
                if forall|k:int| 0<=k<j ==> #[trigger] b[k]==wanted@[k] {
                    assert(b.take(j as int) =~= wanted@);
                }
            }
            is_char_boundary_start_end_of_seq(b);
            if j<n {is_char_boundary_iff_not_is_continuation_byte(b,j as int);}
        }
    }
    (j<=n) & same & ((j==n) | (following<128) | (following>=192))
}

#[inline(never)]
pub(super) fn added_at(bytes:&[u8],off:usize,n:usize)->(result:(u32,usize))
    requires bytes.len()==261,off+n<=261,valid_utf8(bytes@.subrange(off as int,off+n)),
    ensures ({
        let b=bytes@.subrange(off as int,off+n);
        let (id,z)=result;
        if z==0 {added_model(b) is None && id==0} else {
            added_model(b)==Some((id,z as nat)) && BASE_VOCABULARY<=id<VOCABULARY &&
                z<=n && is_char_boundary(b,z as int)
        }
    }),
{
    let ghost b=bytes@.subrange(off as int,off+n);
    let mut aligned=[0u8;262];
    window(bytes,off,&mut aligned);
    assert(aligned@.take(n as int) =~= b);
    let first=aligned[0];
    let mut cursor=VOCABULARY;
    let mut id=0u32;
    let mut size=0usize;
    proof {reveal(added_search);}
    while cursor>BASE_VOCABULARY
        invariant BASE_VOCABULARY<=cursor<=VOCABULARY,off+n<=261,bytes.len()==261,
            b==aligned@.take(n as int),valid_utf8(b),
            if size==0 {added_search(b,cursor) is None} else {
                added_search(b,cursor)==Some((id,size as nat)) && cursor<=id<VOCABULARY &&
                size<=n && is_char_boundary(b,size as int)
            },
        decreases cursor-BASE_VOCABULARY,
    {
        cursor-=1;
        proof {reveal(added_search);}
        match token_bytes(cursor) {
            Err(_)=>{id=0;size=0;}
            Ok(token)=>{
                let hit=matches(&aligned,n,token);
                if hit {size=token.len();id=cursor;}
            }
        }
    }
    crate::tokenizer::verified_core::clear_bytes(&mut aligned);
    core::hint::black_box(&aligned);
    let valid=(n>0) & (first==60) & (size>0);
    let mask=core::hint::black_box(0u64.wrapping_sub(valid as u64));
    let out_id=id & (mask as u32);
    let out_size=(size as u64 & mask) as usize;
    assert(out_id==if valid {id} else {0}) by(bit_vector)
        requires mask==if valid {u64::MAX} else {0u64},out_id==id & (mask as u32);
    assert((size as u64 & mask)==if valid {size as u64} else {0u64}) by(bit_vector)
        requires mask==if valid {u64::MAX} else {0u64};
    (out_id,out_size)
}
}
