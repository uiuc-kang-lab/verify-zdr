//! Encode the bounded composed prefix on a public character and byte schedule.
use super::{composition_scan::masked,TokenizerError};
#[cfg(verus_keep_ghost)]
use super::encode_from;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8;

verus! {
#[inline(always)]
pub(super) fn scalar(cp:u32) -> (out:([u8;4],usize,bool))
    ensures 1<=out.1<=4, out.2==utf8::is_scalar(cp),
        out.2 ==> out.0@.take(out.1 as int)==utf8::encode_scalar(cp),
{
    let two=cp>0x7f;
    let three=cp>0x7ff;
    let four=cp>0xffff;
    let n=1+two as usize+three as usize+four as usize;
    let low=0x80u8|(cp&63) as u8;
    let mid=0x80u8|((cp>>6)&63) as u8;
    let high=0x80u8|((cp>>12)&63) as u8;
    let first=masked(four,(0xf0u8|((cp>>18)&7) as u8) as u64,
        masked(three,(0xe0u8|((cp>>12)&15) as u8) as u64,
        masked(two,(0xc0u8|((cp>>6)&31) as u8) as u64,(cp&127) as u64)));
    let second=masked(four,high as u64,masked(three,mid as u64,low as u64));
    let third=masked(four,mid as u64,low as u64);
    let bytes=[first as u8,second as u8,third as u8,low as u8];
    let valid=(cp<=0x10ffff)&((cp<0xd800)|(cp>0xdfff));
    proof {
        if valid {
            if !two {assert(bytes@.take(1) =~= utf8::encode_scalar(cp));}
            else if !three {assert(bytes@.take(2) =~= utf8::encode_scalar(cp));}
            else if !four {assert(bytes@.take(3) =~= utf8::encode_scalar(cp));}
            else {assert(bytes@.take(4) =~= utf8::encode_scalar(cp));}
        }
    }
    (bytes,n,valid)
}

#[inline(never)]
fn place(bytes:&mut [u8],start:usize,n:usize,encoded:[u8;4],active:bool)
    requires old(bytes).len()==261, start<=261,n<=4,
    ensures final(bytes).len()==261,
        forall|j:int| 0<=j<261 ==> #[trigger] final(bytes)@[j]==
            if active && start<=j<start+n {encoded@[j-start]} else {old(bytes)@[j]},
{
    let mut j=0usize;
    while j<261
        invariant j<=261,bytes.len()==261,start<=261,n<=4,
            forall|k:int| 0<=k<261 ==> #[trigger] bytes@[k]==
                if k<j && active && start<=k<start+n {encoded@[k-start]} else {old(bytes)@[k]},
        decreases 261-j,
    {
        let mut v=bytes[j] as u64;
        let mut k=0usize;
        while k<4
            invariant k<=4,j<261,start<=261,n<=4,
                v==if active && start<=j<start+k && j<start+n {encoded@[j-start] as u64} else {bytes@[j as int] as u64},
            decreases 4-k,
        {
            v=masked(active & (k<n) & (j==start+k),encoded[k] as u64,v);
            k+=1;
        }
        bytes[j]=v as u8;
        j+=1;
    }
}

#[inline(never)]
pub(super) fn bounded(chars:&[u32],count:usize,bytes:&mut [u8]) -> (out:Result<usize,TokenizerError>)
    requires count<=165<=chars.len(), old(bytes).len()==261,
    ensures final(bytes).len()==261, match out {
        Ok(n)=>n<=261 && utf8::valid_utf8(final(bytes)@.take(n as int)) && encode_from(chars@.take(count as int),0,Seq::empty(),261)==Ok(final(bytes)@.take(n as int)),
        Err(e)=>encode_from(chars@.take(count as int),0,Seq::empty(),261)==Err(e),
    },
{
    let ghost input=chars@.take(count as int);
    let mut i=0usize;
    let mut used=0usize;
    let mut invalid=false;
    let mut full=false;
    assert(bytes@.take(0) =~= Seq::<u8>::empty());
    while i<165
        invariant i<=165,used<=261,bytes.len()==261,input==chars@.take(count as int),input.len()==count,count<=165<=chars.len(),
            utf8::valid_utf8(bytes@.take(used as int)), !(invalid && full),
            encode_from(input,0,Seq::empty(),261)==
                if invalid {Err(TokenizerError::InvalidToken)}
                else if full {Err(TokenizerError::NormalizationTooSmall)}
                else {encode_from(input,if i<count {i as int} else {count as int},bytes@.take(used as int),261)},
        decreases 165-i,
    {
        let cp=chars[i];
        let (encoded,n,valid)=scalar(cp);
        let live=(i<count) & !invalid & !full;
        let fits=used+n<=261;
        let active=live & valid & fits;
        let ghost before=bytes@.take(used as int);
        if live {
            assert(cp==input[i as int]);
            proof {reveal(encode_from);}
        }
        place(bytes,used,n,encoded,active);
        proof {
            if active {
                let c=cp as char;
                assert(c as u32==cp);
                utf8::encode_utf8_valid_utf8(seq![c]);
                utf8::encode_utf8_push(Seq::empty(),c);
                assert(Seq::empty().push(c) =~= seq![c]);
                assert(utf8::encode_utf8(seq![c]) =~= encoded@.take(n as int));
                utf8::valid_utf8_concat(before,encoded@.take(n as int));
                assert(bytes@.take(used as int+n as int) =~= before+encoded@.take(n as int));
            } else {assert(bytes@.take(used as int) =~= before);}
        }
        invalid |= live & !valid;
        full |= live & valid & !fits;
        used+=masked(active,n as u64,0) as usize;
        i+=1;
    }
    proof {reveal(encode_from);}
    if invalid {Err(TokenizerError::InvalidToken)}
    else if full {Err(TokenizerError::NormalizationTooSmall)}
    else {Ok(used)}
}
}
