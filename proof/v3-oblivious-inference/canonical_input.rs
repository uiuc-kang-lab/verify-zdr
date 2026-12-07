//! Replace the entire backing array with a canonical bounded preparation input.
use super::rejection_padding;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::valid_utf8;

verus! {
#[inline(never)]
pub(crate) fn retain(buffer:&mut [u8;136],n:usize)
    requires n<=64,
    ensures forall|j:int| 0<=j<136 ==> #[trigger] final(buffer)@[j]==
        if 17<=j<17+n {old(buffer)@[j]} else {0u8},
{
    let mut i=0usize;
    while i<136
        invariant i<=136,n<=64,
            forall|j:int| 0<=j<i ==> #[trigger] buffer@[j]==
                if 17<=j<17+n {old(buffer)@[j]} else {0u8},
            forall|j:int| i<=j<136 ==> #[trigger] buffer@[j]==old(buffer)@[j],
        decreases 136-i,
    {
        let keep=(i>=17) & (i<17+n);
        let mask=core::hint::black_box(0u8.wrapping_sub(keep as u8));
        let b=buffer[i];
        assert(b & mask == if keep {b} else {0u8}) by(bit_vector)
            requires mask==0u8.wrapping_sub(keep as u8);
        buffer[i]=b & mask;
        i+=1;
    }
}

pub(crate) fn select(buffer:&mut [u8;136],len:usize)->(out:(usize,bool))
    requires len<=64,
    ensures ({
        let text=old(buffer)@.subrange(17,17+len as int);
        &&& out.1==valid_utf8(text)
        &&& out.0==if out.1 {len} else {0usize}
        &&& final(buffer)@.subrange(17,17+out.0 as int)==if out.1 {text} else {Seq::<u8>::empty()}
        &&& forall|j:int| 0<=j<136 ==> #[trigger] final(buffer)@[j]==
            if 17<=j<17+out.0 {old(buffer)@[j]} else {0u8}
    }),
{
    let (n,valid)=rejection_padding::select(buffer,len);
    retain(buffer,n);
    assert(buffer@.subrange(17,17+n as int) =~= if valid {
        old(buffer)@.subrange(17,17+len as int)
    } else {Seq::<u8>::empty()});
    (n,valid)
}
}
