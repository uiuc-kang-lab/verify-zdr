//! Decode at every byte position of a valid, bounded UTF-8 prefix.
//! A continuation, or any position at/after EOF, carries the inactive sentinel.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8;

verus! {
pub(super) const INACTIVE: u32 = u32::MAX;

#[inline(always)]
fn select_word(condition: bool, yes: u32, no: u32) -> (value:u32)
    ensures value == if condition { yes } else { no },
{
    let mask = 0u32.wrapping_sub(condition as u32);
    let v = (yes & mask) | (no & !mask);
    proof { if condition { assert(mask == u32::MAX); } else { assert(mask == 0); }
        assert(v == if condition {yes} else {no}) by(bit_vector)
            requires v == ((yes & mask) | (no & !mask)), mask == (if condition {u32::MAX} else {0u32});
    }
    v
}

#[inline(always)]
pub(super) fn scalar(bytes: [u8; 4], present: bool) -> (value:u32)
    ensures !present || utf8::is_continuation_byte(bytes[0]) ==> value==INACTIVE,
        present && utf8::valid_first_scalar(bytes@) ==> value==utf8::decode_first_scalar(bytes@),
{
    let a = bytes[0];
    let b = (bytes[1] & 63) as u32;
    let c = (bytes[2] & 63) as u32;
    let d = (bytes[3] & 63) as u32;
    let two = (((a & 31) as u32) << 6) | b;
    let three = (((a & 15) as u32) << 12) | (b << 6) | c;
    let four = (((a & 7) as u32) << 18) | (b << 12) | (c << 6) | d;
    let cp = select_word(a < 128, a as u32, select_word(a < 224, two, select_word(a < 240, three, four)));
    assert(((a & 192u8) == 128u8) == (128u8 <= a <= 191u8)) by(bit_vector);
    assert(a < 128u8 ==> (a & 127u8)==a) by(bit_vector);
    select_word(present & ((a & 192) != 128), cp, INACTIVE)
}
}
