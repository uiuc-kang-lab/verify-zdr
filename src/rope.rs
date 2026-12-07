//! Fixed model constants with verified indexing and exact bit conversion.
use vstd::prelude::*;
use crate::rope_data::ROPE_BITS;

verus! {
pub open spec fn sine(position: int, channel: int) -> f32 {
    crate::native_float::bits_value(ROPE_BITS@[(position * 64 + channel) * 2])
}
pub open spec fn cosine(position: int, channel: int) -> f32 {
    crate::native_float::bits_value(ROPE_BITS@[(position * 64 + channel) * 2 + 1])
}
#[inline]
pub fn pair(position: usize, channel: usize) -> (out: (f32, f32))
    requires position < 2048, channel < 64,
    ensures out.0 == sine(position as int, channel as int),
        out.1 == cosine(position as int, channel as int),
{
    let index = (position * 64 + channel) * 2;
    let table = &ROPE_BITS;
    (crate::native_float::from_bits(table[index]),
        crate::native_float::from_bits(table[index + 1]))
}
}
