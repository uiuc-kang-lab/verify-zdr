//! Normalize NaN representations only at the public raw-logit output boundary.
//! Non-NaN values, including both signed zeros, retain every bit. Arithmetic
//! hot loops and private cache storage do not pay for this normalization.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::native_float::{canonical, canonical_seq, canonical_seq_idempotent};

verus! {

/// Exposes a unique representation for each canonical arithmetic result.
/// This bit-only operation requires no native floating-point arithmetic premise.
pub fn canonicalize(values: &mut [f32])
    ensures final(values).len() == old(values).len(),
        final(values)@ == canonical_seq(old(values)@),
        canonical_seq(final(values)@) == canonical_seq(old(values)@),
        forall|i: int| 0 <= i < final(values).len() ==>
            f32_to_bits(#[trigger] final(values)@[i]) == f32_to_bits(canonical(old(values)@[i])),
{
    let mut i = 0usize;
    while i < values.len()
        invariant i <= values.len(), values.len() == old(values).len(),
            forall|j: int| 0 <= j < i ==> #[trigger] values@[j] == canonical(old(values)@[j]),
            forall|j: int| i <= j < values.len() ==> #[trigger] values@[j] == old(values)@[j],
        decreases values.len() - i,
    {
        let bits = values[i].to_bits();
        #[cfg(feature = "v3-oblivious")]
        {
            let word = crate::embedding::select((bits & 0x7fff_ffffu32) > 0x7f80_0000u32,
                bits, 0x7fc0_0000u32);
            values[i] = crate::native_float::from_bits(word);
            assert(f32_to_bits(spec_literal_decimal::<f32>("NaN")) == 0x7fc0_0000u32);
        }
        #[cfg(not(feature = "v3-oblivious"))]
        if (bits & 0x7fff_ffffu32) > 0x7f80_0000u32 {
            values[i] = crate::native_float::from_bits(0x7fc0_0000);
            assert(f32_to_bits(spec_literal_decimal::<f32>("NaN")) == 0x7fc0_0000u32);
        }
        i += 1;
    }
    assert(values@ =~= canonical_seq(old(values)@));
    proof { canonical_seq_idempotent(old(values)@); }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::canonicalize;

    #[test]
    fn boundary_canonicalizes_nan_payloads_and_preserves_other_bits() {
        let cases = [
            0u32, 0x8000_0000, 1, 0x8000_0001, 0x007f_ffff, 0x807f_ffff,
            0x0080_0000, 0x8080_0000, 0x3f80_0000, 0xbf80_0000,
            0x7f7f_ffff, 0xff7f_ffff, 0x7f80_0000, 0xff80_0000,
            0x7f80_0001, 0xff80_0001, 0x7fc0_0000, 0xffc0_0000,
            0x7fff_ffff, 0xffff_ffff,
        ];
        let mut values = cases.map(f32::from_bits);
        canonicalize(&mut values);
        for (before, after) in cases.into_iter().zip(&values) {
            let expected = if before & 0x7fff_ffff > 0x7f80_0000 { 0x7fc0_0000 } else { before };
            assert_eq!(after.to_bits(), expected);
        }
        let first = values.map(f32::to_bits);
        canonicalize(&mut values);
        assert_eq!(values.map(f32::to_bits), first);
    }

    #[test]
    fn equivalent_nan_histories_have_identical_raw_output() {
        let mut left = [1.0f32, f32::from_bits(0x7f80_0101), -0.0, f32::from_bits(0xffc0_0202)];
        let mut right = [1.0f32, f32::from_bits(0xff80_3456), -0.0, f32::from_bits(0x7fc0_abcd)];
        canonicalize(&mut left);
        canonicalize(&mut right);
        assert_eq!(left.map(f32::to_bits), right.map(f32::to_bits));
        canonicalize(&mut []);
    }
}
