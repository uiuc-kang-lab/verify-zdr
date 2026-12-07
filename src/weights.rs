//! Read-only weights and verified eight-lane native floating-point matrix products.
//! Arithmetic dependence is conditional on `native_float::native_model`.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::*;
use crate::native_float::{add, mul};
#[cfg(verus_keep_ghost)]
use crate::native_float::{native_model, canonical, canonical_idempotent, canonical_seq, canonical_seq_idempotent, add_value, mul_value};

verus! {

pub open spec fn representation(v: f32) -> u32 { f32_to_bits(v) }

pub open spec fn from_word(word: u32) -> f32 {
    choose|v: f32| #[trigger] representation(v) == word
}

#[derive(Clone, Copy)]
pub enum Weights<'a> {
    Native(&'a [f32]),
    LittleEndian(&'a [u8]),
    /// Original BF16 checkpoint words, expanded exactly to FP32 at each read.
    BFloat16(&'a [u8]),
}

/// One of the eight independent accumulators, in the original reduction order.
pub open spec fn lane(w: Seq<f32>, x: Seq<f32>, row: int, j: int, groups: nat) -> f32
    decreases groups,
{
    if groups == 0 { 0.0f32 } else {
        let k = 8 * (groups - 1) + j;
        add_value(lane(w, x, row, j, (groups - 1) as nat),
            mul_value(canonical(w[row * x.len() + k]), canonical(x[k])))
    }
}

pub open spec fn reduce(s: Seq<f32>, n: nat) -> f32
    decreases n,
{
    if n == 0 { 0.0f32 } else {
        add_value(reduce(s, (n - 1) as nat), canonical(s[n - 1]))
    }
}

pub open spec fn matrix(w: Seq<f32>, x: Seq<f32>, row: int) -> f32 {
    reduce(Seq::new(8, |j: int| lane(w, x, row, j, x.len() / 8)), 8)
}

/// Complete matrix output, preserving the production eight-lane reduction.
/// Zero-width inputs have an empty model; executable matvec requires width > 0.
pub open spec fn matrix_model(w: Seq<f32>, x: Seq<f32>) -> Seq<f32> {
    if x.len() == 0 { Seq::empty() }
    else { Seq::new(w.len() / x.len(), |row: int| matrix(w, x, row)) }
}

/// Equality after canonicalizing NaNs is the only relation arithmetic consumes.
pub open spec fn related(a: Seq<f32>, b: Seq<f32>) -> bool {
    a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==>
        canonical(#[trigger] a[i]) == canonical(b[i])
}

pub proof fn lane_congruent(w: Seq<f32>, x: Seq<f32>, v: Seq<f32>, y: Seq<f32>,
    row: int, j: int, groups: nat)
    requires related(w, v), related(x, y), 0 <= row, 0 <= j < 8,
        8 * groups <= x.len(), (row + 1) * x.len() <= w.len(),
    ensures lane(w, x, row, j, groups) == lane(v, y, row, j, groups),
    decreases groups,
{
    if groups > 0 {
        lane_congruent(w, x, v, y, row, j, (groups - 1) as nat);
        let k = 8 * (groups - 1) + j;
        assert(0 <= k < x.len()) by(nonlinear_arith)
            requires 0 <= j < 8, groups > 0, 8 * groups <= x.len(), k == 8 * (groups - 1) + j;
        assert(0 <= row * x.len() + k < w.len()) by(nonlinear_arith)
            requires row >= 0, 0 <= k < x.len(), (row + 1) * x.len() <= w.len();
    }
}

pub proof fn reduce_congruent(s: Seq<f32>, t: Seq<f32>, n: nat)
    requires related(s, t), n <= s.len(),
    ensures reduce(s, n) == reduce(t, n),
    decreases n,
{
    if n > 0 { reduce_congruent(s, t, (n - 1) as nat); }
}

/// Different previous destination contents are irrelevant: the executable
/// matvec contract fixes every output modulo NaN payloads to this model.
pub proof fn matrix_congruent(w: Seq<f32>, x: Seq<f32>, v: Seq<f32>, y: Seq<f32>, row: int)
    requires related(w, v), related(x, y), x.len() > 0, x.len() % 8 == 0,
        0 <= row, (row + 1) * x.len() <= w.len(),
    ensures matrix(w, x, row) == matrix(v, y, row),
{
    let a = Seq::new(8, |j: int| lane(w, x, row, j, x.len() / 8));
    let b = Seq::new(8, |j: int| lane(v, y, row, j, y.len() / 8));
    assert forall|j: int| 0 <= j < 8 implies a[j] == b[j] by {
        lane_congruent(w, x, v, y, row, j, x.len() / 8);
    }
    assert(a =~= b);
}

impl<'a> Weights<'a> {
    pub proof fn count_bounded(self)
        ensures self.count() <= usize::MAX,
    {
        match self {
            Self::Native(w) => { vstd::slice::axiom_spec_len(w); },
            Self::LittleEndian(w) => { vstd::slice::axiom_spec_len(w); },
            Self::BFloat16(w) => { vstd::slice::axiom_spec_len(w); },
        }
    }
    pub open spec fn count(self) -> nat {
        match self {
            Self::Native(w) => w@.len(),
            Self::LittleEndian(w) => (w@.len() / 4) as nat,
            Self::BFloat16(w) => (w@.len() / 2) as nat,
        }
    }
    pub open spec fn word(self, i: int) -> u32 {
        match self {
            Self::Native(w) => f32_to_bits(w@[i]),
            Self::LittleEndian(w) => (w@[4*i] as u32)
                | ((w@[4*i+1] as u32) << 8)
                | ((w@[4*i+2] as u32) << 16)
                | ((w@[4*i+3] as u32) << 24),
            Self::BFloat16(w) => ((w@[2*i] as u32) << 16)
                | ((w@[2*i+1] as u32) << 24),
        }
    }
    pub open spec fn value(self, i: int) -> f32 { from_word(self.word(i)) }
    pub open spec fn values(self) -> Seq<f32> {
        Seq::new(self.count(), |i: int| self.value(i))
    }
    #[inline(always)]
    pub(crate) fn len(self) -> (n: usize)
        ensures n == self.count(),
    {
        match self {
            Self::Native(w) => w.len(),
            Self::LittleEndian(w) => w.len() / 4,
            Self::BFloat16(w) => w.len() / 2,
        }
    }
    #[inline(always)]
    pub(crate) fn get(self, index: usize) -> (out: f32)
        requires index < self.count(),
        ensures f32_to_bits(out) == self.word(index as int), out == self.value(index as int),
    {
        let out = match self {
            Self::Native(w) => w[index],
            Self::LittleEndian(w) => {
                proof {
                    lemma_fundamental_div_mod(w.len() as int, 4);
                    assert(index as int * 4 + 3 < w.len()) by(nonlinear_arith)
                        requires index < w.len() / 4,
                            w.len() as int == 4 * (w.len() as int / 4) + w.len() as int % 4,
                            0 <= w.len() as int % 4;
                }
                let i = index * 4;
                f32::from_bits((w[i] as u32) | ((w[i+1] as u32) << 8)
                    | ((w[i+2] as u32) << 16) | ((w[i+3] as u32) << 24))
            },
            Self::BFloat16(w) => {
                proof {
                    lemma_fundamental_div_mod(w.len() as int, 2);
                    assert(index as int * 2 + 1 < w.len()) by(nonlinear_arith)
                        requires index < w.len() / 2,
                            w.len() as int == 2 * (w.len() as int / 2) + w.len() as int % 2,
                            0 <= w.len() as int % 2;
                }
                let i = index * 2;
                f32::from_bits(((w[i] as u32) << 16) | ((w[i+1] as u32) << 24))
            },
        };
        assert(representation(out) == self.word(index as int));
        assert(exists|v: f32| #[trigger] representation(v) == self.word(index as int));
        out
    }
    #[inline(always)]
    pub(crate) fn slice(self, start: usize, end: usize) -> (out: Self)
        requires start <= end, end <= self.count(),
        ensures out.count() == end - start,
            forall|i: int| 0 <= i < out.count() ==> out.word(i) == self.word(start + i),
            out.values() == self.values().subrange(start as int, end as int),
    {
        let out = match self {
            Self::Native(w) => Self::Native(&w[start..end]),
            Self::LittleEndian(w) => {
                proof {
                    lemma_fundamental_div_mod(w.len() as int, 4);
                    assert(end as int * 4 <= w.len()) by(nonlinear_arith)
                        requires end <= w.len() / 4,
                            w.len() as int == 4 * (w.len() as int / 4) + w.len() as int % 4,
                            0 <= w.len() as int % 4;
                }
                Self::LittleEndian(&w[start * 4..end * 4])
            },
            Self::BFloat16(w) => {
                proof {
                    lemma_fundamental_div_mod(w.len() as int, 2);
                    assert(end as int * 2 <= w.len()) by(nonlinear_arith)
                        requires end <= w.len() / 2,
                            w.len() as int == 2 * (w.len() as int / 2) + w.len() as int % 2,
                            0 <= w.len() as int % 2;
                }
                Self::BFloat16(&w[start * 2..end * 2])
            },
        };
        assert(out.values() =~= self.values().subrange(start as int, end as int));
        out
    }
    #[cfg(any(not(feature = "oblivious-embeddings"), test))]
    pub(crate) fn copy_to(self, output: &mut [f32])
        requires old(output).len() <= self.count(),
        ensures final(output).len() == old(output).len(),
            final(output)@ == self.values().subrange(0, old(output).len() as int),
    {
        let mut i = 0usize;
        while i < output.len()
            invariant i <= output.len(), output.len() == old(output).len(),
                output.len() <= self.count(),
                forall|j: int| 0 <= j < i ==> #[trigger] output@[j] == self.value(j),
            decreases output.len() - i,
        {
            output[i] = self.get(i);
            i += 1;
        }
        assert(output@ =~= self.values().subrange(0, old(output).len() as int));
    }
    #[cfg(not(feature = "oblivious-embeddings"))]
    pub(crate) fn embedding(self, token: usize, output: &mut [f32])
        requires old(output).len() > 0,
            (token as int + 1) * old(output).len() <= self.count(),
        ensures final(output).len() == old(output).len(),
            final(output)@ == self.values().subrange(token as int * old(output).len(),
                (token as int + 1) * old(output).len()),
            canonical_seq(final(output)@) == canonical_seq(self.values().subrange(
                token as int * old(output).len(), (token as int + 1) * old(output).len())),
    {
        let width = output.len();
        proof {
            self.count_bounded();
            assert(token < usize::MAX) by(nonlinear_arith)
                requires (token as int + 1) * width <= self.count(),
                    self.count() <= usize::MAX, width > 0;
        }
        assert(0 <= token as int * width <= (token as int + 1) * width <= usize::MAX)
            by(nonlinear_arith)
            requires token >= 0, width > 0, (token as int + 1) * width <= self.count(),
                self.count() <= usize::MAX;
        let row = self.slice(token * width, (token + 1) * width);
        assert(row.count() == width) by(nonlinear_arith)
            requires row.count() == (token as int + 1) * width - token as int * width;
        row.copy_to(output);
        assert(output@ =~= self.values().subrange(token as int * width, (token as int + 1) * width));
    }

    /// Executes eight independent multiply/add chains, followed by the original
    /// left-to-right reduction starting at positive zero. Ghost specifications
    /// do not normalize NaNs or add executable checks to the arithmetic loop.
    #[inline(always)]
    fn matvec_impl(self, x: &[f32], y: &mut [f32])
        requires native_model(), x.len() > 0, x.len() % 8 == 0,
            self.count() == x.len() as int * old(y).len() as int,
        ensures final(y).len() == old(y).len(),
            forall|row: int| 0 <= row < final(y).len() ==>
                canonical(#[trigger] final(y)@[row]) == matrix(self.values(), x@, row),
    {
        proof { self.count_bounded(); }
        assert((0u32 & 0x7fff_ffffu32) <= 0x7f80_0000u32) by(bit_vector);
        assert(canonical(0.0f32) == 0.0f32);
        let mut row = 0usize;
        while row < y.len()
            invariant native_model(), canonical(0.0f32) == 0.0f32, x.len() > 0, x.len() % 8 == 0,
                self.count() == x.len() as int * y.len() as int, self.count() <= usize::MAX,
                y.len() == old(y).len(), row <= y.len(),
                forall|r: int| 0 <= r < row ==>
                    canonical(#[trigger] y@[r]) == matrix(self.values(), x@, r),
            decreases y.len() - row,
        {
            let mut sums = [0.0f32; 8];
            assert forall|j: int| 0 <= j < 8 implies canonical(#[trigger] sums@[j])
                == lane(self.values(), x@, row as int, j, 0) by {
                    assert(sums@[j] == 0.0f32);
                    assert(lane(self.values(), x@, row as int, j, 0) == 0.0f32);
                }
            let mut group = 0usize;
            while group < x.len() / 8
                invariant native_model(), canonical(0.0f32) == 0.0f32, x.len() > 0, x.len() % 8 == 0,
                    self.count() == x.len() as int * y.len() as int, self.count() <= usize::MAX, row < y.len(),
                    group <= x.len() / 8,
                    forall|j: int| 0 <= j < 8 ==> canonical(#[trigger] sums@[j])
                        == lane(self.values(), x@, row as int, j, group as nat),
                decreases x.len() / 8 - group,
            {
                proof {
                    lemma_fundamental_div_mod(x.len() as int, 8);
                    assert(8 * group as int + 8 <= x.len()) by(nonlinear_arith)
                        requires group < x.len() / 8, x.len() % 8 == 0,
                            x.len() as int == 8 * (x.len() as int / 8) + x.len() as int % 8;
                    assert(row as int * x.len() + 8 * group as int + 8 <= self.count())
                        by(nonlinear_arith)
                        requires row < y.len(), self.count() == x.len() as int * y.len() as int,
                            8 * group as int + 8 <= x.len(), x.len() > 0;
                }
                let start = row * x.len() + group * 8;
                let chunk = self.slice(start, start + 8);
                let inputs = &x[group * 8..group * 8 + 8];
                let mut j = 0usize;
                while j < 8
                    invariant native_model(), canonical(0.0f32) == 0.0f32, x.len() > 0, x.len() % 8 == 0,
                        self.count() == x.len() as int * y.len() as int, self.count() <= usize::MAX, row < y.len(),
                        group < x.len() / 8, j <= 8,
                        chunk.count() == 8, inputs.len() == 8,
                        row as int * x.len() + group as int * 8 + 8 <= self.count(),
                        chunk.values() == self.values().subrange(row as int * x.len() + group as int * 8,
                            row as int * x.len() + group as int * 8 + 8),
                        inputs@ == x@.subrange(group as int * 8, group as int * 8 + 8),
                        forall|k: int| 0 <= k < j ==> canonical(#[trigger] sums@[k])
                            == lane(self.values(), x@, row as int, k, (group + 1) as nat),
                        forall|k: int| j <= k < 8 ==> canonical(#[trigger] sums@[k])
                            == lane(self.values(), x@, row as int, k, group as nat),
                    decreases 8 - j,
                {
                    proof {
                        lemma_fundamental_div_mod(x.len() as int, 8);
                        assert(8 * group as int + j < x.len()) by(nonlinear_arith)
                            requires group < x.len() / 8, j < 8, x.len() % 8 == 0,
                                x.len() as int == 8 * (x.len() as int / 8) + x.len() as int % 8;
                        assert(row as int * x.len() + 8 * group as int + j < self.count())
                            by(nonlinear_arith)
                            requires row < y.len(), self.count() == x.len() as int * y.len() as int, self.count() <= usize::MAX,
                                8 * group as int + j < x.len(), x.len() > 0;
                    }
                    let ghost col = 8 * group as int + j;
                    let weight = chunk.get(j);
                    assert(weight == chunk.values()[j as int]);
                    assert(chunk.values()[j as int] == self.values()[row as int * x.len() + group as int * 8 + j]);
                    assert(row as int * x.len() + col == row as int * x.len() + group as int * 8 + j)
                        by(nonlinear_arith) requires col == 8 * group as int + j;
                    assert(weight == self.values()[row as int * x.len() + col]);
                    assert(inputs@[j as int] == x@[col as int]);
                    let product = mul(weight, inputs[j]);
                    sums[j] = add(sums[j], product);
                    j += 1;
                }
                group += 1;
            }
            let mut sum = 0.0f32;
            let mut j = 0usize;
            while j < 8
                invariant native_model(), canonical(0.0f32) == 0.0f32, j <= 8,
                    canonical(sum) == reduce(sums@, j as nat),
                decreases 8 - j,
            {
                sum = add(sum, sums[j]);
                j += 1;
            }
            proof {
                let expected = Seq::new(8, |j: int| lane(self.values(), x@, row as int, j, (x.len() / 8) as nat));
                assert forall|k: int| 0 <= k < 8 implies canonical(#[trigger] sums@[k]) == canonical(expected[k]) by {
                    canonical_idempotent(sums@[k]);
                }
                reduce_congruent(sums@, expected, 8);
            }
            y[row] = sum;
            row += 1;
        }
    }
    #[inline]
    pub(crate) fn matvec(self, x: &[f32], y: &mut [f32])
        requires native_model(), x.len() > 0, x.len() % 8 == 0,
            self.count() == x.len() as int * old(y).len() as int,
        ensures final(y).len() == old(y).len(),
            forall|row: int| 0 <= row < final(y).len() ==>
                canonical(#[trigger] final(y)@[row]) == matrix(self.values(), x@, row),
            canonical_seq(final(y)@) == matrix_model(self.values(), canonical_seq(x@)),
    {
        debug_assert_eq!(x.len() % 8, 0);
        debug_assert_eq!(self.len(), x.len() * y.len());
        // Specialize before entering the arithmetic loops, so the storage enum
        // does not need to be inspected for every scalar weight.
        match self {
            Self::Native(w) => Self::Native(w).matvec_impl(x, y),
            Self::LittleEndian(w) => Self::LittleEndian(w).matvec_impl(x, y),
            Self::BFloat16(w) => Self::BFloat16(w).matvec_impl(x, y),
        }
        proof {
            canonical_seq_idempotent(x@);
            assert(related(x@, canonical_seq(x@)));
            assert(related(self.values(), self.values()));
            lemma_div_multiples_vanish(y.len() as int, x.len() as int);
            assert forall|row: int| 0 <= row < y.len() implies
                canonical(#[trigger] y@[row]) == matrix(self.values(), canonical_seq(x@), row) by {
                assert((row + 1) * x.len() <= self.count()) by(nonlinear_arith)
                    requires 0 <= row < y.len(), self.count() == x.len() as int * y.len() as int;
                matrix_congruent(self.values(), x@, self.values(), canonical_seq(x@), row);
            }
            assert(canonical_seq(y@) =~= matrix_model(self.values(), canonical_seq(x@)));
        }
    }
}
}

#[cfg(feature = "oblivious-embeddings")]
verus! {
impl<'a> Weights<'a> {
    /// Bridge the verified fixed-scan implementation to the decoder's exact
    /// embedding-row contract in each supported weight representation.
    pub(crate) fn embedding(self, token: usize, output: &mut [f32])
        requires old(output).len() > 0,
            self.count() % (old(output).len() as nat) == 0,
            (token as int + 1) * old(output).len() <= self.count(),
        ensures final(output).len() == old(output).len(),
            final(output)@ == self.values().subrange(token as int * old(output).len(),
                (token as int + 1) * old(output).len()),
            canonical_seq(final(output)@) == canonical_seq(self.values().subrange(
                token as int * old(output).len(), (token as int + 1) * old(output).len())),
    {
        let table = match self {
            Self::Native(w) => crate::embedding::Table::Native(w),
            Self::LittleEndian(w) => crate::embedding::Table::LittleEndian(w),
            Self::BFloat16(w) => crate::embedding::Table::BFloat16(w),
        };
        let width = output.len();
        proof {
            let start = token as int * width;
            let end = (token as int + 1) * width;
            assert(start >= 0 && start + width == end) by(nonlinear_arith)
                requires token >= 0, width > 0, start == token as int * width,
                    end == (token as int + 1) * width;
            lemma_div_is_ordered(end, self.count() as int, width as int);
            lemma_div_by_multiple(token as int + 1, width as int);
        }
        crate::embedding::scan(&table, token, output);
        assert forall|j:int| 0 <= j < width implies
            #[trigger] output@[j] == self.value(token as int * width + j) by {
            let k = token as int * width + j;
            assert(representation(output@[j]) == table.word(k));
            assert(table.word(k) == self.word(k));
            assert(exists|v:f32| #[trigger] representation(v) == self.word(k));
        }
        assert(output@ =~= self.values().subrange(token as int*width,(token as int+1)*width));
    }
}
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn embedding_selection_preserves_bits_in_every_storage_format() {
        // Include signed zero, infinities, subnormals and NaN payloads. Bitwise
        // selection must not let an unselected NaN contaminate the result.
        let words = [
            0u16, 0x8000, 0x7f80, 0xff80, 1, 0x807f, 0x7fc1, 0xffc2, 0x3f80, 0xc000, 0x7f7f, 0x0080,
        ];
        let native = words.map(|w| f32::from_bits((w as u32) << 16));
        let mut fp32 = [0u8; 48];
        let mut bf16 = [0u8; 24];
        for i in 0..words.len() {
            fp32[i * 4..i * 4 + 4].copy_from_slice(&native[i].to_le_bytes());
            bf16[i * 2..i * 2 + 2].copy_from_slice(&words[i].to_le_bytes());
        }
        for weights in [
            Weights::Native(&native),
            Weights::LittleEndian(&fp32),
            Weights::BFloat16(&bf16),
        ] {
            for width in [1, 3, 4, 12] {
                for token in 0..words.len() / width {
                    let mut out = [42.0f32; 12];
                    weights.embedding(token, &mut out[..width]);
                    for col in 0..width {
                        assert_eq!(out[col].to_bits(), native[token * width + col].to_bits());
                    }
                }
            }
        }
    }
    #[test]
    fn verified_matvec_preserves_original_eight_lane_reduction_and_overwrites_output() {
        // Keep the pre-verification implementation as a numerical-order oracle.
        // Starting the output with different histories must not change any bit.
        let mut weights = [0.0f32; 5 * 64];
        let mut input = [0.0f32; 64];
        let mut seed = 0x1234_5678u32;
        for value in weights.iter_mut().chain(input.iter_mut()) {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            *value = ((seed >> 8) as i32 - (1 << 23)) as f32 / 16777216.0;
        }
        for rows in [1, 2, 5] {
            for cols in [8, 16, 24, 64] {
                let w = &weights[..rows * cols];
                let x = &input[..cols];
                let mut reference = [0.0f32; 5];
                for (row, out) in w.chunks_exact(x.len()).zip(reference.iter_mut()) {
                    let mut sums = [0.0f32; 8];
                    for (a, b) in row.chunks_exact(8).zip(x.chunks_exact(8)) {
                        for j in 0..8 {
                            sums[j] += a[j] * b[j];
                        }
                    }
                    *out = sums.iter().sum();
                }
                let mut left = [f32::NAN; 5];
                let mut right = [f32::NEG_INFINITY; 5];
                Weights::Native(w).matvec(x, &mut left[..rows]);
                Weights::Native(w).matvec(x, &mut right[..rows]);
                for row in 0..rows {
                    assert_eq!(left[row].to_bits(), reference[row].to_bits());
                    assert_eq!(right[row].to_bits(), reference[row].to_bits());
                }
                assert!(left[rows..].iter().all(|v| v.is_nan()));
                assert!(right[rows..].iter().all(|v| *v == f32::NEG_INFINITY));
            }
        }
    }

    #[test]
    fn byte_storage_preserves_bits_and_matvec() {
        let native = [1.0, -2.0, 0.0, -0.0, 7.0, 0.25, 1e-20, 4.0];
        let mut bytes = [0u8; 32];
        for (i, v) in native.iter().enumerate() {
            bytes[i * 4..i * 4 + 4].copy_from_slice(&f32::to_le_bytes(*v));
        }
        let view = Weights::LittleEndian(&bytes);
        for (i, value) in native.iter().enumerate() {
            assert_eq!(view.get(i).to_bits(), value.to_bits());
        }
        let mut a = [0.0];
        let mut b = [0.0];
        Weights::Native(&native).matvec(&[0.5; 8], &mut a);
        view.matvec(&[0.5; 8], &mut b);
        assert_eq!(a, b);
        assert_eq!(view.slice(1, 2).get(0), -2.0);
    }

    #[test]
    fn bf16_expansion_exhaustively_preserves_original_bits() {
        // Includes every finite BF16 value, both zeros, infinities and NaN
        // payloads. No arithmetic occurs in storage expansion.
        for word in 0..=u16::MAX {
            let bytes = word.to_le_bytes();
            let view = Weights::BFloat16(&bytes);
            assert_eq!(view.len(), 1);
            assert_eq!(view.get(0).to_bits(), (word as u32) << 16);
        }
        let bytes = [0x80, 0x3f, 0x00, 0xc0, 0x00, 0x80];
        let view = Weights::BFloat16(&bytes);
        assert_eq!(view.len(), 3);
        let mut copied = [0.0; 2];
        view.slice(1, 3).copy_to(&mut copied);
        assert_eq!(copied[0].to_bits(), (-2.0f32).to_bits());
        assert_eq!(copied[1].to_bits(), (-0.0f32).to_bits());
    }

    #[test]
    fn all_storage_formats_have_bit_identical_fp32_matvec() {
        let mut native = [0.0; 7 * 64];
        let mut fp32 = [0u8; 7 * 64 * 4];
        let mut bf16 = [0u8; 7 * 64 * 2];
        let mut x = [0.0; 64];
        for (i, value) in x.iter_mut().enumerate() {
            *value = ((i % 13) as f32 - 6.0) / 7.0;
        }
        for (i, value) in native.iter_mut().enumerate() {
            let word = match i % 19 {
                0 => 0,
                1 => 0x8000,
                2 => 1,      // positive subnormal
                3 => 0x807f, // negative subnormal
                _ => (0x3c00 + ((i * 37) % 2048) as u16) | (((i % 2) as u16) << 15),
            };
            *value = f32::from_bits((word as u32) << 16);
            fp32[i * 4..i * 4 + 4].copy_from_slice(&value.to_le_bytes());
            bf16[i * 2..i * 2 + 2].copy_from_slice(&word.to_le_bytes());
        }
        for rows in [1, 2, 7] {
            for cols in [8, 16, 24, 64] {
                let mut a = [0.0; 7];
                let mut b = [0.0; 7];
                let mut c = [0.0; 7];
                Weights::Native(&native[..rows * cols]).matvec(&x[..cols], &mut a[..rows]);
                Weights::LittleEndian(&fp32[..rows * cols * 4]).matvec(&x[..cols], &mut b[..rows]);
                Weights::BFloat16(&bf16[..rows * cols * 2]).matvec(&x[..cols], &mut c[..rows]);
                for row in 0..rows {
                    assert_eq!(a[row].to_bits(), b[row].to_bits());
                    assert_eq!(a[row].to_bits(), c[row].to_bits());
                }
            }
        }
    }
}
