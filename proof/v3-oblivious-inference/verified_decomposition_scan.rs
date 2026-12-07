//! Verified fixed-width scan for the opt-in canonical tokenizer source.
//! Each of the 2,060 rows has a key, a width, and four little-endian output words.
//! The historical attested scan remains in `decomposition_scan.rs`.
#[cfg(verus_keep_ghost)]
use crate::tokenizer::{
    verified_core::{single_search, word_value},
    verified_normalization::decomposition_value,
    verified_tables::DECOMPOSITIONS,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Keep the loop and its executable body shared with the standalone native audit.
#[cfg(verus_keep_ghost)]
macro_rules! bounded {
    ($cond:expr, [$($ann:tt)*], $body:block) => {
        vstd::prelude::verus_exec_expr!(while $cond $($ann)* $body)
    }
}
#[cfg(not(verus_keep_ghost))]
macro_rules! bounded {
    ($cond:expr, [$($ann:tt)*], $body:block) => { while $cond $body }
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn valid_row(table: Seq<u8>, row: int) -> bool {
    1 <= word_value(table, 6 * row + 1) <= 4
        && (row == 0 || word_value(table, 6 * (row - 1)) < word_value(table, 6 * row))
}

pub open spec fn schema(table: Seq<u8>) -> bool {
    table.len() == 49440
        && forall|row: int| 0 <= row < 2060 ==> #[trigger] valid_row(table, row)
}

proof fn ordered(table: Seq<u8>, lo: int, hi: int)
    requires schema(table), 0 <= lo < hi < 2060
    ensures word_value(table, 6 * lo) < word_value(table, 6 * hi)
    decreases hi - lo
{
    assert(valid_row(table, hi));
    if lo + 1 < hi {
        ordered(table, lo, hi - 1);
    }
}

proof fn search_hit(table: Seq<u8>, cp: u32, lo: int, hi: int, row: int)
    requires schema(table), 0 <= lo <= row < hi <= 2060, word_value(table, 6 * row) == cp
    ensures single_search(table, 6, cp, lo, hi) == Some(6 * row)
    decreases hi - lo
{
    reveal(single_search);
    let mid = lo + (hi - lo) / 2;
    if mid < row {
        ordered(table, mid, row);
        search_hit(table, cp, mid + 1, hi, row);
    }
    if mid > row {
        ordered(table, row, mid);
        search_hit(table, cp, lo, mid, row);
    }
}

proof fn search_range(table: Seq<u8>, cp: u32, lo: int, hi: int)
    requires 0 <= lo <= hi <= 2060
    ensures match single_search(table, 6, cp, lo, hi) {
        Some(at) => at % 6 == 0 && lo <= at / 6 < hi && word_value(table, at) == cp,
        None => true,
    }
    decreases hi - lo
{
    reveal(single_search);
    if lo < hi {
        let mid = lo + (hi - lo) / 2;
        let key = word_value(table, 6 * mid);
        if key < cp { search_range(table, cp, mid + 1, hi); }
        if key > cp { search_range(table, cp, lo, mid); }
    }
}

// A scan prefix contains the unique binary-search hit exactly when it reaches that row.
spec fn found(table: Seq<u8>, cp: u32, n: int) -> Option<int> {
    match single_search(table, 6, cp, 0, 2060) {
        Some(at) if at < 6 * n => Some(at),
        _ => None,
    }
}

spec fn width(table: Seq<u8>, hit: Option<int>) -> u32 {
    match hit { Some(at) => word_value(table, at + 1), None => 1 }
}

spec fn piece(table: Seq<u8>, cp: u32, hit: Option<int>, j: int) -> u32 {
    match hit {
        Some(at) => word_value(table, at + 2 + j),
        None => if j == 0 { cp } else { 0 },
    }
}

// Every slot is passed to the combining-class lookup, including inactive slots.
pub open spec fn lane(table: Seq<u8>, cp: u32, j: int) -> u32
    recommends 0 <= j < 4
{
    if 0xac00 <= cp < 0xd7a4 {
        let s = cp as int - 0xac00;
        if j == 0 { (0x1100 + s / 588) as u32 }
        else if j == 1 { (0x1161 + s % 588 / 28) as u32 }
        else if j == 2 { (0x11a7 + s % 28) as u32 }
        else { 0 }
    } else {
        match single_search(table, 6, cp, 0, 2060) {
            Some(at) => word_value(table, at + 2 + j),
            None => if j == 0 { cp } else { 0 },
        }
    }
}

proof fn step(table: Seq<u8>, cp: u32, n: int)
    requires schema(table), 0 <= n < 2060
    ensures found(table, cp, n + 1) == (if word_value(table, 6 * n) == cp {
        Some(6 * n)
    } else {
        found(table, cp, n)
    })
{
    search_range(table, cp, 0, 2060);
    if word_value(table, 6 * n) == cp {
        search_hit(table, cp, 0, 2060, n);
    }
}
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (if condition { u32::MAX } else { 0 })))]
fn mask(condition: bool) -> u32 {
    core::hint::black_box(0u32.wrapping_sub(condition as u32))
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => requires bits == 0 || bits == u32::MAX,
    ensures r == (if bits == 0 { no } else { yes })))]
fn select(bits: u32, yes: u32, no: u32) -> u32 {
    #[cfg(verus_keep_ghost)]
    proof! { assert(no ^ ((yes ^ no) & bits) == (if bits == 0 { no } else { yes })) by(bit_vector)
    requires bits == 0 || bits == u32::MAX; }
    no ^ ((yes ^ no) & bits)
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => requires i < 12360, ensures r == word_value(table@, i as int)))]
const fn word(table: &[u8; 49440], i: usize) -> u32 {
    let k = 4 * i;
    let b = [table[k], table[k + 1], table[k + 2], table[k + 3]];
    #[cfg(verus_keep_ghost)]
    proof! { assert(b@ =~= table@.subrange(k as int, k + 4)); }
    u32::from_le_bytes(b)
}

/// Evaluate once at compile time against the immutable table in the caller.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == schema(table@)))]
pub const fn check_schema(table: &[u8; 49440]) -> bool {
    let mut row = 0usize;
    let mut prev = 0u32;
    bounded!(row < 2060, [invariant row <= 2060,
        row > 0 ==> prev == word_value(table@, 6 * (row - 1)),
        forall|i: int| 0 <= i < row ==> #[trigger] valid_row(table@, i),
        decreases 2060 - row,], {
        let key = word(table, 6 * row);
        let len = word(table, 6 * row + 1);
        if (row != 0 && prev >= key) || len == 0 || len > 4 {
            #[cfg(verus_keep_ghost)]
            proof! { assert(!valid_row(table@, row as int)); }
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(valid_row(table@, row as int)); }
        prev = key;
        row += 1;
    });
    true
}

#[inline(never)]
#[cfg_attr(verus_keep_ghost, verus_spec(n =>
    requires schema(table@),
    ensures 1 <= n <= 4,
        forall|j: int| 0 <= j < 4 ==> #[trigger] final(parts)@[j] == lane(table@, cp, j),
        table@ == DECOMPOSITIONS@ ==> decomposition_value(cp) == Ok(final(parts)@.take(n as int))))]
pub fn scan(table: &[u8; 49440], cp: u32, parts: &mut [u32; 4]) -> usize {
    let mut length = 1;
    let mut values = [cp, 0, 0, 0];
    let mut row = 0usize;
    #[cfg(verus_keep_ghost)]
    proof! { search_range(table@, cp, 0, 2060); }
    bounded!(row < 2060, [invariant row <= 2060, schema(table@),
        length == width(table@, found(table@, cp, row as int)),
        forall|j: int| 0 <= j < 4 ==> #[trigger] values@[j] == piece(table@, cp, found(table@, cp, row as int), j),
        decreases 2060 - row,], {
        let base = 6 * row;
        let found_mask = mask(word(table, base) == cp);
        length = select(found_mask, word(table, base + 1), length);
        #[cfg(verus_keep_ghost)]
        proof! { step(table@, cp, row as int); }
        let mut j = 0usize;
        bounded!(j < 4, [invariant j <= 4, row < 2060, base == 6 * row, schema(table@),
            found_mask == (if word_value(table@, base as int) == cp { u32::MAX } else { 0 }),
            forall|k: int| 0 <= k < 4 ==> #[trigger] values@[k] == piece(table@, cp, found(table@, cp,
                if k < j { row + 1 } else { row as int }), k),
            decreases 4 - j,], {
            #[cfg(verus_keep_ghost)]
            proof! { step(table@, cp, row as int); }
            values[j] = select(found_mask, word(table, base + 2 + j), values[j]);
            j += 1;
        });
        row += 1;
    });

    let syllable = cp.wrapping_sub(0xac00);
    let hangul = mask(syllable < 11172);
    let trailing = syllable % 28;
    let decomposed = [
        0x1100 + syllable / 588,
        0x1161 + syllable % 588 / 28,
        0x11a7 + trailing,
        0,
    ];
    let mut i = 0usize;
    bounded!(i < 4, [invariant i <= 4, hangul == 0 || hangul == u32::MAX,
        forall|k: int| 0 <= k < i ==> #[trigger] parts@[k] == (if hangul == 0 { values@[k] } else { decomposed@[k] }),
        decreases 4 - i,], {
        parts[i] = select(hangul, decomposed[i], values[i]);
        i += 1;
    });
    let n = select(hangul, 2 + (trailing != 0) as u32, length) as usize;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((cp.wrapping_sub(0xac00u32) < 11172u32) == (0xac00u32 <= cp && cp < 0xd7a4u32)) by(bit_vector);
        assert forall|j: int| 0 <= j < 4 implies #[trigger] parts@[j] == lane(table@,cp,j) by {
            if hangul != 0 {
                assert(syllable == (cp - 0xac00) as u32);
            } else { search_range(table@, cp, 0, 2060); }
        }
        if hangul != 0 {
            assert(syllable == (cp - 0xac00) as u32);
            if trailing == 0 { assert(parts@.take(n as int) =~= seq![decomposed[0], decomposed[1]]); }
            else { assert(parts@.take(n as int) =~= seq![decomposed[0], decomposed[1]].push(decomposed[2])); }
        } else {
            search_range(table@, cp, 0, 2060);
            match single_search(table@, 6, cp, 0, 2060) {
                None => { assert(parts@.take(1) =~= seq![cp]); }
                Some(a) => {
                    assert(valid_row(table@, a / 6));
                    assert(parts@.take(n as int) =~= Seq::new(n as nat, |j: int| word_value(table@, a + 2 + j)));
                }
            }
        }
    }
    n
}
