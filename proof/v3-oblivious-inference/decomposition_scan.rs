//! Fixed-width decomposition for the enrolled 2060-row Unicode table.
//! The caller pins the table contents, including unique keys and lengths 1..4.
#[inline(always)]
fn mask(condition: bool) -> u32 {
    core::hint::black_box(0u32.wrapping_sub(condition as u32))
}

#[inline(always)]
fn select(bits: u32, yes: u32, no: u32) -> u32 {
    no ^ ((yes ^ no) & bits)
}

#[inline(never)]
pub fn scan(table: &[u8; 49440], cp: u32, parts: &mut [u32; 4]) -> usize {
    let mut length = 1;
    let mut values = [cp, 0, 0, 0];
    for row in table.chunks_exact(24) {
        let word = |i: usize| u32::from_le_bytes(row[i..i + 4].try_into().unwrap());
        let found = mask(word(0) == cp);
        length = select(found, word(4), length);
        for i in 0..4 {
            values[i] = select(found, word(8 + 4 * i), values[i]);
        }
    }

    let syllable = cp.wrapping_sub(0xac00);
    let hangul = mask(syllable < 11172);
    let trailing = syllable % 28;
    let decomposed = [0x1100 + syllable / 588, 0x1161 + syllable % 588 / 28,
                      0x11a7 + trailing, 0];
    for i in 0..4 {
        parts[i] = select(hangul, decomposed[i], values[i]);
    }
    select(hangul, 2 + u32::from(trailing != 0), length) as usize
}
