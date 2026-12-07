//! Checked executable tokenizer primitives and their algorithmic models.
//! The models describe this implementation, not Hugging Face equivalence.
use vstd::prelude::*;
use super::TokenizerError;

verus! {

pub open spec fn word_value(data: Seq<u8>, index: int) -> u32 {
    vstd::bytes::spec_u32_from_le_bytes(data.subrange(4 * index, 4 * index + 4))
}

pub fn word(data: &[u8], index: usize) -> (value: u32)
    requires index < data.len() / 4,
    ensures value == word_value(data@, index as int),
{
    let i = index * 4;
    let bytes = [data[i], data[i + 1], data[i + 2], data[i + 3]];
    assert(bytes@ =~= data@.subrange(4 * index as int, 4 * index as int + 4));
    u32::from_le_bytes(bytes)
}

#[verifier::opaque]
pub open spec fn single_search(data: Seq<u8>, stride: int, key: u32,
    low: int, high: int) -> Option<int>
    decreases high - low,
{
    if low >= high { None } else {
        let mid = low + (high - low) / 2;
        let found = word_value(data, mid * stride);
        if found < key { single_search(data, stride, key, mid + 1, high) }
        else if found > key { single_search(data, stride, key, low, mid) }
        else { Some(mid * stride) }
    }
}

pub fn single_record(data: &[u8], stride: usize, key: u32) -> (result: Option<usize>)
    requires 1 <= stride <= 6,
    ensures match result {
        None => single_search(data@, stride as int, key, 0, data.len() as int / (stride as int * 4)) is None,
        Some(at) => single_search(data@, stride as int, key, 0, data.len() as int / (stride as int * 4)) == Some(at as int)
            && at + stride <= data.len() / 4 && word_value(data@, at as int) == key,
    },
{
    let mut low = 0usize;
    let mut high = data.len() / (stride * 4);
    while low < high
        invariant 1 <= stride <= 6, low <= high <= data.len() as int / (stride as int * 4),
            single_search(data@, stride as int, key, 0, data.len() as int / (stride as int * 4))
                == single_search(data@, stride as int, key, low as int, high as int),
        decreases high - low,
    {
        let mid = low + (high - low) / 2;
        assert((mid as int + 1) * stride <= data.len() / 4) by(nonlinear_arith)
            requires mid < high, high <= data.len() as int / (stride as int * 4), 1 <= stride <= 6;
        assert(0 <= mid as int * stride < data.len() / 4) by(nonlinear_arith)
            requires (mid as int + 1) * stride <= data.len() / 4, mid >= 0, stride >= 1;
        let at = mid * stride;
        assert(at as int + stride <= data.len() / 4) by(nonlinear_arith)
            requires at == mid as int * stride, (mid as int + 1) * stride <= data.len() / 4;
        let found = word(data, at);
        proof { reveal(single_search); }
        if found < key { low = mid + 1; }
        else if found > key { high = mid; }
        else { return Some(at); }
    }
    proof { reveal(single_search); }
    None
}

#[verifier::opaque]
pub open spec fn pair_search(data: Seq<u8>, stride: int, left: u32, right: u32,
    low: int, high: int) -> Option<int>
    decreases high - low,
{
    if low >= high { None } else {
        let mid = low + (high - low) / 2;
        let a = word_value(data, mid * stride);
        let b = word_value(data, mid * stride + 1);
        if a < left || (a == left && b < right) {
            pair_search(data, stride, left, right, mid + 1, high)
        } else if a > left || (a == left && b > right) {
            pair_search(data, stride, left, right, low, mid)
        } else { Some(mid * stride) }
    }
}

pub fn pair_record(data: &[u8], stride: usize, left: u32, right: u32) -> (result: Option<usize>)
    requires 2 <= stride <= 6,
    ensures match result {
        None => pair_search(data@, stride as int, left, right, 0, data.len() as int / (stride as int * 4)) is None,
        Some(at) => pair_search(data@, stride as int, left, right, 0, data.len() as int / (stride as int * 4)) == Some(at as int)
            && at + stride <= data.len() / 4 && word_value(data@, at as int) == left
            && word_value(data@, at as int + 1) == right,
    },
{
    let mut low = 0usize;
    let mut high = data.len() / (stride * 4);
    while low < high
        invariant 2 <= stride <= 6, low <= high <= data.len() as int / (stride as int * 4),
            pair_search(data@, stride as int, left, right, 0, data.len() as int / (stride as int * 4))
                == pair_search(data@, stride as int, left, right, low as int, high as int),
        decreases high - low,
    {
        let mid = low + (high - low) / 2;
        assert((mid as int + 1) * stride <= data.len() / 4) by(nonlinear_arith)
            requires mid < high, high <= data.len() as int / (stride as int * 4), 2 <= stride <= 6;
        assert(0 <= mid as int * stride < data.len() / 4) by(nonlinear_arith)
            requires (mid as int + 1) * stride <= data.len() / 4, mid >= 0, stride >= 1;
        let at = mid * stride;
        assert(at as int + stride <= data.len() / 4) by(nonlinear_arith)
            requires at == mid as int * stride, (mid as int + 1) * stride <= data.len() / 4;
        let a = word(data, at);
        let b = word(data, at + 1);
        proof { reveal(pair_search); }
        if a < left || (a == left && b < right) { low = mid + 1; }
        else if a > left || (a == left && b > right) { high = mid; }
        else { return Some(at); }
    }
    proof { reveal(pair_search); }
    None
}

#[verifier::opaque]
pub open spec fn range_search(data: Seq<u8>, cp: u32, low: int, high: int) -> bool
    decreases high - low,
{
    if low >= high { false } else {
        let mid = low + (high - low) / 2;
        if cp < word_value(data, mid * 2) { range_search(data, cp, low, mid) }
        else if cp > word_value(data, mid * 2 + 1) { range_search(data, cp, mid + 1, high) }
        else { true }
    }
}

pub fn in_ranges(data: &[u8], c: char) -> (result: bool)
    ensures result == range_search(data@, c as u32, 0, data.len() as int / 8),
{
    let cp = c as u32;
    let mut low = 0usize;
    let mut high = data.len() / 8;
    while low < high
        invariant cp == c as u32, low <= high <= data.len() / 8,
            range_search(data@, cp, 0, data.len() as int / 8)
                == range_search(data@, cp, low as int, high as int),
        decreases high - low,
    {
        let mid = low + (high - low) / 2;
        proof { reveal(range_search); }
        if cp < word(data, mid * 2) { high = mid; }
        else if cp > word(data, mid * 2 + 1) { low = mid + 1; }
        else { return true; }
    }
    proof { reveal(range_search); }
    false
}

pub open spec fn zero_bytes(bytes: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < bytes.len() ==> #[trigger] bytes[i] == 0
}
pub open spec fn zero_words(words: Seq<u32>) -> bool {
    forall|i: int| 0 <= i < words.len() ==> #[trigger] words[i] == 0
}

pub fn clear_bytes(bytes: &mut [u8])
    ensures final(bytes).len() == old(bytes).len(), zero_bytes(final(bytes)@),
{
    let mut i = 0usize;
    while i < bytes.len()
        invariant i <= bytes.len(), bytes.len() == old(bytes).len(),
            forall|j: int| 0 <= j < i ==> #[trigger] bytes@[j] == 0,
        decreases bytes.len() - i,
    { bytes[i] = 0; i += 1; }
}

pub fn clear_words(words: &mut [u32])
    ensures final(words).len() == old(words).len(), zero_words(final(words)@),
{
    let mut i = 0usize;
    while i < words.len()
        invariant i <= words.len(), words.len() == old(words).len(),
            forall|j: int| 0 <= j < i ==> #[trigger] words@[j] == 0,
        decreases words.len() - i,
    { words[i] = 0; i += 1; }
}

pub fn append(output: &mut [u8], used: &mut usize, bytes: &[u8]) -> (result: Result<(), TokenizerError>)
    requires *old(used) <= old(output).len(),
    ensures final(output).len() == old(output).len(), *final(used) <= final(output).len(),
        match result {
            Ok(()) => *final(used) == *old(used) + bytes.len()
                && final(output)@ == old(output)@.take(*old(used) as int) + bytes@
                    + old(output)@.skip(*old(used) as int + bytes.len()),
            Err(e) => e == TokenizerError::OutputTooSmall
                && bytes.len() > old(output).len() - *old(used)
                && final(output)@ == old(output)@ && *final(used) == *old(used),
        },
{
    if bytes.len() > output.len() - *used {
        return Err(TokenizerError::OutputTooSmall);
    }
    let start = *used;
    let mut i = 0usize;
    while i < bytes.len()
        invariant i <= bytes.len(), start == *old(used), *used == start,
            output.len() == old(output).len(), start + bytes.len() <= output.len(),
            forall|j: int| 0 <= j < output.len() ==> #[trigger] output@[j]
                == if start <= j < start + i { bytes@[j - start] } else { old(output)@[j] },
        decreases bytes.len() - i,
    { output[start + i] = bytes[i]; i += 1; }
    *used += bytes.len();
    assert(output@ =~= old(output)@.take(*old(used) as int) + bytes@
        + old(output)@.skip(*old(used) as int + bytes.len()));
    Ok(())
}

}
