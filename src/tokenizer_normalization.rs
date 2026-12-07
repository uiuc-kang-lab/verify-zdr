//! Checked normalization implementation and its exact algorithmic model.
//! Table schema is checked where needed; no Unicode-normalization theorem is assumed.
use vstd::prelude::*;
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;
use super::TokenizerError;
use super::verified_core::{word, single_record, pair_record};
#[cfg(verus_keep_ghost)]
use super::verified_core::{word_value, single_search, pair_search};
use super::verified_tables::{COMBINING, COMPOSITIONS, DECOMPOSITIONS};

verus! {

pub open spec fn combining_value(cp: u32) -> u32 {
    match single_search(COMBINING@, 2, cp, 0, COMBINING@.len() as int / 8) {
        Some(at) => word_value(COMBINING@, at + 1), None => 0,
    }
}
fn combining(cp: u32) -> (result: u32)
    ensures result == combining_value(cp),
{
    match single_record(COMBINING, 2, cp) {
        Some(at) => word(COMBINING, at + 1), None => 0,
    }
}

pub open spec fn compose_value(left: u32, right: u32) -> Option<u32> {
    if 0x1100 <= left < 0x1113 && 0x1161 <= right < 0x1176 {
        Some((0xac00 + (left - 0x1100) * 588 + (right - 0x1161) * 28) as u32)
    } else if 0xac00 <= left < 0xac00 + 11172 && (left - 0xac00) % 28 == 0
        && 0x11a8 <= right < 0x11c3 {
        Some((left + right - 0x11a7) as u32)
    } else {
        match pair_search(COMPOSITIONS@, 3, left, right, 0, COMPOSITIONS@.len() as int / 12) {
            Some(at) => Some(word_value(COMPOSITIONS@, at + 2)), None => None,
        }
    }
}
fn compose(left: u32, right: u32) -> (result: Option<u32>)
    ensures result == compose_value(left, right),
{
    if 0x1100 <= left && left < 0x1113 && 0x1161 <= right && right < 0x1176 {
        return Some(0xac00 + (left - 0x1100) * 588 + (right - 0x1161) * 28);
    }
    if 0xac00 <= left && left < 0xac00 + 11172 && (left - 0xac00) % 28 == 0
        && 0x11a8 <= right && right < 0x11c3 {
        return Some(left + right - 0x11a7);
    }
    match pair_record(COMPOSITIONS, 3, left, right) {
        Some(at) => Some(word(COMPOSITIONS, at + 2)), None => None,
    }
}

#[verifier::opaque]
pub open spec fn insertion_at(xs: Seq<u32>, cp: u32, n: int) -> int
    decreases n,
{
    if n <= 0 || combining_value(cp) == 0 || combining_value(xs[n - 1]) == 0
        || combining_value(xs[n - 1]) <= combining_value(cp) { n }
    else { insertion_at(xs, cp, n - 1) }
}
pub open spec fn insert_value(xs: Seq<u32>, cp: u32) -> Seq<u32> {
    let at = insertion_at(xs, cp, xs.len() as int);
    xs.take(at) + seq![cp] + xs.skip(at)
}

fn push_ordered(cp: u32, chars: &mut [u32], used: &mut usize)
    requires *old(used) < old(chars).len(),
    ensures final(chars).len() == old(chars).len(), *final(used) == *old(used) + 1,
        final(chars)@.take(*final(used) as int) == insert_value(old(chars)@.take(*old(used) as int), cp),
{
    let ghost before = chars@.take(*used as int);
    let start = *used;
    let cc = combining(cp);
    let mut at = start;
    while cc != 0 && at != 0 && combining(chars[at - 1]) > cc
        invariant chars.len() == old(chars).len(), *used == start, start < chars.len(),
            before == old(chars)@.take(start as int), start == *old(used), at <= start,
            insertion_at(before, cp, start as int) == insertion_at(before, cp, at as int),
            forall|j: int| 0 <= j < at ==> #[trigger] chars@[j] == before[j],
            forall|j: int| at < j <= start ==> #[trigger] chars@[j] == before[j - 1],
            cc == combining_value(cp),
        decreases at,
    {
        proof { reveal(insertion_at); }
        chars[at] = chars[at - 1];
        at -= 1;
    }
    proof { reveal(insertion_at); }
    assert(insertion_at(before, cp, at as int) == at as int);
    chars[at] = cp;
    *used += 1;
    assert(chars@.take(*used as int) =~= before.take(at as int) + seq![cp] + before.skip(at as int));
}

pub open spec fn decomposition_value(cp: u32) -> Result<Seq<u32>, TokenizerError> {
    if 0xac00 <= cp < 0xac00 + 11172 {
        let s = (cp - 0xac00) as u32;
        let first = seq![(0x1100 + s / 588) as u32, (0x1161 + s % 588 / 28) as u32];
        if s % 28 == 0 { Ok(first) } else { Ok(first.push((0x11a7 + s % 28) as u32)) }
    } else {
        match single_search(DECOMPOSITIONS@, 6, cp, 0, DECOMPOSITIONS@.len() as int / 24) {
            None => Ok(seq![cp]),
            Some(at) => {
                let n = word_value(DECOMPOSITIONS@, at + 1);
                if n > 4 { Err(TokenizerError::InvalidToken) }
                else { Ok(Seq::new(n as nat, |i: int| word_value(DECOMPOSITIONS@, at + 2 + i))) }
            },
        }
    }
}
fn decomposition(cp: u32, parts: &mut [u32; 4]) -> (result: Result<usize, TokenizerError>)
    ensures match result {
        Ok(n) => n <= 4 && decomposition_value(cp) == Ok(final(parts)@.take(n as int)),
        Err(e) => decomposition_value(cp) == Err(e),
    },
{
    if 0xac00 <= cp && cp < 0xac00 + 11172 {
        let s = cp - 0xac00;
        parts[0] = 0x1100 + s / 588;
        parts[1] = 0x1161 + s % 588 / 28;
        if s % 28 == 0 {
            assert(parts@.take(2) =~= seq![parts[0], parts[1]]);
            return Ok(2);
        }
        parts[2] = 0x11a7 + s % 28;
        assert(parts@.take(3) =~= seq![parts[0], parts[1]].push(parts[2]));
        return Ok(3);
    }
    match single_record(DECOMPOSITIONS, 6, cp) {
        None => {
            parts[0] = cp;
            assert(parts@.take(1) =~= seq![cp]);
            Ok(1)
        },
        Some(at) => {
            let n = word(DECOMPOSITIONS, at + 1) as usize;
            if n > 4 { return Err(TokenizerError::InvalidToken); }
            let mut i = 0usize;
            while i < n
                invariant n <= 4, i <= n, at + 6 <= DECOMPOSITIONS@.len() / 4,
                    n == word_value(DECOMPOSITIONS@, at as int + 1),
                    forall|j: int| 0 <= j < i ==> #[trigger] parts@[j] == word_value(DECOMPOSITIONS@, at as int + 2 + j),
                decreases n - i,
            { parts[i] = word(DECOMPOSITIONS, at + 2 + i); i += 1; }
            assert(parts@.take(n as int) =~= Seq::new(n as nat, |j: int| word_value(DECOMPOSITIONS@, at as int + 2 + j)));
            Ok(n)
        },
    }
}

#[verifier::opaque]
pub open spec fn insert_many(xs: Seq<u32>, parts: Seq<u32>, n: nat) -> Seq<u32>
    decreases n,
{
    if n == 0 { xs } else { insert_value(insert_many(xs, parts, (n - 1) as nat), parts[n - 1]) }
}
#[verifier::opaque]
pub open spec fn decompose_from(text: Seq<char>, xs: Seq<u32>, capacity: nat) -> Result<Seq<u32>, TokenizerError>
    decreases text.len(),
{
    if text.len() == 0 { Ok(xs) } else {
        match decomposition_value(text[0] as u32) {
            Err(e) => Err(e),
            Ok(parts) => if xs.len() + parts.len() > capacity { Err(TokenizerError::ScratchTooSmall) }
                else { decompose_from(text.drop_first(), insert_many(xs, parts, parts.len()), capacity) },
        }
    }
}
fn decompose_text(text: &str, chars: &mut [u32]) -> (result: Result<usize, TokenizerError>)
    ensures final(chars).len() == old(chars).len(), match result {
        Ok(n) => n <= final(chars).len() && decompose_from(text@, Seq::empty(), final(chars).len() as nat) == Ok(final(chars)@.take(n as int)),
        Err(e) => decompose_from(text@, Seq::empty(), final(chars).len() as nat) == Err(e),
    },
{
    let mut used = 0usize;
    assert(chars@.take(0) =~= Seq::<u32>::empty());
    let mut iterator = text.chars();
    loop
        invariant chars.len() == old(chars).len(), used <= chars.len(),
            IteratorSpec::decrease(&iterator) is Some,
            decompose_from(text@, Seq::empty(), chars.len() as nat)
                == decompose_from(IteratorSpec::remaining(&iterator), chars@.take(used as int), chars.len() as nat),
        decreases IteratorSpec::decrease(&iterator)->0,
    {
        let ghost remaining = IteratorSpec::remaining(&iterator);
        let item = iterator.next();
        proof { reveal(decompose_from); }
        let c = match item { None => return Ok(used), Some(c) => c };
        let mut parts = [0u32; 4];
        let n = match decomposition(c as u32, &mut parts) { Ok(n) => n, Err(e) => return Err(e) };
        if n > chars.len() - used { return Err(TokenizerError::ScratchTooSmall); }
        let ghost initial = chars@.take(used as int);
        let start = used;
        let mut i = 0usize;
        proof { reveal(insert_many); }
        while i < n
            invariant chars.len() == old(chars).len(), start + n <= chars.len(), n <= 4,
                i <= n, used == start + i,
                chars@.take(used as int) == insert_many(initial, parts@.take(n as int), i as nat),
            decreases n - i,
        {
            push_ordered(parts[i], chars, &mut used);
            i += 1;
            proof { reveal(insert_many); }
        }
    }
}

pub open spec fn compose_step(xs: Seq<u32>, cp: u32, starter: Option<int>, previous: u32)
    -> (Seq<u32>, Option<int>, u32)
{
    let cc = combining_value(cp);
    let appended = (xs.push(cp), if cc == 0 { Some(xs.len() as int) } else { starter }, cc);
    match starter {
        Some(start) => if previous == 0 || previous < cc {
            match compose_value(xs[start], cp) {
                Some(composed) => (xs.update(start, composed), starter, previous),
                None => appended,
            }
        } else { appended },
        None => appended,
    }
}
#[verifier::opaque]
pub open spec fn compose_from(input: Seq<u32>, i: int, xs: Seq<u32>, starter: Option<int>, previous: u32) -> Seq<u32>
    decreases input.len() - i,
{
    if i >= input.len() { xs } else {
        let next = compose_step(xs, input[i], starter, previous);
        compose_from(input, i + 1, next.0, next.1, next.2)
    }
}
pub open spec fn compose_model(input: Seq<u32>) -> Seq<u32> {
    compose_from(input, 0, Seq::empty(), None, 0)
}
fn compose_chars(chars: &mut [u32], used: usize) -> (written: usize)
    requires used <= old(chars).len(),
    ensures final(chars).len() == old(chars).len(), written <= used,
        final(chars)@.take(written as int) == compose_model(old(chars)@.take(used as int)),
{
    let ghost input = chars@.take(used as int);
    let mut written = 0usize;
    let mut starter: Option<usize> = None;
    let mut previous = 0u32;
    let mut i = 0usize;
    assert(chars@.take(0) =~= Seq::<u32>::empty());
    while i < used
        invariant chars.len() == old(chars).len(), written <= i <= used <= chars.len(),
            input.len() == used,
            match starter { Some(at) => at < written, None => true },
            forall|j: int| i <= j < used ==> #[trigger] chars@[j] == input[j],
            compose_model(input) == compose_from(input, i as int, chars@.take(written as int),
                match starter { Some(at) => Some(at as int), None => None }, previous),
        decreases used - i,
    {
        let cp = chars[i];
        let cc = combining(cp);
        let ghost before = chars@.take(written as int);
        let ghost next = compose_step(before, cp, match starter { Some(at) => Some(at as int), None => None }, previous);
        proof { reveal(compose_from); }
        assert(compose_model(input) == compose_from(input, i as int + 1, next.0, next.1, next.2));
        if let Some(start) = starter {
            if previous == 0 || previous < cc {
                if let Some(composed) = compose(chars[start], cp) {
                    chars[start] = composed;
                    assert(chars@.take(written as int) =~= before.update(start as int, composed));
                    assert(next.0 == chars@.take(written as int));
                    assert(next.1 == Some(start as int) && next.2 == previous);
                    i += 1;
                    continue;
                }
            }
        }
        if cc == 0 { starter = Some(written); }
        chars[written] = cp;
        written += 1;
        previous = cc;
        assert(chars@.take(written as int) =~= before.push(cp));
        assert(next.0 == chars@.take(written as int));
        assert(next.1 == (match starter { Some(at) => Some(at as int), None => None }) && next.2 == previous);
        i += 1;
    }
    proof { reveal(compose_from); }
    written
}

fn encode_cp(cp: u32, out: &mut [u8; 4]) -> (result: Result<usize, TokenizerError>)
    ensures match result {
        Ok(n) => 1 <= n <= 4 && vstd::utf8::is_scalar(cp)
            && final(out)@.take(n as int) == vstd::utf8::encode_scalar(cp),
        Err(e) => e == TokenizerError::InvalidToken && !vstd::utf8::is_scalar(cp),
    },
{
    if cp <= 0x7f {
        out[0] = (cp & 0x7f) as u8;
        assert(out@.take(1) =~= vstd::utf8::encode_scalar(cp));
        Ok(1)
    } else if cp <= 0x7ff {
        out[0] = 0xc0 | ((cp >> 6) & 0x1f) as u8;
        out[1] = 0x80 | (cp & 0x3f) as u8;
        assert(out@.take(2) =~= vstd::utf8::encode_scalar(cp));
        Ok(2)
    } else if cp <= 0xffff && !(0xd800 <= cp && cp <= 0xdfff) {
        out[0] = 0xe0 | ((cp >> 12) & 0x0f) as u8;
        out[1] = 0x80 | ((cp >> 6) & 0x3f) as u8;
        out[2] = 0x80 | (cp & 0x3f) as u8;
        assert(out@.take(3) =~= vstd::utf8::encode_scalar(cp));
        Ok(3)
    } else if 0x10000 <= cp && cp <= 0x10ffff {
        out[0] = 0xf0 | ((cp >> 18) & 0x07) as u8;
        out[1] = 0x80 | ((cp >> 12) & 0x3f) as u8;
        out[2] = 0x80 | ((cp >> 6) & 0x3f) as u8;
        out[3] = 0x80 | (cp & 0x3f) as u8;
        assert(out@.take(4) =~= vstd::utf8::encode_scalar(cp));
        Ok(4)
    } else { Err(TokenizerError::InvalidToken) }
}
#[verifier::opaque]
pub open spec fn encode_from(input: Seq<u32>, i: int, bytes: Seq<u8>, capacity: nat) -> Result<Seq<u8>, TokenizerError>
    decreases input.len() - i,
{
    if i >= input.len() { Ok(bytes) }
    else if !vstd::utf8::is_scalar(input[i]) { Err(TokenizerError::InvalidToken) }
    else {
        let encoded = vstd::utf8::encode_scalar(input[i]);
        if bytes.len() + encoded.len() > capacity { Err(TokenizerError::NormalizationTooSmall) }
        else { encode_from(input, i + 1, bytes + encoded, capacity) }
    }
}
fn encode_chars(chars: &[u32], bytes: &mut [u8]) -> (result: Result<usize, TokenizerError>)
    ensures final(bytes).len() == old(bytes).len(), match result {
        Ok(n) => n <= final(bytes).len() && encode_from(chars@, 0, Seq::empty(), final(bytes).len() as nat) == Ok(final(bytes)@.take(n as int)),
        Err(e) => encode_from(chars@, 0, Seq::empty(), final(bytes).len() as nat) == Err(e),
    },
{
    let mut used = 0usize;
    let mut i = 0usize;
    assert(bytes@.take(0) =~= Seq::<u8>::empty());
    while i < chars.len()
        invariant bytes.len() == old(bytes).len(), used <= bytes.len(), i <= chars.len(),
            encode_from(chars@, 0, Seq::empty(), bytes.len() as nat)
                == encode_from(chars@, i as int, bytes@.take(used as int), bytes.len() as nat),
        decreases chars.len() - i,
    {
        proof { reveal(encode_from); }
        let mut encoded = [0u8; 4];
        let n = match encode_cp(chars[i], &mut encoded) { Ok(n) => n, Err(e) => return Err(e) };
        if n > bytes.len() - used { return Err(TokenizerError::NormalizationTooSmall); }
        let ghost before = bytes@.take(used as int);
        let mut j = 0usize;
        while j < n
            invariant bytes.len() == old(bytes).len(), used + n <= bytes.len(), j <= n <= 4,
                before.len() == used,
                forall|k: int| 0 <= k < used ==> #[trigger] bytes@[k] == before[k],
                forall|k: int| 0 <= k < j ==> #[trigger] bytes@[used as int + k] == encoded@[k],
            decreases n - j,
        {
            bytes[used + j] = encoded[j]; j += 1;
        }
        assert forall|k: int| 0 <= k < used as int + n as int implies
            bytes@[k] == (before + encoded@.take(n as int))[k] by {
            if k < used {
                assert(bytes@[k] == before[k]);
            } else {
                assert(bytes@[used as int + (k - used as int)] == encoded@[k - used as int]);
                assert((before + encoded@.take(n as int))[k] == encoded@[k - used as int]);
            }
        }
        assert(bytes@.take(used as int + n as int) =~= before + encoded@.take(n as int));
        used += n;
        i += 1;
    }
    proof { reveal(encode_from); }
    Ok(used)
}

pub open spec fn normalize_model(text: Seq<u8>, scratch_capacity: nat, byte_capacity: nat)
    -> Result<Seq<u8>, TokenizerError>
{
    if !vstd::utf8::valid_utf8(text) { Err(TokenizerError::InvalidToken) }
    else {
        match decompose_from(vstd::utf8::decode_utf8(text), Seq::empty(), scratch_capacity) {
            Err(e) => Err(e),
            Ok(chars) => encode_from(compose_model(chars), 0, Seq::empty(), byte_capacity),
        }
    }
}

pub fn normalize(text: &str, chars: &mut [u32], bytes: &mut [u8]) -> (result: Result<usize, TokenizerError>)
    ensures final(chars).len() == old(chars).len(), final(bytes).len() == old(bytes).len(),
        match result {
            Ok(n) => n <= final(bytes).len() && normalize_model(text.spec_bytes(), final(chars).len() as nat, final(bytes).len() as nat)
                == Ok(final(bytes)@.take(n as int)),
            Err(e) => normalize_model(text.spec_bytes(), final(chars).len() as nat, final(bytes).len() as nat) == Err(e),
        },
{
    proof {
        vstd::utf8::encode_utf8_valid_utf8(text@);
        vstd::utf8::encode_utf8_decode_utf8(text@);
    }
    let used = match decompose_text(text, chars) { Ok(n) => n, Err(e) => return Err(e) };
    let written = compose_chars(chars, used);
    encode_chars(&chars[..written], bytes)
}

}
