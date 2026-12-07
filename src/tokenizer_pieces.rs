//! Deterministic pretokenization over the pinned public Unicode-category tables.
use vstd::prelude::*;
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::*;
use super::verified_core::in_ranges;
#[cfg(verus_keep_ghost)]
use super::verified_core::range_search;
use super::verified_tables::{LETTERS, NUMBERS, SPACES};

verus! {
broadcast use vstd::seq_lib::group_seq_properties;

pub open spec fn letter(c: char) -> bool { range_search(LETTERS@, c as u32, 0, LETTERS@.len() as int / 8) }
pub open spec fn number(c: char) -> bool { range_search(NUMBERS@, c as u32, 0, NUMBERS@.len() as int / 8) }
pub open spec fn space(c: char) -> bool { range_search(SPACES@, c as u32, 0, SPACES@.len() as int / 8) }
pub open spec fn newline(c: char) -> bool { c == '\r' || c == '\n' }
pub open spec fn accepted(c: char, kind: u8) -> bool {
    if kind == 0 { letter(c) }
    else if kind == 1 { !space(c) && !letter(c) && !number(c) }
    else if kind == 2 { newline(c) }
    else { space(c) }
}

fn accepts(c: char, kind: u8) -> (result: bool)
    ensures result == accepted(c, kind),
{
    if kind == 0 { in_ranges(LETTERS, c) }
    else if kind == 1 { !in_ranges(SPACES, c) && !in_ranges(LETTERS, c) && !in_ranges(NUMBERS, c) }
    else if kind == 2 { c == '\r' || c == '\n' }
    else { in_ranges(SPACES, c) }
}

pub open spec fn prefix_bytes(chars: Seq<char>, count: int) -> nat {
    encode_utf8(chars.take(count)).len()
}

pub proof fn prefix_properties(chars: Seq<char>, count: int)
    requires 0 <= count <= chars.len(),
    ensures prefix_bytes(chars, count) <= encode_utf8(chars).len(),
        is_char_boundary(encode_utf8(chars), prefix_bytes(chars, count) as int),
        (count > 0 ==> prefix_bytes(chars, count) > 0),
        (prefix_bytes(chars, count) < encode_utf8(chars).len()) == (count < chars.len()),
    decreases count,
{
    encode_utf8_valid_utf8(chars);
    if count == 0 {
        assert(chars.take(0) =~= Seq::<char>::empty());
    } else {
        encode_utf8_first_scalar(chars);
        prefix_properties(chars.drop_first(), count - 1);
        assert(chars.take(count) =~= seq![chars[0]] + chars.drop_first().take(count - 1));
        encode_utf8_concat(seq![chars[0]], chars.drop_first().take(count - 1));
        reveal_with_fuel(encode_utf8, 2);
        reveal(is_char_boundary);
    }
    assert(chars.take(chars.len() as int) =~= chars);
    if count < chars.len() {
        lemma_encode_utf8_len_strictly_monotonic(chars, count, chars.len() as int);
    }
}

pub proof fn prefix_next(chars: Seq<char>, count: int)
    requires 0 <= count < chars.len(),
    ensures prefix_bytes(chars, count + 1)
        == prefix_bytes(chars, count) + encode_scalar(chars[count] as u32).len(),
{
    assert(chars.take(count + 1) =~= chars.take(count).push(chars[count]));
    encode_utf8_push(chars.take(count), chars[count]);
}

#[verifier::opaque]
pub open spec fn scan_end(chars: Seq<char>, start: int, kind: u8) -> int
    decreases chars.len() - start,
{
    if start >= chars.len() || start < 0 || !accepted(chars[start], kind) { start }
    else { scan_end(chars, start + 1, kind) }
}

#[verifier::opaque]
pub open spec fn last_newline(chars: Seq<char>, start: int, count: int) -> nat
    decreases count - start,
{
    if count <= start { 0 }
    else if newline(chars[count - 1]) { prefix_bytes(chars, count) }
    else { last_newline(chars, start, count - 1) }
}

pub proof fn last_newline_properties(chars: Seq<char>, start: int, count: int)
    requires 0 <= start <= count <= chars.len(),
    ensures last_newline(chars, start, count) <= encode_utf8(chars).len(),
        is_char_boundary(encode_utf8(chars), last_newline(chars, start, count) as int),
    decreases count - start,
{
    reveal(last_newline);
    if count == start {
        encode_utf8_valid_utf8(chars);
    } else if newline(chars[count - 1]) {
        prefix_properties(chars, count);
    } else {
        last_newline_properties(chars, start, count - 1);
    }
}

pub proof fn scalar_width(c: char)
    ensures 1 <= encode_scalar(c as u32).len() <= 4,
{}

pub proof fn lower_ascii_width(c: char)
    requires lower(c) <= '\u{7f}',
    ensures encode_scalar(c as u32).len() == 1,
{
    assert(c as u32 <= 0x7f);
}

/// Character count, byte count, previous byte count, last newline byte count.
fn scan(text: &str, start: usize, kind: u8) -> (out: (usize, usize, usize, usize))
    requires start <= text@.len(),
    ensures start <= out.0 <= text@.len(), out.0 == scan_end(text@, start as int, kind),
        out.1 == prefix_bytes(text@, out.0 as int), out.1 <= text.len(),
        out.2 == if out.0 > start { prefix_bytes(text@, out.0 as int - 1) } else { 0 },
        out.3 == last_newline(text@, start as int, out.0 as int),
{
    let byte_len = text.as_bytes().len();
    assert(byte_len == encode_utf8(text@).len());
    proof { reveal(last_newline); }
    let mut count = 0usize;
    let mut bytes = 0usize;
    let mut previous = 0usize;
    let mut last = 0usize;
    for c in it: text.chars()
        invariant count == it.index(), it.seq() == text@, start <= text@.len(),
            byte_len == encode_utf8(text@).len(), byte_len == text.len(),
            bytes == prefix_bytes(text@, count as int), bytes <= text.len(),
            count >= start ==> scan_end(text@, start as int, kind) == scan_end(text@, count as int, kind),
            previous == if count > start { prefix_bytes(text@, count as int - 1) } else { 0 },
            last == last_newline(text@, start as int, count as int),
    {
        if count >= start && !accepts(c, kind) {
            proof { reveal(scan_end); }
            return (count, bytes, previous, last);
        }
        proof {
            scalar_width(c);
            prefix_next(text@, count as int);
            prefix_properties(text@, count as int + 1);
        }
        if count >= start { previous = bytes; }
        bytes += c.len_utf8();
        if count >= start && (c == '\r' || c == '\n') { last = bytes; }
        proof { reveal(last_newline); reveal(scan_end); }
        count += 1;
    }
    proof { reveal(scan_end); }
    (count, bytes, previous, last)
}

fn at(text: &str, index: usize) -> (out: Option<char>)
    ensures out == if index < text@.len() { Some(text@[index as int]) } else { None },
{
    let mut count = 0usize;
    for c in it: text.chars()
        invariant count == it.index(), it.seq() == text@, count <= index,
    {
        if count == index { return Some(c); }
        count += 1;
    }
    None
}

pub open spec fn lower(c: char) -> char { vstd::std_specs::char::to_ascii_lowercase(c) }

pub open spec fn contraction(chars: Seq<char>) -> int {
    if chars.len() < 2 || chars[0] != '\'' { 0 }
    else {
        let second = lower(chars[1]);
        if second == 's' || second == 't' || second == 'm' || second == 'd' || chars[1] == 'ſ' { 2 }
        else if chars.len() >= 3 && ((second == 'r' && lower(chars[2]) == 'e')
            || (second == 'v' && lower(chars[2]) == 'e')
            || (second == 'l' && lower(chars[2]) == 'l')) { 3 }
        else { 0 }
    }
}

/// Byte-length model; the newline branch directly uses the scan's byte offset.
pub open spec fn piece_value(chars: Seq<char>) -> nat {
    if chars.len() == 0 { 0 }
    else if contraction(chars) != 0 { prefix_bytes(chars, contraction(chars)) }
    else {
        let first = chars[0];
        let start = if !newline(first) && !letter(first) && !number(first) { 1int } else { 0int };
        let letters = scan_end(chars, start, 0);
        if letters > start { prefix_bytes(chars, letters) }
        else if number(first) { prefix_bytes(chars, 1) }
        else {
            let punctuation_start = if first == ' ' { 1int } else { 0int };
            let punctuation = scan_end(chars, punctuation_start, 1);
            if punctuation > punctuation_start { prefix_bytes(chars, scan_end(chars, punctuation, 2)) }
            else {
                let spaces = scan_end(chars, 0, 3);
                let last = last_newline(chars, 0, spaces);
                if last > 0 { last }
                else if spaces > 0 {
                    prefix_bytes(chars, if spaces < chars.len() && spaces > 1 { spaces - 1 } else { spaces })
                } else { prefix_bytes(chars, 1) }
            }
        }
    }
}

pub open spec fn piece_model(bytes: Seq<u8>) -> nat { piece_value(decode_utf8(bytes)) }

pub fn piece_len(text: &str) -> (out: usize)
    requires text.len() > 0,
    ensures 0 < out <= text.len(), out == piece_model(text.spec_bytes()),
        is_char_boundary(text.spec_bytes(), out as int),
{
    let byte_len = text.as_bytes().len();
    assert(byte_len == encode_utf8(text@).len());
    proof { encode_utf8_decode_utf8(text@); encode_utf8_valid_utf8(text@); }
    let first = at(text, 0).unwrap();
    if first == '\'' {
        if let Some(second) = at(text, 1) {
            let s = second.to_ascii_lowercase();
            if s == 's' || s == 't' || s == 'm' || s == 'd' || second == 'ſ' {
                proof { prefix_properties(text@, 2); prefix_next(text@, 0); prefix_next(text@, 1); scalar_width(second); }
                return 1 + second.len_utf8();
            }
            if let Some(third) = at(text, 2) {
                let t = third.to_ascii_lowercase();
                if (s == 'r' && t == 'e') || (s == 'v' && t == 'e') || (s == 'l' && t == 'l') {
                    proof {
                        lower_ascii_width(second); lower_ascii_width(third);
                        prefix_next(text@, 0); prefix_next(text@, 1); prefix_next(text@, 2);
                        prefix_properties(text@, 3);
                    }
                    return 3;
                }
            }
        }
    }
    let start = if first != '\r' && first != '\n'
        && !in_ranges(LETTERS, first) && !in_ranges(NUMBERS, first) { 1usize } else { 0usize };
    let letters = scan(text, start, 0);
    if letters.0 > start { proof { prefix_properties(text@, letters.0 as int); } return letters.1; }
    if in_ranges(NUMBERS, first) {
        proof { prefix_properties(text@, 1); prefix_next(text@, 0); }
        return first.len_utf8();
    }
    let punctuation_start = if first == ' ' { 1usize } else { 0usize };
    let punctuation = scan(text, punctuation_start, 1);
    if punctuation.0 > punctuation_start {
        let lines = scan(text, punctuation.0, 2);
        proof { prefix_properties(text@, lines.0 as int); }
        return lines.1;
    }
    let spaces = scan(text, 0, 3);
    if spaces.3 != 0 {
        proof { last_newline_properties(text@, 0, spaces.0 as int); }
        return spaces.3;
    }
    proof { prefix_properties(text@, spaces.0 as int); }
    if spaces.0 != 0 {
        if spaces.1 < text.len() && spaces.0 > 1 {
            proof { prefix_properties(text@, spaces.0 as int - 1); }
            return spaces.2;
        }
        proof { prefix_properties(text@, spaces.0 as int); }
        return spaces.1;
    }
    proof { prefix_properties(text@, 1); prefix_next(text@, 0); }
    first.len_utf8()
}

}
