//! Immutable public tokenizer tables, with checked executable accesses.
//! Opacity limits proof expansion; it does not replace any executable body.
//! The proof identifies these table values, but does not certify their HF origin.
use vstd::prelude::*;
use super::{TokenizerError, VOCABULARY, BASE_VOCABULARY};
use super::verified_core::word;
#[cfg(verus_keep_ghost)]
use super::verified_core::word_value;

verus! {

#[verifier::opaque]
pub const OFFSETS: &[u8; 606680] = include_bytes!("../models/tokenizer/offsets.bin");
#[verifier::opaque]
pub const BYTES: &[u8; 976309] = include_bytes!("../models/tokenizer/bytes.bin");
#[verifier::opaque]
pub const BYTE_TOKENS: &[u8; 1024] = include_bytes!("../models/tokenizer/byte_tokens.bin");
#[verifier::opaque]
pub const MERGES: &[u8; 2422192] = include_bytes!("../models/tokenizer/merges.bin");
#[verifier::opaque]
pub const LETTERS: &[u8; 5416] = include_bytes!("../models/tokenizer/letters.bin");
#[verifier::opaque]
pub const NUMBERS: &[u8; 1152] = include_bytes!("../models/tokenizer/numbers.bin");
#[verifier::opaque]
pub const SPACES: &[u8; 80] = include_bytes!("../models/tokenizer/spaces.bin");
#[verifier::opaque]
pub const DECOMPOSITIONS: &[u8; 49440] = include_bytes!("../models/tokenizer/decompositions.bin");
#[verifier::opaque]
pub const COMPOSITIONS: &[u8; 11280] = include_bytes!("../models/tokenizer/compositions.bin");
#[verifier::opaque]
pub const COMBINING: &[u8; 6480] = include_bytes!("../models/tokenizer/combining.bin");

pub open spec fn special(id: u32) -> bool { BASE_VOCABULARY <= id < 151_657 }

pub fn is_special(id: u32) -> (result: bool)
    ensures result == special(id),
{ BASE_VOCABULARY <= id && id < 151_657 }

pub open spec fn token_model(id: u32) -> Result<Seq<u8>, TokenizerError> {
    if id >= VOCABULARY { Err(TokenizerError::InvalidToken) }
    else {
        let start = word_value(OFFSETS@, id as int) as int;
        let end = word_value(OFFSETS@, id as int + 1) as int;
        if start <= end && end <= BYTES@.len() { Ok(BYTES@.subrange(start, end)) }
        else { Err(TokenizerError::InvalidToken) }
    }
}

/// Return a table slice after checking both offsets. Malformed public tables
/// fail closed instead of requiring an unchecked validity premise.
pub fn token_bytes(id: u32) -> (result: Result<&'static [u8], TokenizerError>)
    ensures match result {
        Ok(bytes) => token_model(id) == Ok(bytes@),
        Err(e) => token_model(id) == Err(e),
    },
{
    if id >= VOCABULARY { return Err(TokenizerError::InvalidToken); }
    let start = word(OFFSETS, id as usize) as usize;
    let end = word(OFFSETS, id as usize + 1) as usize;
    if start > end || end > BYTES.len() { return Err(TokenizerError::InvalidToken); }
    Ok(&BYTES[start..end])
}

/// Scan the offset table once, including its final sentinel. An out-of-range
/// ID selects zero bounds. The caller checks ID validity independently.
#[cfg(feature = "v3-oblivious")]
#[inline(never)]
fn reply_bounds(id: u32) -> (out: (u32,u32))
    ensures id < VOCABULARY ==> out == (word_value(OFFSETS@,id as int), word_value(OFFSETS@,id as int+1)),
{
    let mut start = 0;
    let mut end = 0;
    let mut row = 0usize;
    while row <= VOCABULARY as usize
        invariant row <= VOCABULARY+1,
            id < row ==> start == word_value(OFFSETS@,id as int),
            id as int+1 < row ==> end == word_value(OFFSETS@,id as int+1),
        decreases VOCABULARY+1-row,
    {
        let value = word(OFFSETS,row);
        start = crate::embedding::select(row == id as usize,start,value);
        end = crate::embedding::select(row > 0 && row-1 == id as usize,end,value);
        row += 1;
    }
    (start,end)
}

/// Each of the 128 residue classes can contain at most one selected byte.
/// Scan a class at public addresses, then rotate the gathered bytes into
/// logical order by scanning the small scratch row for every output byte.
#[cfg(feature = "v3-oblivious")]
#[inline(never)]
fn gather_reply(start: usize, len: usize, output: &mut [u8;128])
    requires len <= 128, start as int+len <= BYTES.len(),
    ensures final(output)@.take(len as int) == BYTES@.subrange(start as int,start+len),
{
    let mut lanes = [0u8;128];
    let mut lane = 0usize;
    while lane < 128
        invariant lane <= 128, len <= 128, start as int+len <= BYTES.len(),
            forall|k:int| 0 <= k < len && (start+k)%128 < lane ==>
                lanes@[(start+k)%128] == #[trigger] BYTES@[start+k],
        decreases 128-lane,
    {
        let mut j = lane;
        let mut byte = 0u32;
        while j < BYTES.len()
            invariant j%128 == lane, lane < 128, j <= BYTES.len()+127,
                len <= 128, start as int+len <= BYTES.len(),
                forall|k:int| 0 <= k < len && (start+k)%128 == lane && start+k < j ==>
                    byte == #[trigger] BYTES@[start+k] as u32,
            decreases BYTES.len()+127-j,
        {
            let take = (start <= j) & (j < start+len);
            byte = crate::embedding::select(take,byte,BYTES[j] as u32);
            assert forall|k:int| 0 <= k < len && (start+k)%128 == lane && start+k < j+128
                implies byte == #[trigger] BYTES@[start+k] as u32 by {
                if start+k != j {
                    assert(start+k <= j as int-128) by(nonlinear_arith)
                        requires (start+k)%128 == j%128, start+k < j+128, start+k != j, start+k >= 0;
                }
            }
            j += 128;
        }
        lanes[lane] = byte as u8;
        lane += 1;
    }
    let mut i = 0usize;
    while i < 128
        invariant i <= 128, len <= 128, start as int+len <= BYTES.len(),
            forall|k:int| 0 <= k < len ==> lanes@[(start+k)%128] == #[trigger] BYTES@[start+k],
            forall|k:int| 0 <= k < i && k < len ==> #[trigger] output@[k] == BYTES@[start+k],
        decreases 128-i,
    {
        let target = (start+i)%128;
        let mut v = 0u32;
        let mut k = 0usize;
        while k < 128
            invariant k <= 128, target < 128, target < k ==> v == lanes@[target as int] as u32,
            decreases 128-k,
        {
            v = crate::embedding::select(k == target,v,lanes[k] as u32);
            k += 1;
        }
        output[i] = v as u8;
        i += 1;
    }
    assert(output@.take(len as int) =~= BYTES@.subrange(start as int,start+len));
}

/// Carry the private validity flag separately from the borrowed slice so
/// both slot descriptors can be stored before interpreting either flag.
#[derive(Clone,Copy)]
pub(super) struct ReplyBytes<'a> {
    pub(super) bytes: &'a [u8],
    pub(super) used: usize,
    pub(super) valid: bool,
}

impl ReplyBytes<'_> {
    pub(super) open spec fn resolves(self, id: u32, skip: bool) -> bool {
        self.used <= self.bytes.len() && (
            if skip && special(id) { self.valid && self.used == 0 }
            else if self.valid { token_model(id) == Ok(self.bytes@.take(self.used as int)) }
            else { self.used == 0 && token_model(id) == Err(TokenizerError::InvalidToken) })
    }
}

#[cfg(feature = "v3-oblivious")]
pub(super) fn reply_bytes<'a>(id: u32, scratch: &'a mut [u8;128], skip_special: bool)
    -> (result: ReplyBytes<'a>)
    ensures result.resolves(id,skip_special),
{
    let (a,b) = reply_bounds(id);
    let valid = (id < VOCABULARY) & (a <= b) & (b <= BYTES.len() as u32);
    let skipped = skip_special & is_special(id);
    let keep = valid & !skipped;
    let start = crate::embedding::select(keep,0,a) as usize;
    let end = crate::embedding::select(keep,0,b) as usize;
    let len = end-start;
    // Preserve the generic table semantics for a future vocabulary with wider tokens.
    if len > 128 {
        let bytes = &BYTES[start..end];
        assert(bytes@.take(len as int) =~= BYTES@.subrange(start as int,end as int));
        return ReplyBytes { bytes, used: len, valid: true };
    }
    gather_reply(start,len,scratch);
    proof {
        if valid && !skipped { assert(scratch@.take(len as int) =~= BYTES@.subrange(start as int,end as int)); }
    }
    ReplyBytes { bytes: scratch, used: len, valid: valid | skipped }
}

}

#[cfg(all(test, feature = "v3-oblivious"))]
mod reply_tests {
    use super::*;

    #[test]
    fn scans_match_linked_slices_across_lane_wrap_and_invalid_ids() {
        let offset = |i: usize| u32::from_le_bytes(OFFSETS[4*i..4*i+4].try_into().unwrap());
        let wrap = (0..VOCABULARY).find(|&id| {
            let start = offset(id as usize);
            let end = offset(id as usize+1);
            start % 128 + (end-start) > 128
        }).unwrap();
        let longest = (0..VOCABULARY)
            .find(|&id| offset(id as usize+1)-offset(id as usize) == 128).unwrap();
        for id in [0, wrap, longest, VOCABULARY-1, VOCABULARY, u32::MAX] {
            let mut scratch = [0xff;128];
            let row = reply_bytes(id,&mut scratch,false);
            let result = if row.valid { Ok(&row.bytes[..row.used]) } else { Err(TokenizerError::InvalidToken) };
            assert_eq!(result,token_bytes(id));
        }
    }
}
