//! Executable byte-pair merging with an exact immutable-table algorithm model.
use vstd::prelude::*;
use super::TokenizerError;
use super::verified_core::{word, pair_record};
#[cfg(verus_keep_ghost)]
use super::verified_core::{word_value, pair_search};
use super::verified_tables::{BYTE_TOKENS, MERGES};

verus! {
broadcast use vstd::seq_lib::group_seq_properties;

pub struct Merge { pub rank: u32, pub at: int, pub token: u32 }

/// Inspect the first `count` adjacent pairs. Strict rank comparison retains the
/// leftmost candidate when ranks tie; rank MAX is the no-merge sentinel.
#[verifier::opaque]
pub open spec fn best(tokens: Seq<u32>, count: nat) -> Option<Merge>
    decreases count,
{
    if count == 0 { None } else {
        let prior = best(tokens, (count - 1) as nat);
        let at = count as int - 1;
        match pair_search(MERGES@, 4, tokens[at], tokens[at + 1], 0, MERGES@.len() as int / 16) {
            None => prior,
            Some(record) => {
                let rank = word_value(MERGES@, record + 2);
                let prior_rank = match prior { None => u32::MAX, Some(m) => m.rank };
                if rank < prior_rank {
                    Some(Merge { rank, at, token: word_value(MERGES@, record + 3) })
                } else { prior }
            },
        }
    }
}

pub open spec fn merged(tokens: Seq<u32>, at: int, token: u32) -> Seq<u32> {
    tokens.take(at) + seq![token] + tokens.skip(at + 2)
}

#[verifier::opaque]
pub open spec fn reduced(tokens: Seq<u32>) -> Seq<u32>
    decreases tokens.len(),
{
    if tokens.len() <= 1 { tokens } else {
        match best(tokens, (tokens.len() - 1) as nat) {
            None => tokens,
            Some(m) => if 0 <= m.at && m.at + 2 <= tokens.len() {
                reduced(merged(tokens, m.at, m.token))
            } else { tokens },
        }
    }
}

pub open spec fn initial(bytes: Seq<u8>) -> Seq<u32> {
    Seq::new(bytes.len(), |i: int| word_value(BYTE_TOKENS@, bytes[i] as int))
}

pub open spec fn bpe_model(bytes: Seq<u8>, scratch_capacity: nat, output_capacity: nat)
    -> Result<Seq<u32>, TokenizerError>
{
    if scratch_capacity < bytes.len() { Err(TokenizerError::ScratchTooSmall) }
    else {
        let tokens = reduced(initial(bytes));
        if output_capacity < tokens.len() { Err(TokenizerError::OutputTooSmall) }
        else { Ok(tokens) }
    }
}

pub fn bpe(bytes: &[u8], scratch: &mut [u32], output: &mut [u32])
    -> (result: Result<usize, TokenizerError>)
    ensures final(scratch).len() == old(scratch).len(), final(output).len() == old(output).len(),
        match result {
            Ok(n) => n <= final(output).len()
                && bpe_model(bytes@, old(scratch).len() as nat, old(output).len() as nat)
                    == Ok(final(output)@.take(n as int))
                && final(output)@.skip(n as int) == old(output)@.skip(n as int),
            Err(e) => bpe_model(bytes@, old(scratch).len() as nat, old(output).len() as nat) == Err(e)
                && final(output)@ == old(output)@,
        },
{
    if scratch.len() < bytes.len() { return Err(TokenizerError::ScratchTooSmall); }
    let mut len = bytes.len();
    let mut i = 0usize;
    while i < bytes.len()
        invariant i <= bytes.len() <= scratch.len(), len == bytes.len(),
            scratch.len() == old(scratch).len(), output@ == old(output)@,
            forall|j: int| 0 <= j < i ==> #[trigger] scratch@[j] == initial(bytes@)[j],
        decreases bytes.len() - i,
    { scratch[i] = word(BYTE_TOKENS, bytes[i] as usize); i += 1; }
    assert(scratch@.take(len as int) =~= initial(bytes@));
    let mut done = false;
    while len > 1 && !done
        invariant len <= bytes.len() <= scratch.len(), scratch.len() == old(scratch).len(),
            output@ == old(output)@,
            reduced(initial(bytes@)) == reduced(scratch@.take(len as int)),
            done ==> reduced(scratch@.take(len as int)) == scratch@.take(len as int),
        decreases len, if done { 0int } else { 1int },
    {
        let ghost current = scratch@.take(len as int);
        let mut best_rank = u32::MAX;
        let mut best_at = 0usize;
        let mut best_token = 0u32;
        let mut j = 0usize;
        proof { reveal(best); }
        while j < len - 1
            invariant 1 < len <= bytes.len() <= scratch.len(), j < len, scratch@.take(len as int) == current,
                current.len() == len, scratch.len() == old(scratch).len(), output@ == old(output)@,
                reduced(initial(bytes@)) == reduced(current),
                match best(current, j as nat) {
                    None => best_rank == u32::MAX,
                    Some(m) => best_rank == m.rank && best_at == m.at && best_token == m.token
                        && best_rank < u32::MAX && best_at + 1 < len,
                },
            decreases len - 1 - j,
        {
            if let Some(at) = pair_record(MERGES, 4, scratch[j], scratch[j + 1]) {
                let rank = word(MERGES, at + 2);
                if rank < best_rank {
                    best_rank = rank;
                    best_at = j;
                    best_token = word(MERGES, at + 3);
                }
            }
            proof { reveal(best); }
            j += 1;
        }
        if best_rank == u32::MAX {
            proof {
                reveal(reduced);
                assert(best(current, (len - 1) as nat) is None);
                assert(reduced(current) == current);
            }
            done = true;
        } else {
        assert(best_at + 1 < len);
        scratch[best_at] = best_token;
        let mut j = best_at + 1;
        while j < len - 1
            invariant best_at < j < len <= bytes.len() <= scratch.len(), best_at + 1 < len,
                current.len() == len, scratch.len() == old(scratch).len(), output@ == old(output)@,
                reduced(initial(bytes@)) == reduced(current),
                best(current, (len - 1) as nat) == Some(Merge{rank:best_rank,at:best_at as int,token:best_token}),
                forall|k: int| 0 <= k < len ==> #[trigger] scratch@[k]
                    == if k < best_at { current[k] }
                       else if k == best_at { best_token }
                       else if k < j { current[k + 1] }
                       else { current[k] },
            decreases len - 1 - j,
        { scratch[j] = scratch[j + 1]; j += 1; }
        len -= 1;
        assert(scratch@.take(len as int) =~= merged(current, best_at as int, best_token));
        proof { reveal(reduced); }
        }
    }
    proof { reveal(reduced); }
    assert(scratch@.take(len as int) == reduced(initial(bytes@)));
    if output.len() < len { return Err(TokenizerError::OutputTooSmall); }
    let mut j = 0usize;
    while j < len
        invariant j <= len <= output.len(), len <= scratch.len(),
            scratch@.take(len as int) == reduced(initial(bytes@)),
            output.len() == old(output).len(), scratch.len() == old(scratch).len(),
            scratch.len() >= bytes.len(),
            forall|k: int| 0 <= k < output.len() ==> #[trigger] output@[k]
                == if k < j { scratch@[k] } else { old(output)@[k] },
        decreases len - j,
    { output[j] = scratch[j]; j += 1; }
    assert(output@.take(len as int) =~= reduced(initial(bytes@)));
    assert(output@.skip(len as int) =~= old(output)@.skip(len as int));
    Ok(len)
}

}
