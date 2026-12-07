//! Current-input encoding composition and caller-buffer cleanup.
use vstd::prelude::*;
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::*;
use super::{TokenizerError, BASE_VOCABULARY, VOCABULARY};
use super::verified_core::{clear_bytes, clear_words};
#[cfg(verus_keep_ghost)]
use super::verified_core::{zero_bytes, zero_words};
use super::verified_tables::token_bytes;
#[cfg(verus_keep_ghost)]
use super::verified_tables::token_model;
use super::verified_pieces::piece_len;
#[cfg(verus_keep_ghost)]
use super::verified_pieces::piece_model;
use super::verified_bpe::bpe;
#[cfg(verus_keep_ghost)]
use super::verified_bpe::bpe_model;
use super::verified_normalization::normalize;
#[cfg(verus_keep_ghost)]
use super::verified_normalization::normalize_model;
use super::verified_utf8::utf8;

verus! {
broadcast use vstd::seq_lib::group_seq_properties;

pub open spec fn prefix(bytes: Seq<u8>, wanted: Seq<u8>) -> bool {
    wanted.len() <= bytes.len() && bytes.take(wanted.len() as int) == wanted
}

fn starts_with(bytes: &[u8], wanted: &[u8]) -> (result: bool)
    ensures result == prefix(bytes@, wanted@),
{
    if wanted.len() > bytes.len() { return false; }
    let mut i = 0usize;
    while i < wanted.len()
        invariant i <= wanted.len() <= bytes.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] bytes@[j] == wanted@[j],
        decreases wanted.len() - i,
    {
        if bytes[i] != wanted[i] { return false; }
        i += 1;
    }
    assert(bytes@.take(wanted.len() as int) =~= wanted@);
    true
}

#[verifier::opaque]
pub open spec fn added_search(bytes: Seq<u8>, id: u32) -> Option<(u32, nat)>
    decreases VOCABULARY - id,
{
    if id >= VOCABULARY { None } else {
        match token_model(id) {
            Err(_) => None,
            Ok(token) => if token.len() > 0 && prefix(bytes, token)
                && is_char_boundary(bytes, token.len() as int) {
                Some((id, token.len()))
            } else { added_search(bytes, (id + 1) as u32) },
        }
    }
}

pub open spec fn added_model(bytes: Seq<u8>) -> Option<(u32, nat)> {
    if bytes.len() == 0 || bytes[0] != 60 { None }
    else { added_search(bytes, BASE_VOCABULARY) }
}

fn added_at(text: &str) -> (result: Option<(u32, usize)>)
    ensures match result {
        None => added_model(text.spec_bytes()) is None,
        Some((id,n)) => added_model(text.spec_bytes()) == Some((id,n as nat))
            && BASE_VOCABULARY <= id < VOCABULARY && 0 < n <= text.len()
            && is_char_boundary(text.spec_bytes(), n as int),
    },
{
    let bytes = text.as_bytes();
    proof { encode_utf8_valid_utf8(text@); }
    if bytes.len() == 0 || bytes[0] != b'<' { return None; }
    let mut id = BASE_VOCABULARY;
    while id < VOCABULARY
        invariant BASE_VOCABULARY <= id <= VOCABULARY, bytes@ == text.spec_bytes(),
            bytes.len() == text.len(), valid_utf8(text.spec_bytes()),
            added_model(text.spec_bytes()) == added_search(text.spec_bytes(),id),
        decreases VOCABULARY - id,
    {
        proof { reveal(added_search); }
        let token = match token_bytes(id) { Ok(t) => t, Err(_) => return None };
        if token.len() > 0 && starts_with(bytes, token) && text.is_char_boundary(token.len()) {
            return Some((id,token.len()));
        }
        id += 1;
    }
    proof { reveal(added_search); }
    None
}

#[verifier::opaque]
pub open spec fn next_added(bytes: Seq<u8>, at: int) -> int
    decreases bytes.len() - at,
{
    if at >= bytes.len() { bytes.len() as int }
    else if at >= 0 && is_char_boundary(bytes,at) && bytes[at] == 60
        && added_model(bytes.skip(at)) is Some { at }
    else { next_added(bytes,at + 1) }
}

fn plain_end(text: &str) -> (out: usize)
    requires text.len() > 0,
    ensures 0 < out <= text.len(), out == next_added(text.spec_bytes(),1),
        is_char_boundary(text.spec_bytes(),out as int),
{
    let mut i = 1usize;
    let bytes = text.as_bytes();
    proof { encode_utf8_valid_utf8(text@); is_char_boundary_start_end_of_seq(text.spec_bytes()); }
    while i < text.len()
        invariant 1 <= i <= text.len(), bytes@ == text.spec_bytes(),
            bytes.len() == text.len(), valid_utf8(text.spec_bytes()),
            is_char_boundary(text.spec_bytes(),text.spec_bytes().len() as int),
            next_added(text.spec_bytes(),1) == next_added(text.spec_bytes(),i as int),
        decreases text.len() - i,
    {
        proof { reveal(next_added); }
        if text.is_char_boundary(i) && bytes[i] == b'<' && added_at(text.split_at(i).1).is_some() {
            return i;
        }
        i += 1;
    }
    proof { reveal(next_added); is_char_boundary_start_end_of_seq(text.spec_bytes()); }
    i
}

pub open spec fn prepend(tokens: Seq<u32>, tail: Result<Seq<u32>,TokenizerError>) -> Result<Seq<u32>,TokenizerError> {
    match tail { Ok(t) => Ok(tokens + t), Err(e) => Err(e) }
}

pub proof fn prepend_assoc(a: Seq<u32>, b: Seq<u32>, tail: Result<Seq<u32>,TokenizerError>)
    ensures prepend(a,prepend(b,tail)) == prepend(a+b,tail),
{ if let Ok(c) = tail { assert(a + (b+c) =~= (a+b)+c); } }

#[verifier::opaque]
pub open spec fn plain_tokens(bytes: Seq<u8>, scratch_capacity: nat, output_capacity: nat)
    -> Result<Seq<u32>,TokenizerError>
    decreases bytes.len(),
{
    if bytes.len()==0 { Ok(Seq::empty()) } else {
        let n=piece_model(bytes);
        if n==0 || n>bytes.len() { Err(TokenizerError::InvalidToken) } else {
            match bpe_model(bytes.take(n as int),scratch_capacity,output_capacity) {
                Err(e)=>Err(e),
                Ok(tokens)=>if tokens.len()>output_capacity { Err(TokenizerError::OutputTooSmall) }
                    else { prepend(tokens,plain_tokens(bytes.skip(n as int),scratch_capacity,(output_capacity-tokens.len()) as nat)) },
            }
        }
    }
}
pub proof fn plain_tokens_equation(bytes: Seq<u8>,scratch_capacity:nat,output_capacity:nat)
    ensures plain_tokens(bytes,scratch_capacity,output_capacity)==if bytes.len()==0 { Ok(Seq::empty()) } else {
        let n=piece_model(bytes);
        if n==0 || n>bytes.len() { Err(TokenizerError::InvalidToken) } else {
            match bpe_model(bytes.take(n as int),scratch_capacity,output_capacity) {
                Err(e)=>Err(e),
                Ok(tokens)=>if tokens.len()>output_capacity { Err(TokenizerError::OutputTooSmall) }
                    else { prepend(tokens,plain_tokens(bytes.skip(n as int),scratch_capacity,(output_capacity-tokens.len()) as nat)) },
            }
        }
    },
{ reveal(plain_tokens); }

#[verifier::opaque]
pub open spec fn encode_tokens(bytes: Seq<u8>, scratch_capacity: nat, output_capacity: nat)
    -> Result<Seq<u32>,TokenizerError>
    decreases bytes.len(),
{
    if bytes.len()==0 { Ok(Seq::empty()) } else {
        match added_model(bytes) {
            Some((id,n))=>if n==0 || n>bytes.len() { Err(TokenizerError::InvalidToken) }
                else if output_capacity==0 { Err(TokenizerError::OutputTooSmall) }
                else { prepend(seq![id],encode_tokens(bytes.skip(n as int),scratch_capacity,(output_capacity-1) as nat)) },
            None=>{
                let end=next_added(bytes,1);
                if end<=0 || end>bytes.len() { Err(TokenizerError::InvalidToken) } else {
                    match plain_tokens(bytes.take(end),scratch_capacity,output_capacity) {
                        Err(e)=>Err(e),
                        Ok(tokens)=>if tokens.len()>output_capacity { Err(TokenizerError::OutputTooSmall) }
                            else { prepend(tokens,encode_tokens(bytes.skip(end),scratch_capacity,(output_capacity-tokens.len()) as nat)) },
                    }
                }
            },
        }
    }
}
pub proof fn encode_tokens_equation(bytes: Seq<u8>,scratch_capacity:nat,output_capacity:nat)
    ensures encode_tokens(bytes,scratch_capacity,output_capacity)==if bytes.len()==0 { Ok(Seq::empty()) } else {
        match added_model(bytes) {
            Some((id,n))=>if n==0 || n>bytes.len() { Err(TokenizerError::InvalidToken) }
                else if output_capacity==0 { Err(TokenizerError::OutputTooSmall) }
                else { prepend(seq![id],encode_tokens(bytes.skip(n as int),scratch_capacity,(output_capacity-1) as nat)) },
            None=>{
                let end=next_added(bytes,1);
                if end<=0 || end>bytes.len() { Err(TokenizerError::InvalidToken) } else {
                    match plain_tokens(bytes.take(end),scratch_capacity,output_capacity) {
                        Err(e)=>Err(e),
                        Ok(tokens)=>if tokens.len()>output_capacity { Err(TokenizerError::OutputTooSmall) }
                            else { prepend(tokens,encode_tokens(bytes.skip(end),scratch_capacity,(output_capacity-tokens.len()) as nat)) },
                    }
                }
            },
        }
    },
{ reveal(encode_tokens); }


pub open spec fn encode_model(text: Seq<u8>, output_capacity: nat, scratch_capacity: nat,
    normalized_capacity: nat) -> Result<Seq<u32>,TokenizerError>
{
    match normalize_model(text,scratch_capacity,normalized_capacity) {
        Err(e) => Err(e),
        Ok(bytes) => if valid_utf8(bytes) { encode_tokens(bytes,scratch_capacity,output_capacity) }
            else { Err(TokenizerError::InvalidToken) },
    }
}

pub proof fn boundary_subsequence(bytes: Seq<u8>, start: int, end: int, n: int)
    requires valid_utf8(bytes), 0 <= start <= end <= bytes.len(),
        valid_utf8(bytes.subrange(start,end)),
        0 <= n <= end-start, is_char_boundary(bytes.subrange(start,end),n),
        is_char_boundary(bytes,end),
    ensures is_char_boundary(bytes,start+n),
{
    if n == end-start { } else {
        is_char_boundary_iff_not_is_continuation_byte(bytes.subrange(start,end),n);
        is_char_boundary_iff_not_is_continuation_byte(bytes,start+n);
    }
}

/// Consume all regex pieces in a previously delimited plain-text span.
#[verifier::rlimit(20)]
fn encode_plain(input: &str, scratch:&mut[u32],output:&mut[u32])
    -> (result:Result<usize,TokenizerError>)
    requires zero_words(old(output)@),
    ensures final(output).len()==old(output).len(),final(scratch).len()==old(scratch).len(),
        match result {
            Ok(n)=> n<=final(output).len()
                && plain_tokens(input.spec_bytes(),old(scratch).len() as nat,old(output).len() as nat)==Ok(final(output)@.take(n as int))
                && zero_words(final(output)@.skip(n as int)),
            Err(e)=>plain_tokens(input.spec_bytes(),old(scratch).len() as nat,old(output).len() as nat)==Err(e),
        },
{
    let bytes=input.as_bytes();
    proof { encode_utf8_valid_utf8(input@);is_char_boundary_start_end_of_seq(input.spec_bytes()); }
    let mut position=0usize;
    let mut used=0usize;
    while position<input.len()
        invariant position<=input.len(),used<=output.len(),bytes@==input.spec_bytes(),bytes.len()==input.len(),
            valid_utf8(input.spec_bytes()),is_char_boundary(input.spec_bytes(),position as int),
            is_char_boundary(input.spec_bytes(),input.spec_bytes().len() as int),
            output.len()==old(output).len(),scratch.len()==old(scratch).len(),
            zero_words(output@.skip(used as int)),
            plain_tokens(input.spec_bytes(),scratch.len() as nat,output.len() as nat)
                ==prepend(output@.take(used as int),plain_tokens(input.spec_bytes().skip(position as int),scratch.len() as nat,(output.len()-used) as nat)),
        decreases input.len()-position,
    {
        let ghost prior_prefix=output@.take(used as int);
        let ghost prior_used=used;
        let remaining=input.split_at(position).1;
        let remaining_bytes=remaining.as_bytes();
        proof { encode_utf8_valid_utf8(remaining@);plain_tokens_equation(remaining.spec_bytes(),scratch.len() as nat,(output.len()-used) as nat); }
        let n=piece_len(remaining);
        proof { boundary_subsequence(input.spec_bytes(),position as int,input.spec_bytes().len() as int,n as int); }
        let tail=&mut output[used..];
        let added=bpe(&remaining_bytes[..n],scratch,tail)?;
        let ghost emitted=tail@.take(added as int);
        proof { assert(bpe_model(remaining_bytes@.take(n as int),scratch.len() as nat,tail.len() as nat)==Ok(emitted)); }
        used+=added;
        position+=n;
        proof {
            assert(emitted =~= output@.subrange(prior_used as int,used as int));
            assert(output@.take(used as int) =~= prior_prefix+emitted);
            assert(input.spec_bytes().skip(position as int) =~= remaining.spec_bytes().skip(n as int));
            prepend_assoc(prior_prefix,emitted,plain_tokens(input.spec_bytes().skip(position as int),scratch.len() as nat,(output.len()-used) as nat));
        }
    }
    proof { plain_tokens_equation(input.spec_bytes().skip(position as int),scratch.len() as nat,(output.len()-used) as nat); }
    Ok(used)
}

#[verifier::rlimit(20)]
fn encode_inner(text: &str, output: &mut [u32], scratch: &mut [u32], normalized: &mut [u8])
    -> (result: Result<usize,TokenizerError>)
    requires zero_words(old(output)@),
    ensures final(output).len()==old(output).len(), final(scratch).len()==old(scratch).len(),
        final(normalized).len()==old(normalized).len(),
        match result {
            Ok(n) => n <= final(output).len()
                && encode_model(text.spec_bytes(),old(output).len() as nat,old(scratch).len() as nat,old(normalized).len() as nat)
                    == Ok(final(output)@.take(n as int))
                && zero_words(final(output)@.skip(n as int)),
            Err(e) => encode_model(text.spec_bytes(),old(output).len() as nat,old(scratch).len() as nat,old(normalized).len() as nat)==Err(e),
        },
{
    let len = normalize(text,scratch,normalized)?;
    let input = utf8(&normalized[..len])?;
    let input_bytes = input.as_bytes();
    proof { is_char_boundary_start_end_of_seq(input.spec_bytes()); }
    let mut position = 0usize;
    let mut used = 0usize;
    while position < input.len()
        invariant position <= input.len(), used <= output.len(),
            input_bytes@ == input.spec_bytes(), input_bytes.len() == input.len(),
            is_char_boundary(input.spec_bytes(),position as int),
            is_char_boundary(input.spec_bytes(),input.spec_bytes().len() as int),
            output.len()==old(output).len(), scratch.len()==old(scratch).len(),
            normalized.len()==old(normalized).len(),
            normalize_model(text.spec_bytes(),old(scratch).len() as nat,old(normalized).len() as nat)==Ok(input.spec_bytes()),
            valid_utf8(input.spec_bytes()),
            encode_tokens(input.spec_bytes(),scratch.len() as nat,output.len() as nat)
                == prepend(output@.take(used as int), encode_tokens(input.spec_bytes().skip(position as int),
                    scratch.len() as nat,(output.len()-used) as nat)),
            zero_words(output@.skip(used as int)),
        decreases input.len()-position,
    {
        let ghost prior_prefix = output@.take(used as int);
        let ghost prior_used = used;
        let ghost prior_position = position;
        let remaining = input.split_at(position).1;
        let remaining_bytes = remaining.as_bytes();
        proof { encode_utf8_valid_utf8(remaining@); is_char_boundary_start_end_of_seq(remaining.spec_bytes()); }
        proof { encode_tokens_equation(remaining.spec_bytes(),scratch.len() as nat,(output.len()-used) as nat); }
        if let Some((id,n)) = added_at(remaining) {
            if used == output.len() { return Err(TokenizerError::OutputTooSmall); }
            proof { boundary_subsequence(input.spec_bytes(),position as int,input.spec_bytes().len() as int,n as int); }
            output[used] = id;
            used += 1;
            position += n;
            proof {
                assert(output@.take(used as int) =~= prior_prefix + seq![id]);
                assert(input.spec_bytes().skip(position as int) =~= remaining.spec_bytes().skip(n as int));
                prepend_assoc(prior_prefix,seq![id],encode_tokens(input.spec_bytes().skip(position as int),scratch.len() as nat,(output.len()-used) as nat));
                assert(encode_tokens(input.spec_bytes(),scratch.len() as nat,output.len() as nat) == prepend(output@.take(used as int),encode_tokens(input.spec_bytes().skip(position as int),scratch.len() as nat,(output.len()-used) as nat)));
            }
        } else {
            let end = plain_end(remaining);
            let plain = remaining.split_at(end).0;
            proof { boundary_subsequence(input.spec_bytes(),position as int,input.spec_bytes().len() as int,end as int); }
            let tail=&mut output[used..];
            let added=encode_plain(plain,scratch,tail)?;
            let ghost emitted=tail@.take(added as int);
            proof { assert(plain_tokens(plain.spec_bytes(),scratch.len() as nat,tail.len() as nat)==Ok(emitted)); }
            used+=added;
            position+=end;
            proof {
                assert(emitted =~= output@.subrange(prior_used as int,used as int));
                assert(plain.spec_bytes() =~= remaining.spec_bytes().take(end as int));
                assert(plain_tokens(remaining.spec_bytes().take(end as int),scratch.len() as nat,(output.len()-prior_used) as nat)==Ok(emitted));
                assert(encode_tokens(remaining.spec_bytes(),scratch.len() as nat,(output.len()-prior_used) as nat)
                    ==prepend(emitted,encode_tokens(remaining.spec_bytes().skip(end as int),scratch.len() as nat,(output.len()-used) as nat)));
                assert(output@.take(used as int) =~= prior_prefix+emitted);
                assert(input.spec_bytes().skip(position as int) =~= remaining.spec_bytes().skip(end as int));
                prepend_assoc(prior_prefix,emitted,encode_tokens(input.spec_bytes().skip(position as int),scratch.len() as nat,(output.len()-used) as nat));
            }
        }
    }
    proof { encode_tokens_equation(input.spec_bytes().skip(position as int),scratch.len() as nat,(output.len()-used) as nat); }
    Ok(used)
}

/// Exact ordinary-return contract. The immutable input is caller-owned.
pub fn encode(text: &str, output: &mut [u32], scratch: &mut [u32], normalized: &mut [u8])
    -> (result: Result<usize,TokenizerError>)
    ensures final(output).len()==old(output).len(), final(scratch).len()==old(scratch).len(),
        final(normalized).len()==old(normalized).len(), zero_words(final(scratch)@),zero_bytes(final(normalized)@),
        match result {
            Ok(n) => n <= final(output).len()
                && encode_model(text.spec_bytes(),old(output).len() as nat,old(scratch).len() as nat,old(normalized).len() as nat)
                    == Ok(final(output)@.take(n as int))
                && zero_words(final(output)@.skip(n as int)),
            Err(e) => encode_model(text.spec_bytes(),old(output).len() as nat,old(scratch).len() as nat,old(normalized).len() as nat)==Err(e)
                && zero_words(final(output)@),
        },
{
    clear_words(output);
    let result = encode_inner(text,output,scratch,normalized);
    clear_words(scratch);
    clear_bytes(normalized);
    if result.is_err() { clear_words(output); }
    result
}

}
