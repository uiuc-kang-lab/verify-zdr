//! Checked byte decoding and incremental UTF-8 repair.
//! Models describe this implementation and its fixed tokenizer tables.
//! Cleanup is logical buffer clearing, not a physical-erasure guarantee.
use vstd::prelude::*;
use super::TokenizerError;
use super::verified_core::{append, clear_bytes};
use super::verified_tables::{token_bytes, is_special};
#[cfg(verus_keep_ghost)]
use super::verified_core::zero_bytes;
#[cfg(verus_keep_ghost)]
use super::verified_tables::{token_model, special};

#[cfg(feature = "v3-oblivious")]
#[path = "tokenizer_reply_utf8.rs"]
mod reply_utf8;
#[cfg(feature = "v3-oblivious")]
#[path = "tokenizer_reply_output.rs"]
mod reply_output;

verus! {

pub open spec fn written(output: Seq<u8>, bytes: Seq<u8>) -> bool {
    bytes.len() <= output.len() && output.take(bytes.len() as int) == bytes
        && zero_bytes(output.skip(bytes.len() as int))
}

pub proof fn written_append(before: Seq<u8>, after: Seq<u8>, prefix: Seq<u8>, bytes: Seq<u8>)
    requires written(before, prefix), prefix.len() + bytes.len() <= before.len(),
        after == before.take(prefix.len() as int) + bytes
            + before.skip(prefix.len() as int + bytes.len()),
    ensures written(after, prefix + bytes),
{
    assert(after.take((prefix + bytes).len() as int) =~= prefix + bytes);
    assert forall|i:int| 0 <= i < after.skip((prefix + bytes).len() as int).len()
        implies #[trigger] after.skip((prefix + bytes).len() as int)[i] == 0 by {
        assert(before.skip(prefix.len() as int)[i + bytes.len()] == 0);
    }
}

#[verifier::opaque]
pub open spec fn raw_prefix(tokens: Seq<u32>, skip: bool, cap: nat, n: nat)
    -> Result<Seq<u8>, TokenizerError>
    recommends n <= tokens.len(),
    decreases n,
{
    if n == 0 { Ok(Seq::empty()) } else {
        match raw_prefix(tokens, skip, cap, (n - 1) as nat) {
            Err(e) => Err(e),
            Ok(prefix) => {
                let id = tokens[n - 1];
                if skip && special(id) { Ok(prefix) } else {
                    match token_model(id) {
                        Err(e) => Err(e),
                        Ok(bytes) => if prefix.len() + bytes.len() <= cap {
                            Ok(prefix + bytes)
                        } else { Err(TokenizerError::OutputTooSmall) },
                    }
                }
            },
        }
    }
}

pub open spec fn decode_bytes_model(tokens: Seq<u32>, skip: bool, cap: nat)
    -> Result<Seq<u8>, TokenizerError>
{ raw_prefix(tokens, skip, cap, tokens.len()) }

pub fn decode_bytes(tokens: &[u32], output: &mut [u8], skip_special: bool)
    -> (result: Result<usize, TokenizerError>)
    ensures final(output).len() == old(output).len(),
        match result {
            Ok(n) => n <= final(output).len()
                && decode_bytes_model(tokens@, skip_special, old(output).len() as nat)
                    == Ok(final(output)@.take(n as int))
                && zero_bytes(final(output)@.skip(n as int)),
            Err(e) => decode_bytes_model(tokens@, skip_special, old(output).len() as nat) == Err(e)
                && zero_bytes(final(output)@),
        },
{
    clear_bytes(output);
    assert(output@.take(0) =~= Seq::<u8>::empty());
    let mut used = 0usize;
    let mut i = 0usize;
    proof { reveal(raw_prefix); }
    while i < tokens.len()
        invariant i <= tokens.len(), used <= output.len(), output.len() == old(output).len(),
            written(output@, output@.take(used as int)),
            raw_prefix(tokens@, skip_special, output.len() as nat, i as nat)
                == Ok(output@.take(used as int)),
        decreases tokens.len() - i,
    {
        let ghost before = output@;
        let ghost prefix = output@.take(used as int);
        let id = tokens[i];
        proof { reveal(raw_prefix); }
        if !(skip_special && is_special(id)) {
            let bytes = match token_bytes(id) {
                Ok(bytes) => bytes,
                Err(e) => {
                    proof { raw_error_tail(tokens@, skip_special, output.len() as nat, i as nat + 1, e); }
                    clear_bytes(output); return Err(e);
                },
            };
            match append(output, &mut used, bytes) {
                Ok(()) => { proof { written_append(before, output@, prefix, bytes@); } },
                Err(e) => {
                    proof { raw_error_tail(tokens@, skip_special, output.len() as nat, i as nat + 1, e); }
                    clear_bytes(output); return Err(e);
                },
            }
        }
        i += 1;
    }
    Ok(used)
}

pub proof fn raw_error_tail(tokens: Seq<u32>, skip: bool, cap: nat, n: nat, error: TokenizerError)
    requires n <= tokens.len(), raw_prefix(tokens, skip, cap, n) == Err(error),
    ensures decode_bytes_model(tokens, skip, cap) == Err(error),
    decreases tokens.len() - n,
{
    if n < tokens.len() {
        reveal(raw_prefix);
        raw_error_tail(tokens, skip, cap, n + 1, error);
    }
}

pub open spec fn replacement() -> Seq<u8> { seq![0xefu8, 0xbfu8, 0xbdu8] }
pub open spec fn width(b: u8) -> nat {
    if b < 0x80 { 1 } else if 0xc2 <= b <= 0xdf { 2 }
    else if 0xe0 <= b <= 0xef { 3 } else if 0xf0 <= b <= 0xf4 { 4 } else { 0 }
}
// The first continuation excludes overlong scalars, surrogates, and values
// beyond U+10FFFF. Subsequent continuations use the ordinary 80..BF range.
pub open spec fn continuation(first: u8, position: nat, byte: u8) -> bool {
    0x80 <= byte <= 0xbf && (position != 1
        || ((first != 0xe0 || byte >= 0xa0) && (first != 0xed || byte <= 0x9f)
        && (first != 0xf0 || byte >= 0x90) && (first != 0xf4 || byte <= 0x8f)))
}
pub open spec fn pending_valid(p: Seq<u8>) -> bool {
    p.len() == 0 || (0 < p.len() < width(p[0]) <= 4
        && forall|i:int| 1 <= i < p.len() ==> continuation(p[0], i as nat, #[trigger] p[i]))
}
pub open spec fn initial(byte: u8) -> (Seq<u8>, Seq<u8>) {
    if width(byte) == 1 { (Seq::empty(), seq![byte]) }
    else if width(byte) == 0 { (Seq::empty(), replacement()) }
    else { (seq![byte], Seq::empty()) }
}
pub open spec fn byte_step(p: Seq<u8>, byte: u8) -> (Seq<u8>, Seq<u8>) {
    if p.len() == 0 { initial(byte) }
    else if continuation(p[0], p.len(), byte) {
        if p.len() + 1 == width(p[0]) { (Seq::empty(), p.push(byte)) }
        else { (p.push(byte), Seq::empty()) }
    // Reject the incomplete prefix, then reconsider this byte as a new lead.
    } else { (initial(byte).0, replacement() + initial(byte).1) }
}

fn byte_width(b: u8) -> (n: usize)
    ensures n == width(b), n <= 4,
{
    if b < 0x80 { 1 } else if 0xc2 <= b && b <= 0xdf { 2 }
    else if 0xe0 <= b && b <= 0xef { 3 }
    else if 0xf0 <= b && b <= 0xf4 { 4 } else { 0 }
}
fn is_continuation(first: u8, position: usize, byte: u8) -> (yes: bool)
    ensures yes == continuation(first, position as nat, byte),
{
    0x80 <= byte && byte <= 0xbf && (position != 1
        || ((first != 0xe0 || byte >= 0xa0) && (first != 0xed || byte <= 0x9f)
        && (first != 0xf0 || byte >= 0x90) && (first != 0xf4 || byte <= 0x8f)))
}

pub struct TextDecoder { pending: [u8; 4], len: usize }

impl TextDecoder {
    pub closed spec fn state(&self) -> Seq<u8> { self.pending@.take(self.len as int) }
    pub closed spec fn valid(&self) -> bool {
        self.len <= 3 && pending_valid(self.state())
            && zero_bytes(self.pending@.skip(self.len as int))
    }
    pub const fn new() -> (result: Self)
        ensures result.valid(), result.state() == Seq::<u8>::empty(),
    { Self { pending: [0; 4], len: 0 } }

    pub fn reset(&mut self)
        ensures final(self).valid(), final(self).state() == Seq::<u8>::empty(),
        opens_invariants none
        no_unwind
    { self.pending = [0, 0, 0, 0]; self.len = 0; }

    fn step(&mut self, byte: u8, emitted: &mut [u8; 6]) -> (n: usize)
        requires old(self).valid(),
        ensures final(self).valid(), n <= 6,
            final(self).state() == byte_step(old(self).state(), byte).0,
            final(emitted)@.take(n as int) == byte_step(old(self).state(), byte).1,
            written(final(emitted)@, final(emitted)@.take(n as int)),
    {
        *emitted = [0; 6];
        let mut used = 0usize;
        if self.len != 0 {
            if is_continuation(self.pending[0], self.len, byte) {
                let count = self.len;
                self.pending[count] = byte;
                self.len += 1;
                if self.len == byte_width(self.pending[0]) {
                    let mut j = 0usize;
                    while j < self.len
                        invariant self.len <= 4, j <= self.len,
                            self.len == old(self).len + 1,
                            self.pending@.take(self.len as int) == old(self).state().push(byte),
                            forall|k:int| 0 <= k < 6 ==> #[trigger] emitted@[k]
                                == if k < j { self.pending@[k] } else { 0 },
                        decreases self.len - j,
                    { emitted[j] = self.pending[j]; j += 1; }
                    used = self.len;
                    assert(emitted@.take(used as int) =~= old(self).state().push(byte));
                    self.reset();
                } else {
                    assert(self.state() =~= old(self).state().push(byte));
                    assert forall|i:int| 1 <= i < self.state().len()
                        implies continuation(self.state()[0], i as nat, #[trigger] self.state()[i]) by {
                        if i < old(self).len { assert(old(self).state()[i] == self.state()[i]); }
                    }
                }
                assert(self.len <= 3);
                assert(zero_bytes(self.pending@.skip(self.len as int))) by {
                    assert forall|i:int| 0 <= i < self.pending@.skip(self.len as int).len()
                        implies #[trigger] self.pending@.skip(self.len as int)[i] == 0 by {
                        if self.len > 0 { assert(old(self).pending@.skip(old(self).len as int)[i + 1] == 0); }
                    }
                }
                assert(self.valid());
                return used;
            }
            emitted[0] = 0xef; emitted[1] = 0xbf; emitted[2] = 0xbd;
            used = 3;
            self.reset();
        }
        assert(self.len == 0);
        assert(self.pending@.skip(0) =~= self.pending@);
        assert(zero_bytes(self.pending@));
        let w = byte_width(byte);
        if w == 1 {
            emitted[used] = byte; used += 1;
        } else if w == 0 {
            emitted[used] = 0xef; emitted[used + 1] = 0xbf; emitted[used + 2] = 0xbd;
            used += 3;
        } else {
            self.pending[0] = byte; self.len = 1;
        }
        assert(emitted@.take(used as int) =~= byte_step(old(self).state(), byte).1);
        assert(self.state() =~= byte_step(old(self).state(), byte).0);
        assert(zero_bytes(self.pending@.skip(self.len as int))) by {
            assert forall|i:int| 0 <= i < self.pending@.skip(self.len as int).len()
                implies #[trigger] self.pending@.skip(self.len as int)[i] == 0 by {
                assert(self.pending@[i + self.len] == 0);
            }
        }
        assert(pending_valid(self.state()));
        used
    }

    pub fn push(&mut self, id: u32, output: &mut [u8], skip_special: bool)
        -> (result: Result<usize, TokenizerError>)
        requires old(self).valid(),
        ensures final(self).valid(), final(output).len() == old(output).len(),
            match result {
                Ok(n) => n <= final(output).len()
                    && push_model(old(self).state(), id, skip_special, old(output).len() as nat)
                        == Ok((final(self).state(), final(output)@.take(n as int)))
                    && zero_bytes(final(output)@.skip(n as int)),
                Err(e) => push_model(old(self).state(), id, skip_special, old(output).len() as nat) == Err(e)
                    && final(self).state() == Seq::<u8>::empty() && zero_bytes(final(output)@),
            },
    {
        clear_bytes(output);
        assert(output@.take(0) =~= Seq::<u8>::empty());
        if skip_special && is_special(id) { return Ok(0); }
        let bytes = match token_bytes(id) {
            Ok(bytes) => bytes,
            Err(e) => { self.reset(); return Err(e); },
        };
        let mut used = 0usize;
        let mut i = 0usize;
        proof { reveal(feed_prefix); }
        while i < bytes.len()
            invariant i <= bytes.len(), used <= output.len(), self.valid(),
                output.len() == old(output).len(),
                token_model(id) == Ok(bytes@), !(skip_special && special(id)),
                written(output@, output@.take(used as int)),
                feed_prefix(old(self).state(), bytes@, output.len() as nat, i as nat)
                    == Ok((self.state(), output@.take(used as int))),
            decreases bytes.len() - i,
        {
            let ghost before = output@;
            let ghost prefix = output@.take(used as int);
            let mut emitted = [0u8; 6];
            let n = self.step(bytes[i], &mut emitted);
            proof { reveal(feed_prefix); }
            match append(output, &mut used, &emitted[..n]) {
                Ok(()) => { proof { written_append(before, output@, prefix, emitted@.take(n as int)); } },
                Err(e) => {
                    proof { feed_error_tail(old(self).state(), bytes@, output.len() as nat, i as nat + 1, e); }
                    clear_bytes(output); self.reset(); return Err(e);
                },
            }
            i += 1;
        }
        Ok(used)
    }

    pub fn finish(&mut self, output: &mut [u8]) -> (result: Result<usize, TokenizerError>)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).state() == Seq::<u8>::empty(),
            final(output).len() == old(output).len(),
            match result {
                Ok(n) => n <= final(output).len()
                    && finish_model(old(self).state(), old(output).len() as nat) == Ok(final(output)@.take(n as int))
                    && zero_bytes(final(output)@.skip(n as int)),
                Err(e) => finish_model(old(self).state(), old(output).len() as nat) == Err(e)
                    && zero_bytes(final(output)@),
            },
    {
        clear_bytes(output);
        assert(output@.take(0) =~= Seq::<u8>::empty());
        let count = self.len;
        self.reset();
        let mut used = 0usize;
        if count != 0 {
            let replacement = [0xefu8, 0xbf, 0xbd];
            let ghost before = output@;
            match append(output, &mut used, &replacement) {
                Ok(()) => { proof { written_append(before, output@, Seq::empty(), replacement@); } },
                Err(e) => { return Err(e); },
            }
        }
        Ok(used)
    }
}

#[verifier::opaque]
pub open spec fn feed_prefix(pending: Seq<u8>, bytes: Seq<u8>, cap: nat, n: nat)
    -> Result<(Seq<u8>, Seq<u8>), TokenizerError>
    recommends n <= bytes.len(),
    decreases n,
{
    if n == 0 { Ok((pending, Seq::empty())) } else {
        match feed_prefix(pending, bytes, cap, (n - 1) as nat) {
            Err(e) => Err(e),
            Ok((p, out)) => {
                let next = byte_step(p, bytes[n - 1]);
                if out.len() + next.1.len() <= cap { Ok((next.0, out + next.1)) }
                else { Err(TokenizerError::OutputTooSmall) }
            },
        }
    }
}

pub proof fn feed_error_tail(p: Seq<u8>, bytes: Seq<u8>, cap: nat, n: nat, error: TokenizerError)
    requires n <= bytes.len(), feed_prefix(p, bytes, cap, n) == Err(error),
    ensures feed_prefix(p, bytes, cap, bytes.len()) == Err(error),
    decreases bytes.len() - n,
{
    if n < bytes.len() { reveal(feed_prefix); feed_error_tail(p, bytes, cap, n + 1, error); }
}

pub open spec fn push_model(p: Seq<u8>, id: u32, skip: bool, cap: nat)
    -> Result<(Seq<u8>, Seq<u8>), TokenizerError>
{
    if skip && special(id) { Ok((p, Seq::empty())) } else {
        match token_model(id) {
            Err(e) => Err(e),
            Ok(bytes) => feed_prefix(p, bytes, cap, bytes.len()),
        }
    }
}
pub open spec fn finish_model(p: Seq<u8>, cap: nat) -> Result<Seq<u8>, TokenizerError> {
    if p.len() == 0 { Ok(Seq::empty()) }
    else if cap >= 3 { Ok(replacement()) } else { Err(TokenizerError::OutputTooSmall) }
}

#[verifier::opaque]
pub open spec fn text_prefix(tokens: Seq<u32>, skip: bool, cap: nat, n: nat)
    -> Result<(Seq<u8>, Seq<u8>), TokenizerError>
    recommends n <= tokens.len(),
    decreases n,
{
    if n == 0 { Ok((Seq::empty(), Seq::empty())) } else {
        match text_prefix(tokens, skip, cap, (n - 1) as nat) {
            Err(e) => Err(e),
            Ok((p, out)) => match push_model(p, tokens[n - 1], skip, (cap - out.len()) as nat) {
                Err(e) => Err(e),
                Ok((next, bytes)) => Ok((next, out + bytes)),
            },
        }
    }
}

pub open spec fn decode_model(tokens: Seq<u32>, skip_special: bool, output_capacity: nat)
    -> Result<Seq<u8>, TokenizerError>
{
    match text_prefix(tokens, skip_special, output_capacity, tokens.len()) {
        Err(e) => Err(e),
        Ok((p, out)) => match finish_model(p, (output_capacity - out.len()) as nat) {
            Err(e) => Err(e),
            Ok(tail) => Ok(out + tail),
        },
    }
}

pub proof fn text_error_tail(tokens: Seq<u32>, skip: bool, cap: nat, n: nat, error: TokenizerError)
    requires n <= tokens.len(), text_prefix(tokens, skip, cap, n) == Err(error),
    ensures decode_model(tokens, skip, cap) == Err(error),
    decreases tokens.len() - n,
{
    if n < tokens.len() { reveal(text_prefix); text_error_tail(tokens, skip, cap, n + 1, error); }
}

pub fn decode(tokens: &[u32], output: &mut [u8], skip_special: bool)
    -> (result: Result<usize, TokenizerError>)
    ensures final(output).len() == old(output).len(),
        match result {
            Ok(n) => n <= final(output).len()
                && decode_model(tokens@, skip_special, old(output).len() as nat)
                    == Ok(final(output)@.take(n as int))
                && zero_bytes(final(output)@.skip(n as int)),
            Err(e) => decode_model(tokens@, skip_special, old(output).len() as nat) == Err(e)
                && zero_bytes(final(output)@),
        },
{
    clear_bytes(output);
    assert(output@.take(0) =~= Seq::<u8>::empty());
    let mut decoder = TextDecoder::new();
    let mut used = 0usize;
    let mut i = 0usize;
    proof { reveal(text_prefix); }
    while i < tokens.len()
        invariant i <= tokens.len(), used <= output.len(), decoder.valid(),
            output.len() == old(output).len(), written(output@, output@.take(used as int)),
            text_prefix(tokens@, skip_special, output.len() as nat, i as nat)
                == Ok((decoder.state(), output@.take(used as int))),
        decreases tokens.len() - i,
    {
        let ghost prefix = output@.take(used as int);
        proof { reveal(text_prefix); }
        let tail = &mut output[used..];
        let result = decoder.push(tokens[i], tail, skip_special);
        let ghost after_tail = tail@;
        assert(output@ =~= prefix + after_tail);
        match result {
            Ok(n) => {
                used += n;
                assert(output@.take(used as int) =~= prefix + after_tail.take(n as int));
                assert(output@.skip(used as int) =~= after_tail.skip(n as int));
            },
            Err(e) => {
                proof { text_error_tail(tokens@, skip_special, output.len() as nat, i as nat + 1, e); }
                clear_bytes(output); return Err(e);
            },
        }
        i += 1;
    }
    let ghost prefix = output@.take(used as int);
    let tail = &mut output[used..];
    let result = decoder.finish(tail);
    let ghost after_tail = tail@;
    assert(output@ =~= prefix + after_tail);
    match result {
        Ok(n) => {
            assert(output@.take(used as int + n) =~= prefix + after_tail.take(n as int));
            assert(output@.skip(used as int + n) =~= after_tail.skip(n as int));
            Ok(used + n)
        },
        Err(e) => { clear_bytes(output); Err(e) },
    }
}

#[cfg(feature = "v3-oblivious")]
pub(crate) struct ReplyText {
    pub(crate) len: usize,
    pub(crate) status: u32,
}

#[cfg(feature = "v3-oblivious")]
impl ReplyText {
    pub(crate) const INVALID: u32 = 1;
    pub(crate) const TOO_SMALL: u32 = 2;

    pub(crate) open spec fn result(self) -> Result<usize,TokenizerError> {
        if self.status == 0 { Ok(self.len) } else if self.status == Self::INVALID {
            Err(TokenizerError::InvalidToken)
        } else { Err(TokenizerError::OutputTooSmall) }
    }
}

#[cfg(feature = "v3-oblivious")]
pub fn decode_reply_slots(tokens: &[u32], output: &mut [u8], skip_special: bool)
    -> (result: Result<usize, TokenizerError>)
    requires tokens.len() == 2,
    ensures final(output).len() == old(output).len(),
        match result {
            Ok(n) => n <= final(output).len()
                && decode_model(tokens@, skip_special, old(output).len() as nat)
                    == Ok(final(output)@.take(n as int))
                && zero_bytes(final(output)@.skip(n as int)),
            Err(e) => decode_model(tokens@, skip_special, old(output).len() as nat) == Err(e)
                && zero_bytes(final(output)@),
        },
{
    let text = prepare_slots(tokens,output,skip_special);
    if text.status == 0 { Ok(text.len) }
    else if text.status == ReplyText::INVALID { Err(TokenizerError::InvalidToken) }
    else { Err(TokenizerError::OutputTooSmall) }
}

#[cfg(feature = "v3-oblivious")]
#[inline(never)]
pub(crate) fn prepare_slots(tokens: &[u32], output: &mut [u8], skip_special: bool)
    -> (text: ReplyText)
    requires tokens.len() == 2,
    ensures final(output).len() == old(output).len(),
        text.status <= ReplyText::TOO_SMALL, text.status != 0 ==> text.len == 0,
        match text.result() {
            Ok(n) => n <= final(output).len()
                && decode_model(tokens@, skip_special, old(output).len() as nat)
                    == Ok(final(output)@.take(n as int))
                && zero_bytes(final(output)@.skip(n as int)),
            Err(e) => decode_model(tokens@, skip_special, old(output).len() as nat) == Err(e)
                && zero_bytes(final(output)@),
        },
{
    let mut first = [0u8;128];
    let mut second = [0u8;128];
    let lookups = [
        super::verified_tables::reply_bytes(tokens[0],&mut first,skip_special),
        super::verified_tables::reply_bytes(tokens[1],&mut second,skip_special),
    ];
    reply_output::decode_pair(output,&lookups,Ghost(tokens@),Ghost(skip_special))
}

impl Default for TextDecoder {
    fn default() -> (result: Self)
        ensures result.valid(), result.state() == Seq::<u8>::empty(),
    { Self::new() }
}
impl Drop for TextDecoder {
    fn drop(&mut self)
        opens_invariants none
        no_unwind
    { self.reset(); }
}

}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::TextDecoder;
    use self::std::{string::String, vec::Vec};

    fn repaired(bytes: &[u8]) -> Vec<u8> {
        let mut decoder = TextDecoder::new();
        let mut output = Vec::new();
        for &byte in bytes {
            let mut emitted = [0x55; 6];
            let n = decoder.step(byte, &mut emitted);
            output.extend_from_slice(&emitted[..n]);
            assert!(emitted[n..].iter().all(|&b| b == 0));
            assert!(decoder.pending[decoder.len..].iter().all(|&b| b == 0));
        }
        let mut tail = [0x55; 3];
        let n = decoder.finish(&mut tail).unwrap();
        output.extend_from_slice(&tail[..n]);
        assert!(tail[n..].iter().all(|&b| b == 0));
        assert_eq!(decoder.pending, [0; 4]);
        assert_eq!(decoder.len, 0);
        output
    }

    #[test]
    fn utf8_repair_matches_rust_for_all_byte_pairs() {
        for a in 0..=255u8 {
            assert_eq!(repaired(&[a]), String::from_utf8_lossy(&[a]).as_bytes());
            for b in 0..=255u8 {
                assert_eq!(repaired(&[a, b]), String::from_utf8_lossy(&[a, b]).as_bytes());
            }
        }
    }

    #[test]
    fn utf8_repair_matches_rust_at_scalar_boundaries_and_longer_inputs() {
        let boundaries = [0, 0x7f, 0x80, 0x7ff, 0x800, 0xd7ff, 0xe000, 0xffff,
            0x10000, 0x10ffff];
        for cp in boundaries {
            let mut bytes = [0; 4];
            let encoded = char::from_u32(cp).unwrap().encode_utf8(&mut bytes).as_bytes();
            for length in 0..=encoded.len() {
                assert_eq!(repaired(&encoded[..length]), String::from_utf8_lossy(&encoded[..length]).as_bytes());
            }
        }
        let mut state = 0x8e5034a1u32;
        for _ in 0..50_000 {
            let mut bytes = [0; 16];
            for b in &mut bytes {
                state ^= state << 13;
                state ^= state >> 17;
                state ^= state << 5;
                *b = state as u8;
            }
            assert_eq!(repaired(&bytes), String::from_utf8_lossy(&bytes).as_bytes());
        }
    }

    #[test]
    fn incomplete_prefix_finish_failure_clears_state_and_output() {
        let mut decoder = TextDecoder::new();
        let mut emitted = [0x55; 6];
        assert_eq!(decoder.step(0xf0, &mut emitted), 0);
        assert_eq!(decoder.step(0x90, &mut emitted), 0);
        let mut output = [0x55; 2];
        assert_eq!(decoder.finish(&mut output), Err(super::TokenizerError::OutputTooSmall));
        assert_eq!(output, [0; 2]);
        assert_eq!(decoder.pending, [0; 4]);
        assert_eq!(decoder.len, 0);
    }
}
