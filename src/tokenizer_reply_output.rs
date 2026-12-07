//! Accumulate two resolved tokens in one fixed output buffer.
use super::*;
use super::super::verified_tables::ReplyBytes;
use crate::embedding::select;

verus! {

/// Every emission visits the complete output. Its six candidate bytes are
/// selected at a public position, even when the emission is empty or too large.
#[inline(never)]
fn append_six(output: &mut [u8], used: &mut usize, bytes: &[u8;6], n: usize) -> (fits: bool)
    requires *old(used) <= old(output).len(), n <= 6,
    ensures final(output).len() == old(output).len(),
        fits == (n <= old(output).len() - *old(used)),
        *final(used) == *old(used) + (if fits {n as int} else {0int}),
        fits ==> final(output)@ == old(output)@.take(*old(used) as int) + bytes@.take(n as int)
            + old(output)@.skip(*old(used)+n),
        !fits ==> final(output)@ == old(output)@,
{
    let start = *used;
    let fits = n <= output.len()-start;
    let capacity = output.len();
    for j in 0..capacity
        invariant output.len() == capacity == old(output).len(), n <= 6,
            forall|k:int| 0 <= k < output.len() ==> #[trigger] output@[k] ==
                if fits && k < j && start <= k < start+n { bytes@[k-start] } else { old(output)@[k] },
    {
        let offset = j.saturating_sub(start);
        let original = output[j];
        let mut value = original as u32;
        for k in 0..6
            invariant k <= 6, n <= 6, value == if fits && start <= j && offset < n && offset < k {
                    bytes@[offset as int] as u32 } else { original as u32 },
        {
            let take = fits & (j >= start) & (offset == k) & (k < n);
            value = select(take,value,bytes[k] as u32);
        }
        output[j] = value as u8;
    }
    *used += select(fits,0,n as u32) as usize;
    proof {
        if fits {
            assert(output@ =~= old(output)@.take(start as int) + bytes@.take(n as int)
                + old(output)@.skip(start+n));
        } else { assert(output@ =~= old(output)@); }
    }
    fits
}

/// Use the same public pass to initialize output and to clear a refused reply.
#[inline(never)]
fn retain_output(output: &mut [u8], keep: bool)
    ensures final(output).len() == old(output).len(),
        keep ==> final(output)@ == old(output)@, !keep ==> zero_bytes(final(output)@),
{
    let capacity = output.len();
    for j in 0..capacity
        invariant capacity == output.len() == old(output).len(),
            forall|k:int| 0 <= k < output.len() ==> #[trigger] output@[k] ==
                if k < j && !keep { 0u8 } else { old(output)@[k] },
    {
        output[j] = select(keep,0,output[j] as u32) as u8;
    }
    if keep { assert(output@ =~= old(output)@); }
}

const INVALID: u32 = ReplyText::INVALID;
const TOO_SMALL: u32 = ReplyText::TOO_SMALL;

spec fn error(code: u32) -> TokenizerError {
    if code == INVALID { TokenizerError::InvalidToken } else { TokenizerError::OutputTooSmall }
}

#[inline(never)]
fn push_token(decoder: &mut TextDecoder, row: ReplyBytes, output: &mut [u8], used: &mut usize,
    Ghost(id): Ghost<u32>, Ghost(skip): Ghost<bool>) -> (code: u32)
    requires old(decoder).valid(), row.resolves(id,skip), *old(used) <= old(output).len(),
        written(old(output)@,old(output)@.take(*old(used) as int)),
    ensures final(decoder).valid(), final(output).len() == old(output).len(),
        *old(used) <= *final(used) <= final(output).len(),
        written(final(output)@,final(output)@.take(*final(used) as int)),
        code <= TOO_SMALL,
        ({
            let result = push_model(old(decoder).state(),id,skip,(old(output).len()-*old(used)) as nat);
            if code == 0 {
                &&& final(output)@.take(*old(used) as int) == old(output)@.take(*old(used) as int)
                &&& result == Ok((final(decoder).state(),final(output)@.subrange(*old(used) as int,*final(used) as int)))
            } else { result == Err(error(code)) }
        }),
{
    let ghost start = *used;
    let ghost logical = row.bytes@.take(row.used as int);
    let ghost cap = (output.len()-start) as nat;
    let mut failed = false;
    let mut i = 0usize;
    proof { reveal(feed_prefix); assert(output@.subrange(start as int,start as int) =~= Seq::<u8>::empty()); }
    while i < row.bytes.len()
        invariant row.resolves(id,skip), i <= row.bytes.len(), decoder.valid(),
            logical == row.bytes@.take(row.used as int), cap == output.len()-start,
            output.len() == old(output).len(), start == *old(used), start <= *used <= output.len(),
            written(output@,output@.take(*used as int)), output@.take(start as int) == old(output)@.take(start as int),
            if failed { feed_prefix(old(decoder).state(),logical,cap,logical.len()) == Err(TokenizerError::OutputTooSmall) }
            else { feed_prefix(old(decoder).state(),logical,cap,if i < row.used {i as nat} else {row.used as nat}) ==
                Ok((decoder.state(),output@.subrange(start as int,*used as int))) },
        decreases row.bytes.len()-i,
    {
        let ghost before = output@;
        let ghost prior = *used;
        let mut emitted = [0u8;6];
        let n = decoder.reply_slot(i < row.used,row.bytes[i],&mut emitted);
        let fits = append_six(output,used,&emitted,n);
        proof {
            reveal(feed_prefix);
            if i < row.used { assert(logical[i as int] == row.bytes@[i as int]); }
            else { assert(emitted@.take(n as int) =~= Seq::<u8>::empty()); }
            if fits {
                written_append(before,output@,before.take(prior as int),emitted@.take(n as int));
                assert(output@.take(start as int) =~= before.take(start as int));
                assert(output@.subrange(start as int,*used as int) =~=
                    before.subrange(start as int,prior as int) + emitted@.take(n as int));
                assert(output@.take(*used as int) =~= before.take(prior as int) + emitted@.take(n as int));
            } else if !failed {
                feed_error_tail(old(decoder).state(),logical,cap,i as nat+1,TokenizerError::OutputTooSmall);
            }
        }
        failed = failed | !fits;
        i += 1;
    }
    proof { reveal(feed_prefix); }
    select(row.valid,INVALID,select(failed,0,TOO_SMALL))
}

#[inline(never)]
pub(super) fn decode_pair(output: &mut [u8], rows: &[ReplyBytes;2],
    Ghost(tokens): Ghost<Seq<u32>>, Ghost(skip): Ghost<bool>)
    -> (text: ReplyText)
    requires tokens.len() == 2,
        forall|i:int| 0 <= i < 2 ==> (#[trigger] rows@[i]).resolves(tokens[i],skip),
    ensures final(output).len() == old(output).len(),
        text.status <= ReplyText::TOO_SMALL, text.status != 0 ==> text.len == 0,
        match text.result() {
            Ok(n) => n <= final(output).len() && decode_model(tokens,skip,old(output).len() as nat)
                == Ok(final(output)@.take(n as int)) && zero_bytes(final(output)@.skip(n as int)),
            Err(e) => decode_model(tokens,skip,old(output).len() as nat) == Err(e) && zero_bytes(final(output)@),
        },
{
    retain_output(output,false);
    let mut decoder = TextDecoder::new();
    let mut used = 0usize;
    let mut code = 0u32;
    proof { reveal(text_prefix); assert(output@.take(0) =~= Seq::<u8>::empty()); }
    for i in 0..2
        invariant tokens.len() == 2, output.len() == old(output).len(), decoder.valid(), code <= TOO_SMALL,
            forall|j:int| 0 <= j < 2 ==> (#[trigger] rows@[j]).resolves(tokens[j],skip),
            used <= output.len(), written(output@,output@.take(used as int)),
            text_prefix(tokens,skip,output.len() as nat,i as nat) ==
                if code == 0 { Ok((decoder.state(),output@.take(used as int))) } else { Err(error(code)) },
    {
        let ghost before = output@.take(used as int);
        let ghost start = used;
        let next = push_token(&mut decoder,rows[i],output,&mut used,Ghost(tokens[i as int]),Ghost(skip));
        proof {
            reveal(text_prefix);
            if next == 0 {
                assert(before + output@.subrange(start as int,used as int) =~= output@.take(used as int));
            }
        }
        code = select(code == 0,code,next);
    }
    let ghost before = output@;
    let ghost start = used;
    let replacement = [0xefu8,0xbf,0xbd,0,0,0];
    let n = 3*(decoder.len != 0) as usize;
    let fits = append_six(output,&mut used,&replacement,n);
    proof {
        if fits {
            written_append(before,output@,before.take(start as int),replacement@.take(n as int));
            assert(output@.take(used as int) =~= before.take(start as int)+replacement@.take(n as int));
            if n == 0 { assert(replacement@.take(n as int) =~= Seq::<u8>::empty()); }
            else { assert(replacement@.take(n as int) =~= super::replacement()); }
        }
    }
    code = select((code == 0) & !fits,code,TOO_SMALL);
    retain_output(output,code == 0);
    let mask = core::hint::black_box(0u64.wrapping_sub((code == 0) as u64));
    let length = (used as u64) & mask;
    assert(length == if code == 0 { used as u64 } else { 0u64 }) by(bit_vector)
        requires mask == if code == 0 { u64::MAX } else { 0u64 }, length == ((used as u64) & mask);
    ReplyText { len: length as usize, status: code }
}
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn capacity_error_precedence_and_partial_scalars_match_ordinary_decode() {
        // Byte tokens E2, 80 exercise a pending scalar at final flush.
        // Token 56940 emits 128 spaces; ID 151669 is invalid.
        for ids in [[158,222],[158,32],[222,222],[56940,151669],[151669,56940],[56940,56940]] {
            for capacity in [0,2,3,4,5,6,127,128,129,255,256] {
                let mut expected = [0xaa;256];
                let mut actual = expected;
                let reference = decode(&ids,&mut expected[..capacity],true);
                assert_eq!(decode_reply_slots(&ids,&mut actual[..capacity],true),reference);
                assert_eq!(actual,expected);
            }
        }
    }
}
