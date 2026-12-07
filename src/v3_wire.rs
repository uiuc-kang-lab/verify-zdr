//! Inner authenticated V3 records. All words are big endian. Private status
//! and token occupancy always occupy the same offsets.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::tokenizer::verified_core::zero_bytes;
use crate::{embedding::select, qwen3::VOCAB, v3_decode::Reply, v3_prompt::PREFILL_SLOTS};

verus! {
pub const REQUEST_BYTES: usize = 8 + 4 * PREFILL_SLOTS;
pub const RESPONSE_BYTES: usize = 16;
/// Two 128-byte repaired-text contributions, certified for the enrolled vocabulary.
pub const DELIVERY_CAPACITY: usize = 256;
pub const QUERY: u32 = 0x56335131; // V3Q1
pub const ANSWER: u32 = 0x56334131; // V3A1

pub open spec fn word_at(bytes: Seq<u8>, i: int) -> u32 {
    ((bytes[i] as u32) << 24) | ((bytes[i+1] as u32) << 16) |
        ((bytes[i+2] as u32) << 8) | bytes[i+3] as u32
}

fn load(bytes: &[u8], i: usize) -> (v: u32)
    requires i as int + 4 <= bytes.len(),
    ensures v == word_at(bytes@,i as int),
{
    ((bytes[i] as u32) << 24) | ((bytes[i+1] as u32) << 16) |
        ((bytes[i+2] as u32) << 8) | bytes[i+3] as u32
}

fn store(bytes: &mut [u8], i: usize, v: u32)
    requires i as int + 4 <= old(bytes).len(),
    ensures final(bytes).len() == old(bytes).len(), word_at(final(bytes)@,i as int) == v,
        forall|j:int| 0 <= j < final(bytes).len() && !(i <= j < i+4) ==>
            #[trigger] final(bytes)@[j] == old(bytes)@[j],
{
    bytes[i] = (v >> 24) as u8;
    bytes[i+1] = (v >> 16) as u8;
    bytes[i+2] = (v >> 8) as u8;
    bytes[i+3] = v as u8;
    assert(((((v >> 24) as u8 as u32) << 24) | (((v >> 16) as u8 as u32) << 16)
        | (((v >> 8) as u8 as u32) << 8) | v as u8 as u32) == v) by(bit_vector);

}

pub fn encode_request(ids: &[u32; PREFILL_SLOTS], used: u32, bytes: &mut [u8; REQUEST_BYTES])
    ensures word_at(final(bytes)@,0) == QUERY, word_at(final(bytes)@,4) == used,
        forall|j:int| 0 <= j < PREFILL_SLOTS ==> word_at(final(bytes)@,8+4*j) == #[trigger] ids@[j],
{
    store(bytes,0,QUERY);
    store(bytes,4,used);
    let mut i = 0usize;
    while i < PREFILL_SLOTS
        invariant i <= PREFILL_SLOTS, word_at(bytes@,0) == QUERY, word_at(bytes@,4) == used,
            forall|j:int| 0 <= j < i ==> word_at(bytes@,8+4*j) == #[trigger] ids@[j],
        decreases PREFILL_SLOTS-i,
    {
        store(bytes,8+4*i,ids[i]);
        i += 1;
    }
}

pub open spec fn valid_prefix(bytes: Seq<u8>, n: u32, end: nat) -> bool {
    forall|j:int| 0 <= j < end ==> {
        let id = #[trigger] word_at(bytes,8+4*j);
        id < VOCAB && (j >= n ==> id == 0)
    }
}
pub open spec fn valid_request(bytes: Seq<u8>) -> bool {
    let n = word_at(bytes,4);
    bytes.len() == REQUEST_BYTES && word_at(bytes,0) == QUERY &&
        0 < n <= PREFILL_SLOTS && valid_prefix(bytes,n,PREFILL_SLOTS as nat)
}

/// Even malformed fixed-size requests give the decoder safe indices and a
/// nonempty safe length. The caller charges the validity bit only at release.
pub fn decode_request(bytes: &[u8; REQUEST_BYTES], ids: &mut [u32; PREFILL_SLOTS])
    -> (out: (usize,bool))
    ensures 0 < out.0 <= PREFILL_SLOTS, out.1 == valid_request(bytes@),
        out.1 ==> out.0 == word_at(bytes@,4),
        forall|j:int| 0 <= j < PREFILL_SLOTS ==> #[trigger] final(ids)@[j] < VOCAB
            && (out.1 ==> final(ids)@[j] == word_at(bytes@,8+4*j)),
{
    let tag = load(bytes,0);
    let n = load(bytes,4);
    let length_ok = (0 < n) & (n <= PREFILL_SLOTS as u32);
    let safe_n = select(length_ok,1,n);
    let mut valid = true;
    let mut i = 0usize;
    while i < PREFILL_SLOTS
        invariant i <= PREFILL_SLOTS, valid == valid_prefix(bytes@,n,i as nat),
            forall|j:int| 0 <= j < i ==> #[trigger] ids@[j] < VOCAB &&
                (valid ==> ids@[j] == word_at(bytes@,8+4*j)),
        decreases PREFILL_SLOTS-i,
    {
        let id = load(bytes,8+4*i);
        let in_vocab = id < VOCAB as u32;
        valid = valid & in_vocab & ((i < n as usize) | (id == 0));
        ids[i] = select(in_vocab,0,id);
        i += 1;
    }
    (safe_n as usize,(tag == QUERY) & length_ok & valid)
}

/// Count zero encodes a private failure. All response bodies have 16 bytes.
pub fn encode_reply(reply: &Reply, accepted: bool, bytes: &mut [u8; RESPONSE_BYTES])
    ensures word_at(final(bytes)@,0) == ANSWER,
        word_at(final(bytes)@,4) == if accepted && reply.valid { reply.count } else { 0u32 },
        word_at(final(bytes)@,8) == if accepted && reply.valid { reply.first } else { 0u32 },
        word_at(final(bytes)@,12) == if accepted && reply.valid { reply.second } else { 0u32 },
{
    let ok = accepted & reply.valid;
    store(bytes,0,ANSWER);
    store(bytes,4,select(ok,0,reply.count));
    store(bytes,8,select(ok,0,reply.first));
    store(bytes,12,select(ok,0,reply.second));
}

pub open spec fn zero_reply(bytes: Seq<u8>) -> bool {
    word_at(bytes,4) == 0 && word_at(bytes,8) == 0 && word_at(bytes,12) == 0
}

pub open spec fn genuine(weights: Seq<f32>, request: Seq<u8>, response: Seq<u8>, cancelled: bool) -> bool {
    let n = word_at(request,4);
    let prompt = Seq::new(n as nat, |j:int| word_at(request,8+4*j));
    let scores = crate::generation_verified::replay(weights,prompt).logits;
    let a = crate::generation_verified::choice(scores) as u32;
    let eos = a == 151643 || a == 151645;
    let next = crate::generation_verified::replay(weights,prompt.push(a)).logits;
    &&& response.len() == RESPONSE_BYTES && word_at(response,0) == ANSWER
    &&& if cancelled || !valid_request(request) || !crate::v3_decode::all_finite(scores)
            || (!eos && !crate::v3_decode::all_finite(next)) {
        zero_reply(response)
    } else {
        &&& word_at(response,4) == if eos { 1u32 } else { 2u32 }
        &&& word_at(response,8) == a
        &&& word_at(response,12) == if eos { 0u32 } else { crate::generation_verified::choice(next) as u32 }
    }
}

/// All fixed-width bodies, including refused requests, run the same outer
/// decoder loop. Sample the public cancellation condition at the release cut.
pub fn evaluate<F: FnMut()->bool>(decoder: &mut crate::decoder::Decoder, logits: &mut [f32],
    request: &[u8; REQUEST_BYTES], response: &mut [u8; RESPONSE_BYTES], cancelled: &mut F)
    -> (stopped: bool)
    requires crate::native_float::native_model(), old(decoder).valid(),
        old(decoder).limit() >= PREFILL_SLOTS+2, old(logits).len() == VOCAB,
        forall|f:F| f.requires(()),
    ensures final(decoder).valid(), final(decoder).limit() == old(decoder).limit(),
        final(decoder).position() == 0, final(decoder).written().len() == 0,
        final(decoder).model_weights() == old(decoder).model_weights(),
        final(logits).len() == VOCAB,
        genuine(old(decoder).model_weights(), request@, final(response)@, stopped),
{
    let mut ids = [0u32; PREFILL_SLOTS];
    let (used,accepted) = decode_request(request,&mut ids);
    proof {
        if accepted {
            let prompt = Seq::new(used as nat, |j:int| word_at(request@,8+4*j));
            assert(ids@.take(used as int) =~= prompt);
        }
    }
    let reply = crate::v3_decode::generate(decoder,&ids,used,logits);
    crate::tokenizer::verified_core::clear_words(&mut ids);
    let stop = cancelled();
    encode_reply(&reply,accepted & !stop,response);
    stop
}

pub open spec fn decodable_reply(bytes:Seq<u8>)->bool {
    let count=word_at(bytes,4);
    let first=word_at(bytes,8);
    let second=word_at(bytes,12);
    let eos=first==151643 || first==151645;
    bytes.len()==RESPONSE_BYTES && word_at(bytes,0)==ANSWER
        && first<VOCAB && second<VOCAB
        && ((count==1 && eos && second==0) || (count==2 && !eos))
}

/// Validate all four words before the caller takes its private delivery decision.
/// A zero count represents every refused record. Both token slots are then zero.
#[inline(never)]
fn parse_reply_words(bytes: &[u8; RESPONSE_BYTES]) -> (out: ([u32; 2], u32))
    ensures
        decodable_reply(bytes@) ==> out == ([word_at(bytes@,8), word_at(bytes@,12)], word_at(bytes@,4)),
        decodable_reply(bytes@) ==> 1 <= out.1 <= 2,
        !decodable_reply(bytes@) ==> out == ([0u32, 0u32], 0u32),
{
    let tag = load(bytes,0);
    let count = load(bytes,4);
    let first = load(bytes,8);
    let second = load(bytes,12);
    let eos = (first == 151643) | (first == 151645);
    let one = (count == 1) & eos & (second == 0);
    let two = (count == 2) & !eos;
    let valid = (tag == ANSWER) & (first < VOCAB as u32) & (second < VOCAB as u32) & (one | two);
    let mask = select(valid, 0, u32::MAX);
    assert forall|v:u32| (v & mask) == (if valid { v } else { 0u32 }) by {
        assert((v & mask) == (if valid { v } else { 0u32 })) by(bit_vector)
            requires mask == if valid { u32::MAX } else { 0u32 };
    }
    ([first & mask, second & mask], count & mask)
}

/// Trusted client parser after the addressed receipt. Count zero and malformed
/// records both withhold output. EOS may be the first (and only) token or the
/// second token, following the reference two-token budget.
pub fn decode_reply(bytes: &[u8; RESPONSE_BYTES]) -> (out: Option<([u32;2],usize)>)
    ensures out.is_some()==decodable_reply(bytes@),
        match out {
        Some((tokens,n)) => word_at(bytes@,0) == ANSWER && 1 <= n <= 2
            && n == word_at(bytes@,4) && tokens@[0] == word_at(bytes@,8)
            && tokens@[1] == word_at(bytes@,12),
        None => true,
    },
{
    let (tokens,count) = parse_reply_words(bytes);
    if count == 0 { None } else { Some((tokens,count as usize)) }
}

const REFUSED: u32 = 3;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplyDisposition { Answer, InvalidToken, OutputTooSmall, Refused }

pub struct PreparedReply {
    pub len: usize,
    pub disposition: ReplyDisposition,
}

pub open spec fn addressed_answer(bytes:Seq<u8>) -> bool {
    decodable_reply(bytes) && word_at(bytes,8) < crate::tokenizer::VOCABULARY
        && word_at(bytes,12) < crate::tokenizer::VOCABULARY
}

/// Return the private delivery decision and length together. Every failure
/// has zero length. A successful empty answer retains the Answer disposition.
#[inline(never)]
pub fn decode_for_delivery(bytes: &[u8; RESPONSE_BYTES], slots: &mut [u32;2], output: &mut [u8])
    -> (reply: PreparedReply)
    ensures final(output).len() == old(output).len(), reply.len <= final(output).len(),
        zero_bytes(final(output)@.skip(reply.len as int)),
        reply.disposition != ReplyDisposition::Answer ==> reply.len == 0,
        (reply.disposition == ReplyDisposition::Refused) == !decodable_reply(bytes@),
        decodable_reply(bytes@) ==> ({
            let ids = seq![word_at(bytes@,8),word_at(bytes@,12)].take(word_at(bytes@,4) as int);
            let model = crate::tokenizer::decode_model(ids,true,old(output).len() as nat);
            match reply.disposition {
                ReplyDisposition::Answer => model == Ok(final(output)@.take(reply.len as int)),
                ReplyDisposition::InvalidToken => model == Err(crate::tokenizer::TokenizerError::InvalidToken),
                ReplyDisposition::OutputTooSmall => model == Err(crate::tokenizer::TokenizerError::OutputTooSmall),
                ReplyDisposition::Refused => false,
            }
        }),
{
    let (ids,count) = parse_reply_words(bytes);
    *slots = [select(count != 0,151643,ids[0]), select(count == 2,151643,ids[1])];
    proof {
        use crate::tokenizer::verified_decode::text_prefix;
        reveal_with_fuel(text_prefix,3);
        if count == 2 {
            assert(slots@ =~= seq![word_at(bytes@,8), word_at(bytes@,12)].take(2));
        } else if count == 1 {
            let one = seq![word_at(bytes@,8), word_at(bytes@,12)].take(1);
            assert(crate::tokenizer::verified_tables::special(slots@[0]));
            assert(crate::tokenizer::decode_model(one,true,output.len() as nat) == Ok(Seq::<u8>::empty()));
            assert(crate::tokenizer::decode_model(slots@,true,output.len() as nat) == Ok(Seq::<u8>::empty()));
        } else {
            assert(crate::tokenizer::decode_model(slots@,true,output.len() as nat) == Ok(Seq::<u8>::empty()));
        }
    }
    let text = crate::tokenizer::verified_decode::prepare_slots(slots,output,true);
    proof { assert(output@.skip(0) =~= output@); }
    let disposition = match select(count == 0,text.status,REFUSED) {
        0 => ReplyDisposition::Answer,
        crate::tokenizer::verified_decode::ReplyText::INVALID => ReplyDisposition::InvalidToken,
        crate::tokenizer::verified_decode::ReplyText::TOO_SMALL => ReplyDisposition::OutputTooSmall,
        _ => ReplyDisposition::Refused,
    };
    PreparedReply { len: text.len, disposition }
}

/// Decode two physical slots for every fixed record. The tokenizer skips
/// the EOS marker used for an absent slot. Report refusal after decoding.
pub fn decode_reply_text(bytes: &[u8; RESPONSE_BYTES], slots: &mut [u32;2], output: &mut [u8])
    -> (result: Result<Option<usize>, crate::tokenizer::TokenizerError>)
    ensures final(output).len() == old(output).len(),
        match result {
            Ok(Some(n)) => zero_bytes(final(output)@.skip(n as int)),
            _ => zero_bytes(final(output)@),
        },
        !decodable_reply(bytes@) ==> result == Ok(None),
        decodable_reply(bytes@) ==> ({
            let ids = seq![word_at(bytes@,8), word_at(bytes@,12)].take(word_at(bytes@,4) as int);
            let model = crate::tokenizer::decode_model(ids,true,old(output).len() as nat);
            match result {
                Ok(Some(n)) => n <= final(output).len() && model == Ok(final(output)@.take(n as int)),
                Err(e) => model == Err(e),
                Ok(None) => false,
            }
        }),
{
    let reply = decode_for_delivery(bytes,slots,output);
    proof { assert(output@.skip(0) =~= output@); }
    match reply.disposition {
        ReplyDisposition::Answer => Ok(Some(reply.len)),
        ReplyDisposition::Refused => Ok(None),
        ReplyDisposition::InvalidToken => Err(crate::tokenizer::TokenizerError::InvalidToken),
        ReplyDisposition::OutputTooSmall => Err(crate::tokenizer::TokenizerError::OutputTooSmall),
    }
}

}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sanitize_every_slot_and_reject_noncanonical_messages() {
        let mut ids = [0; PREFILL_SLOTS];
        ids[0] = 17;
        let mut bytes = [0; REQUEST_BYTES];
        encode_request(&ids,1,&mut bytes);
        let valid = bytes;
        let mut out = [u32::MAX; PREFILL_SLOTS];
        assert_eq!(decode_request(&bytes,&mut out),(1,true));
        assert_eq!(out,ids);
        for (offset, word) in [(0,0), (4,0), (4,u32::MAX), (8,VOCAB as u32),
                               (REQUEST_BYTES - 4,17)] {
            bytes = valid;
            bytes[offset..offset+4].copy_from_slice(&word.to_be_bytes());
            let (n,ok) = decode_request(&bytes,&mut out);
            assert!(!ok);
            assert!((1..=PREFILL_SLOTS).contains(&n));
            assert!(out.iter().all(|&id| id < VOCAB as u32));
        }
    }

    #[test]
    fn two_physical_slots_preserve_text_errors_and_private_refusal() {
        for (count,first,second) in [
            (0,0,0), (1,151643,0), (1,151645,0), (2,0,0), (2,9707,151645),
            (2,151669,0), (2,0,151669), (1,0,0), (1,151645,1), (3,0,0),
        ] {
            let mut record = [0; RESPONSE_BYTES];
            encode_reply(&Reply { count, first, second, valid:true },true,&mut record);
            for cap in [0,1,32] {
                let mut expected = [0xff;32];
                let reference = decode_reply(&record).map(|(ids,n)|
                    crate::tokenizer::decode(&ids[..n],&mut expected[..cap],true)).transpose();
                let mut actual = [0xff;32];
                let mut slots = [u32::MAX;2];
                let result = decode_reply_text(&record,&mut slots,&mut actual[..cap]);
                assert_eq!(result,reference);
                if let Ok(Some(n)) = result { assert_eq!(actual[..n],expected[..n]); }
                if decode_reply(&record).is_none() { assert_eq!(slots,[151643;2]); }
            }
        }
    }

    #[test]
    fn private_reply_status_and_unused_bytes() {
        let mut record = [0; RESPONSE_BYTES];
        let mut slots = [0; 2];
        for (count,first,second,capacity,len,status) in [
            (0,0,0,256,0,ReplyDisposition::Refused),
            (1,151643,0,256,0,ReplyDisposition::Answer),
            (2,56940,56940,256,256,ReplyDisposition::Answer),
            (2,0,151669,256,0,ReplyDisposition::InvalidToken),
            (2,56940,56940,128,0,ReplyDisposition::OutputTooSmall),
        ] {
            encode_reply(&Reply { count, first, second, valid:true },true,&mut record);
            let mut storage = [0xa5; 256];
            let output = &mut storage[..capacity];
            let text = decode_for_delivery(&record,&mut slots,output);
            assert_eq!((text.len,text.disposition),(len,status));
            assert!(output[len..].iter().all(|&b| b == 0));
        }
    }

    #[test]
    fn canonical_reply_keeps_genuine_zero_token_and_eos() {
        let mut bytes = [0; RESPONSE_BYTES];
        for (first,second,count) in [(9707,0,2), (151643,0,1), (151645,0,1)] {
            let r = Reply { first,second,count,valid:true };
            encode_reply(&r,true,&mut bytes);
            assert_eq!(decode_reply(&bytes),Some(([first,second],count as usize)));
            encode_reply(&r,false,&mut bytes);
            assert_eq!(&bytes[4..], &[0;12]);
            assert_eq!(decode_reply(&bytes),None);
        }
    }
}
