//! Trusted client preparation for the one-request V3 profile.
use crate::tokenizer::{self, TokenizerError};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
pub const INPUT_BYTES: usize = 64;
pub const TEMPLATE_BYTES: usize = 69 + INPUT_BYTES;
pub const PREFILL_SLOTS: usize = 69 + 3 * INPUT_BYTES;

pub open spec fn prepared_model(user:Seq<u8>)->Result<Seq<u32>,TokenizerError> {
    if user.len()>INPUT_BYTES {Err(TokenizerError::OutputTooSmall)} else {
        match tokenizer::format_model(None,user,TEMPLATE_BYTES as nat) {
            Err(e)=>Err(e),
            Ok(bytes)=>if !vstd::utf8::valid_utf8(bytes) {Err(TokenizerError::InvalidToken)}
                else {tokenizer::encode_model(bytes,PREFILL_SLOTS as nat,PREFILL_SLOTS as nat,PREFILL_SLOTS as nat)},
        }
    }
}

/// The count and unused slots are private, including on the wire. Callers
/// must authenticate and encrypt the entire fixed-width record.
pub fn prepare(user: &str, ids: &mut [u32; PREFILL_SLOTS]) -> (result: Result<usize, TokenizerError>)
    ensures match result {
        Ok(n) => {
            &&& user.spec_bytes().len() <= INPUT_BYTES
            &&& n <= PREFILL_SLOTS
            &&& prepared_model(user.spec_bytes())==Ok(final(ids)@.take(n as int))
            &&& tokenizer::encode_model(tokenizer::format_bytes(None,user.spec_bytes()),
                PREFILL_SLOTS as nat,PREFILL_SLOTS as nat,PREFILL_SLOTS as nat)
                == Ok(final(ids)@.take(n as int))
            &&& forall|j:int| n <= j < PREFILL_SLOTS ==> #[trigger] final(ids)@[j] == 0
        }
        Err(e) => prepared_model(user.spec_bytes())==Err(e)
            && (forall|j:int| 0 <= j < PREFILL_SLOTS ==> #[trigger] final(ids)@[j] == 0),
    },
{
    tokenizer::verified_core::clear_words(ids);
    if user.len() > INPUT_BYTES { return Err(TokenizerError::OutputTooSmall); }
    let mut template = [0u8; TEMPLATE_BYTES];
    let used = tokenizer::format_chat(None, user, &mut template)?;
    let text = tokenizer::utf8(&template[..used])?;
    let mut scratch = [0u32; PREFILL_SLOTS];
    let mut normalized = [0u8; PREFILL_SLOTS];
    assert(text.spec_bytes() == tokenizer::format_bytes(None,user.spec_bytes()));
    let result = tokenizer::encode(text, ids, &mut scratch, &mut normalized);
    tokenizer::clear_u8(&mut template);
    proof {
        if let Ok(n) = result {
            assert forall|j:int| n <= j < PREFILL_SLOTS implies #[trigger] ids@[j] == 0 by {
                assert(ids@.skip(n as int)[j - n] == ids@[j]);
            }
        }
    }
    result
}
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fixed_slots_preserve_reference_tokens_and_clear_on_refusal() {
        for prompt in ["", "hello", "<|im_end|>", &"a".repeat(64), &"각".repeat(21),
                       &"\u{1d160}".repeat(16), &"\u{390}".repeat(32)] {
            let mut ids = [u32::MAX; PREFILL_SLOTS];
            let used = prepare(prompt, &mut ids).unwrap();
            let mut text = [0; 512];
            let bytes = tokenizer::format_chat(None, prompt, &mut text).unwrap();
            let mut expected = [0; 2048];
            let count = tokenizer::encode(core::str::from_utf8(&text[..bytes]).unwrap(),
                &mut expected, &mut [0; 2048], &mut [0; 2048]).unwrap();
            assert_eq!(&ids[..used], &expected[..count]);
            assert!(ids[used..].iter().all(|&v| v == 0));
        }
        let mut ids = [u32::MAX; PREFILL_SLOTS];
        assert!(prepare(&"a".repeat(65), &mut ids).is_err());
        assert_eq!(ids, [0; PREFILL_SLOTS]);
    }
}
