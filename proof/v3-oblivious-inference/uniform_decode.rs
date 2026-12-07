//! Decode one selected fixed record after the authenticated checkpoint exchange.
use confined_inference::v3_wire::{self, RESPONSE_BYTES};
use confined_tee::channel::{Response, ResponseStatus};
use std::io::Write;
use zeroize::Zeroizing;

#[inline(never)]
fn select_record(record: &mut [u8; RESPONSE_BYTES], allowed: bool) {
    let mut dummy = [0; RESPONSE_BYTES];
    dummy[..4].copy_from_slice(&v3_wire::ANSWER.to_be_bytes());
    let mask = core::hint::black_box(0u8.wrapping_sub(allowed as u8));
    for (byte, fallback) in record.iter_mut().zip(dummy) {
        *byte = (*byte & mask) | (fallback & !mask);
    }
}

#[inline(never)]
pub(super) fn finish<W: Write>(response: &Response, ready: bool, open: impl FnOnce() -> std::io::Result<W>)
    -> Result<(), Box<dyn std::error::Error>>
{
    let mut record = Zeroizing::new([0; RESPONSE_BYTES]);
    let exact = response.copy_fixed_body(&mut record);
    let complete = response.status() == ResponseStatus::Complete;
    select_record(&mut record, ready & exact & complete);
    let mut tokens = Zeroizing::new([0; 2]);
    let mut text = Zeroizing::new([0; v3_wire::DELIVERY_CAPACITY]);
    let reply = v3_wire::decode_for_delivery(&record, &mut tokens, text.as_mut_slice());
    if !ready {
        return Err(std::io::Error::other("no addressed record at checkpoint").into());
    }
    if !complete {
        return Err("V3 channel failure".into());
    }
    if reply.disposition != v3_wire::ReplyDisposition::Answer {
        return Err(Box::new(super::NoReply));
    }
    super::release_response(response.status(), &text[..reply.len], open)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use confined_boundary::records::RESPONSE_HEADER;
    use confined_tee::memory::SecretBuffer;

    #[test]
    fn denied_success_and_semantic_refusal_never_open_stdout() {
        for (words,ready,expected) in [
            ([v3_wire::ANSWER,2,0,1],false,None),
            ([v3_wire::ANSWER,2,0,1],true,Some(&b"!\x22"[..])),
            ([v3_wire::ANSWER,1,151643,0],true,Some(&b""[..])),
            ([v3_wire::ANSWER,0,0,0],true,None),
            ([0;4],false,None),
        ] {
            let mut storage = SecretBuffer::new(RESPONSE_HEADER+RESPONSE_BYTES);
            storage.as_mut_slice()[RESPONSE_HEADER..].copy_from_slice(&words.map(u32::to_be_bytes).concat());
            let response = Response::from_adapter_parts(storage,0).unwrap();
            let mut output = Vec::new();
            let mut opened = false;
            let result = finish(&response,ready,|| { opened = true; Ok(&mut output) });
            assert_eq!(result.is_ok(),expected.is_some());
            assert_eq!(opened,expected.is_some());
            assert_eq!(output.as_slice(),expected.unwrap_or_default());
        }
    }

    #[test]
    fn selects_all_sixteen_bytes() {
        for ready in [false,true] {
            let original = [0xff;RESPONSE_BYTES];
            let mut record = original;
            select_record(&mut record, ready);
            let mut dummy = [0;RESPONSE_BYTES];
            dummy[..4].copy_from_slice(b"V3A1");
            assert_eq!(record,if ready { original } else { dummy });
        }
    }
}
