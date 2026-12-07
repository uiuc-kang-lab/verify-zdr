//! Preserve the fixed encrypted exchange while keeping admission private at publication.
use confined_inference::v3_wire::REQUEST_BYTES;
use confined_tee::channel::Response;

#[inline(never)]
pub(super) fn mask_request(body: &mut [u8; REQUEST_BYTES], admitted: bool) {
    let mask = core::hint::black_box(0u8.wrapping_sub(admitted as u8));
    for byte in body {
        *byte &= mask;
    }
}

#[inline(never)]
pub(super) fn qualifies(response: &Response, admitted: bool) -> bool {
    super::response_qualification::qualifies(response) & admitted
}

#[cfg(test)]
mod tests {
    use super::*;
    use confined_boundary::records::RESPONSE_HEADER;
    use confined_inference::{v3_prompt::PREFILL_SLOTS, v3_wire};
    use confined_tee::memory::SecretBuffer;
    use std::sync::Mutex;

    fn response(words: [u32; 4]) -> Response {
        let mut storage = SecretBuffer::new(RESPONSE_HEADER + v3_wire::RESPONSE_BYTES);
        for (slot, word) in storage.as_mut_slice()[RESPONSE_HEADER..].chunks_exact_mut(4).zip(words) {
            slot.copy_from_slice(&word.to_be_bytes());
        }
        Response::from_adapter_parts(storage, 0).unwrap()
    }

    #[test]
    fn denied_owner_clears_an_otherwise_valid_encoded_request() {
        let mut ids = [0; PREFILL_SLOTS];
        ids[0] = 42;
        let mut valid = [0; REQUEST_BYTES];
        v3_wire::encode_request(&ids, 1, &mut valid);
        for admitted in [false, true] {
            let mut wire = valid;
            mask_request(&mut wire, admitted);
            assert_eq!(wire, if admitted { valid } else { [0; REQUEST_BYTES] });
            assert_eq!(v3_wire::decode_request(&wire, &mut ids).1, admitted);
        }
        let mut dirty = [0xff; REQUEST_BYTES];
        mask_request(&mut dirty, false);
        assert_eq!(dirty, [0; REQUEST_BYTES]);
    }

    #[test]
    fn declined_exchange_never_publishes_readiness_even_for_a_valid_reply() {
        for (words, valid) in [
            ([v3_wire::ANSWER, 2, 7, 8], true),
            ([v3_wire::ANSWER, 0, 0, 0], true),
            ([0, 2, 7, 8], false),
        ] {
            for admitted in [false,true] {
                for deadline in [0,u64::MAX] {
                    let response = response(words);
                    let eligible = qualifies(&response,admitted);
                    let slot = Mutex::new(None);
                    crate::checkpoint_publication::publish(&slot,response,eligible,deadline).unwrap();
                    let (stored,ready) = slot.into_inner().unwrap().unwrap();
                    assert_eq!(stored.body(), &words.map(u32::to_be_bytes).concat());
                    assert_eq!(ready, valid && admitted && deadline != 0);
                }
            }
        }
    }

    #[test]
    fn failed_publication_propagates_on_a_refused_exchange() {
        let slot = Mutex::new(None);
        std::thread::scope(|scope| {
            assert!(scope.spawn(|| {
                let _lock = slot.lock().unwrap();
                panic!("test publication poison");
            }).join().is_err());
        });
        assert!(crate::checkpoint_publication::publish(&slot,0u8,false,u64::MAX).is_err());
    }
}
