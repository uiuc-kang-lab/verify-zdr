//! Run the fixed-record validator for every successfully received response.
use confined_inference::v3_wire::RESPONSE_BYTES;
use confined_tee::channel::{Response, ResponseStatus};
use zeroize::Zeroizing;

#[inline(never)]
pub(super) fn qualifies(response: &Response) -> bool {
    let mut record = Zeroizing::new([0u8; RESPONSE_BYTES]);
    let exact = response.copy_fixed_body(&mut record);
    let valid = super::genuine_checkpoint::record::qualifies(&record);
    valid & exact & (response.status() == ResponseStatus::Complete)
}

#[cfg(test)]
mod tests {
    use super::*;
    use confined_inference::v3_wire::ANSWER;
    use confined_tee::memory::SecretBuffer;
    use confined_boundary::records::RESPONSE_HEADER;

    #[test]
    fn qualification_uses_only_the_authenticated_body() {
        let mut payload = [0u8; RESPONSE_BYTES];
        payload[..4].copy_from_slice(&ANSWER.to_be_bytes());
        for capacity in [0, 9, 10, 11, 25, 26, 27, 40] {
            let mut bytes = vec![0xa5; capacity];
            for (to, from) in bytes.iter_mut().skip(RESPONSE_HEADER).zip(payload) {
                *to = from;
            }
            for used in 0..=capacity+1 {
                for code in 0..=4 {
                    let mut storage = SecretBuffer::new(capacity);
                    storage.as_mut_slice().copy_from_slice(&bytes);
                    let result = Response::from_padded_adapter_parts(storage, code, used);
                    let representable = (RESPONSE_HEADER..=capacity).contains(&used)
                        && code <= 3 && (code == 0 || used == RESPONSE_HEADER);
                    assert_eq!(result.is_ok(), representable);
                    if let Ok(response) = result {
                        assert_eq!(response.body(), &bytes[RESPONSE_HEADER..used]);
                        let exact = used == RESPONSE_HEADER + RESPONSE_BYTES;
                        let mut copied = [0x5a; RESPONSE_BYTES];
                        assert_eq!(response.copy_fixed_body(&mut copied), exact);
                        assert_eq!(copied, if exact { payload } else { [0; RESPONSE_BYTES] });
                        assert_eq!(qualifies(&response), exact && code == 0);
                    }
                }
            }
        }
    }

    #[test]
    fn fixed_width_records_use_the_existing_wire_predicate() {
        for (words, expected) in [
            ([ANSWER, 0, 0, 0], true),
            ([ANSWER, 1, 151645, 0], true),
            ([ANSWER, 1, 151643, 0], true),
            ([ANSWER, 2, 5, 6], true),
            ([ANSWER, 2, 151643, 7], false),
            ([ANSWER, 0, 0, 9], false),
            ([0, 0, 0, 0], false),
        ] {
            let mut storage = SecretBuffer::new(RESPONSE_HEADER + RESPONSE_BYTES);
            for (out, word) in storage.as_mut_slice()[RESPONSE_HEADER..].chunks_exact_mut(4).zip(words) {
                out.copy_from_slice(&word.to_be_bytes());
            }
            let response = Response::from_adapter_parts(storage, 0).unwrap();
            assert_eq!(qualifies(&response), expected);
        }
    }
}
