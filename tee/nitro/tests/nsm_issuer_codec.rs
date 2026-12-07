#![cfg(target_os = "linux")]

use aws_nitro_enclaves_nsm_api::api::{Request, Response};

#[test]
fn attestation_uses_the_binding_as_a_cbor_byte_string() {
    // Cover all byte values and their positions in the same 32-byte field.
    // The native proof tracks both 128-bit halves symbolically.
    for shift in 0..=u8::MAX {
        let binding: Vec<u8> = (0u8..32).map(|i| shift.wrapping_add(i)).collect();
        let request = Request::Attestation {
            user_data: Some(binding.clone().into()),
            nonce: None,
            public_key: None,
        };
        let wire = serde_cbor::to_vec(&request).unwrap();
        let mut expected = b"\xa1\x6bAttestation\xa3\x69user_data\x58\x20".to_vec();
        expected.extend_from_slice(&binding);
        expected.extend_from_slice(b"\x65nonce\xf6\x6apublic_key\xf6");
        assert_eq!(wire, expected);
        match serde_cbor::from_slice(&wire).unwrap() {
            Request::Attestation { user_data: Some(user_data), nonce: None, public_key: None } => {
                assert_eq!(user_data.as_ref(), binding.as_slice());
            }
            other => panic!("unexpected decoded request {other:?}"),
        }
    }
}

#[test]
fn attestation_response_preserves_the_document_bytes() {
    for document in [vec![], vec![0], (0..=u8::MAX).collect()] {
        let wire = serde_cbor::to_vec(&Response::Attestation { document: document.clone() }).unwrap();
        match serde_cbor::from_slice(&wire).unwrap() {
            Response::Attestation { document: decoded } => assert_eq!(decoded, document),
            other => panic!("unexpected decoded response {other:?}"),
        }
    }
}

#[test]
fn attestation_writer_reaches_the_payload_growth_case() {
    use std::io::{self, Write};

    #[derive(Default)]
    struct TracedVec {
        bytes: Vec<u8>,
        writes: Vec<(usize, usize, usize, usize)>,
    }
    impl Write for TracedVec {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            let used = self.bytes.len();
            let capacity = self.bytes.capacity();
            self.bytes.extend_from_slice(bytes);
            self.writes.push((used, capacity, bytes.len(), self.bytes.capacity()));
            Ok(bytes.len())
        }

        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    let binding: Vec<u8> = (0..32).collect();
    let request = Request::Attestation {
        user_data: Some(binding.clone().into()),
        nonce: None,
        public_key: None,
    };
    let mut trace = TracedVec::default();
    serde_cbor::to_writer(&mut trace, &request).unwrap();
    assert_eq!(trace.bytes, serde_cbor::to_vec(&request).unwrap());
    assert_eq!(&trace.bytes[24..26], &[0x58, 0x20]);
    assert_eq!(&trace.bytes[26..58], binding);
    assert!(trace.writes.windows(2).any(|writes| {
        writes == [(24, 32, 2, 32), (26, 32, 32, 64)]
    }));
}
