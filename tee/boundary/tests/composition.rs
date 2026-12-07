use confined_boundary::{
    composition::{self, Failure, Handler, Transport},
    Completion, Gate,
};

// This fixture exercises control flow, not cryptography. Real Noise mutation
// and replay tests remain in confined-tee's encrypted-channel integration suite.
struct Channel {
    plaintext: Vec<u8>,
    fail_open: bool,
    opened: usize,
    sent: Vec<Vec<u8>>,
}
impl Transport for Channel {
    fn open(&mut self, _: &[u8], output: &mut [u8]) -> Result<usize, Failure> {
        self.opened += 1;
        output.fill(0xa5); // failed authentication is permitted to touch staging
        if self.fail_open {
            return Err(Failure::Crypto);
        }
        output.copy_from_slice(&self.plaintext);
        Ok(output.len())
    }
    fn seal(&mut self, input: &[u8], output: &mut [u8]) -> Result<usize, Failure> {
        self.sent.push(input.to_vec());
        let n = input.len() + 16;
        output[..n].fill(0xc7);
        Ok(n)
    }
}
struct Producer {
    calls: usize,
    input: Vec<u8>,
    cancelled: bool,
    oversized: bool,
}
impl Handler for Producer {
    fn invoke(&mut self, input: &[u8], output: &mut [u8]) -> Completion {
        self.calls += 1;
        self.input = input.to_vec();
        output[..5].copy_from_slice(b"reply");
        if self.cancelled {
            Completion::Cancelled
        } else if self.oversized {
            Completion::Complete(usize::MAX)
        } else {
            Completion::Complete(5)
        }
    }
}
fn fixture() -> (Gate, Channel, Producer, Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>) {
    let mut plaintext = vec![1];
    plaintext.extend_from_slice(&[1, 2, 3, 4, 5, 6, 7, 8]);
    plaintext.extend_from_slice(b"prompt");
    let ciphertext = vec![0; plaintext.len() + 16];
    let staging = vec![0; plaintext.len()];
    (
        Gate::new(),
        Channel {
            plaintext,
            fail_open: false,
            opened: 0,
            sent: vec![],
        },
        Producer {
            calls: 0,
            input: vec![],
            cancelled: false,
            oversized: false,
        },
        ciphertext,
        staging,
        vec![0; 42],
        vec![0; 58],
    )
}

#[test]
fn actual_orchestrator_passes_exact_body_and_id_and_burns_gate() {
    let (mut gate, mut channel, mut producer, ciphertext, mut staging, mut response, mut out) =
        fixture();
    assert_eq!(
        composition::serve(
            &mut gate,
            &mut channel,
            &mut producer,
            &ciphertext,
            &mut staging,
            &mut response,
            &mut out,
            32,
            32
        ),
        Ok(31)
    );
    assert_eq!(producer.input, b"prompt");
    let mut expected = vec![2, 1, 2, 3, 4, 5, 6, 7, 8, 0];
    expected.extend_from_slice(b"reply");
    assert_eq!(channel.sent, vec![expected]);
    assert!(composition::serve(
        &mut gate,
        &mut channel,
        &mut producer,
        &ciphertext,
        &mut staging,
        &mut response,
        &mut out,
        32,
        32
    )
    .is_err());
    assert_eq!(
        (channel.opened, producer.calls, channel.sent.len()),
        (1, 1, 1)
    );
}

#[test]
fn failed_crypto_or_bad_envelope_cannot_invoke_or_encrypt() {
    for crypto_failure in [true, false] {
        let (mut gate, mut channel, mut producer, ciphertext, mut staging, mut response, mut out) =
            fixture();
        channel.fail_open = crypto_failure;
        if !crypto_failure {
            channel.plaintext[0] = 2;
        }
        assert!(composition::serve(
            &mut gate,
            &mut channel,
            &mut producer,
            &ciphertext,
            &mut staging,
            &mut response,
            &mut out,
            32,
            32
        )
        .is_err());
        assert_eq!(producer.calls, 0);
        assert!(channel.sent.is_empty());
        channel.fail_open = false;
        channel.plaintext[0] = 1;
        assert!(composition::serve(
            &mut gate,
            &mut channel,
            &mut producer,
            &ciphertext,
            &mut staging,
            &mut response,
            &mut out,
            32,
            32
        )
        .is_err());
        assert_eq!(channel.opened, 1);
    }
}

#[test]
fn current_written_secret_is_not_encrypted_on_cancellation_or_bad_length() {
    for cancelled in [true, false] {
        let (mut gate, mut channel, mut producer, ciphertext, mut staging, mut response, mut out) =
            fixture();
        producer.cancelled = cancelled;
        producer.oversized = !cancelled;
        assert_eq!(
            composition::serve(
                &mut gate,
                &mut channel,
                &mut producer,
                &ciphertext,
                &mut staging,
                &mut response,
                &mut out,
                32,
                32
            ),
            Ok(26)
        );
        assert_eq!(channel.sent[0].len(), 10);
        assert_eq!(channel.sent[0][9], if cancelled { 2 } else { 3 });
        assert!(response[10..].iter().all(|byte| *byte == 0));
    }
}

#[test]
fn canonical_offer_and_preimages_preserve_existing_wire_bytes() {
    use confined_boundary::{offer, preimage};
    let key = [7; 32];
    let deployment = [[1; 32], [2; 32], [3; 32], [4; 32]];
    let evidence = b"signed-evidence";
    let value = offer::Offer {
        key,
        deployment,
        max_request: 0x01020304,
        max_response: 0x05060708,
        evidence,
    };
    let mut encoded = vec![0; 176 + evidence.len()];
    assert!(offer::encode(&mut encoded, value));
    let mut expected = b"ZTO1".to_vec();
    expected.extend_from_slice(&key);
    for part in deployment {
        expected.extend_from_slice(&part);
    }
    expected.extend_from_slice(&0x01020304u32.to_be_bytes());
    expected.extend_from_slice(&0x05060708u32.to_be_bytes());
    expected.extend_from_slice(&(evidence.len() as u32).to_be_bytes());
    expected.extend_from_slice(evidence);
    assert_eq!(encoded, expected);
    let decoded = offer::decode(&encoded).unwrap();
    assert_eq!(decoded.deployment, deployment);
    assert_eq!(decoded.key, key);
    assert_eq!(decoded.evidence, evidence);
    encoded.push(0);
    assert!(offer::decode(&encoded).is_none());
    let mut expected = b"zdr-tee/deployment-identity/v1\0".to_vec();
    for part in deployment {
        expected.extend_from_slice(&part);
    }
    assert_eq!(preimage::deployment(&deployment).as_slice(), expected);
    let mut expected = b"confined-tee/config/v1\0one-request\0no-resume\0no-early-data\0".to_vec();
    expected.extend_from_slice(b"Noise_NK_25519_ChaChaPoly_SHA256");
    expected.extend_from_slice(&0x01020304u32.to_be_bytes());
    expected.extend_from_slice(&0x05060708u32.to_be_bytes());
    assert_eq!(
        preimage::configuration(0x01020304, 0x05060708).as_slice(),
        expected
    );
    let mut expected = b"confined-tee/attested-channel/v1\0".to_vec();
    expected.extend_from_slice(b"Noise_NK_25519_ChaChaPoly_SHA256");
    expected.extend_from_slice(&[6; 32]);
    expected.extend_from_slice(&key);
    expected.extend_from_slice(&[8; 32]);
    assert_eq!(
        preimage::binding(&[6; 32], &key, &[8; 32]).as_slice(),
        expected
    );
}
