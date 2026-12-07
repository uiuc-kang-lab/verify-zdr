#![cfg(all(unix, feature = "client"))]
use confined_nitro::{config::PLATFORM, recipient::*};
use confined_tee::{channel::*, policy::*};
use snow::resolvers::DefaultResolver;
use std::{io, os::unix::net::UnixStream};

struct TestAuthority {
    measurement: Vec<u8>,
    debug: bool,
}

impl EvidenceProvider for TestAuthority {
    fn evidence(&mut self, binding: Digest) -> Result<Vec<u8>, Error> {
        Ok(binding.to_vec())
    }
}

impl EvidenceVerifier for TestAuthority {
    fn verify(&mut self, evidence: &[u8]) -> Result<VerifiedEvidence, Error> {
        Ok(VerifiedEvidence {
            profile: SecurityProfile {
                platform: PLATFORM.into(),
                measurement: self.measurement.clone(),
                debug: self.debug,
                application_enclave: false,
                tcb_status: TcbStatus::AwsManaged,
            },
            report_data: evidence.try_into().map_err(|_| Error::Evidence)?,
        })
    }
}

fn slots(n: usize, count: bool) -> [u8; SLOT_BYTES] {
    let mut raw = [0u8; SLOT_BYTES];
    let mut remaining = n;
    for (i, (slot, demand)) in raw
        .chunks_exact_mut(1120)
        .zip([1, 3, 1024, 1024])
        .enumerate()
    {
        let used = remaining.min(demand);
        slot[..used].fill(0x73);
        for (j, offset) in [1024, 1040, 1056, 1072].into_iter().enumerate() {
            if count || offset != 1024 {
                slot[offset + 8..offset + 16]
                    .copy_from_slice(&((4 * i + j + 1) as i64).to_le_bytes());
            }
        }
        slot[1088..1096].copy_from_slice(&(used as i64).to_le_bytes());
        if count {
            slot[1096..1100].copy_from_slice(&(remaining as i32).to_le_bytes());
        }
        slot[1100] = if used == 0 { 16 } else { 17 };
        remaining -= used;
    }
    raw
}

#[test]
fn four_slots_accept_every_bounded_answer_and_reject_malformed_metadata() {
    for n in 0..=1024 {
        for count in [false, true] {
            validate_slots(&slots(n, count), count).unwrap();
        }
    }
    for (offset, byte) in [
        (1095, 255),
        (1100, 0),
        (1119, 1),
        (1, 1),
        (1120 + 1100, 1),
        (1120 + 1088, 2),
        (1120 + 1048, 0),
        (2240 + 1096, 1),
    ] {
        let mut bad = slots(2, true);
        bad[offset] = byte;
        assert!(validate_slots(&bad, true).is_err(), "offset {offset}");
    }
    assert!(validate_slots(&slots(2, true), false).is_err());
}

#[test]
fn transcript_matches_independent_vector() {
    let digest = sender_binding(
        &[1; 32],
        &[2; 32],
        &[3; 32],
        b"offer",
        &[4; 48],
        &[5; 48],
        &[6; CIPHER_BYTES],
    )
    .unwrap();
    assert_eq!(
        digest,
        confined_nitro::config::hex(
            "1c4b33f2ed5b5f6342dbba1c372339b627357c1c76a3563a72f3fb75942604ef"
        )
        .unwrap()
    );
}

fn exchange(
    mismatched_epoch: bool,
    debug: bool,
    wrong_sender: bool,
    wrong_recipient: bool,
    bad_slot: bool,
) -> (bool, bool, bool) {
    let pcrs = [[1; 48]; 3];
    let origin = common_guest_policy(&pcrs, [8; 32], GuestRole::Origin).unwrap();
    let recipient = common_guest_policy(&pcrs, [8; 32], GuestRole::Recipient).unwrap();
    assert_ne!(origin.deployment, recipient.deployment);
    let verifier = || TestAuthority {
        measurement: origin.measurement.clone(),
        debug: false,
    };
    let mut source_verifier = verifier();
    let mut sink_verifier = verifier();
    sink_verifier.debug = debug;
    let mut sink_issuer = verifier();
    let mut source_issuer = verifier();
    let mut expected_origin = origin.clone();
    if wrong_sender {
        expected_origin.deployment = recipient.deployment.clone();
    }
    let mut expected_recipient = recipient.clone();
    if wrong_recipient {
        expected_recipient.measurement[0] ^= 1;
    }
    let (mut a, mut b) = UnixStream::pair().unwrap();
    let sink = std::thread::spawn(move || {
        let mut accepted = false;
        let epoch = [if mismatched_epoch { 4 } else { 3 }; 32];
        let result = receive(
            &mut b,
            &recipient.deployment,
            &expected_origin,
            &epoch,
            &mut sink_issuer,
            &mut sink_verifier,
            Box::new(DefaultResolver),
            |raw| -> io::Result<()> {
                validate_slots(raw, false)?;
                assert_eq!(raw, &slots(4, false));
                accepted = true;
                Ok(())
            },
        );
        (result.is_ok(), accepted)
    });
    let mut raw = slots(4, false);
    if bad_slot {
        raw[1119] = 1;
    }
    let sent = send(
        &mut a,
        &expected_recipient,
        &origin.deployment,
        &[3; 32],
        &raw,
        &mut source_issuer,
        &mut source_verifier,
        Box::new(DefaultResolver),
    )
    .is_ok();
    drop(a);
    let (received, accepted) = sink.join().unwrap();
    (sent, received, accepted)
}

#[test]
fn both_policies_epoch_and_private_slot_validation_are_mandatory() {
    assert_eq!(
        exchange(false, false, false, false, false),
        (true, true, true)
    );
    for i in 0..5 {
        assert_eq!(
            exchange(i == 0, i == 1, i == 2, i == 3, i == 4),
            (false, false, false)
        );
    }
    let mut pcrs = [[1; 48]; 3];
    pcrs[2] = [0; 48];
    assert!(common_guest_policy(&pcrs, [4; 32], GuestRole::Origin).is_err());
}

#[test]
fn accepted_statement_binds_only_public_identifiers_and_domain() {
    let digest = completion_binding(&[1; 32], &[2; 32]);
    assert_eq!(
        digest,
        confined_nitro::config::hex(
            "29e0135cd0d9ab8d99b93cf5a94fe97adde14fd5a6ba0f20ef99a8041f291680"
        )
        .unwrap()
    );
    assert_ne!(digest, completion_binding(&[0; 32], &[2; 32]));
    assert_ne!(digest, completion_binding(&[1; 32], &[3; 32]));
}
