#![cfg(all(unix, feature = "client"))]
use confined_nitro::{config::*, protocol};
use confined_tee::{channel::*, policy::*};
use sha2::{Digest as _, Sha256};
use std::{
    os::unix::net::UnixStream,
    sync::{Arc, Mutex},
};

#[derive(Clone)]
struct Authority(Arc<Mutex<Option<VerifiedEvidence>>>);
impl EvidenceProvider for Authority {
    fn evidence(&mut self, report_data: Digest) -> Result<Vec<u8>, Error> {
        let mut slot = self.0.lock().unwrap();
        *slot = Some(VerifiedEvidence {
            profile: SecurityProfile {
                platform: PLATFORM.into(),
                measurement: vec![1; 32],
                debug: false,
                application_enclave: false,
                tcb_status: TcbStatus::AwsManaged,
            },
            report_data,
        });
        Ok(b"private-test-registry".to_vec())
    }
}
impl EvidenceVerifier for Authority {
    fn verify(&mut self, evidence: &[u8]) -> Result<VerifiedEvidence, Error> {
        if evidence != b"private-test-registry" {
            return Err(Error::Evidence);
        }
        self.0.lock().unwrap().clone().ok_or(Error::Evidence)
    }
}
fn roundtrip(
    handler: impl FnOnce(&[u8], &mut [u8]) -> Result<usize, ServiceError> + Send + 'static,
    text: &str,
    tokens: usize,
) -> Response {
    let identity = DeploymentIdentity {
        executable: [1; 32],
        model: [2; 32],
        tokenizer: [3; 32],
        configuration: CHANNEL.digest(),
    };
    session_roundtrip(identity,move |stream,identity,authority| {
        protocol::serve(stream,identity,authority,Box::new(snow::resolvers::DefaultResolver),handler)
    },text,tokens)
}
fn session_roundtrip(
    identity:DeploymentIdentity,
    run:impl FnOnce(&mut UnixStream,DeploymentIdentity,&mut Authority)->std::io::Result<()>+Send+'static,
    text:&str,tokens:usize,
)->Response {
    let policy = Policy {
        platform: PLATFORM.into(),
        measurement: vec![1; 32],
        deployment: identity.clone(),
    };
    let authority = Authority(Arc::new(Mutex::new(None)));
    let mut server_authority = authority.clone();
    let mut verifier = authority;
    let (mut client, mut server) = UnixStream::pair().unwrap();
    let worker=std::thread::spawn(move || run(&mut server,identity,&mut server_authority));
    let session = protocol::connect(
        &mut client,
        &policy,
        &mut verifier,
        Box::new(snow::resolvers::DefaultResolver),
    )
    .unwrap();
    let body = protocol::encode_request(text, tokens).unwrap();
    let response = protocol::request(&mut client, session, &body).unwrap();
    worker.join().unwrap().unwrap();
    response
}
#[test]
fn framed_session_maps_inference_body_and_status() {
    let response = roundtrip(
        |body, out| {
            let (text, n) = protocol::decode_request(body)?;
            assert_eq!(n, 3);
            out[..text.len()].copy_from_slice(text.as_bytes());
            Ok(text.len())
        },
        "private prompt",
        3,
    );
    assert_eq!(response.body(), b"private prompt");
    assert_eq!(response.status(), ResponseStatus::Complete);
    for error in [
        ServiceError::Rejected,
        ServiceError::Cancelled,
        ServiceError::Failed,
    ] {
        let response = roundtrip(
            move |_, out| {
                out.fill(0x55);
                Err(error)
            },
            "must not escape",
            1,
        );
        assert!(response.body().is_empty());
        assert_ne!(response.status(), ResponseStatus::Complete);
    }
}
#[test]
fn nitro_does_not_invent_an_up_to_date_tcb_claim() {
    let d = DeploymentIdentity {
        executable: [1; 32],
        model: [2; 32],
        tokenizer: [3; 32],
        configuration: CHANNEL.digest(),
    };
    let mut p = Policy {
        platform: PLATFORM.into(),
        measurement: vec![1; 32],
        deployment: d.clone(),
    };
    let mut e = VerifiedEvidence {
        profile: SecurityProfile {
            platform: PLATFORM.into(),
            measurement: vec![1; 32],
            debug: false,
            application_enclave: false,
            tcb_status: TcbStatus::AwsManaged,
        },
        report_data: [9; 32],
    };
    assert!(p.verify(&e, &d, &[9; 32]).is_ok());
    e.profile.tcb_status = TcbStatus::UpToDate;
    assert!(p.verify(&e, &d, &[9; 32]).is_err());
    p.platform = "other".into();
    e.profile.platform = "other".into();
    e.profile.tcb_status = TcbStatus::AwsManaged;
    e.profile.application_enclave = true;
    assert!(p.verify(&e, &d, &[9; 32]).is_err());
}
#[test]
fn client_policy_rejects_zero_missing_and_malformed_pcrs() {
    let manifest = Manifest {
        version: 1,
        executable_sha256: "01".repeat(32),
        model_sha256: "02".repeat(32),
        tokenizer_sha256: "03".repeat(32),
        model_bytes: 1_192_099_840,
    };
    let mut policy = ClientPolicy {
        manifest,
        pcr0: "01".repeat(48),
        pcr1: "02".repeat(48),
        pcr2: "03".repeat(48),
    };
    assert!(policy.policy().is_ok());
    policy.pcr1 = "00".repeat(48);
    assert!(policy.policy().is_err());
    policy.pcr1 = "x".repeat(96);
    assert!(policy.policy().is_err());
}

#[cfg(feature = "service")]
#[test]
#[ignore = "requires local public model fixture; set ZDR_NITRO_TEST_MODEL"]
fn real_model_through_encrypted_service() {
    let path = std::env::var("ZDR_NITRO_TEST_MODEL").unwrap();
    let weights = Arc::new(std::fs::read(path).unwrap());
    let digest: [u8; 32] = Sha256::digest(weights.as_slice()).into();
    assert_eq!(
        digest,
        confined_nitro::config::hex::<32>(
            "a74093f6d736652f709bbfd39c436c32601125d56c674215a4b67153cf1805e9"
        )
        .unwrap()
    );
    let identity=DeploymentIdentity {
        executable:[1;32],model:digest,tokenizer:confined_nitro::inference::tokenizer_digest(),
        configuration:CHANNEL.digest(),
    };
    for cancel in [false,true] {
        let weights=weights.clone();
        let response=session_roundtrip(identity.clone(),move |stream,identity,authority| {
            let mut workspace=confined_nitro::inference::Workspace::new().unwrap();
            let mut polls=0;
            let mut producer=workspace.producer(&weights,|| {
                polls+=1;
                cancel && polls>=5
            }).unwrap();
            protocol::serve_model(stream,identity,authority,
                Box::new(snow::resolvers::DefaultResolver),&mut producer)
        },"What is 2 + 2?",8);
        if cancel {
            assert_eq!(response.status(),ResponseStatus::Cancelled);
            assert!(response.body().is_empty());
        } else {
            assert_eq!(response.status(),ResponseStatus::Complete);
            assert_eq!(std::str::from_utf8(response.body()).unwrap(),"2 + 2 = 4.");
        }
    }
}
