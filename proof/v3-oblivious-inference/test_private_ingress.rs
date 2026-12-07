//! End-to-end encrypted socket test with a local test-only attestation authority.
#[allow(dead_code)]
#[path = "../src/bin/recipient_origin/private_ingress.rs"]
mod private_ingress;
use confined_nitro::{config::PLATFORM, protocol};
use confined_tee::{channel::*, policy::*};
use std::io::{self, Read, Write};
use std::os::unix::net::UnixStream;
use std::sync::{Arc, Mutex};
use snow::resolvers::DefaultResolver;
use sha2::{Digest as _, Sha256};

#[derive(Clone, Default)]
struct Authority(Arc<Mutex<Option<VerifiedEvidence>>>);
impl EvidenceProvider for Authority {
    fn evidence(&mut self, report_data: Digest) -> Result<Vec<u8>, Error> {
        *self.0.lock().unwrap() = Some(VerifiedEvidence {
            profile: SecurityProfile {
                platform: PLATFORM.into(), measurement: vec![7; 32], debug: false,
                application_enclave: false, tcb_status: TcbStatus::AwsManaged,
            }, report_data,
        });
        Ok(vec![1])
    }
}
impl EvidenceVerifier for Authority {
    fn verify(&mut self, doc: &[u8]) -> Result<VerifiedEvidence, Error> {
        if doc != [1] { return Err(Error::Evidence); }
        self.0.lock().unwrap().clone().ok_or(Error::Evidence)
    }
}

struct Wire {
    peer: UnixStream,
    corrupt: bool,
    bytes: Vec<u8>,
    incoming: Vec<u8>,
}
impl Read for Wire {
    fn read(&mut self, dest: &mut [u8]) -> io::Result<usize> {
        let n = self.peer.read(dest)?;
        self.incoming.extend_from_slice(&dest[..n]);
        Ok(n)
    }
}
impl Write for Wire {
    fn write(&mut self, data: &[u8]) -> io::Result<usize> {
        let mut data = data.to_vec();
        if self.corrupt && data.len() == 90 { data[89] ^= 1; }
        let n = self.peer.write(&data)?;
        self.bytes.extend_from_slice(&data[..n]);
        Ok(n)
    }
    fn flush(&mut self) -> io::Result<()> { self.peer.flush() }
}

fn exchange(body: &[u8], corrupt: bool, wrong_policy: bool, deliver: bool)
    -> (Option<Vec<u8>>, Vec<u8>, Vec<Vec<u8>>)
{
    let (client, mut guest) = UnixStream::pair().unwrap();
    let mut client = Wire { peer: client, corrupt, bytes: Vec::new(), incoming: Vec::new() };
    let mut verifier = Authority::default();
    let mut issuer = verifier.clone();
    let callback = std::thread::spawn(move || {
        let mut received = Vec::new();
        let _ = private_ingress::serve(&mut guest, [1; 32], &mut issuer, Box::new(DefaultResolver), |record| {
            received.push(record.to_vec());
            if deliver { Ok(()) } else { Err(io::ErrorKind::BrokenPipe.into()) }
        });
        received
    });
    let policy = Policy {
        platform: PLATFORM.into(), measurement: vec![7; 32],
        deployment: private_ingress::identity([if wrong_policy { 2 } else { 1 }; 32]),
    };
    let result = protocol::connect(&mut client, &policy, &mut verifier, Box::new(DefaultResolver))
        .and_then(|session| protocol::request(&mut client, session, body))
        .ok().filter(|r| r.status() == ResponseStatus::Complete).map(|r| r.body().to_vec());
    if result.is_some() {
        let data = &client.incoming;
        let trailing = &data[data.len() - 31..];
        assert_eq!(&trailing[..4], &27u32.to_be_bytes());
        let digest: [u8;32] = Sha256::digest(&trailing[4..]).into();
        assert_eq!(client.bytes[client.bytes.len()-32..], digest);
    }
    drop(client.peer);
    (result, client.bytes, callback.join().unwrap())
}

#[test]
fn common_public_action_accepts_distinct_private_records() {
    for input in [[64;65], [65;65], [0;65]] {
        let (receipt, bytes, received) = exchange(&input, false, false, true);
        assert_eq!(receipt, Some(vec![1]));
        assert_eq!(received, [input]);
        // Challenge, handshake, encrypted record, digest of encrypted response.
        let mut pos = 0;
        for expected in [32usize, 48, 90, 32] {
            assert_eq!(u32::from_be_bytes(bytes[pos..pos+4].try_into().unwrap()) as usize, expected);
            pos += 4 + expected;
        }
        assert_eq!(pos, bytes.len());
    }
}
#[test]
fn only_authenticated_exact_width_requests_reach_pipeline() {
    for (width, corrupt, policy) in [(64,false,false), (66,false,false), (65,true,false), (65,false,true)] {
        let (receipt, _, received) = exchange(&vec![42; width], corrupt, policy, true);
        assert!(receipt.is_none());
        assert!(received.is_empty());
    }
    let (receipt, _, received) = exchange(&[99;65], false, false, false);
    assert_eq!(receipt, Some(vec![0]));
    assert_eq!(received, [[99;65]]);
    assert!(private_ingress::policy([1;32], [[0;48];3]).is_err());
}
