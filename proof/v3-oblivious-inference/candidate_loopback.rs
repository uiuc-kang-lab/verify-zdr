// Included only in the offline audit-loopback binary. The registry and policy
// are the software-only session test fixture. The normal Nitro entry is separate.
// Offline peer-side observation. Keep the bytes within this process and check
// the whole FIFO result after the service has independently accepted the receipt.
struct ObservedPeer {
    tcp: TcpStream,
    incoming: Vec<u8>,
    outgoing: Vec<u8>,
}

impl Read for ObservedPeer {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        let n = self.tcp.read(buf)?;
        self.incoming.extend_from_slice(&buf[..n]);
        Ok(n)
    }
}
impl Write for ObservedPeer {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        let n = self.tcp.write(buf)?;
        self.outgoing.extend_from_slice(&buf[..n]);
        Ok(n)
    }
    fn flush(&mut self) -> std::io::Result<()> { self.tcp.flush() }
}

fn frames(mut bytes: &[u8]) -> Vec<&[u8]> {
    let mut parts = Vec::new();
    while !bytes.is_empty() {
        let (size, rest) = bytes.split_at(4);
        let (payload, tail) = rest.split_at(u32::from_be_bytes(size.try_into().unwrap()) as usize);
        parts.push(payload);
        bytes = tail;
    }
    parts
}

impl ObservedPeer {
    fn check(&mut self) {
        assert_eq!(self.tcp.read(&mut [0;1]).unwrap(), 0, "trailing client bytes");
        use sha2::{Digest, Sha256};
        let incoming = frames(&self.incoming);
        let outgoing = frames(&self.outgoing);
        assert_eq!(incoming.iter().map(|part| part.len()).collect::<Vec<_>>(), [32,48,1081,32]);
        assert_eq!(outgoing.len(),3);
        assert!(!outgoing[0].is_empty());
        assert_eq!((outgoing[1].len(),outgoing[2].len()), (48,46));
        assert_eq!(incoming[3], &Sha256::digest(outgoing[2])[..]);
    }
}

static EXPECTED_RECORD: std::sync::OnceLock<[u8; 16]> = std::sync::OnceLock::new();
static RESPONSE_CHECKED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

fn audit_record(response: confined_tee::channel::Response) -> confined_tee::channel::Response {
    if response.status() == ResponseStatus::Complete && Some(response.body()) == EXPECTED_RECORD.get().map(|r| r.as_slice()) {
        RESPONSE_CHECKED.store(true, std::sync::atomic::Ordering::SeqCst);
    }
    response
}

fn main() {
    use confined_inference::v3_wire;
    use confined_nitro::config::{CHANNEL, PLATFORM};
    use confined_tee::{channel::ServiceError, policy::{DeploymentIdentity, Policy}};
    use std::net::TcpListener;
    use std::sync::{Arc, Mutex};

    let mut args = std::env::args().skip(1);
    let record: [u8; v3_wire::RESPONSE_BYTES] = std::fs::read(args.next().unwrap()).unwrap().try_into().unwrap();
    let expected: [u8; v3_wire::REQUEST_BYTES] = std::fs::read(args.next().unwrap()).unwrap().try_into().unwrap();
    let weights = args.next();
    assert!(args.next().is_none());
    EXPECTED_RECORD.set(record).unwrap();
    let identity = DeploymentIdentity {
        executable: [1; 32], model: MODEL_PIN, tokenizer: [3; 32], configuration: CHANNEL.digest(),
    };
    let policy = Policy {platform: PLATFORM.into(), measurement: vec![1; 32], deployment: identity.clone()};
    let mut verifier = audit_authority::Authority(Arc::new(Mutex::new(None)));
    let mut issuer = verifier.clone();
    let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
    let address = listener.local_addr().unwrap();
    let service = std::thread::spawn(move || {
        let (tcp, _) = listener.accept().unwrap();
        tcp.set_read_timeout(Some(Duration::from_secs(600))).unwrap();
        let mut peer = ObservedPeer {tcp, incoming: Vec::new(), outgoing: Vec::new()};
        if let Some(path) = weights {
            audit_live_model(&mut peer, identity, &mut issuer, &path).unwrap();
            peer.check();
            return;
        }
        let mut fixture_matched = false;
        audit_peer::serve_loopback(&mut peer, identity, &mut issuer, Box::new(snow::resolvers::DefaultResolver),
            |request, output| {
                if request != expected || v3_wire::decode_reply(&record).is_none() {
                    return Err(ServiceError::Failed);
                }
                fixture_matched = true;
                output[..record.len()].copy_from_slice(&record);
                Ok(record.len())
            }).expect("service confirmation");
        peer.check();
        assert!(fixture_matched, "fixture plaintext mismatch");
    });
    let mut stream = TcpStream::connect(address).unwrap();
    stream.set_read_timeout(Some(Duration::from_secs(600))).unwrap();
    let session = protocol::connect(&mut stream, &policy, &mut verifier,
                                    Box::new(snow::resolvers::DefaultResolver)).unwrap();
    let application = audit_application(stream, session);
    // Successful serve includes verification of the client's response digest.
    service.join().unwrap();
    assert!(RESPONSE_CHECKED.load(std::sync::atomic::Ordering::SeqCst), "authenticated response differs from reference");
    if application.is_err() { std::process::exit(1); }
}
