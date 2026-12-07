// The checker prepends the pinned session test's development Authority.
use confined_nitro::{config::{CHANNEL, PLATFORM}, inference, protocol};
use confined_tee::{channel::*, policy::*};
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};
use std::io::{self, Read, Write};
use std::net::Shutdown;
use std::os::unix::net::UnixStream;
use std::sync::{Arc, Mutex};
use std::thread;

const PROMPT: &str = "What is 2 + 2?";
const ANSWER: &[u8] = b"2 + 2 = 4.";
const MODEL: &str = "a74093f6d736652f709bbfd39c436c32601125d56c674215a4b67153cf1805e9";

struct Meter {
    stream: UnixStream,
    read_bytes: usize,
    written_bytes: usize,
    eof_at: Vec<usize>,
    last_flush: Option<usize>,
}

impl Meter {
    fn new(stream: UnixStream) -> Self {
        Self { stream, read_bytes: 0, written_bytes: 0, eof_at: Vec::new(), last_flush: None }
    }
}

impl Read for Meter {
    fn read(&mut self, dst: &mut [u8]) -> io::Result<usize> {
        let n = self.stream.read(dst)?;
        self.read_bytes += n;
        if !dst.is_empty() && n == 0 {
            self.eof_at.push(self.read_bytes);
        }
        Ok(n)
    }
}

impl Write for Meter {
    fn write(&mut self, src: &[u8]) -> io::Result<usize> {
        let n = self.stream.write(src)?;
        self.written_bytes += n;
        Ok(n)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.stream.flush()?;
        self.last_flush = Some(self.written_bytes);
        Ok(())
    }
}

fn pair() -> (UnixStream, UnixStream) {
    UnixStream::pair().unwrap()
}

fn frame(socket: &mut UnixStream, low: usize, high: usize) -> Vec<u8> {
    let mut header = [0; 4];
    socket.read_exact(&mut header).unwrap();
    let n = u32::from_be_bytes(header) as usize;
    assert!((low..=high).contains(&n), "unexpected public frame size");
    let mut bytes = Vec::with_capacity(n + 4);
    bytes.extend_from_slice(&header);
    bytes.resize(n + 4, 0);
    socket.read_exact(&mut bytes[4..]).unwrap();
    bytes
}

fn forward(src: &mut UnixStream, dest: &mut UnixStream, min: usize, max: usize) -> Vec<u8> {
    let bytes = frame(src, min, max);
    dest.write_all(&bytes).unwrap();
    bytes
}

fn session(weights: Option<Arc<Vec<u8>>>, cut: usize) -> Value {
    assert!(cut <= 36);
    let actual_model = weights.is_some();
    let identity = DeploymentIdentity {
        executable: [1; 32],
        model: if actual_model { confined_nitro::config::hex::<32>(MODEL).unwrap() } else { [2; 32] },
        tokenizer: inference::tokenizer_digest(),
        configuration: CHANNEL.digest(),
    };
    let policy = Policy {
        platform: PLATFORM.into(),
        measurement: vec![1; 32],
        deployment: identity.clone(),
    };
    let authority = Authority(Arc::new(Mutex::new(None)));
    let mut provider = authority.clone();
    let (client_end, mut from_client) = pair();
    let (mut from_worker, server_end) = pair();
    let worker = thread::spawn(move || {
        let mut io = Meter::new(server_end);
        let resolver = Box::new(snow::resolvers::DefaultResolver);
        let outcome = match weights {
            Some(model) => {
                let mut work = inference::Workspace::new().unwrap();
                let mut producer = work.producer(&model, || false).unwrap();
                protocol::serve_model(&mut io, identity, &mut provider, resolver, &mut producer)
            },
            None => protocol::serve(&mut io, identity, &mut provider, resolver, |body, out| {
                let (text, tokens) = protocol::decode_request(body)?;
                assert_eq!((text, tokens), (PROMPT, 8));
                out[..ANSWER.len()].copy_from_slice(ANSWER);
                Ok(ANSWER.len())
            }),
        };
        (outcome, io)
    });
    let client = thread::spawn(move || {
        let mut io = Meter::new(client_end);
        let mut verifier = authority;
        let connected = protocol::connect(&mut io, &policy, &mut verifier,
                                          Box::new(snow::resolvers::DefaultResolver)).unwrap();
        let body = protocol::encode_request(PROMPT, 8).unwrap();
        let reply = protocol::request(&mut io, connected, &body).unwrap();
        assert_eq!(reply.status(), ResponseStatus::Complete);
        assert_eq!(reply.body(), ANSWER);
        (reply.body().to_vec(), io)
    });

    let challenge = forward(&mut from_client, &mut from_worker, 32, 32);
    let offer = forward(&mut from_worker, &mut from_client, 177, 176 + 16384);
    assert_eq!(&offer[4..8], b"ZTO1");
    assert_eq!(&offer[4 + 176..], b"private-test-registry");
    let first = forward(&mut from_client, &mut from_worker, 48, 48);
    let second = forward(&mut from_worker, &mut from_client, 48, 48);
    let request = forward(&mut from_client, &mut from_worker, 33 + PROMPT.len(), 33 + PROMPT.len());
    let response = forward(&mut from_worker, &mut from_client, 26 + ANSWER.len(), 26 + ANSWER.len());
    let receipt = frame(&mut from_client, 32, 32);
    assert_eq!(receipt[4..], Sha256::digest(&response[4..])[..]);

    // No byte of the receipt can reach the worker before this join.
    let (answer, client_io) = client.join().unwrap();
    let before_receipt = challenge.len() + first.len() + request.len();
    let server_bytes = offer.len() + second.len() + response.len();
    assert_eq!(client_io.read_bytes, server_bytes);
    assert_eq!(client_io.written_bytes, before_receipt + receipt.len());
    assert_eq!(client_io.last_flush, Some(before_receipt + receipt.len()));
    assert!(client_io.eof_at.is_empty());

    from_worker.write_all(&receipt[..cut]).unwrap();
    from_worker.shutdown(Shutdown::Write).unwrap();
    let (outcome, service_io) = worker.join().unwrap();
    assert_eq!(service_io.read_bytes, before_receipt + cut);
    assert_eq!(service_io.written_bytes, server_bytes);
    let expected_success = cut == receipt.len();
    assert_eq!(outcome.is_ok(), expected_success);
    if expected_success {
        assert!(service_io.eof_at.is_empty());
    } else {
        // protocol::serve[_model] maps effect errors to io::ErrorKind::Other.
        // The independent endpoint read witness identifies its EOF here.
        assert_eq!(outcome.unwrap_err().kind(), io::ErrorKind::Other);
        assert_eq!(service_io.eof_at, [before_receipt + cut]);
    }
    json!({
        "handler": if actual_model { "checked model producer" } else { "fixed public callback" },
        "forwarded_receipt_bytes":cut, "client_buffered_receipt_bytes":receipt.len(),
        "client_receipt_flushed":true, "client_return_before_receipt_forward":true,
        "client_answer":std::str::from_utf8(&answer).unwrap(),
        "service_returned_success":expected_success,
        "service_eof_reads":service_io.eof_at.len(), "service_receipt_bytes_read":service_io.read_bytes-before_receipt,
        "client_sent_bytes":client_io.written_bytes, "client_received_bytes":client_io.read_bytes,
        "service_sent_bytes":service_io.written_bytes, "service_received_bytes":service_io.read_bytes,
        "frame_payload_bytes":[challenge.len()-4,offer.len()-4,first.len()-4,second.len()-4,
                               request.len()-4,response.len()-4,receipt.len()-4]
    })
}

fn main() {
    let mut args=std::env::args().skip(1);
    match args.next().as_deref() {
        Some("callback") => {
            assert!(args.next().is_none());
            for cut in 0..=36 {
                println!("{}",session(None,cut));
            }
        },
        Some("model") => {
            let path=args.next().expect("model path required");
            assert!(args.next().is_none());
            let weights=Arc::new(std::fs::read(path).unwrap());
            assert_eq!(weights.len(),1_192_099_840);
            let expected = confined_nitro::config::hex::<32>(MODEL).unwrap();
            assert_eq!(Sha256::digest(weights.as_slice())[..],expected);
            for cut in [0,17,36] {
                println!("{}",session(Some(weights.clone()),cut));
            }
        },
        _ => panic!("expected callback or model"),
    }
}
