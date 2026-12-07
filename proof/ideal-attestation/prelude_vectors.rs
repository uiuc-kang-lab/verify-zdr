// Compare the production serve front end and the candidate under the same
// deterministic primitive and stream outcomes. All bytes here are test data.
use confined_boundary::{
    composition::{Failure, Handler, Transport},
    effects::{self, measured_prelude, Io},
    handshake::Crypto, preimage, server::Primitives, Completion,
};

struct Channel;
impl Transport for Channel {
    fn open(&mut self, _: &[u8], _: &mut [u8]) -> Result<usize, Failure> { panic!("private request reached") }
    fn seal(&mut self, _: &[u8], _: &mut [u8]) -> Result<usize, Failure> { panic!("private response reached") }
}
impl Handler for Channel {
    fn invoke(&mut self, _: &[u8], _: &mut [u8]) -> Completion { panic!("handler reached") }
}

struct Handshake([u8; 32]);
impl Crypto for Handshake {
    type Transport = Channel;
    fn read(&mut self, first: &[u8]) -> Result<usize, Failure> {
        if first == [0x17; 48] {
            Ok(0)
        } else {
            Err(Failure::Protocol)
        }
    }
    fn write_empty(&mut self, second: &mut [u8; 48]) -> Result<usize, Failure> {
        second[..32].copy_from_slice(&self.0);
        second[32..].fill(0x62);
        Ok(48)
    }
    fn into_transport(self) -> Option<Channel> { Some(Channel) }
}

#[derive(Clone, Copy)]
enum Mode {
    Ordinary,
    KeyFailure,
    BuilderFailure,
    IssuerFailure,
}
struct Provider(Mode);
impl Primitives for Provider {
    type Private = ();
    type Handshake = Handshake;
    fn generate(&mut self) -> Option<((), [u8; 32])> {
        (!matches!(self.0, Mode::KeyFailure)).then_some(((), [0x41; 32]))
    }
    // An arithmetic test double makes challenge and deployment changes visible.
    fn sha256(input: &[u8]) -> [u8; 32] {
        let mut out = [0u8; 32];
        for (i, &byte) in input.iter().enumerate() {
            let v = &mut out[i % 32];
            *v = v.wrapping_mul(7).wrapping_add(byte);
        }
        out
    }
    fn build_responder(&mut self, _: (), _: &[u8; 32], binding: &[u8; 32]) -> Option<Handshake> {
        (!matches!(self.0, Mode::BuilderFailure)).then_some(Handshake(*binding))
    }
    fn evidence(&mut self, binding: &[u8; 32]) -> Option<Vec<u8>> {
        (!matches!(self.0, Mode::IssuerFailure)).then(|| binding.to_vec())
    }
}

#[derive(Clone)]
struct Stream {
    input: Vec<u8>,
    cursor: usize,
    output: Vec<u8>,
    cut: usize,
    flushes: usize,
    failed_flush: usize,
}

impl Stream {
    fn new(input: Vec<u8>) -> Self {
        Self { input, cursor: 0, output: Vec::new(), cut: usize::MAX, flushes: 0, failed_flush: 0 }
    }
}
impl Io for Stream {
    fn read_exact(&mut self, dst: &mut [u8]) -> bool {
        let n = dst.len().min(self.input.len() - self.cursor);
        dst[..n].copy_from_slice(&self.input[self.cursor..self.cursor + n]);
        self.cursor += n;
        n == dst.len()
    }
    fn write_all(&mut self, src: &[u8]) -> bool {
        let n = src.len().min(self.cut - self.output.len());
        self.output.extend_from_slice(&src[..n]);
        n == src.len()
    }
    fn flush(&mut self) -> bool {
        self.flushes += 1;
        self.flushes != self.failed_flush
    }
}

fn frame(bytes: &[u8]) -> Vec<u8> {
    let mut out = (bytes.len() as u32).to_be_bytes().to_vec();
    out.extend_from_slice(bytes);
    out
}

fn wire(nonce: [u8; 32], first: [u8; 48]) -> Vec<u8> {
    let mut input = frame(&nonce);
    input.extend(frame(&first));
    input
}

fn deployment() -> [[u8; 32]; 4] {
    [[8; 32], [11; 32], [19; 32], Provider::sha256(&preimage::configuration(64, 64))]
}

fn expected(nonce: [u8; 32], deploy: [[u8; 32]; 4]) -> Vec<u8> {
    let key = [0x41; 32];
    let id = Provider::sha256(&preimage::deployment(&deploy));
    let binding = Provider::sha256(&preimage::binding(&nonce, &key, &id));
    let mut offer = b"ZTO1".to_vec();
    offer.extend(key);
    for digest in deploy {
        offer.extend(digest);
    }
    for field in [64u32, 64, 32] {
        offer.extend(field.to_be_bytes());
    }
    offer.extend(binding);
    let mut second = binding.to_vec();
    second.extend([0x62; 16]);
    let mut out = frame(&offer);
    out.extend(frame(&second));
    out
}

fn compare(stream: Stream, mode: Mode, deploy: [[u8; 32]; 4], bytes: &[u8], success: bool) {
    let mut real = stream.clone();
    let mut candidate = stream;
    let epoch = measured_prelude::provision(Provider(mode), deploy, 64, 64);
    let result = measured_prelude::respond(epoch, &mut candidate);
    // When the handshake completes, the production service attempts the
    // application read. The fixture supplies exactly the public input.
    let _ = effects::serve(
        &mut real, &mut Provider(mode), &mut Channel, &deploy, 64, 64,
        &mut [0; 176 + 16384], &mut [0; 61440 + 26], &mut [0; 64 + 9],
        &mut [0; 64 + 10], &mut [0; 64 + 26],
    );
    assert_eq!(real.cursor, candidate.cursor);
    assert_eq!(real.output, candidate.output);
    assert_eq!(real.flushes, candidate.flushes);
    assert_eq!(candidate.output, bytes);
    assert_eq!(result.result.is_ok(), success);
}

fn main() {
    let mut cases = 0;
    for nonce in [[0x24; 32], [0x9f; 32]] {
        let input = wire(nonce, [0x17; 48]);
        let deploy = deployment();
        let bytes = expected(nonce, deploy);
        let first_frame = bytes.len() - 52;
        for cut in 0..=bytes.len() {
            let mut stream = Stream::new(input.clone());
            stream.cut = cut;
            compare(stream, Mode::Ordinary, deploy, &bytes[..cut], cut == bytes.len());
            cases += 1;
        }
        for end in 0..=input.len() {
            let output = if end < 36 {
                &bytes[..0]
            } else if end < input.len() {
                &bytes[..first_frame]
            } else {
                &bytes
            };
            compare(Stream::new(input[..end].to_vec()), Mode::Ordinary, deploy, output, end == input.len());
            cases += 1;
        }
        for (flush, end) in [(1, first_frame), (2, bytes.len())] {
            let mut stream = Stream::new(input.clone());
            stream.failed_flush = flush;
            compare(stream, Mode::Ordinary, deploy, &bytes[..end], false);
            cases += 1;
        }
        for mode in [Mode::KeyFailure, Mode::BuilderFailure, Mode::IssuerFailure] {
            compare(Stream::new(input.clone()), mode, deploy, &[], false);
            cases += 1;
        }
        let mut wrong_config = deploy;
        wrong_config[3][0] ^= 1;
        compare(Stream::new(input.clone()), Mode::Ordinary, wrong_config, &[], false);
        compare(Stream::new(wire(nonce, [0; 48])), Mode::Ordinary, deploy, &bytes[..first_frame], false);
        let mut extra = input.clone();
        extra.extend(b"private-stage sentinel");
        let mut stream = Stream::new(extra);
        let epoch = measured_prelude::provision(Provider(Mode::Ordinary), deploy, 64, 64);
        assert!(measured_prelude::respond(epoch, &mut stream).result.is_ok());
        assert_eq!(stream.cursor, input.len());
        assert_eq!(stream.output, bytes);
        cases += 3;
    }
    println!("{cases} production and candidate boundary checks passed");
}
