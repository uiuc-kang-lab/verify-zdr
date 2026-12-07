// Public test coins drive both copies of the selected Noise implementation.
use confined_boundary::{
    composition::Handler,
    effects::{self, Error, Io},
    noise_nk, offer, Completion,
};
use confined_tee::{
    channel::{self, EvidenceProvider, ServiceConfig},
    noise,
    policy::DeploymentIdentity,
};
use sha2::{Digest, Sha256};
use snow::{
    params::{CipherChoice, DHChoice, HashChoice},
    resolvers::{CryptoResolver, DefaultResolver},
    types::{Cipher, Dh, Hash, Random},
};
use std::collections::VecDeque;

#[derive(Clone)]
struct Coins(u8);
impl Random for Coins {
    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), snow::Error> {
        dest.fill(self.0);
        self.0 += 1;
        Ok(())
    }
}
impl CryptoResolver for Coins {
    fn resolve_rng(&self) -> Option<Box<dyn Random>> {
        Some(Box::new(self.clone()))
    }
    fn resolve_dh(&self, n: &DHChoice) -> Option<Box<dyn Dh>> {
        DefaultResolver.resolve_dh(n)
    }
    fn resolve_hash(&self, n: &HashChoice) -> Option<Box<dyn Hash>> {
        DefaultResolver.resolve_hash(n)
    }
    fn resolve_cipher(&self, n: &CipherChoice) -> Option<Box<dyn Cipher>> {
        DefaultResolver.resolve_cipher(n)
    }
}
struct Marker(usize);
impl EvidenceProvider for Marker {
    fn evidence(&mut self, binding: [u8; 32]) -> Result<Vec<u8>, channel::Error> {
        self.0 += 1;
        Ok(binding.to_vec())
    }
}

fn frame(bytes: &[u8]) -> Vec<u8> {
    [&(bytes.len() as u32).to_be_bytes()[..], bytes].concat()
}
fn request(n: usize) -> Vec<u8> {
    let mut record = vec![1, 0, 0, 0, 0, 0, 0, 0, 0];
    let mut body = b"ZNR1\0\0\0\x01".to_vec();
    body.resize(n, b' ');
    record.extend(body);
    record
}
fn response(n: usize) -> Vec<u8> {
    let mut record = vec![2, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    record.resize(n + 10, b' ');
    record
}

#[derive(Debug, Clone, Copy)]
enum Input {
    Good,
    WireSize(usize),
    BadTag,
    BadRole,
    OtherId,
}
#[derive(Debug, Clone, Copy)]
enum Ack {
    Good,
    Wrong,
    Size(usize),
}
#[derive(Debug, Clone, Copy)]
struct Case {
    size: usize,
    answer: usize,
    limit: u32,
    input: Input,
    ack: Ack,
    // A read cut can deliver a proper prefix. A write can fail even after all bytes transfer.
    fault: Option<(usize, usize)>,
}
#[derive(Debug, PartialEq)]
enum Call {
    Read(usize, Vec<u8>, bool),
    Write(Vec<u8>, usize, bool),
    Flush(bool),
}
struct Peer {
    case: Case,
    deployment: [[u8; 32]; 4],
    queued: VecDeque<u8>,
    out: Vec<u8>,
    ops: Vec<Call>,
    frames: usize,
    pending: Option<noise_nk::Initiator<noise::Primitives>>,
    channel: Option<noise_nk::Channel<noise::Primitives>>,
}
impl Peer {
    fn limit(&self) -> Option<usize> {
        self.case
            .fault
            .filter(|(i, _)| *i == self.ops.len())
            .map(|(_, n)| n)
    }
    fn receive(&mut self, bytes: &[u8]) {
        match self.frames {
            1 => {
                let profile = offer::decode(bytes).unwrap();
                assert_eq!(profile.deployment, self.deployment);
                assert_eq!(
                    (profile.max_request, profile.max_response),
                    (self.case.limit, self.case.limit)
                );
                let [executable, model, tokenizer, configuration] = self.deployment;
                let identity = DeploymentIdentity {
                    executable,
                    model,
                    tokenizer,
                    configuration,
                };
                let binding = channel::report_binding(&[37; 32], &profile.key, &identity);
                assert_eq!(profile.evidence, binding);
                let mut first = [0; 48];
                let local = noise::Primitives::new(Box::new(Coins(71))).unwrap();
                self.pending =
                    Some(noise_nk::initiate(local, &profile.key, &binding, &mut first).unwrap());
                self.queued.extend(frame(&first));
            }
            2 => {
                let mut ch =
                    noise_nk::finish_initiator(self.pending.take().unwrap(), bytes).unwrap();
                let packet = match self.case.input {
                    Input::WireSize(n) => vec![0; n],
                    other => {
                        let mut plain = request(self.case.size);
                        if matches!(other, Input::BadRole) {
                            plain[0] = 0;
                        }
                        if matches!(other, Input::OtherId) {
                            plain[1] = 1;
                        }
                        let mut ct = vec![0; plain.len() + 16];
                        assert_eq!(ch.seal_once(&plain, &mut ct).unwrap(), ct.len());
                        if matches!(other, Input::BadTag) {
                            ct[0] ^= 1;
                        }
                        ct
                    }
                };
                self.queued.extend(frame(&packet));
                self.channel = Some(ch);
            }
            3 => {
                let mut plain = vec![0; bytes.len() - 16];
                let n = self
                    .channel
                    .as_mut()
                    .unwrap()
                    .open_once(bytes, &mut plain)
                    .unwrap();
                assert_eq!(n, plain.len());
                assert_eq!(plain, response(self.case.answer));
                let mut ack = Sha256::digest(bytes).to_vec();
                match self.case.ack {
                    Ack::Good => {}
                    Ack::Wrong => ack[0] ^= 1,
                    Ack::Size(n) => ack.resize(n, 0),
                }
                self.queued.extend(frame(&ack));
            }
            _ => panic!("unexpected frame"),
        }
    }
}
impl Io for Peer {
    fn read_exact(&mut self, dst: &mut [u8]) -> bool {
        let n = dst
            .len()
            .min(self.queued.len())
            .min(self.limit().unwrap_or(usize::MAX));
        for byte in &mut dst[..n] {
            *byte = self.queued.pop_front().unwrap();
        }
        let ok = n == dst.len();
        self.ops.push(Call::Read(dst.len(), dst[..n].to_vec(), ok));
        ok
    }
    fn write_all(&mut self, src: &[u8]) -> bool {
        let cut = self.limit();
        let n = src.len().min(cut.unwrap_or(usize::MAX));
        self.out.extend_from_slice(&src[..n]);
        self.ops.push(Call::Write(src.to_vec(), n, cut.is_none()));
        cut.is_none()
    }
    fn flush(&mut self) -> bool {
        let ok = self.limit().is_none();
        self.ops.push(Call::Flush(ok));
        if ok {
            let framed = std::mem::take(&mut self.out);
            assert_eq!(framed[..4], ((framed.len() - 4) as u32).to_be_bytes());
            self.frames += 1;
            self.receive(&framed[4..]);
        }
        ok
    }
}

struct Work {
    case: Case,
    calls: usize,
    allowed: Option<usize>,
}
impl Handler for Work {
    fn invoke(&mut self, body: &[u8], out: &mut [u8]) -> Completion {
        assert_eq!(body, &request(self.case.size)[9..]);
        self.calls += 1;
        out.fill(b' ');
        Completion::Complete(self.case.answer)
    }
}
#[cfg(feature = "candidate")]
impl confined_boundary::LengthRelease for Work {
    fn take(&mut self) -> Option<usize> {
        self.calls += 1;
        self.allowed
    }
}
#[derive(Debug, PartialEq)]
struct Run {
    ops: Vec<Call>,
    result: Result<(), Error>,
    issued: usize,
    calls: usize,
}
fn execute(c: Case, ideal: bool, allowed: Option<usize>) -> Run {
    let cfg = ServiceConfig {
        max_request_bytes: c.limit,
        max_response_bytes: c.limit,
    };
    let deployment = [[8; 32], [11; 32], [19; 32], cfg.digest()];
    let mut io = Peer {
        case: c,
        deployment,
        queued: frame(&[37; 32]).into(),
        out: vec![],
        ops: vec![],
        frames: 0,
        pending: None,
        channel: None,
    };
    let mut issuer = Marker(0);
    let mut server = channel::server_primitives(&mut issuer, Box::new(Coins(19))).unwrap();
    let mut work = Work {
        case: c,
        calls: 0,
        allowed,
    };
    let max = c.limit as usize;
    let result = if ideal {
        #[cfg(feature = "candidate")]
        {
            let epoch = effects::measured_prelude::provision(server, deployment, c.limit, c.limit);
            confined_boundary::retained_session(epoch, &mut io, &mut work).result
        }
        #[cfg(not(feature = "candidate"))]
        {
            unreachable!()
        }
    } else {
        effects::serve(
            &mut io,
            &mut server,
            &mut work,
            &deployment,
            c.limit,
            c.limit,
            &mut vec![0; 16560],
            &mut vec![0; 61466],
            &mut vec![0; max + 9],
            &mut vec![0; max + 10],
            &mut vec![0; max + 26],
        )
        .result
    };
    Run {
        ops: io.ops,
        result,
        issued: issuer.0,
        calls: work.calls,
    }
}

fn main() {
    let ordinary = Case {
        size: 10,
        answer: 12,
        limit: 64,
        input: Input::Good,
        ack: Ack::Good,
        fault: None,
    };
    let mut cases = Vec::new();
    for size in [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 64, 4096, 61440] {
        cases.push((
            Case {
                size,
                answer: size,
                limit: size.max(64) as u32,
                ..ordinary
            },
            true,
        ));
    }
    for input in [
        Input::WireSize(0),
        Input::WireSize(24),
        Input::WireSize(90),
        Input::WireSize(61467),
        Input::BadTag,
        Input::BadRole,
    ] {
        cases.push((Case { input, ..ordinary }, false));
    }
    for ack in [
        Ack::Wrong,
        Ack::Size(0),
        Ack::Size(1),
        Ack::Size(31),
        Ack::Size(33),
    ] {
        cases.push((Case { ack, ..ordinary }, false));
    }
    let normal = execute(ordinary, false, None);
    assert_eq!((normal.ops.len(), normal.calls, normal.issued), (17, 1, 1));
    for (i, op) in normal.ops.iter().enumerate() {
        let mut cuts = match op {
            Call::Read(n, _, _) => vec![0, 1, n - 1],
            Call::Write(b, _, _) => vec![0, 1, b.len() - 1, b.len()],
            Call::Flush(_) => vec![0],
        };
        cuts.sort_unstable();
        cuts.dedup();
        for n in cuts {
            cases.push((
                Case {
                    fault: Some((i, n)),
                    ..ordinary
                },
                false,
            ));
        }
    }
    let mut fingerprint = Sha256::new();
    let mut observations = 0;
    for (case, success) in &cases {
        let real = execute(*case, false, Some(case.answer));
        assert_eq!(real.result.is_ok(), *success, "{case:?}");
        if let Some((i, _)) = case.fault {
            assert_eq!(real.ops.len(), i + 1);
        }
        if let Input::WireSize(n) = case.input {
            assert_eq!(real.ops.len(), if n == 0 || n > 61466 { 11 } else { 12 });
        }
        #[cfg(feature = "candidate")]
        assert_eq!(execute(*case, true, Some(case.answer)), real, "{case:?}");
        observations += real.ops.len();
        fingerprint.update(format!("{real:?}\n").as_bytes());
    }
    #[cfg(feature = "candidate")]
    {
        for (input, allowed, calls) in [
            (Input::Good, None, 1),
            (Input::Good, Some(65), 1),
            (Input::OtherId, Some(12), 0),
        ] {
            let r = execute(Case { input, ..ordinary }, true, allowed);
            assert_eq!(
                (r.result, r.ops.len(), r.issued, r.calls),
                (Err(Error::Protocol), 12, 1, calls)
            );
        }
    }
    println!(
        "{} schedules, {observations} completed I/O calls, {:x}",
        cases.len(),
        fingerprint.finalize()
    );
}
