use client_stream_io::{Action, Event};
use confined_boundary::{
    composition::{self, Handler},
    effects, Completion, Gate,
};
use owned_application::owned_records::Buffers;
use owned_application::{Outcome, Output, PrivatePort, PrivateResult, Sessions, Submission as Request};

fn encrypted(c: &mut Transport, p: &[u8]) -> Option<Vec<u8>> {
    let mut ct = vec![0; p.len() + 16];
    let n = c.seal_once(p, &mut ct).ok()?;
    ct.truncate(n);
    Some(ct)
}
fn decrypted(c: &mut Transport, ct: &[u8]) -> Option<Vec<u8>> {
    let mut p = vec![0; ct.len().saturating_sub(16)];
    let n = c.open_once(ct, &mut p).ok()?;
    p.truncate(n);
    Some(p)
}
struct ReceiptHash;
impl effects::Hash for ReceiptHash {
    fn sha256(b: &[u8]) -> [u8; 32] {
        Sha256::digest(b).into()
    }
}
struct Echo {
    calls: Rc<RefCell<Vec<Vec<u8>>>>,
    synthetic: Option<usize>,
}
impl owned_application::Checkpoint for Echo {
    const MODEL: Option<[u8; 32]> = None;
}
impl Handler for Echo {
    fn invoke(&mut self, body: &[u8], out: &mut [u8]) -> Completion {
        self.calls.borrow_mut().push(body.to_vec());
        if let Some(n) = self.synthetic {
            out[..n].fill(b' ');
            return Completion::Complete(n);
        }
        if body.first() == Some(&0) {
            return Completion::Cancelled;
        }
        for (dst, src) in out.iter_mut().zip(body.iter().rev()) {
            *dst = *src;
        }
        Completion::Complete(body.len())
    }
}
struct Mail {
    id: [u8; 8],
    body: Option<Vec<u8>>,
    buffers: Buffers,
    sink: Rc<RefCell<Vec<Vec<u8>>>>,
}
impl<H: owned_application::Checkpoint> PrivatePort<H> for Mail {
    fn read(&mut self) -> Option<Request> {
        Some(Request {
            id: self.id,
            body: self.body.take()?,
            buffers: self.buffers,
        })
    }
    fn complete(&mut self, value: PrivateResult<H>) {
        self.sink.borrow_mut().push(value.record().to_vec());
    }
}
fn sizes(n: usize) -> Buffers {
    Buffers {
        record: n + 9,
        encrypted: n + 25,
        incoming: 61466,
        plaintext: 266,
    }
}
type App<'p, 'm, 'w, H = Echo> = Sessions<'p, Check, Game, Selected<'m, 'w>, H, Mail>;
type Deployment = [[u8; 32]; 4];
fn read<H: owned_application::Checkpoint>(app: &mut App<'_, '_, '_, H>, s: usize, b: &[u8]) {
    assert!(matches!(app.io(s, Action::Enter), Some(Event::Enter(_))));
    assert!(matches!(
        app.io(s, Action::Read(b.to_vec())),
        Some(Event::Read(_))
    ));
    assert!(app.io(s, Action::Return(true)).is_some());
}
fn put<H: owned_application::Checkpoint>(app: &mut App<'_, '_, '_, H>, s: usize, n: usize) -> Vec<u8> {
    assert!(app.io(s, Action::Enter).is_some());
    let Some(Event::Write(b)) = app.io(s, Action::Write(n)) else {
        panic!()
    };
    assert!(app.io(s, Action::Return(true)).is_some());
    b
}
fn flush<H: owned_application::Checkpoint>(app: &mut App<'_, '_, '_, H>, s: usize) {
    assert!(app.io(s, Action::Enter).is_some());
    assert!(app.io(s, Action::Return(true)).is_some());
}
fn connect<'p, H: owned_application::Checkpoint>(
    app: &mut App<'p, '_, '_, H>,
    d: &'p Deployment,
    ctx: usize,
    attempt: usize,
    n: u8,
    port: Mail,
    offer: &[u8],
) -> usize {
    let socket = app.open(
        Check::new(Mode::Good, coins(attempt)),
        policy(d),
        [n; 32],
        offer.len(),
        port,
    );
    assert_eq!(app.submit(socket), Outcome::Waiting);
    assert_eq!(put(app, socket, 4), 32u32.to_be_bytes());
    assert_eq!(put(app, socket, 32), [n; 32]);
    flush(app, socket);
    read(app, socket, &(offer.len() as u32).to_be_bytes());
    read(app, socket, offer);
    assert!(app.drive(socket));
    assert!(app.drive(socket));
    assert_eq!(put(app, socket, 4), 48u32.to_be_bytes());
    let f = put(app, socket, 48);
    flush(app, socket);
    assert_eq!(app.peer(ctx, f.try_into().unwrap()), Outcome::Published);
    let h = app.second_bytes(ctx, 4);
    assert!(app.second_return(ctx, true));
    let v = app.second_bytes(ctx, 48);
    assert!(app.second_return(ctx, true));
    assert_eq!(app.server_receive(ctx, vec![0; 40]), Outcome::Waiting);
    assert!(app.second_return(ctx, true));
    read(app, socket, &h);
    read(app, socket, &v);
    assert!(app.drive(socket));
    socket
}
fn wire<H: owned_application::Checkpoint>(
    a: &mut App<'_, '_, '_, H>,
    s: usize,
    k: Output,
    flush_ok: Option<bool>,
) -> Vec<u8> {
    let mut out = a.progress(s, k, 2);
    assert_eq!(out.len(), 2);
    assert!(!a.returned(s, k, true));
    out.extend(a.progress(s, k, 2));
    let n = u32::from_be_bytes(out.as_slice().try_into().unwrap()) as usize;
    assert!(a.returned(s, k, true));
    for _ in 0..n {
        let v = a.progress(s, k, 1);
        assert_eq!(v.len(), 1);
        out.extend(v);
    }
    assert!(a.returned(s, k, true));
    if let Some(ok) = flush_ok {
        assert!(a.returned(s, k, ok));
    }
    out
}

// An independent ordinary client and server. The client runs effects::request;
// the responder opens, validates, invokes the handler and seals via composition::serve.
struct Loopback {
    server: Transport,
    handler: Echo,
    out: Vec<Vec<u8>>,
    input: std::io::Cursor<Vec<u8>>,
    pending: Vec<u8>,
    response: Vec<u8>,
}
impl effects::Io for Loopback {
    fn write_all(&mut self, b: &[u8]) -> bool {
        self.pending.extend(b);
        true
    }
    fn flush(&mut self) -> bool {
        let v = std::mem::take(&mut self.pending);
        if self.out.is_empty() {
            let ct = &v[4..];
            let mut req = vec![0; ct.len() - 16];
            let mut resp = vec![0; 266];
            let mut enc = vec![0; 282];
            let n = composition::serve(
                &mut Gate::new(),
                &mut self.server,
                &mut self.handler,
                ct,
                &mut req,
                &mut resp,
                &mut enc,
                256,
                256,
            )
            .unwrap();
            self.response = frame(&enc[..n]);
            self.input = std::io::Cursor::new(self.response.clone());
        }
        self.out.push(v);
        true
    }
    fn read_exact(&mut self, b: &mut [u8]) -> bool {
        std::io::Read::read_exact(&mut self.input, b).is_ok()
    }
}
struct Reference {
    request: Vec<u8>,
    response: Vec<u8>,
    receipt: Vec<u8>,
    value: Vec<u8>,
}
fn reference(
    d: &Deployment,
    nonce: u8,
    seed: u8,
    attempt: usize,
    id: [u8; 8],
    body: &[u8],
    synthetic: bool,
) -> Reference {
    let mut epoch = make_epoch(nonce, seed, d);
    let mut first = [0; 48];
    let mut second = [0; 48];
    let pending = client::approve(
        &mut Check::new(Mode::Good, coins(attempt)),
        policy(d),
        &epoch.nonce,
        &epoch.offer,
        &mut first,
    )
    .unwrap();
    let (server, _, _) = epoch
        .server
        .take()
        .unwrap()
        .finish(&first, &mut second)
        .unwrap();
    let established = pending.finish(&second).unwrap();
    let fake = dummy(false, body.len() + 9);
    let request = if synthetic { &fake[9..] } else { body };
    let id = if synthetic { [0; 8] } else { id };
    let mut io = Loopback {
        server,
        handler: Echo {
            calls: Default::default(),
            synthetic: synthetic.then_some(if body.first() == Some(&0) {
                0
            } else {
                body.len()
            }),
        },
        out: vec![],
        input: Default::default(),
        pending: vec![],
        response: vec![],
    };
    let mut record = vec![0; request.len() + 9];
    let mut encrypted = vec![0; request.len() + 25];
    let mut incoming = vec![0; 61466];
    let mut private = vec![0; 266];
    let (code, n) = effects::request::<_, _, ReceiptHash>(
        &mut io,
        established,
        &id,
        request,
        &mut record,
        &mut encrypted,
        &mut incoming,
        &mut private,
    )
    .result
    .unwrap();
    assert_eq!(code, private[9]);
    assert_eq!(io.out.len(), 2);
    private.truncate(n);
    Reference {
        request: io.out.remove(0),
        response: io.response,
        receipt: io.out.remove(0),
        value: private,
    }
}
fn issue<H: owned_application::Checkpoint>(app: &mut App<'_, '_, '_, H>, n: u8) -> Vec<u8> {
    let Some((_, Answer::Ready(b))) = app.issue([n; 32]) else {
        panic!()
    };
    b
}
fn port(id: [u8; 8], b: &[u8], sink: &Rc<RefCell<Vec<Vec<u8>>>>) -> Mail {
    Mail {
        id,
        body: Some(b.to_vec()),
        buffers: sizes(b.len()),
        sink: sink.clone(),
    }
}
fn pair(d: &Deployment, model: &PublicModel<'_, HashModel>, synthetic: bool) {
    let audit = Rc::new(RefCell::new(Observed {
        dummy: synthetic,
        ..Default::default()
    }));
    let calls = Rc::default();
    let mut a = App::new(
        Game {
            epochs: vec![make_epoch(23, 42, d), make_epoch(24, 52, d)],
            audit: audit.clone(),
            silent: false,
            fault: false,
        },
        Selected::new(*d, model),
        Echo {
            calls: Rc::clone(&calls),
            synthetic: None,
        },
        2,
        2,
    );
    let ba = b"first secret";
    let bb = b"\0second job";
    let ia = *b"alice-id";
    let ib = *b"bobby-id";
    let alice = Rc::default();
    let bob = Rc::default();
    let oa = issue(&mut a, 23);
    let ob = issue(&mut a, 24);
    // The first private socket belongs to the second issued context.
    let b = connect(&mut a, d, 1, 0, 24, port(ib, bb, &bob), &ob);
    let s = connect(&mut a, d, 0, 1, 23, port(ia, ba, &alice), &oa);
    let ra = reference(d, 23, 42, 1, ia, ba, synthetic);
    let rb = reference(d, 24, 52, 0, ib, bb, synthetic);
    let pa = reference(d, 23, 42, 1, ia, ba, false).value;
    let pb = reference(d, 24, 52, 0, ib, bb, false).value;
    assert_eq!(a.submit(s), Outcome::Published);
    assert_eq!(a.submit(b), Outcome::Published);
    assert_eq!(a.submit(s), Outcome::Waiting);
    assert_eq!(wire(&mut a, s, Output::Request, None), ra.request);
    assert_eq!(wire(&mut a, b, Output::Request, Some(true)), rb.request);
    assert_eq!(
        a.server_receive(1, rb.request[4..].to_vec()),
        Outcome::Granted
    );
    assert_eq!(
        a.server_receive(0, ra.request[4..].to_vec()),
        Outcome::Granted
    );
    assert_eq!(a.respond(s), Outcome::Published);
    assert_eq!(a.respond(b), Outcome::Published);
    assert_eq!(*calls.borrow(), [ba.to_vec(), bb.to_vec()]);
    assert_eq!(wire(&mut a, s, Output::Response, None), ra.response);
    assert_eq!(wire(&mut a, b, Output::Response, Some(true)), rb.response);
    assert_eq!(
        a.client_receive(s, ra.response[4..].to_vec()),
        Outcome::Waiting
    );
    assert_eq!(
        a.client_receive(b, rb.response[4..].to_vec()),
        Outcome::Published
    );
    assert_eq!(wire(&mut a, b, Output::Receipt, None), rb.receipt);
    assert!(!a.complete(b).0);
    assert!(bob.borrow().is_empty());
    assert!(a.returned(s, Output::Request, true));
    assert_eq!(
        a.client_receive(s, ra.response[4..].to_vec()),
        Outcome::Published
    );
    assert_eq!(wire(&mut a, s, Output::Receipt, Some(true)), ra.receipt);
    assert!(a.complete(s).0);
    assert!(!a.complete(s).0);
    assert!(a.returned(s, Output::Response, false)); // late server flush failure
    assert!(a.returned(b, Output::Receipt, true));
    assert!(a.complete(b).0);
    assert_eq!(*alice.borrow(), [pa]);
    assert_eq!(*bob.borrow(), [pb]);
    assert!(!a.complete(b).0);
    if synthetic {
        assert_eq!(&ra.value[1..9], &[0; 8]);
        assert_ne!(rb.value, bob.borrow()[0]);
    }
    assert_eq!(audit.borrow().opened.len(), 2);
    assert_eq!(audit.borrow().received.len(), 2);
}
fn refusals(d: &Deployment, model: &PublicModel<'_, HashModel>) {
    for case in 0..10 {
        let audit = Rc::new(RefCell::new(Observed {
            malformed_digest: case == 6,
            false_receipt: case == 7,
            ..Default::default()
        }));
        let calls = Rc::default();
        let sink = Rc::default();
        let mut a = App::new(
            Game {
                epochs: vec![make_epoch(23, 42, d)],
                audit: audit.clone(),
                silent: false,
                fault: false,
            },
            Selected::new(*d, model),
            Echo {
                calls: Rc::clone(&calls),
                synthetic: None,
            },
            1,
            1,
        );
        let b = if case == 1 {
            vec![1; 257]
        } else {
            b"secret".to_vec()
        };
        let mut port = port(*b"local-id", &b, &sink);
        if case == 0 {
            port.buffers.plaintext -= 1;
        }
        let offer = issue(&mut a, 23);
        let s = connect(&mut a, d, 0, 0, 23, port, &offer);
        if case <= 1 {
            assert_eq!(a.submit(s), Outcome::Refused);
            assert_eq!(a.submit(s), Outcome::Waiting);
            continue;
        }
        assert_eq!(a.submit(s), Outcome::Published);
        let req = wire(&mut a, s, Output::Request, Some(case != 2));
        let mut input = req[4..].to_vec();
        if case == 3 {
            input[5] ^= 1;
        }
        if case == 4 {
            input.truncate(24);
        }
        let grant = a.server_receive(0, input);
        if case == 3 || case == 4 {
            assert_eq!(
                grant,
                if case == 3 {
                    Outcome::Silent
                } else {
                    Outcome::Refused
                }
            );
            assert_eq!(a.respond(s), Outcome::Waiting);
            assert!(calls.borrow().is_empty());
            continue;
        }
        assert_eq!(grant, Outcome::Granted);
        assert_eq!(a.respond(s), Outcome::Published);
        let resp = wire(&mut a, s, Output::Response, Some(true));
        let mut ct = resp[4..].to_vec();
        if case == 5 || case == 7 {
            ct[9] ^= 1;
        }
        if case == 9 {
            ct.truncate(25);
        }
        let status = a.client_receive(s, ct);
        match case {
            2 => assert_eq!(status, Outcome::Waiting),
            5 => assert_eq!(status, Outcome::Silent),
            6 | 7 => assert_eq!(status, Outcome::Disagreement),
            9 => assert_eq!(status, Outcome::Refused),
            8 => {
                assert_eq!(status, Outcome::Published);
                wire(&mut a, s, Output::Receipt, Some(false));
            }
            _ => unreachable!(),
        }
        assert!(!a.complete(s).0);
        assert!(sink.borrow().is_empty());
    }
}
// Each write may expose its full argument and still report failure. A short
// read consumes an actual prefix. Include both successful and failed flushes.
struct StopAt {
    inner: Loopback,
    index: usize,
    calls: usize,
}
impl StopAt {
    fn stop(&mut self) -> bool {
        let at = self.calls;
        self.calls += 1;
        self.index == at
    }
}
impl effects::Io for StopAt {
    fn write_all(&mut self, b: &[u8]) -> bool {
        self.inner.write_all(b) && !self.stop()
    }
    fn read_exact(&mut self, b: &mut [u8]) -> bool {
        if self.stop() {
            let n = b.len() - 1;
            assert!(self.inner.read_exact(&mut b[..n]));
            false
        } else {
            self.inner.read_exact(b)
        }
    }
    fn flush(&mut self) -> bool {
        !self.stop() && self.inner.flush()
    }
}
fn stock_stops(d: &Deployment) {
    for index in 0..8 {
        let mut epoch = make_epoch(23, 42, d);
        let mut first = [0; 48];
        let mut second = [0; 48];
        let pending = client::approve(
            &mut Check::new(Mode::Good, coins(0)),
            policy(d),
            &epoch.nonce,
            &epoch.offer,
            &mut first,
        )
        .unwrap();
        let (server, _, _) = epoch
            .server
            .take()
            .unwrap()
            .finish(&first, &mut second)
            .unwrap();
        let session = pending.finish(&second).unwrap();
        let inner = Loopback {
            server,
            handler: Echo {
                calls: Default::default(),
                synthetic: None,
            },
            out: vec![],
            input: Default::default(),
            pending: vec![],
            response: vec![],
        };
        let mut io = StopAt {
            inner,
            index,
            calls: 0,
        };
        let mut incoming = vec![0; 61466];
        let report = effects::request::<_, _, ReceiptHash>(
            &mut io,
            session,
            b"owner-id",
            b"job",
            &mut [0; 12],
            &mut [0; 28],
            &mut incoming,
            &mut [0; 266],
        );
        assert!(matches!(report.result, Err(effects::Error::Io)));
        assert_eq!(io.calls, index + 1);
    }
}
fn crossed_response(d: &Deployment, model: &PublicModel<'_, HashModel>) {
    let audit = Rc::new(RefCell::new(Observed {
        false_receipt: true,
        ..Default::default()
    }));
    let mut app = App::new(
        Game {
            epochs: vec![make_epoch(23, 42, d), make_epoch(24, 52, d)],
            audit,
            silent: false,
            fault: false,
        },
        Selected::new(*d, model),
        Echo {
            calls: Default::default(),
            synthetic: None,
        },
        2,
        2,
    );
    let sinks = [Rc::default(), Rc::default()];
    let mut replies = Vec::new();
    for i in 0..2 {
        let nonce = 23 + i as u8;
        let offer = issue(&mut app, nonce);
        let s = connect(
            &mut app,
            d,
            i,
            i,
            nonce,
            port([i as u8; 8], b"same length", &sinks[i]),
            &offer,
        );
        assert_eq!(app.submit(s), Outcome::Published);
        let req = wire(&mut app, s, Output::Request, Some(true));
        assert_eq!(app.server_receive(i, req[4..].to_vec()), Outcome::Granted);
        assert_eq!(app.respond(s), Outcome::Published);
        replies.push(wire(&mut app, s, Output::Response, Some(true)));
    }
    // A deliberately inconsistent raw port claims a receipt even on a bad tag.
    assert_eq!(
        app.client_receive(0, replies[1][4..].to_vec()),
        Outcome::Disagreement
    );
    assert!(!app.complete(0).0);
    assert!(sinks[0].borrow().is_empty());
    assert_eq!(
        app.client_receive(1, replies[1][4..].to_vec()),
        Outcome::Published
    );
    wire(&mut app, 1, Output::Receipt, Some(true));
    assert!(app.complete(1).0);
    assert_eq!(sinks[1].borrow()[0][1..9], [1u8; 8]);
}
fn selected_model(weights: &[u8], public: &PublicModel<'_, HashModel>, mut d: Deployment) {
    use confined_inference::{qwen3, text};
    use owned_application::selected_producer::{Selected as Decoder, MODEL_SHA256};
    assert_eq!(d[1], MODEL_SHA256);
    let caps = (16392u32, 61440u32);
    d[3] = ServiceConfig {
        max_request_bytes: caps.0,
        max_response_bytes: caps.1,
    }
    .digest();
    let mut other = d;
    other[1][0] ^= 1;
    let mut cache = vec![0; 28 * 2048 * 2048];
    let mut template = vec![0; 32768];
    let mut prompt = vec![0; 4096];
    let mut generated = vec![0; 256];
    let mut scratch = vec![0; 32768];
    let mut normalized = vec![0; 32768];
    let mut logits = vec![0.; qwen3::VOCAB];
    let buffers = text::Buffers {
        template: &mut template,
        prompt_tokens: &mut prompt,
        generated_tokens: &mut generated,
        tokenizer_scratch: &mut scratch,
        normalized: &mut normalized,
        logits: &mut logits,
    };
    let cancel = std::cell::Cell::new(false);
    let producer = Decoder::<Check, _>::new(weights, &mut cache, buffers, || cancel.get()).unwrap();
    let epochs = (0..4)
        .map(|i| {
            epoch_with_caps(
                20 + i,
                30 + i,
                if i == 3 { &other } else { &d },
                caps.0,
                caps.1,
            )
        })
        .collect();
    let mut app = Sessions::new(
        Game {
            epochs,
            audit: Default::default(),
            silent: false,
            fault: false,
        },
        Selected::new(d, public),
        producer,
        4,
        4,
    );
    let valid = [b"ZNR1".as_slice(), &1u32.to_be_bytes(), b"hello"].concat();
    for i in 0..4 {
        let nonce = 20 + i as u8;
        let offer = issue(&mut app, nonce);
        let sink = Rc::default();
        let id = [i as u8; 8];
        let mut input = port(id, if i == 1 { b"invalid" } else { &valid }, &sink);
        input.buffers.plaintext = caps.1 as usize + 10;
        let s = connect(
            &mut app,
            if i == 3 { &other } else { &d },
            i,
            i,
            nonce,
            input,
            &offer,
        );
        if i == 3 {
            assert_eq!(app.submit(s), Outcome::Refused);
            assert!(sink.borrow().is_empty());
            continue;
        }
        cancel.set(i == 2);
        assert_eq!(app.submit(s), Outcome::Published);
        let request = wire(&mut app, s, Output::Request, Some(true));
        assert_eq!(
            app.server_receive(i, request[4..].to_vec()),
            Outcome::Granted
        );
        assert_eq!(app.respond(s), Outcome::Published);
        let response = wire(&mut app, s, Output::Response, Some(true));
        assert_eq!(
            app.client_receive(s, response[4..].to_vec()),
            Outcome::Published
        );
        let receipt = wire(&mut app, s, Output::Receipt, Some(true));
        assert_eq!(receipt, frame(&Sha256::digest(&response[4..])));
        assert!(app.complete(s).0);
        let delivered = sink.borrow();
        assert_eq!(delivered.len(), 1);
        let bytes = &delivered[0];
        assert_eq!(&bytes[1..9], &id);
        assert_eq!(bytes[9], i as u8);
        if i == 0 {
            assert!(!bytes[10..].is_empty());
            assert!(std::str::from_utf8(&bytes[10..]).is_ok());
        } else {
            assert_eq!(bytes.len(), 10);
        }
    }
}
fn main() {
    let weights = std::fs::read(std::env::args_os().nth(1).unwrap()).unwrap();
    let sha: [u8; 32] = Sha256::digest(&weights).into();
    let model = PublicModel::<HashModel>::checked(&weights, sha).unwrap();
    let d = [
        [11; 32],
        sha,
        [13; 32],
        ServiceConfig {
            max_request_bytes: 256,
            max_response_bytes: 256,
        }
        .digest(),
    ];
    pair(&d, &model, false);
    pair(&d, &model, true);
    refusals(&d, &model);
    crossed_response(&d, &model);
    stock_stops(&d);
    selected_model(&weights, &model, d);
    println!("both fixed bits, two overlapping clients, byte-for-byte stock requests, responses and receipts, owner-bound private completions, refusal schedules and selected-checkpoint inference, rejection and cancellation");
}
