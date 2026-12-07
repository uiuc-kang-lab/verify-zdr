use client_stream::Sockets;
use client_stream_io::{Action, Event, Phase, Query};
use confined_boundary::effects;
use std::sync::mpsc::{sync_channel, Receiver, SyncSender};
use std::thread::{self, JoinHandle};

type Hub<'p, 'm, 'w> = Sockets<'p, Check, Game, Selected<'m, 'w>>;

#[derive(Debug, PartialEq)]
enum Observation {
    Read(usize),
    Write(Vec<u8>),
    Flush,
    Received(Vec<u8>),
    Sent(Vec<u8>),
    Returned(bool),
    Done(bool, bool),
}
#[derive(Clone, Copy)]
struct Failure {
    call: usize,
    bytes: usize,
}
struct Observer {
    send: SyncSender<Observation>,
    resume: Receiver<()>,
    wire: std::io::Cursor<Vec<u8>>,
    failure: Option<Failure>,
    calls: usize,
}
impl Observer {
    fn report(&self, o: Observation) {
        self.send.send(o).unwrap();
        self.resume.recv().unwrap();
    }
    fn count(&mut self, n: usize) -> (usize, bool) {
        let call = self.calls;
        self.calls += 1;
        match self.failure {
            Some(f) if f.call == call => {
                assert!(f.bytes <= n);
                (f.bytes, false)
            }
            _ => (n, true),
        }
    }
}
impl effects::Io for Observer {
    fn read_exact(&mut self, dst: &mut [u8]) -> bool {
        self.report(Observation::Read(dst.len()));
        let (n, ok) = self.count(dst.len());
        assert_eq!(ok, n == dst.len());
        std::io::Read::read_exact(&mut self.wire, &mut dst[..n]).unwrap();
        for &b in &dst[..n] {
            self.report(Observation::Received(vec![b]));
        }
        self.report(Observation::Returned(ok));
        ok
    }
    fn write_all(&mut self, src: &[u8]) -> bool {
        self.report(Observation::Write(src.to_vec()));
        let (n, ok) = self.count(src.len());
        for &b in &src[..n] {
            self.report(Observation::Sent(vec![b]));
        }
        self.report(Observation::Returned(ok));
        ok
    }
    fn flush(&mut self) -> bool {
        self.report(Observation::Flush);
        let (_, ok) = self.count(0);
        self.report(Observation::Returned(ok));
        ok
    }
}
struct Worker {
    events: Receiver<Observation>,
    resume: SyncSender<()>,
    task: JoinHandle<()>,
}
impl Worker {
    fn start(
        d: [[u8; 32]; 4],
        nonce: [u8; 32],
        seed: u8,
        mode: Mode,
        capacity: usize,
        wire: Vec<u8>,
        failure: Option<Failure>,
    ) -> Self {
        let (send, events) = sync_channel(0);
        let (resume, ack) = sync_channel(0);
        let task = thread::spawn(move || {
            let mut io = Observer {
                send,
                resume: ack,
                wire: std::io::Cursor::new(wire),
                failure,
                calls: 0,
            };
            let mut buffer = vec![0; capacity];
            let result = effects::connect(
                &mut io,
                &mut Check::new(mode, seed),
                policy(&d),
                &nonce,
                &mut buffer,
            )
            .result;
            let outcome = match result {
                Ok(_) => Observation::Done(true, false),
                Err(effects::Error::Io) => Observation::Done(false, true),
                Err(effects::Error::Protocol) => Observation::Done(false, false),
                Err(other) => panic!("unexpected client error {other:?}"),
            };
            io.send.send(outcome).unwrap();
        });
        Self {
            events,
            resume,
            task,
        }
    }
    // The source remains blocked inside its actual Io callback until acknowledge().
    fn compare(&self, hub: &mut Hub<'_, '_, '_>, socket: usize) -> Observation {
        let event = self.events.recv().unwrap();
        use Observation::*;
        let mut steps = 0;
        while hub.drive(socket) {
            steps += 1;
            assert!(steps <= 2);
        }
        let actual = match &event {
            Read(_) | Write(_) | Flush => match hub.io(socket, Action::Enter).unwrap() {
                Event::Enter(Query::Read(n)) => Read(n),
                Event::Enter(Query::Write(b)) => Write(b),
                Event::Enter(Query::Flush) => Flush,
                _ => panic!("unexpected event on entry"),
            },
            Received(b) => match hub.io(socket, Action::Read(b.clone())).unwrap() {
                Event::Read(x) => Received(x),
                _ => panic!(),
            },
            Sent(b) => match hub.io(socket, Action::Write(b.len())).unwrap() {
                Event::Write(x) => Sent(x),
                _ => panic!(),
            },
            Returned(ok) => match hub.io(socket, Action::Return(*ok)).unwrap() {
                Event::Return(x) => Returned(x),
                _ => panic!(),
            },
            Done(_, _) => Done(
                match hub.phase(socket) {
                    Some(Phase::Connected) => true,
                    Some(Phase::Closed) => false,
                    x => panic!("unfinished {x:?}"),
                },
                hub.failed_io(socket),
            ),
        };
        assert_eq!(actual, event);
        event
    }
    fn acknowledge(&self) {
        self.resume.send(()).unwrap();
    }
    fn finish(self, hub: &mut Hub<'_, '_, '_>, id: usize) -> (bool, usize) {
        let mut events = 0;
        loop {
            match self.compare(hub, id) {
                Observation::Done(ok, _) => {
                    self.task.join().unwrap();
                    return (ok, events);
                }
                _ => {
                    events += 1;
                    self.acknowledge();
                }
            }
        }
    }
}
fn peer_response(
    d: &[[u8; 32]; 4],
    nonce: u8,
    server_seed: u8,
    client_seed: u8,
) -> (Vec<u8>, [u8; 48], [u8; 48]) {
    let mut e = make_epoch(nonce, server_seed, d);
    let mut first = [0; 48];
    let mut second = [0; 48];
    let accepted = client::approve(
        &mut Check::new(Mode::Good, client_seed),
        policy(d),
        &e.nonce,
        &e.offer,
        &mut first,
    )
    .unwrap();
    e.server
        .take()
        .unwrap()
        .finish(&first, &mut second)
        .unwrap();
    accepted.finish(&second).unwrap();
    (e.offer, first, second)
}
fn main() {
    let weights = std::fs::read(std::env::args_os().nth(1).unwrap()).unwrap();
    let sha: [u8; 32] = Sha256::digest(&weights).into();
    let model = PublicModel::<HashModel>::checked(&weights, sha).unwrap();
    let cfg = ServiceConfig {
        max_request_bytes: 256,
        max_response_bytes: 256,
    }
    .digest();
    let d = [[11; 32], sha, [13; 32], cfg];
    let (offer, first, second) = peer_response(&d, 23, 42, coins(0));
    let wire = [frame(&offer), frame(&second)].concat();
    let mut checks = 0;
    let check = |mode,
                 capacity,
                 bytes: Vec<u8>,
                 failure: Option<Failure>,
                 expected: bool,
                 firsts: usize,
                 finishes: usize| {
        let audit = Rc::new(RefCell::new(Observed::default()));
        let mut hub = Hub::new(
            Game {
                epochs: vec![make_epoch(23, 42, &d)],
                audit: audit.clone(),
                silent: false,
                fault: false,
            },
            Selected::new(d, &model),
            1,
            1,
        );
        let id = hub.open(Check::new(mode, coins(0)), policy(&d), [23; 32], capacity);
        assert!(matches!(hub.issue([23;32]),Some((0,Answer::Ready(ref b))) if b==&offer));
        let worker = Worker::start(d, [23; 32], coins(0), mode, capacity, bytes, failure);
        let (ok, cuts) = worker.finish(&mut hub, id);
        assert_eq!(ok, expected);
        assert_eq!(audit.borrow().first.len(), firsts);
        assert_eq!(audit.borrow().finishes.len(), finishes);
        cuts
    };
    let cuts = check(Mode::Good, offer.len(), wire.clone(), None, true, 1, 1);
    let sizes = [4, 32, 0, 4, offer.len(), 4, 48, 0, 4, 48];
    for (call, n) in sizes.into_iter().enumerate() {
        let read = matches!(call, 3 | 4 | 8 | 9);
        // Every interrupted write prefix, including a full write followed by error.
        // Reads can return failure only while at least one requested byte is missing.
        let limit = if read { n - 1 } else { n };
        for bytes in 0..=limit {
            check(
                Mode::Good,
                offer.len(),
                wire.clone(),
                Some(Failure { call, bytes }),
                false,
                usize::from(call >= 5),
                0,
            );
            checks += 1;
        }
    }
    for n in [0u32, offer.len() as u32 + 1, 16561, u32::MAX] {
        check(
            Mode::Good,
            offer.len(),
            n.to_be_bytes().to_vec(),
            None,
            false,
            0,
            0,
        );
    }
    for n in [0u32, 1, 47, 49, u32::MAX] {
        let mut w = frame(&offer);
        w.extend(n.to_be_bytes());
        if n <= 48 {
            w.extend(vec![0; n as usize]);
        }
        check(Mode::Good, offer.len(), w, None, false, 1, 0);
    }
    let mut bad = second;
    bad[47] ^= 1;
    check(
        Mode::Good,
        offer.len(),
        [frame(&offer), frame(&bad)].concat(),
        None,
        false,
        1,
        1,
    );
    check(Mode::Debug, offer.len(), wire.clone(), None, false, 0, 0);
    check(Mode::Build, offer.len(), wire.clone(), None, false, 0, 0);
    // Leave the first socket inside its first-flight flush. A second socket
    // uses a different replica and reaches Connected before that flush returns.
    let (offer2, _, second2) = peer_response(&d, 24, 52, coins(1));
    let audit = Rc::new(RefCell::new(Observed::default()));
    let mut hub = Hub::new(
        Game {
            epochs: vec![
                make_epoch(23, 42, &d),
                make_epoch(24, 52, &d),
                make_epoch(23, 42, &d),
            ],
            audit: audit.clone(),
            silent: false,
            fault: false,
        },
        Selected::new(d, &model),
        3,
        2,
    );
    let a = hub.open(
        Check::new(Mode::Good, coins(0)),
        policy(&d),
        [23; 32],
        offer.len(),
    );
    let b = hub.open(
        Check::new(Mode::Good, coins(1)),
        policy(&d),
        [24; 32],
        offer2.len(),
    );
    assert!(hub.issue([23; 32]).is_some());
    let left = Worker::start(d, [23; 32], coins(0), Mode::Good, offer.len(), wire, None);
    loop {
        let o = left.compare(&mut hub, a);
        if o == Observation::Flush && hub.phase(a) == Some(Phase::FirstFlush) {
            break;
        }
        left.acknowledge();
    }
    assert!(matches!(hub.responder(0,first),Some(Answer::Protected(f)) if f==second));
    assert!(hub.io(a, Action::Write(1)).is_none());
    assert!(!hub.drive(a));
    assert!(hub.issue([24; 32]).is_some());
    assert!(hub.issue([23; 32]).is_some());
    let right = Worker::start(
        d,
        [24; 32],
        coins(1),
        Mode::Good,
        offer2.len(),
        [frame(&offer2), frame(&second2)].concat(),
        None,
    );
    assert!(right.finish(&mut hub, b).0);
    assert_eq!(audit.borrow().finishes, [(1, 1)]);
    assert_eq!(hub.phase(a), Some(Phase::FirstFlush));
    left.acknowledge();
    assert!(left.finish(&mut hub, a).0);
    assert_eq!(audit.borrow().finishes, [(1, 1), (0, 0)]);
    println!("{cuts} synchronized I/O observations on a valid handshake, {checks} interrupted returns, 12 malformed or rejected cases, two overlapping clients finishing in reverse order");
}
