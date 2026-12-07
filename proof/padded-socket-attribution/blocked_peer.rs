use confined_boundary::{effects, policy::Policy as Expected, socket_route};
use confined_tee::channel::{client_primitives, server_primitives};
use std::{io::Write, net::{TcpListener,TcpStream}, sync::mpsc::{self,Receiver,Sender}};

#[derive(Clone, Copy, PartialEq)]
enum Stop { Short, Full, Flush }

struct Gate {
    stop: Stop,
    entered: Sender<()>,
    release: Receiver<()>,
    writes: usize,
    flushes: usize,
}

impl Gate {
    fn hold(&self) -> bool {
        self.entered.send(()).unwrap();
        self.release.recv_timeout(Duration::from_secs(20)).unwrap();
        false
    }
}

struct Socket {
    stream: TcpStream,
    gate: Option<Gate>,
}

impl effects::Io for Socket {
    fn read_exact(&mut self, bytes:&mut [u8]) -> bool {
        self.stream.read_exact(bytes).is_ok()
    }

    fn write_all(&mut self, bytes:&[u8]) -> bool {
        if let Some(gate) = &mut self.gate {
            gate.writes += 1;
            if gate.writes == 4 && gate.stop != Stop::Flush {
                assert_eq!(bytes.len(), 48);
                let count = if gate.stop == Stop::Short {47} else {48};
                self.stream.write_all(&bytes[..count]).unwrap();
                return gate.hold();
            }
        }
        self.stream.write_all(bytes).is_ok()
    }

    fn flush(&mut self) -> bool {
        if let Some(gate) = &mut self.gate {
            gate.flushes += 1;
            if gate.flushes == 2 && gate.stop == Stop::Flush {
                assert_eq!(gate.writes, 4);
                return gate.hold();
            }
        }
        self.stream.flush().is_ok()
    }
}

fn case(stop:Stop) {
    let listener = TcpListener::bind(("127.0.0.1",0)).unwrap();
    let client = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    let (service,_) = listener.accept().unwrap();
    for stream in [&client,&service] {
        stream.set_read_timeout(Some(Duration::from_secs(20))).unwrap();
        stream.set_write_timeout(Some(Duration::from_secs(20))).unwrap();
    }
    let (entered, entry) = mpsc::channel();
    let (release, proceed) = mpsc::channel();
    let (finished, verdict) = mpsc::channel();
    let server = std::thread::spawn(move || {
        let policy = policy();
        let d = policy.deployment;
        let fields = [d.executable,d.model,d.tokenizer,d.configuration];
        let mut issuer = TestAuthority{checks:0,issued:None};
        let mut provider = server_primitives(&mut issuer,Box::new(DefaultResolver)).unwrap();
        let gate = Gate{stop, entered, release:proceed, writes:0, flushes:0};
        let wire = Socket{stream:service, gate:Some(gate)};
        assert!(socket_route::accept(wire,&mut provider,&fields).is_none());
    });
    let caller = std::thread::spawn(move || {
        let policy = policy();
        let d = policy.deployment;
        let fields = [d.executable,d.model,d.tokenizer,d.configuration];
        let expected = Expected{platform:policy.platform.as_bytes(),measurement:&policy.measurement,deployment:&fields};
        let mut authority = TestAuthority{checks:0,issued:None};
        let mut verifier = client_primitives(&mut authority,Box::new(DefaultResolver));
        let wire = Socket{stream:client,gate:None};
        let ok = socket_route::connect(wire,&mut verifier,expected,[9;32]).is_some();
        assert_eq!(authority.checks,1);
        finished.send(ok).unwrap();
    });
    entry.recv_timeout(Duration::from_secs(20)).unwrap();
    if stop != Stop::Short {
        assert!(verdict.recv_timeout(Duration::from_secs(20)).unwrap());
    }
    release.send(()).unwrap();
    if stop == Stop::Short {
        assert!(!verdict.recv_timeout(Duration::from_secs(20)).unwrap());
    }
    server.join().unwrap();
    caller.join().unwrap();
}

fn main() {
    case(Stop::Short);
    println!("47 payload bytes then failure: client refused");
    case(Stop::Full);
    println!("48 payload bytes: client established before writer returned failure");
    case(Stop::Flush);
    println!("flush pending: client established before flush returned failure");
}
