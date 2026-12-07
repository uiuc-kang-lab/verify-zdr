use confined_boundary::{composition::Handler, Completion};
use confined_boundary::source_transport_handoff::pool::{Command, Output, Pool};
use snow::{
    params::{CipherChoice, DHChoice, HashChoice},
    resolvers::{CryptoResolver, DefaultResolver},
    types::{Cipher, Dh, Hash, Random},
};

// The checker copies the unmodified production adapter and cleanup module here.
mod memory;
mod noise;

struct Fixed(u8);
impl Random for Fixed {
    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), snow::Error> {
        dest.fill(self.0);
        Ok(())
    }
}
impl CryptoResolver for Fixed {
    fn resolve_rng(&self) -> Option<Box<dyn Random>> { Some(Box::new(Fixed(self.0))) }
    fn resolve_dh(&self, name: &DHChoice) -> Option<Box<dyn Dh>> { DefaultResolver.resolve_dh(name) }
    fn resolve_hash(&self, name: &HashChoice) -> Option<Box<dyn Hash>> { DefaultResolver.resolve_hash(name) }
    fn resolve_cipher(&self, name: &CipherChoice) -> Option<Box<dyn Cipher>> { DefaultResolver.resolve_cipher(name) }
}
fn provider(seed: u8) -> noise::Primitives { noise::Primitives::new(Box::new(Fixed(seed))).unwrap() }
fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{x:02x}")).collect() }
fn wire(o: Output) -> Vec<u8> {
    match o { Output::Wire(v) => v, other => panic!("wire expected, got {other:?}") }
}
fn record(o: Output) -> Vec<u8> {
    match o { Output::Record(v) => v, other => panic!("record expected, got {other:?}") }
}
struct Answer { calls: usize }
impl Handler for Answer {
    fn invoke(&mut self, request: &[u8], out: &mut [u8]) -> Completion {
        self.calls += 1;
        assert_eq!(request, b"private request");
        let body = b"private result";
        out[..body.len()].copy_from_slice(body);
        Completion::Complete(body.len())
    }
}

fn main() {
    let mut pool = Pool::new();
    for i in 0..4 {
        assert_eq!(pool.enroll(provider(12+i), provider(54+i), &[77;32], &[19;32]), Some(usize::from(i)));
    }
    let first: Vec<_> = (0..4).map(|i| pool.emitted_flight(i).unwrap()).collect();
    let responds = pool.schedule(&[(2,Command::Respond),(0,Command::Respond),(3,Command::Respond),(1,Command::Respond)]);
    assert!(responds.iter().all(|r| matches!(r, Output::Progress)));
    let second: Vec<_> = (0..4).map(|i| pool.emitted_flight(i).unwrap()).collect();
    for i in [3, 1, 0, 2] {
        assert!(matches!(pool.step(i, Command::Finish), Output::Progress));
        assert!(pool.emitted_flight(i).is_none());
        println!("handshake {i} {} {}", hex(&first[i]), hex(&second[i]));
    }
    let request_a = b"\x01client-Aquestion-A";
    let request_b = b"\x01client-Bquestion-B";
    let q1 = wire(pool.step(1, Command::Send(request_b)));
    let q0 = wire(pool.step(0, Command::Send(request_a)));
    let q3 = wire(pool.step(3, Command::Send(request_a)));
    assert_eq!(record(pool.step(0, Command::Open(&q0))), request_a);
    let response_a = b"\x02client-A\0answer-A";
    let r0 = wire(pool.step(0, Command::Send(response_a)));
    assert!(matches!(pool.step(3, Command::Open(&q0)), Output::Rejected));
    assert!(matches!(pool.step(3, Command::Open(&q3)), Output::Ignored));
    assert!(matches!(pool.step(0, Command::Send(response_a)), Output::Ignored));
    assert_eq!(record(pool.step(1, Command::Open(&q1))), request_b);
    let response_b = b"\x02client-B\0answer-B";
    let r1 = wire(pool.step(1, Command::Send(response_b)));
    assert_eq!(record(pool.step(1, Command::Open(&r1))), response_b);
    assert_eq!(record(pool.step(0, Command::Open(&r0))), response_a);
    assert!(matches!(pool.step(0, Command::Open(&r0)), Output::Ignored));
    assert!(matches!(pool.step(99, Command::Open(&r1)), Output::Ignored));
    assert!(pool.take_ready(0).is_none());
    println!("wire 0 {} {}", hex(&q0), hex(&r0));
    println!("wire 1 {} {}", hex(&q1), hex(&r1));

    let pair = pool.take_ready(2).unwrap();
    assert!(pool.take_ready(2).is_none());
    let mut handler=Answer { calls:0 };
    let delivery=pair.exchange(&mut handler,b"client-C",b"private request",72).unwrap();
    assert_eq!(handler.calls,1);
    assert_eq!(delivery.status,0);
    assert_eq!(delivery.plaintext,b"\x02client-C\0private result");
    println!("wire 2 {} {}", hex(&delivery.request_cipher), hex(&delivery.response_cipher));
    println!("controls cross-slot wrong-state replay absent-slot one-shot-handoff");
}
