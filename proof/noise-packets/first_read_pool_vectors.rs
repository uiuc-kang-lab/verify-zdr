use first_read_pool::ReadPool;
use first_read_pool::flight_stream::{ReadCut, StartWrite, Transfer};
use first_read_pool::flight_stream::flight_history::{FirstFlight, HandshakeOracle, Key, PublicProjection};
use first_read_pool::flight_stream::flight_history::query_driver::{Action, Call, Command, Feedback, Input};

struct Identity;
impl PublicProjection for Identity {
    fn project(key: Key) -> Key { key }
}

struct Oracle;
impl HandshakeOracle for Oracle {
    type Reply = [u8; 16];

    fn first(&mut self, call: Call) -> Option<FirstFlight> {
        assert_eq!(call.channel, Input::InitiatorFirst);
        Some(FirstFlight { key: [0x40 + call.session as u8; 32], tag: [0x20 + call.session as u8; 16] })
    }

    fn respond(&mut self, call: Call, peer: FirstFlight) -> Option<Self::Reply> {
        assert_eq!(call.channel, Input::ResponderFlight);
        Some(peer.tag)
    }
}

type Pool = ReadPool<Oracle, Identity>;

fn ack(pool: &mut Pool, ch: Input, id: usize) {
    assert!(matches!(pool.control(Command::Ask(ch, id)), Action::Forward(_)));
    assert_eq!(pool.control(Command::Feedback(ch, id, Feedback::Output)), Action::Recorded);
}

fn configured(contexts: usize, attempts: usize) -> Pool {
    let mut pool = Pool::new(Oracle, contexts, attempts);
    ack(&mut pool, Input::Start, 0);
    for i in 0..contexts {
        assert!(!pool.open(i));
        assert_eq!(pool.control(Command::Epoch), Action::Enrolled(i));
        ack(&mut pool, Input::Context, i);
        ack(&mut pool, Input::Prologue, i);
        assert!(pool.open(i));
        assert!(!pool.open(i));
    }
    assert_eq!(pool.control(Command::Epoch), Action::Refused);
    assert!(!pool.open(contexts));
    pool
}

fn packet(session: u8) -> Vec<u8> {
    [48u32.to_be_bytes().as_slice(), &[0x40 + session; 32], &[0x20 + session; 16]].concat()
}

fn feed(pool: &mut Pool, context: usize, mut bytes: &[u8]) {
    while !bytes.is_empty() {
        let Some(ReadCut::Need(remaining)) = pool.status(context) else { panic!("no remaining read") };
        let count = bytes.len().min(remaining);
        assert!(pool.receive(context, Transfer::Interrupted));
        assert_eq!(pool.status(context), Some(ReadCut::Need(remaining)));
        assert!(pool.receive(context, Transfer::Progress(&bytes[..count])));
        bytes = &bytes[count..];
    }
}

fn tombstone(pool: &mut Pool, context: usize) {
    assert_eq!(pool.status(context), None);
    assert!(!pool.open(context));
    assert!(pool.dispatch(context).is_none());
    assert!(!pool.receive(context, Transfer::Interrupted));
    assert!(!pool.open(context));
}

fn concurrent(cut: usize) {
    let mut pool = configured(2, 2);
    assert_eq!(pool.control(Command::Attempt(1)), Action::Enrolled(0));
    assert_eq!(pool.control(Command::Attempt(0)), Action::Enrolled(1));
    let wire = packet(0);
    feed(&mut pool, 0, &wire[..cut]);
    feed(&mut pool, 1, &wire[..cut]);
    let StartWrite::Published(call, _) = pool.publish(0) else { panic!("missing publication") };
    assert_eq!((call.session, call.context), (0, 1));
    let StartWrite::Published(call, _) = pool.publish(1) else { panic!("missing publication") };
    assert_eq!((call.session, call.context), (1, 0));
    assert!(matches!(pool.publish(0), StartWrite::Refused));
    feed(&mut pool, 1, &wire[cut..]);
    feed(&mut pool, 0, &wire[cut..]);
    // Contexts share the same received first flight, but only context 1 published its key.
    for (context, own) in [(1, true), (0, false)] {
        assert_eq!(pool.status(context), Some(ReadCut::Complete));
        let result = pool.dispatch(context).unwrap();
        assert_eq!(result.call.context, context);
        assert_eq!(result.matched, own);
        assert_eq!(result.reply, Some([0x20; 16]));
        tombstone(&mut pool, context);
    }
}

fn terminal_cases() -> usize {
    let wire = packet(0);
    let mut count = 0;
    for cut in 0..52 {
        let mut pool = configured(1, 0);
        feed(&mut pool, 0, &wire[..cut]);
        assert!(pool.dispatch(0).is_none());
        assert!(pool.receive(0, Transfer::Stopped));
        tombstone(&mut pool, 0);
        count += 1;
    }
    for n in 1u8..48 {
        let mut pool = configured(1, 0);
        feed(&mut pool, 0, &[0, 0, 0, n]);
        feed(&mut pool, 0, &vec![0xA5; n as usize]);
        tombstone(&mut pool, 0);
        count += 1;
    }
    for header in [0u32, 49, 256, 65536, 1 << 24, u32::MAX] {
        let mut pool = configured(1, 0);
        feed(&mut pool, 0, &header.to_be_bytes());
        tombstone(&mut pool, 0);
        count += 1;
    }
    for invalid_count in [0, 5] {
        let mut pool = configured(1, 0);
        assert!(pool.receive(0, Transfer::Progress(&[0; 5][..invalid_count])));
        tombstone(&mut pool, 0);
        count += 1;
    }
    count
}

fn main() {
    for cut in 0..=52 { concurrent(cut); }
    let terminal = terminal_cases();
    let mut empty = configured(0, 0);
    assert!(!empty.open(usize::MAX));
    assert!(empty.dispatch(usize::MAX).is_none());

    let (mut a, mut b) = (configured(1, 1), configured(1, 1));
    assert_eq!(a.control(Command::Attempt(0)), Action::Enrolled(0));
    feed(&mut a, 0, &packet(0)[..19]);
    feed(&mut b, 0, &packet(0));
    assert!(matches!(a.publish(0), StartWrite::Published(_, _)));
    assert!(!b.dispatch(0).unwrap().matched);
    tombstone(&mut b, 0);
    assert_eq!(a.status(0), Some(ReadCut::Need(33)));
    feed(&mut a, 0, &packet(0)[19..]);
    assert!(a.dispatch(0).unwrap().matched);

    // A complete input before the responder is permitted is consumed even on refusal.
    let mut early = Pool::new(Oracle, 1, 0);
    assert_eq!(early.control(Command::Epoch), Action::Enrolled(0));
    assert!(early.open(0));
    feed(&mut early, 0, &packet(0));
    assert!(early.dispatch(0).is_none());
    ack(&mut early, Input::Start, 0);
    ack(&mut early, Input::Context, 0);
    ack(&mut early, Input::Prologue, 0);
    tombstone(&mut early, 0);

    println!("53 two-context publication cuts, {terminal} terminal reads, 2 isolated pools, 1 refused complete dispatch");
}
