use application_frame::{FrameRead, FrameWrite, Phase, ReadStatus, Transfer, WriteStatus};

fn payload(n: usize) -> Vec<u8> {
    (0..n).map(|i| ((37 * i + 19) & 255) as u8).collect()
}

fn wire(body: &[u8]) -> Vec<u8> {
    [(body.len() as u32).to_be_bytes().as_slice(), body].concat()
}

fn feed(reader: &mut FrameRead, mut bytes: &[u8], max_chunk: usize) {
    while !bytes.is_empty() {
        let ReadStatus::Need(limit) = reader.status() else { panic!("reader stopped before expected end") };
        let k = bytes.len().min(max_chunk).min(limit);
        assert!(reader.receive(Transfer::Interrupted));
        assert_eq!(reader.status(), ReadStatus::Need(limit));
        assert!(reader.receive(Transfer::Progress(&bytes[..k])));
        bytes = &bytes[k..];
    }
}

fn send(writer: &mut FrameWrite, expected: &[u8], out: &mut Vec<u8>, upto: usize, max_chunk: usize) {
    while out.len() < upto {
        let i = out.len();
        let lim = if i < 4 { 4 } else { expected.len() };
        assert_eq!(writer.status(), WriteStatus::Pending);
        assert_eq!(writer.pending(), &expected[i..lim]);
        assert!(writer.advance(Transfer::Interrupted).is_empty());
        let k = (upto - i).min(lim - i).min(max_chunk);
        let accepted = writer.advance(Transfer::Progress(k));
        assert_eq!(accepted, &expected[i..i + k]);
        out.extend_from_slice(accepted);
    }
}

fn round_trip(phase: Phase, n: usize, write_chunk: usize, read_chunk: usize) {
    let body = payload(n);
    let expected = wire(&body);
    let mut w = FrameWrite::new(phase, body.clone()).unwrap();
    let mut out = Vec::new();
    send(&mut w, &expected, &mut out, expected.len(), write_chunk);
    assert!(w.pending().is_empty());
    assert_eq!(w.status(), WriteStatus::Complete);
    assert!(w.advance(Transfer::Progress(1)).is_empty());
    let mut r = FrameRead::new(phase);
    feed(&mut r, &out, read_chunk);
    assert_eq!(r.status(), ReadStatus::Ready);
    assert_eq!(r.take().unwrap(), body);
    assert_eq!(r.status(), ReadStatus::Taken);
    assert!(!r.receive(Transfer::Progress(&[99])));
    assert!(r.take().is_none());
}

fn truncations(p: Phase, n: usize) -> usize {
    let packet = payload(n);
    let expected = wire(&packet);
    for cut in 0..expected.len() {
        let mut w = FrameWrite::new(p, packet.clone()).unwrap();
        let mut out = Vec::new();
        send(&mut w, &expected, &mut out, cut, 3);
        assert!(w.advance(Transfer::Stopped).is_empty());
        assert!(w.advance(Transfer::Progress(1)).is_empty());
        assert_eq!(w.status(), WriteStatus::Stopped);
        assert_eq!(out, expected[..cut]);
        let mut r = FrameRead::new(p);
        feed(&mut r, &out, 5);
        assert!(matches!(r.status(), ReadStatus::Need(_)));
        assert!(r.take().is_none());
        assert!(r.receive(Transfer::Stopped));
        assert!(!r.receive(Transfer::Progress(&[0])));
        assert_eq!(r.status(), ReadStatus::Stopped);
        assert!(r.take().is_none());
    }
    expected.len()
}

fn invalid(p: Phase, n: usize, framed: bool) {
    let header = (n as u32).to_be_bytes();
    let mut r = FrameRead::new(p);
    feed(&mut r, &header, 2);
    if framed {
        assert_eq!(r.status(), ReadStatus::Need(n));
        let body = payload(n);
        feed(&mut r, &body[..n-1], 641);
        assert_eq!(r.status(), ReadStatus::Need(1));
        feed(&mut r, &body[n-1..], 1);
        assert_eq!(r.status(), ReadStatus::RecordLength);
    } else {
        assert_eq!(r.status(), ReadStatus::FrameError);
    }
    assert!(r.take().is_none());
    assert!(!r.receive(Transfer::Interrupted));
    if n <= 65536 { assert!(FrameWrite::new(p, vec![0; n]).is_none()); }
}

fn main() {
    let sizes: &[(Phase, &[usize])] = &[
        (Phase::SecondFlight, &[48]), (Phase::Receipt, &[32]),
        (Phase::Request, &[25, 26, 255, 256, 257, 16392 + 25]),
        (Phase::Response, &[26, 27, 255, 256, 257, 61440 + 26]),
    ];
    let mut rounds = 0;
    for (p, lengths) in sizes {
        for n in *lengths {
            for (write, read) in [(u16::MAX as usize, 7), (13, 503), (4097, 17)] {
                round_trip(*p, *n, write, read);
                rounds += 1;
            }
        }
    }
    let cut_count: usize = [(Phase::Request, 25), (Phase::Response, 26), (Phase::Receipt, 32),
                            (Phase::SecondFlight, 48)].into_iter().map(|(p,n)| truncations(p,n)).sum();
    let mut rejected = 0;
    for (p, short, over) in [(Phase::Request, 25, 61_467), (Phase::Response, 26, 61_467),
                              (Phase::Receipt, 32, 33), (Phase::SecondFlight, 48, 49)] {
        for n in 1..short {
            invalid(p, n, true);
            rejected += 1;
        }
        for n in [0, over, u32::MAX as usize] {
            invalid(p, n, false);
            rejected += 1;
        }
    }
    for n in [16_418, 61_465, 61_466] { invalid(Phase::Request, n, true); rejected += 1; }
    for count in [0, 5] {
        let mut r = FrameRead::new(Phase::Receipt);
        let buffer = [0u8; 5];
        assert!(r.receive(Transfer::Progress(&buffer[..count])));
        assert_eq!(r.status(), ReadStatus::Stopped);
        let mut w = FrameWrite::new(Phase::Receipt, payload(32)).unwrap();
        assert!(w.advance(Transfer::Progress(count)).is_empty());
        assert_eq!(w.status(), WriteStatus::Stopped);
    }
    println!("{rounds} partitioned round trips, {cut_count} interrupted prefixes, {rejected} rejected lengths, 4 invalid transfer counts");
}
