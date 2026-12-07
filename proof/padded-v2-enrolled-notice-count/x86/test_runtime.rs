//! Exercise the strictly compiled typed notice function on the original WireGate.
use notice_focus::{
    notice_count::{eof, feed, select, stop},
    prompt_gate::{Decision, Notice},
    wire::Status,
    wire_gate::WireGate,
};

fn record(address: u64, accepted: bool) -> Vec<u8> {
    format!("{{\"address\":{address},\"accepted\":{accepted}}}\n").into_bytes()
}

fn assert_pending(gate: &mut WireGate, chunk: &[u8]) {
    assert!(matches!(feed(gate, chunk), (Status::Pending, None)));
}

fn assert_complete(gate: &mut WireGate, chunk: &[u8], value: bool) {
    match feed(gate, chunk) {
        (Status::Complete(parsed), Some(Notice { session: 0, accepted })) => {
            assert_eq!((parsed, accepted), (value, value));
        }
        _ => panic!("the first complete chunk must deliver the one typed notice"),
    }
}

fn assert_stopped(gate: &mut WireGate, chunk: &[u8]) {
    assert!(matches!(feed(gate, chunk), (Status::Stopped, None)));
}

fn all_split_boundaries() {
    let mut addresses = vec![0_u64, 1, u64::MAX];
    for exponent in 1..=19 {
        let base = 10_u64.pow(exponent);
        addresses.extend([base - 1, base, base + 1]);
    }
    let mut splits = 0;
    for &address in &addresses {
        for bit in [false, true] {
            let bytes = record(address, bit);
            for split in 0..bytes.len() {
                let mut gate = WireGate::start(address);
                assert_pending(&mut gate, &bytes[..split]);
                assert_pending(&mut gate, &[]);
                assert!(matches!(select(&mut gate, address), Decision::Wait));
                assert_complete(&mut gate, &bytes[split..], bit);
                assert!(matches!(feed(&mut gate, &[]), (Status::Complete(value), None) if value == bit));
                assert!(matches!(select(&mut gate, address ^ 1), Decision::Wait));
                assert!(matches!(eof(&mut gate), Status::Complete(value) if value == bit));
                assert!(matches!(select(&mut gate, address), Decision::Request(0, value) if value == bit));
                assert!(matches!(select(&mut gate, address), Decision::Wait));
                assert!(matches!(feed(&mut gate, &[]), (Status::Complete(value), None) if value == bit));
                splits += 1;
            }
        }
    }
    println!("addresses={} records={} splits={splits} typed_notices={splits}", addresses.len(), addresses.len() * 2);
}

fn terminal_and_fresh() {
    let address = 42;
    let good = record(address, true);
    let mut gate = WireGate::start(address);
    for byte in &good[..good.len() - 1] {
        assert_pending(&mut gate, std::slice::from_ref(byte));
    }
    assert_complete(&mut gate, &good[good.len() - 1..], true);
    assert_stopped(&mut gate, &good);
    assert_stopped(&mut gate, &[]);
    assert!(matches!(select(&mut gate, address), Decision::Wait));
    println!("byte_stream=complete_once duplicate=retired");

    let mut trailing = good.clone();
    trailing.push(b'X');
    for malformed in [&b"bad\n"[..], &record(address + 1, true), &trailing] {
        let mut gate = WireGate::start(address);
        assert_stopped(&mut gate, malformed);
        assert_stopped(&mut gate, &good);
        assert!(matches!(select(&mut gate, address), Decision::Wait));
    }
    println!("malformed=retired foreign=retired same_chunk_junk=no_notice");

    let mut gate = WireGate::start(address);
    assert_pending(&mut gate, &good[..7]);
    stop(&mut gate);
    assert_stopped(&mut gate, &good[7..]);
    assert!(matches!(select(&mut gate, address), Decision::Wait));
    for prefix in [&[][..], &good[..7]] {
        let mut gate = WireGate::start(address);
        assert_pending(&mut gate, prefix);
        assert!(matches!(eof(&mut gate), Status::Stopped));
        assert_stopped(&mut gate, &good);
    }
    println!("explicit_stop=no_notice empty_eof=retired partial_eof=retired");

    let mut gate = WireGate::start(address);
    assert_complete(&mut gate, &record(address, false), false);
    assert!(matches!(select(&mut gate, address), Decision::Request(0, false)));
    assert!(matches!(select(&mut gate, address), Decision::Wait));
    println!("fresh_same_address=independent refusal=typed_and_one_shot");
}

fn main() {
    all_split_boundaries();
    terminal_and_fresh();
}
