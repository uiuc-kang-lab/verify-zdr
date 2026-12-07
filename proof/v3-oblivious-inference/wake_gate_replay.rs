//! Replay harness for the public wake and monotonic-clock release rules.
mod adaptive_dispatch;
mod clock_simulator;
mod checkpoint_timing;
mod checkpoint_padding;
mod recipient_probes;
mod recipient_schedule;
mod release_jitter;
mod release_slots;
mod wake_order;
mod wake_schedule;
mod wake_simulator;

use std::env;
use std::fs::File;
use std::io::{self, BufRead, Read, Write};

fn simulated(word: u32, offset: u32) -> usize {
    if wake_simulator::gates(word, 512 + offset).0 {
        if wake_simulator::gates(word, 1538 + offset).1 { 3 } else { 2 }
    } else if wake_simulator::gates(word, 768 + offset).0 { 1 } else { 0 }
}

// The diagnostic reads immediately before the callback on a matching wake.
fn observed(write: u32, close: u32) -> usize {
    if write + 1 < 512 {
        if close + 1026 < 1538 { 3 } else { 2 }
    } else if write + 1 < 768 { 1 } else { 0 }
}

fn release_word(raw: Option<&str>) -> u32 {
    match raw {
        None | Some("random") => {
            let mut bytes = [0u8; 3];
            File::open("/dev/urandom").unwrap().read_exact(&mut bytes).unwrap();
            u32::from_be_bytes([0, bytes[0], bytes[1], bytes[2]])
        }
        Some(raw) => {
            assert!(raw.len() == 6 && raw.bytes().all(|b| b.is_ascii_hexdigit()));
            u32::from_str_radix(raw, 16).unwrap()
        }
    }
}

fn main() {
    let mut args = env::args().skip(1);
    let mode = args.next();
    if mode.as_deref() == Some("--notification") {
        let deadline: u64 = args.next().expect("public checkpoint").parse().unwrap();
        let bit: u8 = args.next().expect("disclosed readiness bit").parse().unwrap();
        assert!(bit <= 1);
        let word = match args.next() {
            Some(raw) => u32::from_str_radix(&raw, 16).expect("four-byte replay word"),
            None => {
                let mut bytes = [0; 4];
                File::open("/dev/urandom").unwrap().read_exact(&mut bytes).unwrap();
                u32::from_le_bytes(bytes)
            }
        };
        assert!(args.next().is_none());
        match checkpoint_padding::notification_target(deadline, word) {
            Some(target) => println!("{target} {bit}"),
            None => println!("overflow"),
        }
        return;
    }
    let padded = mode.as_deref() == Some("--padded-checkpoint");
    if padded || mode.as_deref() == Some("--checkpoint") {
        let lo: u64 = args.next().expect("first public timestamp").parse().unwrap();
        let end: u64 = args.next().expect("last public base or timestamp").parse().unwrap();
        assert!(lo <= end);
        let mut coins = File::open("/dev/urandom").unwrap();
        let (lo, hi) = if padded {
            let width: u64 = args.next().expect("number of padding slots").parse().unwrap();
            assert!(width > 0 && end-lo <= width && end.checked_add(width-1).is_some());
            let mut coin = [0; 1];
            coins.read_exact(&mut coin).unwrap();
            let start = if coin[0] & 1 == 0 { lo } else { end };
            (start, start + (width-1))
        } else { (lo, end) };
        let bit: u8 = args.next().expect("disclosed readiness bit").parse().unwrap();
        assert!(bit <= 1 && args.next().is_none());
        loop {
            let mut bytes = [0; 8];
            coins.read_exact(&mut bytes).unwrap();
            if let Some(at) = checkpoint_timing::timestamp(lo, hi, u64::from_ne_bytes(bytes)) {
                println!("{at} {bit}");
                return;
            }
        }
    }
    if mode.as_deref() == Some("--clock") {
        let eof: u64 = args.next().expect("public monotonic EOF timestamp").parse().unwrap();
        let word = release_word(args.next().as_deref());
        assert!(args.next().is_none());
        let mut previous = 0;
        for line in io::stdin().lock().lines() {
            let now = line.unwrap().parse::<u64>().expect("monotonic timestamp");
            assert!(now >= previous);
            previous = now;
            let (write, close) = clock_simulator::gates(word, eof, now);
            println!("{} {}", u8::from(write), u8::from(close));
            io::stdout().flush().unwrap();
        }
        return;
    }
    let word = release_word(mode.as_deref());
    assert!(args.next().is_none());
    let mut actual = [0u32; 4];
    let mut early = [0u32; 4];
    let mut disclosed_mismatches = 0;
    for close in 0..1024 {
        for write in 0..1024 {
            let a = observed(write, close);
            let packed = (close << 10) | write;
            assert_eq!(a, simulated(packed, 0));
            let b = simulated(packed, 1);
            actual[a] += 1;
            early[b] += 1;
            disclosed_mismatches += u32::from(a != b);
        }
    }
    // Equal denominators. For the joint (word,history) test each different
    // conditional history contributes its entire mass.
    let gap: u32 = actual.iter().zip(early).map(|(&a,b)| a.saturating_sub(b)).sum();
    assert_eq!((gap, disclosed_mismatches), (1024, 2559));
    println!("word {word:06x}, simulated history {}", simulated(word, 0));
    println!("real and conservative {actual:?}, immediate {early:?}, denominator 1048576");
    println!("immediate TV numerator {gap}, with final word disclosure {disclosed_mismatches}");
}
