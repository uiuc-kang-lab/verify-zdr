//! Ordinary Rust replay using the exact erased Verus driver.
#[path = "driver.rs"]
mod driver;
use driver::{observe, Driver, Observer, Reply, Transcript};

struct Trace {
    events: Vec<(usize, usize, &'static str, Vec<u8>, bool)>,
}

impl Observer for Trace {
    fn choose(&self) -> Option<(usize, usize)> {
        let request = match self.events.len() {
            0 => (0, 2),
            1 => (usize::from(self.events[0].3 == b"ab"), 1),
            2 => (0, 2),
            3 => (0, 1),
            4 => (0, 1),
            5 => (0, 1),
            6 => (0, 0),
            7 => (3, 2),
            8 => (0, 1),
            9 => (0, 1),
            10 => (0, 1),
            11 => (1, 20),
            12..=15 => (1, 1),
            _ => return None,
        };
        Some(request)
    }

    fn record(&mut self, address: usize, budget: usize, reply: Reply) {
        let (kind, bytes, short) = match reply {
            Reply::Bytes(bytes, short) => ("bytes", bytes, short),
            Reply::ZeroBudget => ("zero", &[][..], false),
            Reply::MissingWorker => ("missing", &[][..], false),
            Reply::Absent => ("absent", &[][..], false),
            Reply::NoApplication => ("no-application", &[][..], false),
            Reply::Finished => ("finished", &[][..], false),
        };
        self.events.push((address, budget, kind, bytes.to_vec(), short));
    }

    fn vote(&self) -> bool {
        self.events.len() == 16 && self.events.last().unwrap().3 == b"R"
    }
}

fn main() {
    let roster = [
        Transcript { offer: Some(b"abcd"), first: None, second: Some(b""), traffic: None },
        Transcript { offer: Some(b"xy"), first: None, second: None, traffic: Some((None, Some(b"R"))) },
    ];
    let mut trace = Trace { events: Vec::new() };
    let mut driver = Driver::new(&roster);
    assert!(observe(&mut driver, &mut trace, 40));
    let expected: &[(usize, &str, &[u8], bool)] = &[
        (0, "bytes", b"ab", false), (1, "bytes", b"x", false), (0, "bytes", b"cd", false),
        (0, "bytes", b"", true), (0, "absent", b"", false), (0, "bytes", b"", true),
        (0, "zero", b"", false), (3, "missing", b"", false), (0, "no-application", b"", false),
        (0, "no-application", b"", false), (0, "finished", b"", false), (1, "bytes", b"y", true),
        (1, "absent", b"", false), (1, "absent", b"", false), (1, "absent", b"", false),
        (1, "bytes", b"R", false),
    ];
    for ((address, _, kind, bytes, short), x) in trace.events.iter().zip(expected) {
        assert_eq!((*address, *kind, bytes.as_slice(), *short), *x);
    }
    let mut second = Trace { events: Vec::new() };
    let mut driver = Driver::new(&roster);
    assert!(!observe(&mut driver, &mut second, 3));
    assert_eq!(second.events, trace.events[..3]);
    println!("16 addressed events and 3-event bounded replay passed");
}
