use std::collections::BTreeSet;
use std::mem::size_of;
use incremental_signing_monitor::{Input, Monitor, Outcome, Slot};

#[derive(Clone, Copy)]
enum Action<'a> {
    Enroll(&'a [u8]),
    Sign(&'a [u8], &'a [u8]),
    Verify(&'a [u8], &'a [u8], &'a [u8], bool),
}
impl<'a> Action<'a> {
    fn input(self) -> Input<'a> {
        match self {
            Self::Enroll(k) => Input::Enroll(k),
            Self::Sign(k, m) => Input::Sign(k, m),
            Self::Verify(k, m, s, b) => Input::Verify(k, m, s, b),
        }
    }
}

fn exercise(events: &[Action<'_>], slots: usize, bytes: usize) -> usize {
    let mut descriptors = vec![Slot::empty(); slots];
    let mut arena = vec![0xa5; bytes];
    let mut monitor = Monitor::new(&mut descriptors, &mut arena);
    let mut monitored = BTreeSet::<Vec<u8>>::new();
    let mut signed = BTreeSet::<(Vec<u8>, Vec<u8>)>::new();
    let mut used = 0;
    let mut missing = false;
    let mut stopped = false;
    for action in events.iter().copied() {
        let entries = monitored.len() + signed.len();
        let (new_bytes, reply) = match action {
            Action::Enroll(k) => ((!monitored.contains(k)).then_some(k.len()), None),
            Action::Sign(k, m) => {
                let fresh = !signed.contains(&(k.to_vec(), m.to_vec()));
                (fresh.then_some(k.len() + m.len()), None)
            }
            Action::Verify(_, _, _, ok) => (None, Some(ok)),
        };
        let prev_stopped = stopped;
        if let Some(n) = new_bytes {
            stopped |= entries == slots || n > bytes - used;
        }
        let update = monitor.step(action.input());
        assert_eq!(update.probes, if prev_stopped { 0 } else { entries });
        assert!(update.compared <= used);
        if stopped {
            assert!(matches!(update.outcome, Outcome::Capacity));
            assert_eq!(update.copied, 0);
            continue;
        }
        assert_eq!(update.copied, new_bytes.unwrap_or(0));
        used += update.copied;
        match action {
            Action::Enroll(k) => {
                monitored.insert(k.to_vec());
            }
            Action::Sign(k, m) => {
                signed.insert((k.to_vec(), m.to_vec()));
            }
            Action::Verify(k, m, _, ok) => {
                missing |= ok && monitored.contains(k) && !signed.contains(&(k.to_vec(), m.to_vec()));
            }
        }
        match update.outcome {
            Outcome::Applied {answer, missing:actual} => assert_eq!((answer, actual), (reply, missing)),
            Outcome::Capacity => panic!("bounded admitted prefix was rejected"),
        }
    }
    events.len()
}

fn main() {
    adaptive();
    let events = [
        Action::Enroll(b""), Action::Enroll(b"k"), Action::Enroll(b"z"),
        Action::Sign(b"k", b"raw"), Action::Sign(b"k", b"rAw"), Action::Sign(b"", b""),
        Action::Verify(b"k", b"raw", b"one", true), Action::Verify(b"k", b"raw", b"two", false),
        Action::Verify(b"", b"", b"", true), Action::Verify(b"z", b"raw", b"", true),
    ];
    let mut streams:usize = 0;
    let mut prefixes:usize = 0;
    for (slots, bytes) in [(0, 0), (1, 0), (2, 4), (4, 5), (5, 16)] {
        for mut word in 0..events.len().pow(4) {
            let mut sequence = [events[0]; 4];
            for event in sequence.iter_mut() {
                *event = events[word % events.len()];
                word /= events.len();
            }
            prefixes += exercise(&sequence, slots, bytes);
            streams += 1;
        }
    }
    let original = vec![0x84;16_297];
    let mut different = original.clone();
    *different.last_mut().unwrap() ^= 1;
    let key = [0x4a;97];
    let signature = [0x28;96];
    let another_signature = vec![0x35;65_535];
    let sequence = [
        Action::Sign(&key, &original),
        Action::Enroll(&key),
        Action::Verify(&key, &original, &signature, true),
        Action::Verify(&key, &original, &another_signature, true),
        Action::Verify(&key, &different, &signature, true),
        Action::Sign(&key, &different),
        Action::Verify(&key, &different, &signature, true),
    ];
    prefixes += exercise(&sequence, 3, 3 * key.len() + original.len() + different.len());
    streams += 1;
    println!("streams={streams} prefixes={prefixes} adaptive_runs=4 slot_bytes={}", size_of::<Slot>());
}

// An adaptive supplier sees only the previous public reply. This erased
// example uses no trace or future-event array; the branch depends on feedback.
struct Adaptive {
    round: usize,
}

impl incremental_signing_monitor::Source<'static> for Adaptive {
    fn pull(&mut self, previous: Option<bool>) -> Option<Input<'static>> {
        let next = match self.round {
            0 => {
                assert_eq!(previous, None);
                Some(Input::Enroll(b"owner"))
            }
            1 => {
                assert_eq!(previous, None);
                Some(Input::Verify(b"owner", b"x", b"s1", false))
            }
            2 => (previous == Some(false)).then_some(Input::Sign(b"owner", b"x")),
            3 => {
                assert_eq!(previous, None);
                Some(Input::Verify(b"owner", b"x", b"s2", true))
            }
            4 => (previous == Some(true)).then_some(Input::Verify(b"owner", b"y", b"s3", true)),
            _ => {
                assert_eq!(previous, Some(true));
                None
            }
        };
        self.round += 1;
        next
    }
}

fn adaptive() {
    use incremental_signing_monitor::{drive, End};
    let mut descriptors = [Slot::empty(); 2];
    let mut bytes = [0u8; 11];
    let mut m = Monitor::new(&mut descriptors, &mut bytes);
    let mut src = Adaptive { round: 0 };

    let zero = drive(&mut m, &mut src, 0, None);
    assert!(matches!(zero.end, End::Limit));
    assert_eq!((zero.missing, src.round), (Some(false), 0));

    let first = drive(&mut m, &mut src, 2, None);
    assert!(matches!(first.end, End::Limit));
    assert_eq!((first.processed, first.feedback, first.missing), (2, Some(false), Some(false)));

    let rest = drive(&mut m, &mut src, 10, first.feedback);
    assert!(matches!(rest.end, End::SourceEnd));
    assert_eq!((rest.processed, rest.feedback, rest.missing), (3, Some(true), Some(true)));

    let mut smaller = [Slot::empty(); 1];
    let mut space = [0u8; 11];
    let mut m = Monitor::new(&mut smaller, &mut space);
    let mut src = Adaptive { round: 0 };
    let stopped = drive(&mut m, &mut src, 7, None);
    assert!(matches!(stopped.end, End::Capacity));
    assert_eq!((stopped.processed, src.round, stopped.missing, m.status()), (2, 3, None, None));
}
