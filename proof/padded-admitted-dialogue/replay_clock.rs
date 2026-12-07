// Replay each recorded socket return through the compiled Verus observer.
use deadline::{Clock, Event};
use std::io::{self, BufRead};

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let expected: u64 = args[0].parse().unwrap();
    let mut clock = Clock::Before;
    for row in io::stdin().lock().lines() {
        let row = row.unwrap();
        let fields: Vec<_> = row.split_whitespace().collect();
        let time = fields[0].parse().unwrap();
        let count = fields[2].parse().unwrap();
        let event = match fields[1] {
            "send" => Event::RequestSent,
            "read" => Event::ResponseRead(count),
            "other" => Event::Other,
            _ => panic!("unknown observer event"),
        };
        // Interleave a positive read on another socket and a zero return.
        // Neither can complete this socket's outstanding observation.
        let before = clock;
        clock.observe(0, 1, Event::ResponseRead(1), time);
        clock.observe(0, 0, Event::ResponseRead(0), time);
        assert!(clock == before);
        clock.observe(0, 0, event, time);
        assert_eq!(clock.vote(expected), fields[3] == "returned");
        if expected > 0 {
            assert!(!clock.vote(expected - 1));
        }
    }
    assert!(clock == Clock::Returned(expected));
}
