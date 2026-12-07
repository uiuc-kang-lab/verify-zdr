mod graph;
mod monitor;

use std::io::{self, Read};
use graph::Edge;
use monitor::{Monitor, Public};

fn main() {
    let mut input = String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    let mut fields = input.split_whitespace();
    let mode = fields.next().unwrap();
    let mut numbers = fields.map(|s| s.parse::<u64>().unwrap());
    match mode {
        "certify" => {
            let start = numbers.next().unwrap() as usize;
            let vertices = numbers.next().unwrap();
            let mut table = Vec::new();
            let mut pcs = Vec::new();
            for _ in 0..vertices {
                pcs.push(numbers.next().unwrap());
                let mask = numbers.next().unwrap();
                assert!(mask < 1 << 13);
                table.push(std::array::from_fn(|p| mask & (1 << p) != 0));
            }
            let count = numbers.next().unwrap();
            let edges = (0..count).map(|_| Edge {
                src: numbers.next().unwrap() as usize, dst: numbers.next().unwrap() as usize,
                mark: numbers.next().unwrap() as usize,
            }).collect();
            if !monitor::inspect(&table, &pcs, &edges, start) {
                eprintln!("certificate rejected");
                std::process::exit(1);
            }
            println!("certificate accepted");
        }
        "observe" => {
            let slots = numbers.next().unwrap() as usize;
            let mut monitor = Monitor {current: None, slots: vec![monitor::UNSEEN; slots]};
            let count = numbers.next().unwrap();
            for _ in 0..count {
                let kind = numbers.next().unwrap();
                let arg = numbers.next().unwrap();
                let message = match kind {
                    0 => Public::Schedule(if arg == u64::MAX { None } else { Some(arg as usize) }),
                    1 => Public::Access(arg),
                    _ => panic!("unknown public observation"),
                };
                match monitor.feed(message) {
                    Some(mark) => println!("{mark}"),
                    None => { eprintln!("inconsistent public prefix"); std::process::exit(1); }
                }
            }
        }
        _ => panic!("unknown mode"),
    }
    assert_eq!(numbers.next(), None);
}
