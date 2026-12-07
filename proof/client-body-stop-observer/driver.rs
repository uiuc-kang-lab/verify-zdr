mod graph;
mod monitor;
mod stop;

fn main() {
    use std::io::{self, Read};
    let mut input = String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    let mut fields = input.split_whitespace();
    let mode = fields.next().unwrap();
    let mut nums = fields.map(|s| s.parse::<u64>().unwrap());
    match mode {
        "certify" => {
            let start = nums.next().unwrap() as usize;
            let size = nums.next().unwrap();
            let (mut pcs, mut masks, mut after) = (Vec::new(), Vec::new(), Vec::new());
            for _ in 0..size {
                pcs.push(nums.next().unwrap());
                let mask = nums.next().unwrap();
                assert!(mask < 8192);
                masks.push(std::array::from_fn(|p| mask & (1 << p) != 0));
                after.push(match nums.next().unwrap() { 0 => false, 1 => true, _ => panic!() });
            }
            let count = nums.next().unwrap();
            let edges = (0..count).map(|_| graph::Edge {src: nums.next().unwrap() as usize,
                dst: nums.next().unwrap() as usize, mark: nums.next().unwrap() as usize}).collect();
            if !stop::certify(&masks, &pcs, &after, &edges, start) {
                eprintln!("incorrect body-stop certificate"); std::process::exit(1);
            }
            println!("certificate accepted");
        }
        "observe" => {
            let slots = nums.next().unwrap() as usize;
            let mut m = monitor::Monitor {current: None, slots: vec![monitor::UNSEEN; slots]};
            for _ in 0..nums.next().unwrap() {
                let kind = nums.next().unwrap();
                let value = nums.next().unwrap();
                let msg = match kind {
                    0 => monitor::Public::Schedule(Some(value.try_into().unwrap())),
                    1 => monitor::Public::Access(value),
                    _ => panic!("unknown message"),
                };
                println!("{}", stop::feed(&mut m, msg).expect("invalid public word"));
            }
        }
        _ => panic!("invalid mode"),
    }
    assert_eq!(nums.next(), None);
}
