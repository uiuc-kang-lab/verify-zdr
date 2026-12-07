use std::io::{self, BufRead};

fn main() {
    let input = io::stdin();
    let mut lines = input.lock().lines().map(Result::unwrap);
    let cuts: Vec<u64> = lines.next().unwrap().split_whitespace()
        .map(|word| word.parse().unwrap()).collect();
    assert!(cuts.windows(2).all(|w| w[0] < w[1]));
    for line in lines {
        let (before, after) = line.split_once(' ').unwrap();
        let before: u64 = before.parse().unwrap();
        let after: u64 = after.parse().unwrap();
        assert!(before <= after);
        let (first, last) = deadline::possible(&cuts, before, after);
        println!("{first} {last}");
    }
}
