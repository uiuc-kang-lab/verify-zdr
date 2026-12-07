// The verified checker consumes exactly this graph and invariant table.
fn main() {
    use std::io::{self, Read};
    let mut input = String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    let mut words = input.split_whitespace().map(|w| w.parse::<usize>().unwrap());
    let start = words.next().unwrap();
    let n = words.next().unwrap();
    let table = (0..n).map(|_| {
        let mask = words.next().unwrap();
        assert!(mask < 1 << 13);
        std::array::from_fn(|i| mask & (1 << i) != 0)
    }).collect();
    let count = words.next().unwrap();
    let edges = (0..count).map(|_| Edge {
        src: words.next().unwrap(), dst: words.next().unwrap(), mark: words.next().unwrap(),
    }).collect();
    assert_eq!(words.next(), None);
    if !certify(&table,&edges,start) {
        eprintln!("certificate rejected");
        std::process::exit(1);
    }
    println!("certificate accepted");
}
