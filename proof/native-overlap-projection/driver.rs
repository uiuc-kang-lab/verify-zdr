// Outside verus!, parse the recorded public word and call the verified monitor and cut checker.
fn main() {
    use std::io::{self, Read};
    use monitor::{Monitor, Public, UNSEEN};
    let mut input=String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    let mut numbers=input.split_whitespace().map(|s| s.parse::<u64>().unwrap());
    let mut word=Vec::new();
    let mut observed=Monitor {current:None,slots:vec![UNSEEN;2]};
    for _ in 0..numbers.next().unwrap() {
        let kind=numbers.next().unwrap();
        let value=numbers.next().unwrap();
        let msg=match kind {
            0 => Public::Schedule(Some(value.try_into().unwrap())),
            1 => Public::Access(value),
            _ => panic!("unknown public message"),
        };
        let mark=observed.feed(msg).expect("inconsistent public prefix");
        println!("mark {mark}");
        word.push(msg);
    }
    assert_eq!(numbers.next(),None);
    for k in 0..=word.len() {
        for which in 0u8..=2 {
            if projection::check_cut(&word,k,which) { println!("two {k} {which}"); }
        }
    }
}
