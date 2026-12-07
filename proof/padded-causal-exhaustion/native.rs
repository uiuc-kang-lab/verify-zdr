use exhaustion_proof::exhaustion::{Input, Side};
use exhaustion_proof::failed::reached;
use vstd::prelude::Ghost;

fn input(context: &[u8], keys: &[u8]) -> Input {
    let words = |values: &[u8]| values.iter().map(|&x| vec![x]).collect();
    Input {
        weights: vec![vec![2]],
        context: words(context),
        limit: vec![vec![2]],
        keys: words(keys),
    }
}

fn run(inputs: &[Input]) -> String {
    match reached(inputs, Ghost::assume_new(), Ghost::assume_new()) {
        None => String::from("complete"),
        Some(reports) => {
            let mut history = Vec::new();
            for r in reports {
                let side = match r.side { Side::Context => "context", Side::Key => "key" };
                let disposition = if r.accepted { "accepted" } else { "exhausted" };
                history.push(format!("{side} {} {disposition}", r.count));
            }
            history.join(", ")
        }
    }
}

fn main() {
    let cases = [
        ("skipped key", vec![input(&[20, 30], &[0])], "context 2 exhausted"),
        ("changed skipped key", vec![input(&[20, 30], &[250, 3, 1])], "context 2 exhausted"),
        ("exhausted key", vec![input(&[20, 1, 250], &[5, 6])],
         "context 2 accepted, key 2 exhausted"),
        ("later exhaustion", vec![input(&[0, 200], &[1, 140]), input(&[4], &[1]), input(&[0], &[0])],
         "context 1 accepted, key 1 accepted, context 1 exhausted"),
        ("changed unused words", vec![input(&[0, 8, 9], &[1]), input(&[4], &[]), input(&[200], &[254])],
         "context 1 accepted, key 1 accepted, context 1 exhausted"),
        ("empty attempts", vec![input(&[], &[0])], "context 0 exhausted"),
        ("all accepted", vec![input(&[0], &[8, 1])], "complete"),
        ("no registrations", vec![], "complete"),
    ];
    for (name, inputs, expected) in cases {
        let actual = run(&inputs);
        assert_eq!(actual, expected);
        println!("{name}: {actual}");
    }
}
