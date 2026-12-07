use handoff_calibration::{handoff_profile_policy::from_public_profile, header_deadline::Observation};
use std::io::{self, BufRead, Write};

fn bytes(hex: &str) -> Vec<u8> {
    assert!(hex.is_ascii() && hex.len() % 2 == 0);
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect()
}

fn main() {
    let mut lines = io::stdin().lock().lines().map(Result::unwrap);
    let mut original = Vec::new();
    for schedule in ["honest", "model-answer"] {
        let line = lines.next().unwrap();
        let fields: Vec<_> = line.split_whitespace().collect();
        assert_eq!(fields.len(), 3);
        assert_eq!(&fields[..2], ["original", schedule]);
        let chunk = bytes(fields[2]);
        assert_eq!(chunk.len(), 4);
        original.push(Observation { chunk, tickets: 1 });
    }

    let mut offered = [[[0u8; 4]; 2]; 2];
    for (i, (name, profile)) in [
        ("pooled", original.as_slice()),
        ("model-answer-only", &original[1..]),
    ]
    .into_iter()
    .enumerate()
    {
        for socket in 0..2 {
            let (decision, _) = from_public_profile(socket, 61_440, profile);
            assert_eq!(decision.address(), socket);
            let body = decision
                .selected()
                .expect("the public profile selected a legal header");
            offered[i][socket] = (26 + body).to_be_bytes();
            println!("selected {name} {socket} {body} {:08x}", 26 + body);
        }
    }
    io::stdout().flush().unwrap();

    for socket in 0..2 {
        let mut prefix = Vec::new();
        while prefix.len() < 4 {
            let line = lines.next().unwrap();
            let fields: Vec<_> = line.split_whitespace().collect();
            assert_eq!(fields.len(), 3);
            assert_eq!(fields[0], "piece");
            assert_eq!(fields[1].parse::<usize>().unwrap(), socket);
            let part = bytes(fields[2]);
            assert!(!part.is_empty() && part.len() <= 4 - prefix.len());
            prefix.extend_from_slice(&part);
            let n = prefix.len();
            println!(
                "returned {socket} {n} {} {} {}",
                fields[2],
                offered[0][socket][..n] == prefix,
                offered[1][socket][..n] == prefix
            );
        }
    }
    assert!(lines.next().is_none());
}
