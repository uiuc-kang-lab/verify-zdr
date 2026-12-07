use std::env;
use std::fs;
use std::path::Path;

fn number(fields: &mut std::slice::Iter<'_, &str>) -> usize {
    fields.next().expect("missing field").parse().expect("invalid integer")
}

fn main() {
    let root = env::args().nth(1).expect("capture replay directory");
    let root = Path::new(&root);
    let archive = fs::read(root.join("archive.bin")).unwrap();
    let sends = fs::read(root.join("offered.bin")).unwrap();
    let manifest = fs::read_to_string(root.join("spans.tsv")).unwrap();
    let mut offset = 0usize;
    let mut count = 0usize;
    let mut total = 0usize;
    for line in manifest.lines() {
        let words: Vec<_> = line.split_whitespace().collect();
        let mut fields = words.iter();
        let available = number(&mut fields);
        let offered = number(&mut fields);
        let accepted = number(&mut fields);
        let span_count = number(&mut fields);
        let mut positions = Vec::new();
        for _ in 0..span_count {
            let start = number(&mut fields);
            let n = number(&mut fields);
            positions.extend(start..start.checked_add(n).unwrap());
        }
        assert!(fields.next().is_none());
        if !evidence::capture::check(&archive[..available], &positions, &sends[offset..offset + offered], accepted) {
            eprintln!("invalid causal send at row {count}");
            std::process::exit(1);
        }
        offset += offered;
        total += accepted;
        count += 1;
    }
    assert_eq!(offset, sends.len());
    println!("{count} {total}");
}
