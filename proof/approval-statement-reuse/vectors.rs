// Public parser and monitor postprocessing only. The archived sample has its
// own historical profile. The small labels below test a comparison algorithm.
use confined_boundary::{
    attestation_document as document, attestation_parser as cose, extraction::{self, Report},
    probe::{self, Entry, Journal, Port, Submission},
};
use std::{env, fs, path::Path};
use vstd::prelude::Ghost;

fn comparison_labels(label: u8) -> Report {
    let mut nonce = [0; 32];
    let mut digest = [0; 32];
    nonce[31] = label / 2;
    digest[31] = label % 2;
    Report {nonce, digest, preimage:[0; 161], key:vec![], message:vec![], signature:vec![]}
}

fn prefix_checks() -> usize {
    let mut checked = 0;
    for mut path in 0..4usize.pow(5) {
        let mut rows: Vec<Entry> = Vec::new();
        for _ in 0..5 {
            let next = comparison_labels((path % 4) as u8);
            path /= 4;
            let reference = rows.iter().position(|e|
                e.report.digest == next.digest && e.report.nonce != next.nonce);
            assert_eq!(probe::find(&rows, &next), reference);
            rows.push(Entry {report: next, trial: Ghost::assume_new(), position: Ghost::assume_new()});
            checked += 1;
        }
    }
    checked
}

fn main() {
    let args: Vec<_> = env::args_os().collect();
    let wire = fs::read(&args[1]).unwrap();
    let destination = Path::new(&args[2]);
    let envelope = cose::decode(&wire).unwrap();
    // Original certificate interval from the frozen historical callback fixture.
    let leaf = &wire[932..1570];
    let key = extraction::certificate_point(leaf).unwrap();
    let message = document::signature_structure(envelope.protected, envelope.payload).unwrap();
    let signature = envelope.signature;
    let mut journal = Journal::new();
    journal.enrollment(key);
    journal.signing(key, &message);
    journal.verify(key, &message, signature);
    let left = [0; 161];
    let right = [1; 161];
    journal.compare(&left, &right);
    match journal.emitted() {
        [Submission::Leaf(k), Submission::Sign(k2, m), Submission::Check(k3, input, sig), Submission::Pair(x,y)] => {
            assert_eq!((k.as_slice(),k2.as_slice(),k3.as_slice()), (key,key,key));
            assert_eq!(m, &message);
            assert_eq!(input, &message);
            assert_eq!(sig.as_slice(), signature);
            assert_eq!((x,y), (&left,&right));
            fs::write(destination.join("leaf.sec1"), k3).unwrap();
            fs::write(destination.join("sig-structure"), input).unwrap();
            fs::write(destination.join("signature"), sig).unwrap();
        }
        _ => panic!("missing or reordered public record"),
    }
    assert!(extraction::certificate_point(&leaf[..leaf.len()-1]).is_none());
    assert!(extraction::certificate_point(&[]).is_none());
    println!("{} synthetic comparison prefixes", prefix_checks());
}
