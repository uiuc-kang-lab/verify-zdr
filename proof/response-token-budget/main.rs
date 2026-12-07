//! Offline replay using the linked production vocabulary and public sizing decisions.
pub mod admission;
pub mod application;
pub mod coins;
pub mod full_record;
pub mod header_test;
pub mod submission;
pub mod singleton;
pub mod buckets;
pub mod budget;
pub mod client;
pub mod policy;

fn main() {
    assert!(budget::validate_table());
    let support = singleton::Support::build();
    let count = support.count(61440);
    let lengths: Vec<_> = (0..count).map(|i| support.select(i)).collect();
    for cap in [0, 5, 83, 84, 96, 127, 128, 61440] {
        let n = support.count(cap);
        let mut counts = vec![0usize; n];
        for word in 0..=u16::MAX {
            let rank = coins::rank(word,n);
            counts[rank] += 1;
        }
        for (i,hits) in counts.iter().enumerate() {
            let choice = full_record::select(&support,cap,i,17);
            assert_eq!(choice.address(),17);
            assert_eq!(choice.selected(),Some(lengths[i]));
            assert!(lengths[i] <= cap);
            assert_eq!(*hits,65536/n+usize::from(i<65536%n));
        }
    }
    println!("{:?}",lengths);
    for (upper, cap) in [(0, 61440), (1, 61440), (2, 229), (2, 230),
                         (2, 61440), (256, 0), (256, 61440)] {
        let max = cap.min(144 * upper);
        let slots = buckets::count(upper, cap);
        let mut headers = Vec::new();
        for slot in 0..slots {
            let decision = buckets::choose(17, upper, cap, slot);
            assert_eq!(decision.address(), 17);
            let body = decision.selected().unwrap();
            assert!(body <= max);
            let header = (body + 26).to_be_bytes();
            headers.push([header[0], header[1], header[2]]);
        }
        for length in 0..=max {
            let header = (length + 26).to_be_bytes();
            let prefix = [header[0], header[1], header[2]];
            assert_eq!(headers.iter().filter(|p| **p == prefix).count(), 1);
        }
    }
}
