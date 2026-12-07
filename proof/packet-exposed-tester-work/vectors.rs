use exposed_meter::blocks::seal_blocks;
use exposed_meter::test_table::PublicTable;

fn main() {
    let mut cases = Vec::new();
    for n in [0, 1, 63, 64, 65, 128, 129, 16401, 61450] {
        let nonce = 37u128;
        let mut oracle = PublicTable(Vec::new());
        let plain: Vec<u8> = (0..n).map(|i| i as u8).collect();
        let ((r, s), actual) = seal_blocks(&mut oracle, nonce, &plain);
        assert_eq!(r, [37; 16]);
        assert_eq!(s, [37; 16]);
        for (i, byte) in actual.into_iter().enumerate() {
            let count = 1 + i / 64;
            let word = 37 ^ count as u8;
            assert_eq!(byte, plain[i] ^ word);
        }
        let count = (n + 63) / 64;
        assert_eq!(oracle.0, (0..=count as u32).map(|c| (nonce, c)).collect::<Vec<_>>());
        cases.push(format!("[{},{}]", n, oracle.0.len()));
    }
    println!("[{}]", cases.join(","));
}
