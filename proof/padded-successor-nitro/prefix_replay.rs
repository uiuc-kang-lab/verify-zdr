// Ordinary replay harness, calling the verified checker on every recorded returned fragment.
use successor_prefix::returned_prefix;

fn main() {
    let wire = include_bytes!("capture.bin").as_slice();
    let mut frames = Vec::new();
    let mut cursor = 0;
    while cursor < wire.len() {
        let header: [u8; 4] = wire[cursor..cursor + 4].try_into().unwrap();
        let end = cursor + 4 + u32::from_be_bytes(header) as usize;
        frames.push(&wire[cursor..end]);
        cursor = end;
    }
    assert_eq!(frames.len(), 7);
    let mut streams: [Vec<u8>; 4] = Default::default();
    let mut offsets = [[0usize; 2]; 7];
    let mut seen = Vec::new();
    let mut eofs = 0;
    for (ordinal, line) in include_str!("cuts.tsv").lines().enumerate() {
        let row: Vec<usize> = line.split_whitespace().map(|s| s.parse().unwrap()).collect();
        let &[phase, leg, method, at, stream_offset, demand, count] = row.as_slice() else {
            panic!("invalid call row")
        };
        let lane = 2 * leg + method;
        assert_eq!(streams[lane].len(), stream_offset);
        if phase == 7 {
            assert_eq!((lane, demand, count), (0, 1, 0));
            assert_eq!(ordinal + 1, include_str!("cuts.tsv").lines().count());
            assert_eq!(seen, wire);
            eofs += 1;
            println!("{ordinal} {} 0 0 {stream_offset}", seen.len());
            continue;
        }
        let frame = frames[phase];
        assert_eq!(leg, (phase % 2) ^ method);
        assert_eq!(offsets[phase][method], at);
        let fragment = &frame[at..at + count];
        let delta = returned_prefix::check(&frame[4..], at, demand, fragment).unwrap();
        if method == 0 {
            seen.extend_from_slice(fragment);
        }
        streams[lane].extend_from_slice(fragment);
        assert_eq!(seen.as_slice(), &wire[..seen.len()]);
        offsets[phase][method] += count;
        println!("{ordinal} {} {} {} {}", seen.len(), delta.header, delta.payload, streams[lane].len());
    }
    assert_eq!(eofs, 1);
    for (phase, frame) in frames.iter().enumerate() {
        assert_eq!(offsets[phase], [frame.len(); 2]);
    }
    assert_eq!(streams[0], streams[3]);
    assert_eq!(streams[1], streams[2]);
}
