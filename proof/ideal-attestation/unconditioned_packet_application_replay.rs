use unconditioned_packet_application::unconditioned_fixture::toy;

fn passes<const DUMMY: bool>(title: u8, admitted: bool, seed: u8, next: u64, n: usize) -> usize {
    let mut count = 0;
    for mask in 0..(1usize << n) {
        let bits: Vec<bool> = (0..n).map(|i| mask & (1 << i) != 0).collect();
        let mut words = if admitted { vec![0; n] } else { vec![] };
        if words.len() >= 2 {
            let index = words.len() - 2;
            words[index] = next;
        }
        let expected = admitted && n >= 4 && next != 9 &&
            (seed ^ DUMMY as u8) == u8::from(title == 1 && bits[3]);
        for flipped in [false,true] {
            assert_eq!(toy::<DUMMY>(title, admitted, seed, words.clone(), &bits, flipped), expected ^ flipped);
        }
        count += usize::from(expected);
    }
    count
}

fn main() {
    for n in [0,4,6] {
        for title in [0,1] {
            for admitted in [false,true] {
                for seed in [0,1] {
                    for next in [0,9] {
                        let real = passes::<false>(title,admitted,seed,next,n);
                        let dummy = passes::<true>(title,admitted,seed,next,n);
                        println!("{n} {title} {} {seed} {next} {real} {dummy}", u8::from(admitted));
                    }
                }
            }
        }
    }
}
