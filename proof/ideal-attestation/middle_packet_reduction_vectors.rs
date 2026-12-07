// Enumerate every local fair tape for this independent, weighted experiment.
use middle_packet_reduction::packet_machine::example;
use query_driver::Input;

fn ticket<const DUMMY: bool>(local: bool, seed: u8, first: u64, next: u64,
                              bits: &[bool], flip: bool) -> (u64, usize) {
    let n = bits.len();
    let mut stack = vec![145; n.max(2)];
    let end = stack.len();
    stack[end - 2] = next;
    stack[end - 1] = first;
    let (answer, queue, port, unused) =
        example::<DUMMY>(local, seed, stack.clone(), bits, flip);
    let first_reply = seed ^ first as u8 ^ DUMMY as u8;
    let matched = n >= 4 && first_reply == u8::from(local && bits[3]);
    let context = matched || n >= 5;
    let calls: Vec<_> = [(!bits.is_empty(), Input::Start), (context, Input::Context)]
        .into_iter().filter_map(|(used, ch)| used.then_some(ch)).collect();
    assert_eq!(port.calls, calls);
    assert_eq!(queue.calls.iter().map(|c| c.channel).collect::<Vec<_>>(), calls);
    assert!(queue.calls.iter().all(|c| c.context == 0 && c.session == 0));
    assert_eq!(port.used, stack.iter().rev().take(calls.len()).copied().collect::<Vec<_>>());
    assert_eq!(unused, stack[..end - calls.len()]);
    assert_eq!(answer, (matched && next != 9) ^ flip);
    (u64::from(answer), calls.len())
}

fn main() {
    let mut tested = 0;
    for n in [0, 1, 3, 4, 5, 6, 8] {
        let mut mass = 0;
        let mut pass = [[0; 2]; 2];
        for (local, lw) in [(false, 2), (true, 1)] {
            for (seed, first, sw) in [(1, 1, 3), (0, 1, 1)] {
                for tape in 0..1 << n {
                    let bits: Vec<_> = (0..n).map(|i| tape >> i & 1 == 1).collect();
                    let w = lw * sw;
                    for (j, flip) in [false, true].into_iter().enumerate() {
                        pass[0][j] += w * ticket::<false>(local, seed, first, 42, &bits, flip).0;
                        pass[1][j] += w * ticket::<true>(local, seed, first, 42, &bits, flip).0;
                        tested += 2;
                    }
                    mass += w;
                }
            }
        }
        assert_eq!(mass, 12 << n);
        assert_eq!(pass[0][0] + pass[0][1], mass);
        assert_eq!(pass[1][0] + pass[1][1], mass);
        let correct = pass[0][1] + pass[1][0];
        let complement = pass[0][0] + pass[1][1];
        assert_eq!(correct + complement, 2 * mass);
        if n >= 4 {assert_eq!((correct, complement), (2 * mass / 3, 4 * mass / 3));}
        else {assert_eq!((correct, complement), (mass, mass));}
        if n == 6 {println!("W={mass} real={} dummy={} correct={correct} complement={complement}",
                             pass[0][0], pass[1][0]);}
    }
    // This silent, accepted context call still shifts the secret word clock.
    assert_eq!(ticket::<false>(false, 1, 1, 9, &[false; 8], false), (0, 2));
    println!("weighted orientation runs={tested} silent forwarded context=1");
}
