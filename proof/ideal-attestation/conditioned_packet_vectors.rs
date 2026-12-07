use conditioned_packet_application::public_packet_boot::example;
use query_driver::Input;

fn observes<const DUMMY: bool>(history: &[u8], key: u8, raw: &[bool], flip: bool) -> u64 {
    let words = vec![0; raw.len()];
    let (answer, transport, port, unused) = example::<DUMMY>(history, key, words, raw, flip);
    let predicted = (key ^ DUMMY as u8) == u8::from(history[0] == 1 && raw[3]);
    assert_eq!(answer, predicted ^ flip);
    let calls = if predicted {vec![Input::Start, Input::Context]} else {vec![Input::Start]};
    assert_eq!(port.calls, calls);
    assert_eq!(transport.calls.iter().map(|c| c.channel).collect::<Vec<_>>(), calls);
    assert_eq!(unused.len(), raw.len()-calls.len());
    u64::from(answer)
}

fn main() {
    let histories = [[0,9],[1,9]];
    let weights = [[3u64,1],[1,3]];
    let mut real = [0u64;2];
    let mut ideal = [0u64;2];
    let mut product = [0u64;2];
    for (i, history) in histories.iter().enumerate() {
        for key in 0..2u8 {
            for rank in 0..16u8 {
                let bits: Vec<_> = (0..4).map(|j| (rank & (1<<j)) != 0).collect();
                let x = observes::<false>(history,key,&bits,false);
                let y = observes::<true>(history,key,&bits,false);
                assert_eq!(x+observes::<false>(history,key,&bits,true),1);
                assert_eq!(y+observes::<true>(history,key,&bits,true),1);
                real[i] += weights[i][usize::from(key)]*x;
                ideal[i] += weights[i][usize::from(key)]*y;
                product[0] += 2*x;
                product[1] += 2*y;
            }
        }
    }
    assert_eq!(real,[48,32]);assert_eq!(ideal,[16,32]);assert_eq!(product,[64,64]);
    println!("128 weighted sealed tickets, prefix accepts [48, 32] versus [16, 32], marginal product [64, 64], two orientations");
}
