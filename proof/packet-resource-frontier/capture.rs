// Enumerate the pinned ordinary packet reduction. The port and queue belong to
// this execution; the fixture never substitutes a planned event for a forward.
use middle_packet_reduction::packet_machine::example;
use std::collections::BTreeMap;

fn population<const DUMMY: bool>(n: usize) {
    let mut hist = BTreeMap::<String,(usize,usize)>::new();
    for (local, local_weight) in [(false,2usize),(true,1)] {
        for (seed, first, seed_weight) in [(1u8,1u64,3usize),(0,1,1)] {
            for tape in 0..1usize << n {
                let bits: Vec<_> = (0..n).map(|i| tape >> i & 1 != 0).collect();
                let mut words = vec![145;n.max(2)];
                let last = words.len()-1;
                words[last]=first; words[last-1]=42;
                let (answer,queue,port,_) = example::<DUMMY>(local,seed,words,&bits,false);
                let observed:Vec<_> = queue.calls.iter().map(|call| call.channel).collect();
                assert_eq!(observed,port.calls);
                let key=queue.calls.iter().map(|call| format!("{:?}/{}/{}",call.channel,call.context,call.session))
                    .collect::<Vec<_>>().join(",");
                let pair=hist.entry(key).or_default();
                let weight=local_weight*seed_weight;
                pair.0+=weight;
                if answer { pair.1+=weight; }
            }
        }
    }
    for (key,(weight,votes)) in hist {
        println!("{}|{}|{}|{}|{}",n,u8::from(DUMMY),weight,votes,key);
    }
}
fn main(){
    for n in [0,4,6] {population::<false>(n);population::<true>(n);}
}
