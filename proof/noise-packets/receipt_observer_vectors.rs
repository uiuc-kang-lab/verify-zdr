// Independent byte-vector oracle for the verified, allocation-free public tester.
use receipt_observer::{byte_at, guess, select, Config, Probe, Released};

fn visible(outputs: &[Released<'_>], session: u64, reverse: bool, written: u64, limit: u64) -> Vec<u8> {
    let request = outputs.iter().find_map(|v| match v {
        Released::Request { session: id, reverse: dir, raw, .. } if *id == session && *dir == reverse => Some(*raw),
        _ => None,
    });
    let receipt = outputs.iter().find_map(|v| match v {
        Released::Receipt { session: id, reverse: dir, frame } if *id == session && *dir == reverse => Some(*frame),
        _ => None,
    });
    let mut stream = Vec::new();
    if let Some(raw) = request {
        stream.extend((raw.len() as u32).to_be_bytes());
        stream.extend(raw);
        if let Some(frame) = receipt {
            stream.extend(32u32.to_be_bytes());
            stream.extend(frame.iter().skip(4).take(32));
        }
    }
    stream.truncate(usize::try_from(written.min(limit)).unwrap_or(usize::MAX));
    stream
}

fn accepts(outputs: &[Released<'_>], p: &Probe, reverse: bool, written: u64) -> bool {
    let stream = visible(outputs, p.session, reverse, written, p.limit);
    usize::try_from(p.offset).ok().and_then(|i| stream.get(i)).copied() == Some(p.value)
}

fn request(session: u64, reverse: bool, raw: &[u8]) -> Released<'_> {
    Released::Request {session, reverse, raw, counter: [91; 8], frame: &[9,8,7]}
}

fn main() {
    let mut byte_checks = 0u64;
    let mut normal = [0u64; 2];
    let mut routes = [0u64; 2];
    let mut complement_checks = 0u64;
    let base: Vec<u8> = (0..1025).map(|n| (n * 37 + 5) as u8).collect();
    let digest: Vec<u8> = (0..41).map(|n| (n * 11 + 12) as u8).collect();
    let mut absent_checks = 0u64;
    for n in [0usize,1,17,255,256,1025] {
        for m in [0usize,1,3,4,5,35,36,41] {
            for layout in 0..4 {
                let mut outputs = vec![
                    request(77,false,&[1,2,3]), request(3,true,&[21]), request(4,true,&[31,41]),
                    Released::Receipt {session:4,reverse:true,frame:&digest},
                ];
                if layout!=2 {outputs.push(Released::Receipt {session:7,reverse:false,frame:&digest[..m]});}
                if layout!=3 {outputs.push(request(7,false,&base[..n]));}
                if layout==1 {
                    outputs.push(request(7,false,&[99]));
                    outputs.push(Released::Receipt {session:7,reverse:false,frame:&[4,3,2,1,240]});
                }
                let pivot = 4+n as u64;
                let mut offsets = vec![0,1,2,3,4,pivot-1,u64::MAX];
                offsets.extend(pivot..=pivot+38);
                let first = select(&outputs,7,false);
                for offset in offsets {
                    let bound = offset.saturating_add(1);
                    for (written,limit) in [(0,u64::MAX),(offset,u64::MAX),(bound,u64::MAX),
                          (u64::MAX,offset),(u64::MAX,bound),(u64::MAX,u64::MAX)] {
                        let expected = visible(&outputs,7,false,written,limit);
                        let value = usize::try_from(offset).ok().and_then(|i| expected.get(i)).copied();
                        assert_eq!(byte_at(&first,written,limit,offset), value);
                        byte_checks += 1;
                        absent_checks += u64::from(value.is_none());
                        for needle in [value.unwrap_or(0),!value.unwrap_or(0)] {
                            let c = Config {
                                first: Probe{session:7,offset,limit,value:needle},
                                on_hit: Probe{session:3,offset:4,limit:5,value:21},
                                on_miss: Probe{session:4,offset:4,limit:5,value:1},
                                first_written:written,second_written:5,
                            };
                            let hit=accepts(&outputs,&c.first,false,written);
                            let answer=accepts(&outputs,if hit {&c.on_hit} else {&c.on_miss},true,c.second_written);
                            assert_eq!(guess(&outputs,&c,false),answer);
                            assert_eq!(guess(&outputs,&c,true),!answer);
                            routes[usize::from(hit)] += 1;
                            normal[usize::from(answer)] += 1;
                            complement_checks += 1;
                        }
                    }
                }
            }
        }
    }
    assert!(normal.iter().chain(&routes).all(|&n| n>0));
    println!("{{\"byte_comparisons\":{byte_checks},\"absent_bytes\":{absent_checks},\"guesses\":{},\
        \"complements\":{complement_checks},\"hit\":{},\"miss\":{},\"true\":{},\"false\":{}}}",
        normal[0]+normal[1],routes[1],routes[0],normal[1],normal[0]);
}
