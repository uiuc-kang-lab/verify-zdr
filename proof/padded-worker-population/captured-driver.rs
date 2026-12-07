#[path="driver.rs"] mod driver;
use driver::{Driver, Observer, Reply, Transcript, observe};
use std::io::Read;

struct Reader { events: Vec<(usize,usize,Vec<u8>,bool)> }
impl Observer for Reader {
    fn choose(&self) -> Option<(usize,usize)> {
        let n = self.events.len();
        match n {
            0..=8 => Some((n%3, 1<<20)),
            9 => Some((0,11)),
            10 => Some((1+usize::from(self.events[9].2[10]&1), 11)),
            11 => Some((3-self.events[10].0, 11)),
            12..=14 => Some((n-12, 1<<20)),
            15..=17 => Some((17-n, 61474)),
            18..=20 => Some((n-18, 1)),
            _ => None,
        }
    }
    fn record(&mut self,address:usize,budget:usize,reply:Reply) {
        let Reply::Bytes(bytes, short) = reply else {panic!("unexpected phase")};
        self.events.push((address,budget,bytes.to_vec(),short));
    }
    fn vote(&self)->bool { self.events.len()==21 }
}

fn main() {
    let mut input=std::io::stdin().lock();
    let mut captured = Vec::new();
    for _ in 0..3 {
        let mut phases=Vec::new();
        for _ in 0..5 {
            let mut header=[0;4];input.read_exact(&mut header).unwrap();
            let n=u32::from_be_bytes(header) as usize;
            assert!(n<1<<20);
            let mut frame=header.to_vec();frame.resize(4+n,0);
            input.read_exact(&mut frame[4..]).unwrap();
            phases.push(frame);
        }
        captured.push(phases);
    }
    assert_eq!(input.read(&mut [0u8]).unwrap(),0);
    let views:Vec<_>=captured.iter().map(|p|Transcript {
        offer:Some(&p[0]),first:Some(&p[1]),second:Some(&p[2]),traffic:Some((Some(&p[3]),Some(&p[4])))
    }).collect();
    let mut reader=Reader{events:Vec::new()};let mut d=Driver::new(&views);
    assert!(observe(&mut d,&mut reader,40));
    let mut phase=[0;3];let mut offset=[0;3];
    for (i,budget,bytes,short) in reader.events {
        let source=&captured[i][phase[i]][offset[i]..];
        let n=budget.min(source.len());
        assert_eq!(bytes,source[..n]);assert_eq!(short,n<budget);
        if short {phase[i]+=1;offset[i]=0;} else {offset[i]+=n;}
    }
    assert_eq!(phase,[5;3]);assert_eq!(offset,[0;3]);
    println!("3 locally signed TCP sessions, 5 phases each, 21 addressed reads");
}
