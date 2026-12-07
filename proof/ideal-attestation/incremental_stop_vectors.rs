// Supply ordinary typed public records to both monitors. Read the next record only if open.
use std::{env,io::{self,BufRead}};
use stop::{incremental_stop as fast,stop_cost::Work,stopped_public_observer::{Item,Matches,Selection,Transfer,Watch}};

fn counts(w:&Work)->[u64;7] { [w.compile,w.checks,w.views,w.visits,w.bytes,w.arrivals,w.votes] }

fn main(){
    let args:Vec<_>=env::args().skip(1).collect();
    let k=args[0].parse().unwrap();let p=args[1].parse().unwrap();let d=args[2].parse().unwrap();
    let occurrence=args[3].parse().unwrap();let first=if args[4]=="-"{None}else{Some(u8::from_str_radix(&args[4],16).unwrap())};
    let end:usize=args[5].parse().unwrap();let flip=args[6]=="1";
    let mut online=fast::Monitor::new(k,p,d,occurrence,first,flip);
    let mut watch=Watch::new(Selection{kind:k,phase:p,destination:d,occurrence,first},Matches);
    let mut lines=io::stdin().lock().lines();let mut seen=Vec::new();
    while !online.done(){
        let Some(line)=lines.next() else {break};
        let line=line.unwrap();let fields:Vec<_>=line.split('\t').collect();
        assert_eq!(fields.len(),5);assert_eq!(fields[4].len()%2,0);
        let make=||Item{token:Transfer{kind:fields[0].parse().unwrap(),phase:fields[1].parse().unwrap(),
            source:fields[2].parse().unwrap(),destination:fields[3].parse().unwrap(),bytes:fields[4].as_bytes().chunks_exact(2)
                .map(|ch|u8::from_str_radix(std::str::from_utf8(ch).unwrap(),16).unwrap()).collect()},terminal:seen.len()+1==end};
        let item=make();online.observe(&item);watch.observe(make());seen.push(item);
        let (h,r,t)=watch.results();assert_eq!(h.len(),seen.len());assert_eq!(online.done(),r||t);
    }
    let a=online.finish();let (h,r,t)=watch.results();
    let (b,old)=fast::compare(&seen,k,p,d,occurrence,first,flip);
    for v in [&a,&b,&old]{assert_eq!((v.n,v.rule,v.terminal,v.bit),(h.len(),r,t,r^flip));}
    assert_eq!(counts(&a.work),counts(&b.work));
    print!("{} {} {} {}",a.n,a.rule,a.terminal,a.bit);
    for v in counts(&a.work).into_iter().chain(counts(&old.work)){print!(" {v}");}
    println!();
}
