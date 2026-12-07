// Replay already decoded public archive tokens with the original Watch and the compiled lift.
use std::{env,io::{self,BufRead}};
use stop::{stop_cost,stopped_public_observer::{Item,Matches,Selection,Transfer,Watch}};

fn main(){
    let a:Vec<_>=env::args().skip(1).collect();
    let k=a[0].parse().unwrap();let p=a[1].parse().unwrap();let d=a[2].parse().unwrap();
    let n=a[3].parse().unwrap();let first=if a[4]=="-"{None}else{Some(u8::from_str_radix(&a[4],16).unwrap())};
    let end:usize=a[5].parse().unwrap();let flip=a[6]=="1";
    let mut data=Vec::new();let mut watch=Watch::new(Selection{kind:k,phase:p,destination:d,occurrence:n,first},Matches);
    for (i,line) in io::stdin().lock().lines().enumerate(){
        let line=line.unwrap();let row:Vec<_>=line.split('\t').collect();
        let make=||Item{token:Transfer{kind:row[0].parse().unwrap(),phase:row[1].parse().unwrap(),
            source:row[2].parse().unwrap(),destination:row[3].parse().unwrap(),bytes:row[4].as_bytes().chunks_exact(2)
                .map(|ch|u8::from_str_radix(std::str::from_utf8(ch).unwrap(),16).unwrap()).collect()},terminal:i+1==end};
        data.push(make());watch.observe(make());
    }
    let a=stop_cost::lifted(&data,k,p,d,n,first,flip);
    let (h,r,t)=watch.results();assert_eq!((a.n,a.rule,a.terminal,a.bit),(h.len(),r,t,r^flip));
    let w=a.work;
    println!("{} {} {} {} {} {} {} {} {} {} {}",a.n,a.rule,a.terminal,a.bit,w.compile,w.checks,w.views,w.visits,w.bytes,w.arrivals,w.votes);
}
