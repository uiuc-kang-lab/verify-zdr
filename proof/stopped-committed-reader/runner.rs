use alloc::collections::BTreeMap;
use std::io::{self,BufRead};
use committed_reader::cursor::{Input,Reader,Result as Seen};
use committed_reader::multiplexed_session_relay::Relay;
use committed_reader::observer::Route;
extern crate alloc;

fn unhex(s:&str)->Vec<u8>{
    assert_eq!(s.len()%2,0);
    (0..s.len()).step_by(2).map(|i|u8::from_str_radix(&s[i..i+2],16).unwrap()).collect()
}
fn render(b:&[u8])->String {b.iter().map(|x|format!("{x:02x}")).collect()}

fn main(){
    let args:Vec<_>=std::env::args().collect();
    let limit=args[1].parse::<usize>().unwrap();
    let trigger=args[2].parse::<i32>().unwrap();
    let passive=args[3]=="passive";
    let mut fifo=Relay::new();
    let mut rooms:Vec<_>=(0..2).flat_map(|id|[false,true].map(|d|Reader::new(Route{id,to_service:d}))).collect();
    let mut pending=BTreeMap::<(usize,u8),usize>::new();
    let mut lines=io::stdin().lock().lines();
    let mut events=0;
    let mut stopped=false;
    while events<limit && !stopped {
        let Some(line)=lines.next() else{break};
        let line=line.unwrap();
        let f:Vec<_>=line.split_whitespace().collect();
        let id=f[1].parse::<usize>().unwrap();
        let dir=f[2].parse::<u8>().unwrap();
        assert!(id<2 && dir<2);
        let key=(id,dir);
        let r=Route{id,to_service:dir!=0};
        let mut delivered=None;
        let (input,record)=match f[0] {
            "commit"=>{
                let bytes=unhex(f[4]);
                let n=fifo.send(id,r.to_service,&bytes,f[3].parse().unwrap());
                if n==0 {continue;}
                (Input::Commit(r,bytes[..n].to_vec()),format!("commit {id} {dir} {}",render(&bytes[..n])))
            },
            "issue"=>{
                let n=f[3].parse::<usize>().unwrap();
                assert!(n>0 && pending.insert(key,n).is_none());
                (Input::Issue(r,n),format!("issue {id} {dir} {n}"))
            },
            "try"=>{
                let mut dst=vec![0xa5;pending[&key]];
                let budget=f[3].parse::<usize>().unwrap();
                let n=fifo.receive(id,r.to_service,&mut dst,budget);
                assert!(dst[n..].iter().all(|&b|b==0xa5));
                if n==0 {continue;}
                pending.remove(&key);
                let actual=dst[..n].to_vec();
                delivered=Some(actual.clone());
                (Input::Read(r,n),format!("read {id} {dir} {}",render(&actual)))
            },
            "shut"=>(Input::Shut(r),format!("shut {id} {dir}")),
            "eof"=>{
                // This is an externally reported, qualified positive-demand EOF.
                assert!(pending.remove(&key).is_some());
                (Input::Eof(r),format!("eof {id} {dir}"))
            },
            _=>panic!("unrecognized input")
        };
        for (k,c) in rooms.iter_mut().enumerate() {
            let observed=c.apply(&input);
            if k!=2*id+dir as usize {
                assert!(matches!(observed,Seen::Foreign));
            }else{
                match (observed,&delivered) {
                    (Seen::Data(v),Some(b))=>assert_eq!(&v,b),
                    (Seen::Acknowledged,None)=>{},
                    _=>panic!("a qualified completion was not reconstructed")
                }
            }
        }
        // The passive interface cannot stop on a commit, issue, or foreign return.
        if !passive || (id==0 && dir==0 && (delivered.is_some() || f[0]=="eof")) {
            println!("{record}");
            events+=1;
            stopped=delivered.is_some_and(|b|b.iter().any(|&x|x as i32==trigger));
        }
    }
}
