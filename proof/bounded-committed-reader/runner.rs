use bounded_reader::bounded::{dispatch,Lane,Outcome};
use bounded_reader::cursor::{Input, Reader, Result as Previous};
use bounded_reader::observer::Route;
use std::io::{self,BufRead};
use vstd::prelude::Ghost;

fn decode(s:&str)->Vec<u8> {
    if s=="-" {return vec![];}
    assert_eq!(s.len()%2,0);
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i+2],16).unwrap()).collect()
}
fn main() {
    let mut args=std::env::args().skip(1);
    let capacity:usize=args.next().unwrap().parse().unwrap();
    let mut lanes=Vec::new();
    let mut prior=Vec::new();
    for id in 0..2 {
        for to_service in [false,true] {
            let r=Route{id,to_service};
            lanes.push(Lane::new(r,vec![0xba;capacity]));
            prior.push(Reader::new(r));
        }
    }
    for line in io::stdin().lock().lines() {
        let s=line.unwrap();
        let mut fields=s.split_whitespace();
        let op=fields.next().unwrap();
        let lane:usize=fields.next().unwrap().parse().unwrap();
        let route=Route{id:lane/2,to_service:lane%2!=0};
        let arg=fields.next().unwrap();
        let output_len:usize=fields.next().unwrap().parse().unwrap();
        let apply_only=fields.next().is_some();
        let event=match op {
            "c"=>Input::Commit(route,decode(arg)),
            "i"=>Input::Issue(route,arg.parse().unwrap()),
            "r"=>Input::Read(route,arg.parse().unwrap()),
            "s"=>Input::Shut(route),
            "e"=>Input::Eof(route),
            _=>panic!("unknown notice"),
        };
        let mut out=vec![0xa5;output_len];
        let (kind,work)=if apply_only {
            lanes[lane].apply(&event,&mut out,Ghost::assume_new())
        } else {
            dispatch(&mut lanes,&event,&mut out,Ghost::assume_new(),Ghost::assume_new())
        };
        let (label,len)=match kind {
            Outcome::Invalid=>("invalid",0), Outcome::Foreign=>("foreign",0),
            Outcome::ShortOutput=>("short",0), Outcome::NoRoom=>("full",0),
            Outcome::Accepted=>{
                assert!(matches!(prior[lane].apply(&event),Previous::Acknowledged));
                ("ok",0)
            },
            Outcome::Returned(n)=>{
                let Previous::Data(bytes)=prior[lane].apply(&event) else {panic!("original reader rejected return")};
                assert_eq!(out[..n],bytes);
                ("data",n)
            },
        };
        assert!(out[len..].iter().all(|&x|x==0xa5));
        let hex:String=out[..len].iter().map(|x|format!("{x:02x}")).collect();
        println!("{label} {work} {hex}");
    }
}
