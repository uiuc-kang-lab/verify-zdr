use std::io::{self,BufRead};
use full_socket::bounded::{Lane,Outcome};
use full_socket::cursor::Input;
use full_socket::literal_decoder::ByteStop;
use full_socket::observer::Route;
use full_socket::stopped_public_observer::{Item,Transfer};
use full_socket::ring_capacity::{try_one,Attempt,Space};
use full_socket::ring_driver::{run,Gate,Retained,ByteGate};
use vstd::prelude::Ghost;

fn native(name:&str)->Vec<u8> {
    if name=="eof"{return vec![];}
    (0..name.len()).step_by(2).map(|i|u8::from_str_radix(&name[i..i+2],16).unwrap()).collect()
}
fn hex(bytes:&[u8])->String {
    if bytes.is_empty(){return "eof".into();}
    bytes.iter().map(|b|format!("{b:02x}")).collect()
}
fn lanes(cap:usize)->Vec<Lane>{
    (0..4).map(|i|Lane::new(Route{id:i/2,to_service:i%2!=0},vec![0xce;cap])).collect()
}
fn notice_plan(pieces:&[Vec<u8>],owner:Route)->Vec<Input>{
    let foreign=Route{id:1,to_service:true};
    let mut plan=Vec::new();let mut offset=0;
    plan.push(Input::Commit(foreign,vec![8,9,10]));
    for part in pieces {
        let demand=if offset<4{4-offset}else{52-offset};
        plan.push(Input::Issue(owner,demand));
        if part.is_empty(){
            plan.push(Input::Shut(owner));plan.push(Input::Eof(owner));
        }else{
            plan.push(Input::Commit(owner,part.clone()));
            plan.push(Input::Read(owner,part.len()));offset+=part.len();
        }
        if plan.iter().filter(|n|matches!(n,Input::Read(r,_) if r.id==1)).count()==0{
            plan.push(Input::Issue(foreign,2));plan.push(Input::Read(foreign,2));
        }
    }
    if pieces.last().is_none_or(|p|!p.is_empty()) && offset<52{
        plan.push(Input::Issue(owner,if offset<4{4-offset}else{52-offset}));
    }
    plan
}
fn errors(r:Route){
    let mut lane=Lane::new(r,vec![0;2]);let mut out=vec![0x3c;2];
    let mut attempt=|i:Input,buf:&mut[u8]|try_one(&mut lane,&i,buf,Ghost::assume_new());
    assert!(matches!(attempt(Input::Commit(r,vec![1,2]),&mut out),Attempt::Forward(Outcome::Accepted,2)));
    assert!(matches!(attempt(Input::Commit(r,vec![3]),&mut out),Attempt::Resource(Space::Full)));
    assert!(matches!(attempt(Input::Issue(r,2),&mut out),Attempt::Forward(Outcome::Accepted,0)));
    assert!(matches!(attempt(Input::Read(r,2),&mut out[..1]),Attempt::Resource(Space::ShortOutput)));
    assert_eq!(out,[0x3c;2]);
    assert!(matches!(attempt(Input::Read(r,2),&mut out),Attempt::Forward(Outcome::Returned(2),2)));
    assert_eq!(out,[1,2]);
    let mut bank=lanes(1);
    let future=[Input::Commit(r,vec![1,2,3])];
    let mut already=Retained::new(ByteStop{limit:0,at:usize::MAX,offset:0,byte:0});
    let z=run(&mut bank,&future,&mut out,&mut already,r,Ghost::assume_new(),Ghost::assume_new(),Ghost::assume_new(),Ghost::assume_new());
    assert_eq!((z.taken,z.copies),(0,0));
    let mut gate=ByteGate::new(0x39,false,false);
    let path=[Input::Commit(r,vec![0x39]),Input::Issue(r,1),Input::Read(r,1),Input::Commit(r,vec![1,2,3])];
    let z=run(&mut bank,&path,&mut out,&mut gate,r,Ghost::assume_new(),Ghost::assume_new(),Ghost::assume_new(),Ghost::assume_new());
    assert_eq!((z.taken,z.copies,gate.done()),(3,2,true));
    for terminal in [false,true] {
        let previous=vec![Item{token:Transfer{kind:1,phase:0,source:1,destination:2,bytes:vec![7]},terminal}];
        let mut carry=Retained::resume(ByteStop{limit:2,at:usize::MAX,offset:0,byte:0},&previous);
        let mut fresh=lanes(1);
        let z=run(&mut fresh,&path,&mut out,&mut carry,r,Ghost::assume_new(),Ghost::assume_new(),Ghost::assume_new(),Ghost::assume_new());
        assert_eq!(carry.items()[0].token.bytes,[7]);
        assert_eq!(carry.items()[0].terminal,terminal);
        if terminal {assert_eq!((z.taken,z.copies,carry.items().len()),(0,0,1));}
        else {assert_eq!((z.taken,z.copies,carry.items().len()),(3,2,2));}
    }
}
fn main(){
    let r=Route{id:0,to_service:false};errors(r);
    for line in io::stdin().lock().lines(){
        let line=line.unwrap();let mut fields=line.split_whitespace();
        let limit:usize=fields.next().unwrap().parse().unwrap();
        let pieces:Vec<_>=fields.map(native).collect();let plan=notice_plan(&pieces,r);
        let mut bank=lanes(4);let mut scratch=[0x7e;4];
        let mut gate=Retained::new(ByteStop{limit,at:usize::MAX,offset:0,byte:0});
        let z=run(&mut bank,&plan,&mut scratch,&mut gate,r,Ghost::assume_new(),Ghost::assume_new(),Ghost::assume_new(),Ghost::assume_new());
        let emitted=gate.items().iter().map(|x|{
            assert_eq!((x.token.kind,x.token.phase,x.token.source,x.token.destination,x.terminal),(0,1,0,1,false));
            hex(&x.token.bytes)
        }).collect::<Vec<_>>().join(",");
        println!("{} {} {} {}",z.taken,z.copies,gate.done() as u8,if emitted.is_empty(){"-"}else{&emitted});
    }
}
