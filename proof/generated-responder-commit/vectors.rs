// The only fixture inputs are public seed recipes and an owner number.
extern crate confined_boundary as core_proof;
use core_proof::{
    bounded::{Lane,Outcome}, common_driver::Driver, cursor::Input, generated_commit::{self,Result,Writer},
    generated_flight::{generate,paired}, noise_nk::{self,Primitives as _}, observer::Route,
    online_prefix::Band, ring_driver::ByteGate,
};
use snow::{
    params::{CipherChoice,DHChoice,HashChoice}, resolvers::{CryptoResolver,DefaultResolver},
    types::{Cipher,Dh,Hash,Random},
};
use vstd::prelude::Ghost;
mod memory;
mod noise;

#[derive(Clone)]
struct Fixed([u8;32]);
impl Random for Fixed {
    fn try_fill_bytes(&mut self,dst:&mut[u8])->std::result::Result<(),snow::Error> {
        assert_eq!(dst.len(),32);
        dst.copy_from_slice(&self.0);
        Ok(())
    }
}
impl CryptoResolver for Fixed {
    fn resolve_rng(&self)->Option<Box<dyn Random>>{Some(Box::new(self.clone()))}
    fn resolve_dh(&self,n:&DHChoice)->Option<Box<dyn Dh>>{DefaultResolver.resolve_dh(n)}
    fn resolve_hash(&self,n:&HashChoice)->Option<Box<dyn Hash>>{DefaultResolver.resolve_hash(n)}
    fn resolve_cipher(&self,n:&CipherChoice)->Option<Box<dyn Cipher>>{DefaultResolver.resolve_cipher(n)}
}
fn engine(seed:[u8;32])->noise::Primitives{noise::Primitives::new(Box::new(Fixed(seed))).unwrap()}
fn unhex(s:&str)->[u8;32] {
    std::array::from_fn(|i|u8::from_str_radix(&s[i*2..i*2+2],16).unwrap())
}
fn hex(s:&[u8])->String{s.iter().map(|b|format!("{b:02x}")).collect()}
fn table(dest:u8,groups:&[usize])->Driver {
    let levels=groups.iter().enumerate().map(|(i,n)|vec![Band{child:i+1,width:1,
        token:(1<<25)|(1<<22)|((dest as u32)<<16)|(*n as u32),terminal:false,present:*n!=0}]).collect();
    Driver{levels,bound:1,total:1}
}
fn issue(lane:&mut Lane,r:Route,n:usize){
    assert!(matches!(lane.apply(&Input::Issue(r,n),&mut [],Ghost::assume_new()).0,Outcome::Accepted));
}
fn main(){
    let args:Vec<_>=std::env::args().skip(1).collect();
    let [a,s,e,b,alternative]=std::array::from_fn(|i|unhex(&args[i]));
    let dest:u8=args[5].parse().unwrap();
    let r=Route{id:dest as usize,to_service:false};
    let mut p=engine(a);
    let key=p.import(&s);
    let public=p.public(&key);
    let mut first=[0;48];
    noise_nk::initiate(p,&public,&b,&mut first).unwrap();
    let mut actual=[0;48];
    let (made,channel)=paired(&mut engine(a),engine(e),&s,&e,&b,&first,r,&mut actual,&mut Ghost::assume_new());
    assert!(channel.is_some());
    assert!(generate(&mut engine(a),&s,&e,&b,&first[..47],r).is_none());
    let make=|ephemeral|generate(&mut engine(a),&s,ephemeral,&b,&first,r).unwrap();
    let original=[&[0,0,0,48][..],&actual].concat();
    assert_eq!(made.unwrap().fragment(52),original);
    let changed=make(&alternative).fragment(52);
    assert_eq!(&changed[..4],&original[..4]);
    assert_ne!(changed,original);
    let loss:Vec<_>=(0..=52).map(|k|u8::from(changed[..k]!=original[..k])).collect();
    let mixed_weight:u32=loss.iter().enumerate().map(|(k,x)| (if k==4{5}else if k==52{7}else{0}) * *x as u32).sum();
    assert_eq!(mixed_weight,7);
    let group=[2,2,13,35];
    let plan=table(dest,&group);
    let setup=generated_commit::Setup::new(&plan,s,e,b,r,dest,0);
    let open=ByteGate::new(255,false,false);
    let mut writer=match setup.receive(&mut engine(a),&open,&first){generated_commit::Start::Live(w)=>w,_=>panic!("unavailable")};
    let mut lane=Lane::new(r,vec![0;52]);
    let stopped=ByteGate::new(0,false,true);
    assert_eq!(writer.tick(&mut lane,&stopped,true,Ghost::assume_new()),Result::Stopped);
    let mut buf=[0;52];let mut offset=0;let mut readback=Vec::new();
    for n in group {
        // Fresh rule for each return; this loop tests all pieces, separately from the cut below.
        let mut gate=ByteGate::new(255,false,false);
        assert_eq!(writer.tick(&mut lane,&gate,false,Ghost::assume_new()),Result::Committed(n));
        issue(&mut lane,r,n);
        assert!(generated_commit::read(&writer,&mut lane,&mut gate,n,&mut buf,
            Ghost::assume_new(),Ghost::assume_new(),Ghost::assume_new()));
        assert_eq!(&buf[..n],&original[offset..offset+n]);
        readback.extend_from_slice(&buf[..n]);offset+=n;
    }
    let gate=ByteGate::new(0,false,false);
    assert_eq!(writer.tick(&mut lane,&gate,false,Ghost::assume_new()),Result::Finished);
    // NoRoom after first half header. Drain and retry under a different flip without consuming a third code.
    let plan=table(dest,&[2,2,0]);let mut lane=Lane::new(r,vec![0;2]);
    let mut writer=Writer::enroll(&plan,make(&e),dest,0).unwrap();
    assert_eq!(writer.tick(&mut lane,&gate,false,Ghost::assume_new()),Result::Committed(2));
    assert_eq!(writer.tick(&mut lane,&gate,false,Ghost::assume_new()),Result::Full);
    issue(&mut lane,r,2);
    let mut cut=ByteGate::new(0,false,false);
    assert!(generated_commit::read(&writer,&mut lane,&mut cut,2,&mut buf,Ghost::assume_new(),Ghost::assume_new(),Ghost::assume_new()));
    assert_eq!(writer.tick(&mut lane,&cut,true,Ghost::assume_new()),Result::Stopped);
    assert_eq!(writer.tick(&mut lane,&gate,true,Ghost::assume_new()),Result::Committed(2));
    assert_eq!(writer.tick(&mut lane,&gate,false,Ghost::assume_new()),Result::Exhausted);
    let wrong=table(if dest==1{3}else{1},&[4]);
    let mut w=Writer::enroll(&wrong,make(&e),dest,0).unwrap();
    assert_eq!(w.tick(&mut lane,&gate,false,Ghost::assume_new()),Result::Unsupported);
    let mut shut=Lane::new(r,vec![0;2]);
    assert!(matches!(shut.apply(&Input::Shut(r),&mut [],Ghost::assume_new()).0,Outcome::Accepted));
    let mut w=Writer::enroll(&plan,make(&e),dest,0).unwrap();
    assert_eq!(w.tick(&mut shut,&gate,false,Ghost::assume_new()),Result::Closed);
    let no_draw=Driver{total:3,..table(dest,&[4])};
    assert!(Writer::enroll(&no_draw,make(&e),dest,u32::MAX).is_none());
    println!("first {}",hex(&[&[0,0,0,48][..],&first].concat()));
    println!("returned {}",hex(&readback));
    println!("changed {}",hex(&changed));
    println!("charges {}",hex(&loss));
}
