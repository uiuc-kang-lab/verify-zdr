use std::cell::RefCell;
use std::rc::Rc;
use confined_boundary::{effects,stream::{Checked,Raw,Step}};
use header_view::{writer::{self,Writer},cuts};

#[derive(Clone, Debug, PartialEq, Eq)]
enum Offer { Count(usize), Interrupted, Fail }
#[derive(Clone, Debug, PartialEq, Eq)]
struct Returned { offered:usize, reply:Offer, accepted:Vec<u8> }
#[derive(Default,Debug,PartialEq,Eq)]
struct Seen { calls:Vec<Returned>, flushes:usize }
struct Script { steps:Vec<Offer>, seen:Rc<RefCell<Seen>>, flush_ok:bool }
impl Raw for Script {
    fn read_once(&mut self,_:&mut[u8])->Step {panic!("unexpected read")}
    fn write_once(&mut self,bytes:&[u8])->Step {
        let mut seen=self.seen.borrow_mut();
        let answer=self.steps.get(seen.calls.len()).cloned().unwrap_or(Offer::Count(bytes.len()));
        let (step,n,reply)=match answer {
            Offer::Interrupted=>(Step::Interrupted,0,Offer::Interrupted),
            Offer::Fail=>(Step::Failed,0,Offer::Fail),
            Offer::Count(limit)=>{
                let n=limit.min(bytes.len());
                (Step::Progress(n),n,Offer::Count(n))
            },
        };
        seen.calls.push(Returned{offered:bytes.len(),reply,accepted:bytes[..n].to_vec()});
        step
    }
    fn flush_once(&mut self)->bool {self.seen.borrow_mut().flushes+=1;self.flush_ok}
}
fn frame(body:usize,steps:&[Offer],flush_ok:bool) {
    let ct=vec![0x71;body+25];
    let before=(body as u32+25).to_be_bytes();
    let one=Rc::new(RefCell::new(Seen::default()));
    let two=Rc::new(RefCell::new(Seen::default()));
    let make=|seen|Script{steps:steps.to_vec(),seen,flush_ok};
    let real=effects::write_frame(&mut Checked::new(make(one.clone())),&ct,61466).is_ok();
    let derived=writer::framed_write(&mut Writer::new(make(two.clone())),&ct,61466).is_ok();
    assert_eq!(real,derived);
    assert_eq!(*one.borrow(),*two.borrow());
    let mut pos=0;
    let mut wire=before.to_vec();wire.extend_from_slice(&ct);
    for call in &one.borrow().calls {
        assert_eq!(call.offered,if pos<4{4-pos}else{wire.len()-pos});
        let end=pos+call.accepted.len();
        assert_eq!(call.accepted,wire[pos..end]);
        pos=end;
    }
    if real{assert_eq!(pos,wire.len());assert_eq!(one.borrow().flushes,1);}
}
fn main(){
    for bits in 0u16..8192 {
        let encoded=header_view::law::generate(bits);
        assert_eq!(confined_boundary::records::inference_tokens(&encoded,16384,1),Some(1));
        assert_eq!(encoded.len(),231+bits as usize);
        assert!(std::str::from_utf8(&encoded[8..]).is_ok());
    }
    let mut runs=0;
    for n in [8,230,231,232,486,487,8422,16392,61440] {
        let scripted=[
            vec![],vec![Offer::Interrupted,Offer::Interrupted],
            vec![Offer::Count(3),Offer::Interrupted,Offer::Count(1),Offer::Count(2),Offer::Fail],
            vec![Offer::Count(4),Offer::Count(0)],vec![Offer::Count(4),Offer::Count(2),Offer::Interrupted],
        ];
        for s in scripted {frame(n,&s,true);runs+=1;}
        for k in 0..=4 {
            let s=if k==0 {vec![Offer::Fail]}else{vec![Offer::Interrupted,Offer::Count(k),Offer::Fail]};
            frame(n,&s,true);runs+=1;
        }
        frame(n,&[],false);runs+=1;
    }
    let mut checks=0;
    for n in 8u32..=61440 {
        for (lo,hi) in [(n,n),(n,n.saturating_add(1).min(61440)),(8,n),(n,61440)] {
            let lo_bytes=(lo+25).to_be_bytes();let hi_bytes=(hi+25).to_be_bytes();
            let common=lo_bytes.iter().zip(hi_bytes).take_while(|(l,h)|**l==*h).count();
            for k in 0..=4 {
                assert_eq!(cuts::forced(lo,hi,k),lo_bytes[..k.min(common)]);
                checks+=1;
            }
        }
    }
    println!("{runs} production/recorded writer pairs; {checks} public range/cut checks");
}
