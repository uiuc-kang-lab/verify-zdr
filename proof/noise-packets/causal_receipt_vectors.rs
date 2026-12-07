// Independent materialized byte streams for interleaved release, poll and stop.
use causal_receipt_driver::{Driver,Status};
use finite_receipt_program::{Entry,Node,Program,Read,guess};
use receipt_observer::Released;
use std::collections::{BTreeMap,BTreeSet};

#[derive(Clone,Copy)]
struct Event { lane:(u64,bool), receipt:bool, variant:usize }
const DATA:&[&[u8]]=&[&[],&[0x01],&[0xaa,0x01,0x55],&[0x03;25]];
const FRAMES:&[&[u8]]=&[&[],&[1,2,3],&[0,0,0,32,0xdb,0xa5],&[0x31;36]];
impl Event {
    fn released(self)->Released<'static>{
        let (session,reverse)=self.lane;
        if self.receipt {Released::Receipt{session,reverse,frame:FRAMES[self.variant]}}
        else {Released::Request{session,reverse,counter:[7;8],raw:DATA[self.variant],frame:&[0xff]}}
    }
}
fn material(events:&[Event],lane:(u64,bool),cut:u64)->Vec<u8>{
    let first=events.iter().find(|e| e.lane==lane && !e.receipt);
    let Some(first)=first else {return vec![];};
    let raw=DATA[first.variant];
    let mut bytes=(raw.len() as u32).to_be_bytes().to_vec();bytes.extend(raw);
    if let Some(e)=events.iter().find(|e| e.lane==lane && e.receipt) {
        bytes.extend(32u32.to_be_bytes());bytes.extend(FRAMES[e.variant].iter().skip(4).take(32));
    }
    bytes.truncate(cut as usize);bytes
}
#[derive(PartialEq,Eq,Debug,Clone,Copy)]
enum Observation {Wait,Advanced,Done(bool)}
#[derive(Default)]
struct Reference {
    events:Vec<Event>,closed:BTreeSet<(u64,bool)>,ended:bool,pc:usize,used:usize,cursors:BTreeMap<(u64,bool),(u64,u64)>,
}
impl Reference {
    fn step(&mut self,p:&Program,max:usize)->Observation{
        let op=match p.code.get(self.pc) {None=>return Observation::Done(p.fallback),
            Some(Node::Halt(x))=>return Observation::Done(*x),Some(Node::Read(x))=>x};
        if self.used>=max.min(p.budget).min(op.poll_before){return Observation::Done(p.fallback);}
        let l=(op.session,op.reverse);let (start,cut)=*self.cursors.get(&l).unwrap_or(&(0,op.first_cut));
        let bytes=material(&self.events,l,cut);
        let slice=bytes.get(start as usize..).unwrap_or(&[]);
        let n=slice.len().min(op.limit as usize) as u64;
        // Compute the two future phase presences separately from the driver's storage.
        let request=self.events.iter().any(|e| e.lane==l && !e.receipt);
        let receipt=self.events.iter().any(|e| e.lane==l && e.receipt);
        if !self.ended && !self.closed.contains(&l) && !(request && receipt)
            && n<op.limit && start+n<cut {return Observation::Wait;}
        let v=if op.offset<n {Some(slice[op.offset as usize])} else {None};
        self.cursors.insert(l,(start+n,cut));self.pc=if v==op.expected {op.yes} else {op.no};
        self.used+=1;Observation::Advanced
    }
}
fn seen(s:Status)->Observation{match s{Status::Wait=>Observation::Wait,Status::Advanced=>Observation::Advanced,
    Status::Done(b)=>Observation::Done(b)}}
fn duplicate<'a>(p:&Program<'a>)->Program<'a>{
    Program{code:p.code,start:p.start,budget:p.budget,fallback:p.fallback}
}
fn rng(s:&mut u64)->u64{*s=s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);*s>>32}
fn probe(session:u64,reverse:bool)->Read{
    Read{session,reverse,limit:1,offset:0,expected:None,first_cut:1,poll_before:4,yes:1,no:2}
}
fn main(){
    let code=[Node::Read(probe(0,false)),Node::Halt(true),Node::Halt(false)];
    let p=Program{code:&code,start:0,budget:1,fallback:false};
    let mut stopped=Driver::new(duplicate(&p),1);let mut later=Driver::new(duplicate(&p),1);
    assert_eq!(seen(stopped.poll()),Observation::Wait);assert_eq!(seen(later.poll()),Observation::Wait);
    assert!(stopped.finish());
    assert!(later.publish(Event{lane:(0,false),receipt:false,variant:3}.released()));
    assert_eq!(seen(later.poll()),Observation::Advanced);assert_eq!(seen(later.poll()),Observation::Done(false));
    assert!(!later.finish());
    let mut rnd=963125u64;
    let (mut waits,mut advances,mut early,mut rejects,mut revisits,mut cases)=(0,0,0,0,0,0);
    for i in 0..8192 {
        let mut code=Vec::new();
        for _ in 0..5 {
            let n=rng(&mut rnd);code.push(Node::Read(Read{session:n%2,reverse:(n&4)!=0,
                limit:if n%8==0 {u64::MAX} else {(n>>4)%19},offset:(n>>9)%10,
                expected:if n%3==0 {Some((n>>11) as u8)}else{None},
                first_cut:if n%16==0 {u64::MAX} else {(n>>7)%29},poll_before:((n>>20)%9) as usize,
                yes:((n>>12)%8) as usize,no:((n>>17)%8) as usize}));
        }
        code.extend([Node::Halt(true),Node::Halt(false)]);
        let p=Program{code:&code,start:i%6,budget:i%11,fallback:i%3==0};
        let max=i%8;let mut d=Driver::new(duplicate(&p),max);
        let mut r=Reference{pc:p.start,..Reference::default()};let mut returned=None;
        for j in 0..35 {
            let n=rng(&mut rnd);let l=(n%2,(n&2)!=0);
            match n%7 {
              0=>{d.close_lane(l.0,l.1);r.closed.insert(l);}
              1..=3=>{
                let ev=Event{lane:l,receipt:n&8!=0,variant:((n>>8)%4) as usize};
                let ok=!r.ended && !r.closed.contains(&l);
                assert_eq!(d.publish(ev.released()),ok);if ok {r.events.push(ev)} else {rejects+=1}
              }
              4 if j>19 && i%4==0=>{d.end_releases();r.ended=true;}
              _=>{
                let old=r.cursors.len();let expect=r.step(&p,max);
                assert_eq!(seen(d.poll()),expect);
                match expect {Observation::Wait=>waits+=1,Observation::Advanced=>{advances+=1;if old==r.cursors.len(){revisits+=1;}},
                    Observation::Done(b)=>{if !r.ended{early+=1;}if let Some(prev)=returned {assert_eq!(prev,b);}returned=Some(b);}}
              }
            }
        }
        let released:Vec<_>=r.events.iter().map(|e|e.released()).collect();
        let mut scratch=vec![Entry::default();p.budget.min(max)];
        let expected=guess(&released,&p,max,&mut scratch,false);
        r.ended=true;let ref_answer=loop {if let Observation::Done(b)=r.step(&p,max){break b;}};
        assert_eq!(expected,ref_answer);assert_eq!(d.finish(),expected);if let Some(prev)=returned{assert_eq!(prev,expected);}
        cases+=1;
    }
    println!("{{\"cases\":{cases},\"waits\":{waits},\"advanced\":{advances},\"early_done\":{early},\"rejected_late_releases\":{rejects},\"revisits\":{revisits},\"indistinguishable_prefix_outcomes\":[true,false]}}");
}
