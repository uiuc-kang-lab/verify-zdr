// Live, offline, fixed two-client example. The parent process supplies each suffix and
// the final native branch through stdin only after the program flushes its checkpoint.
use application_scheduler::{Event,Outcome,Position,PublicStep,Quota,Scheduled,Worker};
use application_scheduler::monitor::{Monitor,Public,UNSEEN};
use application_scheduler::queued::Queue;
use application_scheduler::queued::verdict::{advance,Advance,Slot};
use application_scheduler::application_frame::Transfer;
use application_scheduler::application_lane::{Digest,Side,Stage};
use application_scheduler::flight_sessions as ports;
use ports::{In,Out,Publication,SendResult,TrafficOracle};
use ports::first_read_pool::flight_stream::{
    Transfer as FirstTransfer,flight_history::{FirstFlight,HandshakeOracle,
        query_driver::{Action,Call,Command,Feedback,Input}},
};
use std::{cell::RefCell,io::{self,BufRead,Write},rc::Rc};
mod snow_traffic;
use snow_traffic::{Cofactor,Observations,SnowGame};
include!("inputs.rs");
include!("seeds.rs");

struct Sha;
impl Digest for Sha {fn digest(bytes:&[u8])->[u8;32]{snow_traffic::digest(bytes)}}

#[derive(Clone)]
struct Open {call:Call, input:Vec<u8>, result:Option<[u8;32]>,record:Option<Vec<u8>>}
type Calls=Rc<RefCell<Vec<Open>>>;
struct Game {inner:SnowGame,calls:Calls,observations:Observations}
impl HandshakeOracle for Game {
    type Reply=FirstFlight;
    fn first(&mut self,c:Call)->Option<FirstFlight>{self.inner.first(c)}
    fn respond(&mut self,c:Call,f:FirstFlight)->Option<FirstFlight>{self.inner.respond(c,f)}
}
impl TrafficOracle for Game {
    fn apply(&mut self,c:Call,input:In)->Out {
        let operand=match &input {In::ReceiveResponse(v)=>Some(v.clone()),_=>None};
        let out=self.inner.apply(c,input);
        if let Some(bytes)=operand {
            let result=match &out {Out::Receipt(d)=>Some(*d),Out::Silent=>None,_=>panic!()};
            self.calls.borrow_mut().push(Open{call:c,input:bytes,result,record:self.observations.last(c)});
        }
        out
    }
}
type Q=Quota<Game,Cofactor,Sha>;
type W=Worker<'static,Game,Cofactor,Sha>;
type S=Slot<'static,FirstFlight>;
// The handshake/window driver is the frozen queued-native-access fixture setup,
// with the genuine Snow game in place of its replay table.
include!("setup.rs");

struct Run {
    worker:W, queue:Queue<'static,FirstFlight>, clients:[S;2],
    calls:Calls, monitor:Monitor, active:[Option<usize>;2],
    phases:Vec<(u8,u8)>,message_count:usize, public_returns:[usize;2], votes:[Option<bool>;2],
}
impl Run {
    fn new()->Self {
        let (w,calls)=initial();
        Self{worker:w,queue:Queue::new(),clients:[S::new(0,FRAMES[0][3][4..].to_vec()),S::new(1,FRAMES[1][3][4..].to_vec())],
             calls,monitor:Monitor{current:None,slots:vec![UNSEEN;2]},active:[None,None],
             phases:vec![(0,0)],message_count:0,public_returns:[0;2],votes:[None,None]}
    }
    fn wire(&mut self,slot:usize) {
        let request=FRAMES[slot][2];
        let mut bytes=Vec::new();
        for size in [4,request.len()-4] {
            let Some(PublicStep::Application(Outcome::Bytes(part)))=self.worker.wire(slot,Event::Write(Transfer::Progress(size))) else {panic!()};
            bytes.extend(part);
        }
        assert_eq!(bytes,request);
        assert!(matches!(self.worker.wire(slot,Event::Flush(true)),Some(PublicStep::Application(Outcome::Applied(true)))));
        let frame=FRAMES[slot][3];
        let end=if slot==0 {frame.len()-1} else {frame.len()};
        for part in [&frame[..4],&frame[4..end]] {
            assert!(matches!(self.worker.wire(slot,Event::Read(Transfer::Progress(part))),Some(PublicStep::Application(Outcome::Applied(true)))));
        }
    }
    fn next(&mut self,msg:Public)->bool {
        let owner=self.monitor.current;
        let mut preview=Monitor{current:owner,slots:self.monitor.slots.clone()};
        let Some(m)=preview.feed(msg) else {return false;};
        let slot=owner.unwrap_or(0);
        let input=(m==2).then(|| (REQUEST.to_vec(),false));
        let [left,right]=&mut self.clients;
        let before=self.worker.counts();
        let outcome=advance(&mut self.queue,left,right,msg,input,self.active[slot]);
        match outcome {
            Advance::Held|Advance::Invalid=>return false,
            Advance::Quiet=>assert!(!matches!(m,2|3|7|8|11|12)),
            Advance::Issue(id)=>{
                assert!(self.active[slot].replace(id).is_none());
                if m==7 {
                    // An actual pending decrypt issue, the complete retained body and the
                    // already enrolled server frame are the only service inputs.
                    assert!(self.clients[slot].service(&mut self.queue,&mut self.worker,id));
                } else {
                    assert_eq!(m,2);
                    assert!(self.queue.work(&mut self.worker,id));
                }
            },
            Advance::EncryptReturn(id)=>{assert_eq!(m,3);assert_eq!(self.active[slot].take(),Some(id));},
            Advance::DecryptReturn(owner)=>{
                assert_eq!((m,owner),(8,slot)); assert!(self.active[slot].take().is_some());
                self.public_returns[slot]+=1;
                assert_eq!(self.votes[slot],None);
            },
            Advance::Vote(owner,yes)=>{
                assert_eq!((owner,yes),(slot,m==11)); assert!(m==11||m==12);
                assert_eq!(self.public_returns[slot],1);
                assert!(self.votes[slot].replace(yes).is_none());
            },
        }
        if m!=2 && m!=7 {assert_eq!(before,self.worker.counts());}
        // At the outer seal return the fixture peer gets the emitted request and supplies
        // the recorded framed response (one byte remains outstanding for slot 0).
        if m==5 {self.wire(slot);}
        self.monitor=preview;
        self.message_count+=1;
        self.phases.push((self.clients[0].phase(),self.clients[1].phase()));
        true
    }
    fn report(&self,label:&str) {
        let vote=|x| match x {Some(true)=>"A",Some(false)=>"R",None=>"-"};
        println!("{label} {} {} {} {} {} {} {}",self.message_count,self.public_returns[0],self.public_returns[1],
                 vote(self.votes[0]),vote(self.votes[1]),self.worker.counts()[0],self.worker.counts()[1]);
        io::stdout().flush().unwrap();
    }
    fn finish(&mut self) {
        self.report("END");
        println!("PHASES {}",self.phases.iter().map(|(l,r)|format!("{l}{r}")).collect::<Vec<_>>().join(","));
        let rows=self.calls.borrow();
        for row in rows.iter() {
            assert_eq!(row.call.channel,Input::InitiatorReceive);
            assert_eq!(row.call.context,row.call.session);
            let record=&row.record;
            assert_eq!(record.is_some(),row.result.is_some());
            if let Some(bytes)=record {assert_eq!(bytes,PLAIN);}
            let hash=row.result.map_or("-".into(),|d| hex(&d));
            println!("OPEN {} {} {} {}",row.call.session,hex(&row.input),if record.is_some() {"receipt"} else {"silent"},hash);
        }
    }
}
fn hex(b:&[u8])->String {b.iter().map(|x|format!("{x:02x}")).collect()}
fn msg(kind:u64,value:u64)->Public {
    match kind {0=>Public::Schedule(Some(value as usize)),1=>Public::Access(value),_=>panic!()}
}
fn main() {
    let mut r=Run::new();
    for &(k,v) in COMMON {assert!(r.next(msg(k,v)));}
    r.report("CUT");
    let stdin=io::stdin();
    let mut lines=stdin.lock().lines();
    let input=lines.next().unwrap().unwrap();
    if input=="EOF" {
        assert!(matches!(r.worker.wire(0,Event::Read(Transfer::Stopped)),Some(PublicStep::Application(Outcome::Applied(true)))));
    } else {
        let b=[u8::from_str_radix(&input,16).unwrap()];
        assert!(matches!(r.worker.wire(0,Event::Read(Transfer::Progress(&b))),Some(PublicStep::Application(Outcome::Applied(true)))));
    }
    for line in lines {
        let line=line.unwrap();
        if line=="MID" {r.report("MID");continue;}
        if line=="END" {r.finish();break;}
        let args:Vec<_>=line.split_whitespace().collect();
        let k=args[1].parse().unwrap(); let v=args[2].parse().unwrap();
        let ok=r.next(msg(k,v));
        if args[0]=="HOLD" {assert!(!ok);} else {assert_eq!(args[0],"M");assert!(ok);}
    }
}
