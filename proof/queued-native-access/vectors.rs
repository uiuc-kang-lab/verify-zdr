// Ordinary erased Rust. All five frames of each independent public fixture are hash-checked
// against the two-client native receipt by the parent process before compiling this program.
use application_scheduler::{Event,Outcome,Position,PublicStep,Quota,Scheduled,Worker};
use application_scheduler::queued::{Cipher,Matched,Queue,Result as Match};
use application_scheduler::monitor::{Monitor,Public,UNSEEN};
use application_scheduler::application_frame::Transfer;
use application_scheduler::application_lane::{Digest,Side,Stage};
use application_scheduler::flight_sessions::{In,Out,Publication,SendResult,TrafficOracle};
use application_scheduler::flight_sessions::first_read_pool::flight_stream::{
    Transfer as FirstTransfer,flight_history::{FirstFlight,HandshakeOracle,PublicProjection,
        query_driver::{Action,Call,Command,Feedback,Input}},
};
use std::{cell::RefCell,rc::Rc};
include!("inputs.rs");

struct Identity;
impl PublicProjection for Identity { fn project(key:[u8;32])->[u8;32] {key} }
struct DigestOnly;
impl Digest for DigestOnly { fn digest(_: &[u8])->[u8;32] {panic!("no responder receipt check")} }

fn flight(frame:&[u8])->FirstFlight {
    assert_eq!(frame.len(),52);
    FirstFlight{key:frame[4..36].try_into().unwrap(),tag:frame[36..52].try_into().unwrap()}
}
type Calls=Rc<RefCell<Vec<(usize,&'static str)>>>;
struct Game {calls:Calls,silent:bool}
impl HandshakeOracle for Game {
    type Reply=FirstFlight;
    fn first(&mut self,call:Call)->Option<FirstFlight> {Some(flight(FRAMES[call.session][0]))}
    fn respond(&mut self,call:Call,first:FirstFlight)->Option<FirstFlight> {
        assert_eq!(first.key,flight(FRAMES[call.context][0]).key);
        assert_eq!(first.tag,flight(FRAMES[call.context][0]).tag);
        Some(flight(FRAMES[call.context][1]))
    }
}
impl TrafficOracle for Game {
    fn apply(&mut self,call:Call,input:In)->Out {
        let slot=call.session;
        assert_eq!(call.context,slot);
        match input {
            In::Finish(reply)=>{
                assert_eq!(reply.key,flight(FRAMES[slot][1]).key);
                assert_eq!(reply.tag,flight(FRAMES[slot][1]).tag);
                Out::FinishOk
            },
            In::Request(record,true)=>{
                assert_eq!(record,REQUEST);
                self.calls.borrow_mut().push((slot,"encrypt"));
                if self.silent && slot==0 {Out::Silent}
                else {Out::Ciphertext(FRAMES[slot][2][4..].to_vec())}
            },
            In::ReceiveResponse(wire)=>{
                assert_eq!(wire,&FRAMES[slot][3][4..]);
                self.calls.borrow_mut().push((slot,"decrypt"));
                Out::Receipt(FRAMES[slot][4][4..].try_into().unwrap())
            },
            _=>panic!("unexpected packet game input"),
        }
    }
}
type Q=Quota<Game,Identity,DigestOnly>;
type W=Worker<'static,Game,Identity,DigestOnly>;

fn setup(q:&mut Q,cmd:Command)->Action {
    let Some(PublicStep::Setup(result))=q.tick(Scheduled::Setup(cmd)) else {panic!()};
    result
}
fn enable(q:&mut Q,ch:Input,slot:usize) {
    assert!(matches!(setup(q,Command::Ask(ch,slot)),Action::Forward(_)));
    assert_eq!(setup(q,Command::Feedback(ch,slot,Feedback::Output)),Action::Recorded);
}
fn initial(silent:bool,capped:bool)->(W,Calls) {
    let calls=Rc::new(RefCell::new(Vec::new()));
    let mut limits=[2;7];
    if capped {limits[1]=0;}
    let mut q=Q::new(Game{calls:calls.clone(),silent},2,2,limits,None);
    enable(&mut q,Input::Start,0);
    for slot in 0..2 {
        assert_eq!(setup(&mut q,Command::Epoch),Action::Enrolled(slot));
        enable(&mut q,Input::Context,slot);
        enable(&mut q,Input::Prologue,slot);
        assert!(matches!(q.tick(Scheduled::Open(slot)),Some(PublicStep::Applied(true))));
        assert_eq!(setup(&mut q,Command::Attempt(slot)),Action::Enrolled(slot));
        assert!(matches!(q.tick(Scheduled::Initiate(slot)),Some(PublicStep::Initiate(Publication::Started(_,_)))));
        let mut first=Vec::new();
        while let Some(n)=q.read().next_write(Side::Client,slot) {
            let Some(PublicStep::FirstWrite(SendResult::Bytes(bytes)))=q.tick(Scheduled::WriteFirst(slot,FirstTransfer::Progress(n))) else {panic!()};
            first.extend(bytes);
        }
        assert_eq!(first,FRAMES[slot][0]);
        q.tick(Scheduled::FirstFlush(slot,true)).unwrap();
        for bytes in [&first[..4],&first[4..]] {q.tick(Scheduled::ReadFirst(slot,FirstTransfer::Progress(bytes))).unwrap();}
        let Some(PublicStep::Respond(Some(reply)))=q.tick(Scheduled::Respond(slot)) else {panic!()};
        assert!(reply.matched && reply.reply.is_some());
        let mut second=Vec::new();
        while let Some(n)=q.read().next_write(Side::Server,slot) {
            let Some(PublicStep::Application(Outcome::Bytes(bytes)))=q.tick(Scheduled::Application(Side::Server,slot,Event::Write(Transfer::Progress(n)))) else {panic!()};
            second.extend(bytes);
        }
        assert_eq!(second,FRAMES[slot][1]);
        q.tick(Scheduled::Application(Side::Server,slot,Event::Flush(true))).unwrap();
        for bytes in [&second[..4],&second[4..]] {
            q.tick(Scheduled::Application(Side::Client,slot,Event::Read(Transfer::Progress(bytes)))).unwrap();
        }
        q.tick(Scheduled::Application(Side::Client,slot,Event::Dispatch)).unwrap();
        assert_eq!(q.read().status(Side::Client,slot),Position::Application(Stage::RequestInput));
    }
    (Worker::new(q),calls)
}

// The earlier send must have completed before we can export its bytes and retain a response
// on the ordinary stream. Neither wire direction is an extra cipher issue/return edge.
fn exchange(w:&mut W,slot:usize) {
    let request=FRAMES[slot][2];
    let mut actual=Vec::new();
    for n in [4,request.len()-4] {
        let Some(PublicStep::Application(Outcome::Bytes(bytes)))=w.wire(slot,Event::Write(Transfer::Progress(n))) else {panic!()};
        actual.extend(bytes);
    }
    assert_eq!(actual,request);
    assert!(matches!(w.wire(slot,Event::Flush(true)),Some(PublicStep::Application(Outcome::Applied(true)))));
    let response=FRAMES[slot][3];
    for piece in [&response[..4],&response[4..]] {
        assert!(matches!(w.wire(slot,Event::Read(Transfer::Progress(piece))),Some(PublicStep::Application(Outcome::Applied(true)))));
    }
}

fn run(word:&[(u8,u64)],mode:&str,print:bool)->(usize,[usize;7]) {
    let (mut worker,calls)=initial(mode=="silent",mode=="quota");
    let mut queue=Queue::new();
    let mut monitor=Monitor{current:None,slots:vec![UNSEEN;2]};
    let mut open=[None;2];
    let mut consumed=0;
    if print {println!("cut 0 - - 0");}
    for &(kind,value) in word {
        let msg=match kind {0=>Public::Schedule(Some(value as usize)),1=>Public::Access(value),_=>panic!()};
        let slot=monitor.current.unwrap_or(0);
        let Some(mark)=monitor.feed(msg) else {
            assert!(matches!(queue.feed(msg,None,None),Match::Invalid)); break;
        };
        // At the outer open entry the complete framed response is available to the client.
        if mark==6 {exchange(&mut worker,slot);}
        let mut answer=open[slot].map(|(_,h)| h);
        if mark==3 || mark==8 {
            // The work choice uses only the delivered message, owner and existing handle.
            // A delayed implementation can leave both public issues outstanding until this point.
            let h=answer.unwrap();
            if mode=="early" && slot==0 && mark==3 {
                assert!(matches!(queue.feed(msg,None,answer),Match::Held));
                break;
            }
            if mode=="retry" {assert!(matches!(queue.feed(msg,None,answer),Match::Held));}
            let authorized=queue.work(&mut worker,h);
            if !authorized {
                assert!(matches!(queue.feed(msg,None,answer),Match::Held));
                break;
            }
            if mode=="other" && slot==0 && mark==3 {
                answer=open[1].map(|(_,h)| h);
                assert!(matches!(queue.feed(msg,None,answer),Match::Held));
                break;
            }
        }
        let supplied=(mark==2 && mode!="missing").then(|| (REQUEST.to_vec(),true));
        let outcome=queue.feed(msg,supplied,answer);
        match outcome {
            Match::Matched(Matched::Issued(h))=>{
                assert!(open[slot].is_none() && (mark==2||mark==7));
                open[slot]=Some((if mark==2 {"encrypt"} else {"decrypt"},h));
            },
            Match::Matched(Matched::Returned(h))=>{
                let (cipher,i)=open[slot].take().unwrap();
                assert_eq!(h,i);
                assert_eq!(cipher,if mark==3 {"encrypt"} else {"decrypt"});
            },
            Match::Matched(Matched::Ignored)=>assert!(!matches!(mark,2|3|7|8)),
            Match::Held=>break, Match::Invalid=>panic!("native decoder disagreed"),
        }
        consumed+=1;
        let mut actual=[None;2];
        for i in 0..queue.count() {
            if let Some(t)=queue.outstanding(i) {
                let name=match t.cipher {Cipher::Encrypt=>"encrypt",Cipher::Decrypt=>"decrypt"};
                assert!(actual[t.slot].replace((name,i)).is_none());
            }
        }
        assert_eq!(actual,open);
        if print {
            println!("cut {consumed} {} {} {}",open[0].map_or("-",|p|p.0),open[1].map_or("-",|p|p.0),calls.borrow().len());
        }
    }
    (consumed,worker.counts())
}

fn main() {
    let (end,ledger)=run(WORD,"okay",true);
    assert_eq!(end,WORD.len());
    assert_eq!(ledger,[2,2,0,0,2,2,2]);
    for k in 0..=WORD.len() {assert_eq!(run(&WORD[..k],"okay",false).0,k);}
    assert_eq!(run(WORD,"retry",false),(end,ledger));
    for k in [0,11,24,30,36,45] {
        let mut extension=WORD[..k].to_vec();
        extension.extend([(0,0),(1,0),(0,1),(1,0)]);
        let (reached,extended_ledger)=run(&extension,"okay",false);
        assert_eq!(reached,k+4);
        assert_eq!(extended_ledger,run(&WORD[..k],"okay",false).1);
    }
    for mode in ["early","silent","other","quota","missing"] {
        let (frontier,cost)=run(WORD,mode,false);
        println!("control {mode} {frontier} {cost:?}");
    }
}
