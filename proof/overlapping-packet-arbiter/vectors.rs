use application_scheduler::{Arbiter,Board,Worker,serve,two,Causal,TwoHandles,Turn,Quota,PublicStep,Scheduled,SharedBit};
use application_scheduler::application_lane::{Digest,Side};
use application_scheduler::flight_sessions::{In,Out,TrafficOracle,Publication};
use application_scheduler::flight_sessions::first_read_pool::flight_stream::{Transfer,flight_history::{
    FirstFlight,HandshakeOracle,PublicProjection,query_driver::{Action,Call,Command,Feedback,Input},
}};
use std::sync::mpsc::{channel,Sender,Receiver,TryRecvError};
use std::thread;
include!("archive_inputs.rs");

fn decode(v:&[u8;52])->FirstFlight {
    assert_eq!(&v[0..4], &[0,0,0,48]);
    FirstFlight{key:v[4..36].try_into().unwrap(),tag:v[36..52].try_into().unwrap()}
}
fn encode(p:FirstFlight)->Vec<u8> {[&[0,0,0,48][..],&p.key,&p.tag].concat()}

struct Identity;
impl PublicProjection for Identity {fn project(v:[u8;32])->[u8;32] {v}}
struct DigestOnly;
impl Digest for DigestOnly {fn digest(_:&[u8])->[u8;32] {unreachable!("no receipt in this fixture")}}
struct Gate {lane:usize,started:Sender<Call>,release:Receiver<()>}
struct Backend {probe:Option<Gate>, stateful:Option<SharedBit>, seen:Sender<usize>}
impl HandshakeOracle for Backend {
    type Reply=FirstFlight;
    fn first(&mut self,c:Call)->Option<FirstFlight> {Some(decode(&FIRST[c.context]))}
    fn respond(&mut self,c:Call,p:FirstFlight)->Option<FirstFlight> {
        assert_eq!(encode(p),FIRST[c.context]);
        self.seen.send(c.context).unwrap();
        if self.probe.as_ref().is_some_and(|p| p.lane==c.context) {
            let gate=self.probe.take().unwrap();
            gate.started.send(c).unwrap();
            gate.release.recv().unwrap();
        }
        if let Some(s)=&mut self.stateful {Some(s.respond(c,p))} else {Some(decode(&SECOND[c.context]))}
    }
}
impl TrafficOracle for Backend {fn apply(&mut self,_:Call,_:In)->Out {unreachable!("no traffic calls in first/second fixture")}}
type Q=Quota<Backend,Identity,DigestOnly>;
type W=Worker<'static,Backend,Identity,DigestOnly>;
type B=Board<'static,FirstFlight>;

fn setup(q:&mut Q,cmd:Command)->Action {
    let Some(PublicStep::Setup(result))=q.tick(Scheduled::Setup(cmd)) else {panic!()};
    result
}
fn enable(q:&mut Q,ch:Input,id:usize) {
    assert!(matches!(setup(q,Command::Ask(ch,id)),Action::Forward(_)));
    assert_eq!(setup(q,Command::Feedback(ch,id,Feedback::Output)),Action::Recorded);
}
fn initial(stateful:bool,probe:Option<Gate>)->(Q,Receiver<usize>) {
    let (seen,log)=channel();
    let mut q=Q::new(Backend{seen,probe,stateful:stateful.then(SharedBit::new)},2,2,[2;7],None);
    enable(&mut q,Input::Start,0);
    for lane in 0..2 {
        assert_eq!(setup(&mut q,Command::Epoch),Action::Enrolled(lane));
        enable(&mut q,Input::Context,lane);
        enable(&mut q,Input::Prologue,lane);
        assert!(matches!(q.tick(Scheduled::Open(lane)),Some(PublicStep::Applied(true))));
        assert_eq!(setup(&mut q,Command::Attempt(lane)),Action::Enrolled(lane));
        assert!(matches!(q.tick(Scheduled::Initiate(lane)),Some(PublicStep::Initiate(Publication::Started(_, _)))));
    }
    (q,log)
}

fn group(q:&mut Q,lane:usize,mut bytes:&[u8]) {
    while !bytes.is_empty() {
        let n=q.read().next_read(Side::Server,lane).unwrap().min(bytes.len());
        assert!(n>0);
        let (piece,rest)=bytes.split_at(n);
        assert!(matches!(q.tick(Scheduled::ReadFirst(lane,Transfer::Progress(piece))),Some(PublicStep::Applied(true))));
        bytes=rest;
    }
}

fn delivered(board:&mut B,id:usize,lane:usize)->Vec<u8> {
    packet(board.deliver(id).unwrap(),lane)
}
fn packet(answer:Option<PublicStep<FirstFlight>>,lane:usize)->Vec<u8> {
    let Some(PublicStep::Respond(Some(r)))=answer else {panic!("expected an actual responder result")};
    assert_eq!(r.call.context,lane);
    assert!(r.matched);
    encode(r.reply.unwrap())
}

fn schedule(order:[usize;2],stateful:bool)->[Vec<u8>;2] {
    let (mut q,log)=initial(stateful,None);
    let mut board=B::new();
    let mut handles=[usize::MAX;2];
    for &(lane,part,done) in GROUPS {
        group(&mut q,lane,part);
        if done {
            handles[lane]=board.release(Scheduled::Respond(lane)).unwrap();
            assert!(board.release(Scheduled::Respond(lane)).is_none());
        }
    }
    assert_eq!(handles,[1,0]);
    assert!(board.deliver(handles[0]).is_none());
    let mut worker=W::new(q);
    let (left,right)=two(&mut board,&mut worker,handles[0],handles[1],order==[1,0]);
    let packets=[packet(left,0),packet(right,1)];
    assert!(!serve(&mut board,&mut worker,handles[0]));
    assert!(board.deliver(handles[0]).is_none());
    assert_eq!(log.try_iter().collect::<Vec<_>>(),order);
    assert_eq!(worker.counts(),[0,0,0,0,2,2,0]);
    packets
}

fn live_window() {
    let (started,entered)=channel();
    let (release,held)=channel();
    let (mut q,log)=initial(false,Some(Gate{lane:0,started,release:held}));
    for &(lane,part,_) in GROUPS {group(&mut q,lane,part);}
    let (mut board,mut worker)=Arbiter::new(q).split();
    let early=board.release(Scheduled::Respond(1)).unwrap();
    let delayed=board.release(Scheduled::Respond(0)).unwrap();
    assert!(serve(&mut board,&mut worker,early));
    let job=board.choose(delayed).unwrap();
    let (completed,handoff)=channel();
    let thread=thread::spawn(move||{
        let r=worker.execute(job);
        completed.send((worker,r)).unwrap();
    });
    assert_eq!(entered.recv().unwrap().context,0);
    assert!(matches!(handoff.try_recv(),Err(TryRecvError::Empty)));
    let later=board.release(Scheduled::Setup(Command::Epoch)).unwrap();
    assert_eq!(later,2);
    assert!(board.choose(later).is_none());
    assert!(board.deliver(delayed).is_none());
    assert_eq!(delivered(&mut board,early,1),SECOND[1]);
    assert!(matches!(handoff.try_recv(),Err(TryRecvError::Empty)));
    // Finite cutoff here: earlier public reply delivered, one backend entered, another operation waiting.
    release.send(()).unwrap();
    let (mut worker,r)=handoff.recv().unwrap();
    thread.join().unwrap();
    board.store(r);
    assert_eq!(delivered(&mut board,delayed,0),SECOND[0]);
    assert!(serve(&mut board,&mut worker,later));
    assert!(matches!(board.deliver(later),Some(Some(PublicStep::Setup(Action::Refused)))));
    assert_eq!(log.try_iter().collect::<Vec<_>>(),[1,0]);
    assert_eq!(worker.counts(),[0,0,0,0,2,2,0]);
}

fn fixed_rule(seed:u64) {
    let (mut q,log)=initial(false,None);
    for &(lane,part,_) in GROUPS {group(&mut q,lane,part);}
    let mut c=Causal::<_,_,_,TwoHandles>::new(q,seed);
    assert!(matches!(c.turn(),Turn::Wait));
    assert_eq!(c.release(Scheduled::Respond(1)),Some(0));
    assert!(matches!(c.turn(),Turn::Wait));
    assert_eq!(c.release(Scheduled::Respond(0)),Some(1));
    assert!(matches!(c.turn(),Turn::Served(id,true) if id==(seed%2) as usize));
    assert!(matches!(c.turn(),Turn::Served(id,true) if id==1-(seed%2) as usize));
    for (id,lane) in [(1,0),(0,1)] {
        let Turn::Delivered(got,Some(result))=c.turn() else {panic!()};
        assert_eq!(got,id);
        assert_eq!(packet(result,lane),SECOND[lane]);
    }
    assert!(matches!(c.turn(),Turn::Wait));
    let expected=if seed%2==0 {[1,0]} else {[0,1]};
    assert_eq!(log.try_iter().collect::<Vec<_>>(),expected);
}

fn gate_stop() {
    let (seen,_log)=channel();
    let q=Q::new(Backend{seen,probe:None,stateful:None},2,2,[0;7],Some(0));
    let mut a=Arbiter::new(q);
    let id=a.release(Scheduled::Initiate(0)).unwrap();
    assert!(a.deliver(id).is_none());
    assert!(a.serve(id));
    assert!(matches!(a.deliver(id),Some(None)));
    assert!(a.deliver(id).is_none());
}

fn main() {
    let a=schedule([1,0],false);
    let b=schedule([0,1],false);
    assert_eq!(a,b);
    assert_eq!(a,[SECOND[0].to_vec(),SECOND[1].to_vec()]);
    let f=schedule([0,1],true);
    let r=schedule([1,0],true);
    assert_ne!(f[0],r[0]);
    assert_eq!([f[0][36],r[0][36]],[0,1]);
    live_window();
    fixed_rule(2);
    fixed_rule(3);
    gate_stop();
    println!("two archived public flights matched in both service orders; shared-bit tags 0 and 1; a queued release and buffered delivery occurred during a blocked backend call; quota stop delivered once");
}
