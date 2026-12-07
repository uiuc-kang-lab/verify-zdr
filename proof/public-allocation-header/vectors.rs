use b::layout_capture::{self as capture, Capture, Event, Permit, Row};
use b::public_layout::{Advance, Bind, Public};

const GENERATION:u64=97;
const OWNER:usize=19;

fn row(event:Event, timestamp:u64)->Row {
    Row{event,occurred:timestamp,delivered:timestamp}
}
fn path(size:u32)->[Row;4] {
    [row(Event::Edge(capture::CALL,capture::ALLOC),1),row(Event::Layout(size),2),
     row(Event::Edge(capture::RETURN,capture::NONNULL),3),row(Event::Edge(capture::ENTER,capture::HEAD),4)]
}
fn admission(size:u32)->Permit {
    let mut book:Vec<_>=(0..=OWNER).map(|_|Capture::new(GENERATION)).collect();
    let mut result=None;
    for r in path(size) {
        result=capture::deliver(&mut book,OWNER,GENERATION,r);
    }
    result.expect("timely public permit")
}
fn transport(pipe:Pipe,plan:Vec<Step>)->(Checked<Tap>,Watch,Events) {
    let trace=Rc::new(RefCell::new(Vec::new()));
    let raw=Tap{pipe,plan:plan.into_iter().collect(),trace:trace.clone(),barrier:false};
    (Checked::new(raw),Watch(trace.clone()),trace)
}
#[derive(Clone,Copy,PartialEq)]
enum Test { Deliver, StopBefore, StopAfter, WrongOwner, WrongGeneration, MissingByte, ExtraByte, Fail, Zero }
fn run(bits:u16,k:usize,short:usize,action:Test)->Vec<u8> {
    // PREPARE_AUTHENTICATED_TICKET
    let n=256+bits as u32;
    let mut plan=Vec::new();
    if k>0 {plan.extend([Step::Interrupted,Step::Progress(k)]);}
    if short>0 {plan.push(Step::Progress(short));}
    match action { Test::Fail=>plan.push(Step::Failed), Test::Zero=>plan.push(Step::Progress(0)), _=>{} }
    let (io,watch,trace)=transport(client_io,plan.clone());
    let mut public=Public::open(admission(n),io,watch);
    let word=n.to_be_bytes();
    let mut offset=0;
    assert_eq!(bus.borrow().input.len(),88);
    for (i,expected) in plan.into_iter().enumerate(){
        let (outcome,actual,_)=public.advance();
        assert_eq!(actual,expected);
        let log=trace.borrow();
        assert_eq!(&log[3*i..3*i+3],&[Moment::Issue(owner,4-offset),
            Moment::Raw(word[offset..].to_vec()),Moment::Return(owner,actual)]);
        if let Step::Progress(count)=actual {offset+=count;}
        assert_eq!(&bus.borrow().input[88..],&word[..offset]);
        public=match outcome {
            Advance::Again(a)=>{assert!(offset<4);a}
            Advance::Done(a)=>{assert_eq!(offset,4);a}
            Advance::Failed(_,watch)=>{
                assert!(action==Test::Fail || action==Test::Zero);
                assert!(Rc::ptr_eq(&watch.0,&trace));assert_eq!(*calls.borrow(),0);
                return Vec::new();
            }
        };
    }
    let cut=bus.borrow().input.clone();
    let count=trace.borrow().len();
    let unchanged=||{
        assert_eq!(*calls.borrow(),0);
        assert_eq!(trace.borrow().len(),count);
        assert_eq!(bus.borrow().input,cut);
    };
    if action==Test::StopBefore {
        let (_,watch)=public.stop();
        assert!(Rc::ptr_eq(&watch.0,&trace));unchanged();return Vec::new();
    }
    let addressed=if action==Test::WrongOwner {owner+1} else {owner};
    let generation=if action==Test::WrongGeneration {GENERATION+1} else {GENERATION};
    match action {Test::MissingByte=>{wire.pop().unwrap();},Test::ExtraByte=>wire.push(0),_=>{}}
    let posted=match public.bind(addressed,generation,wire) {
        Bind::Rejected(_,watch)=>{
            assert!(matches!(action,Test::WrongOwner|Test::WrongGeneration|Test::MissingByte|Test::ExtraByte));
            assert!(Rc::ptr_eq(&watch.0,&trace));unchanged();return Vec::new();
        }
        Bind::Accepted(p)=>{assert!(matches!(action,Test::Deliver|Test::StopAfter));p}
    };
    let (end,_,watch)=posted.resume::<_,_,_,TestHash,_>(action==Test::StopAfter,live,private);
    assert!(Rc::ptr_eq(&watch.0,&trace));
    if action==Test::StopAfter {
        assert!(matches!(end,Outcome::Stopped));unchanged();return Vec::new();
    }
    let delivered=match end {Outcome::Complete(d)=>d,_=>panic!("missing private result")};
    assert_eq!(delivered.private.into_private_record(),[&[2][..],&ID,&[0],RETURN].concat());
    assert_eq!(*calls.borrow(),1);assert_eq!(bus.borrow().flushes,2);
    let final_input=bus.borrow().input.clone();
    assert_eq!(&final_input[88..92],&word);assert_eq!(final_input.len(),153+231+bits as usize);
    final_input
}
fn capture_cases()->(usize,usize) {
    let mut slots=[Capture::new(71),Capture::new(72)];
    let a=path(256);let b=path(8431);
    for i in 0..3 {
        assert!(capture::deliver(&mut slots,0,72,b[i]).is_none());
        assert!(capture::deliver(&mut slots,1,72,b[i]).is_none());
        assert!(capture::deliver(&mut slots,0,71,a[i]).is_none());
    }
    for (slot,g,rows,n) in [(1,72,b,8431u32),(0,71,a,256u32)] {
        let permit=capture::deliver(&mut slots,slot,g,rows[3]).unwrap();
        let bus=Rc::new(RefCell::new(Bus::default()));
        let (io,m,trace)=transport(Pipe{bus:bus.clone(),server:false},vec![Step::Progress(4)]);
        let (result,_,_)=Public::open(permit,io,m).advance();
        let p=match result {Advance::Done(p)=>p,_=>panic!("incomplete public word")};
        assert_eq!(bus.borrow().input,n.to_be_bytes());
        assert_eq!(trace.borrow()[0],Moment::Issue(slot,4));
        assert!(matches!(p.bind(slot,g,vec![0;n as usize]), Bind::Accepted(_)));
        assert!(capture::deliver(&mut slots,slot,g,rows[3]).is_none());
    }
    let mut late=a[3];late.delivered+=1;
    let cases=[vec![a[0],a[1],a[2],late],vec![a[0],a[1],row(Event::Stop,3),a[3]],
               vec![a[0],row(Event::Gap,2),a[2],a[3]],vec![a[0],a[1],a[3],a[2]],
               vec![a[0],a[1],row(Event::Layout(257),2),a[2],a[3]],
               vec![a[0],a[1],row(Event::Edge(capture::RETURN,0),3),a[3]]];
    for history in &cases {
        let mut one=[Capture::new(77)];
        for &r in history {assert!(capture::deliver(&mut one,0,77,r).is_none());}
        assert!(capture::deliver(&mut one,0,77,row(Event::Edge(capture::ENTER,capture::HEAD),8)).is_none());
    }
    (2,cases.len())
}
fn main() {
    let mut delivered=0;let mut before=0;let mut after=0;let mut terminated=0;let mut rejected=0;let mut suffixes=0;let mut shorts=0;
    for bits in [0,1,256,8191] {
        for k in 0..=4 {
            run(bits,k,0,Test::StopBefore);before+=1;
            run(bits,k,0,Test::StopAfter);after+=1;
            for action in [Test::WrongOwner,Test::WrongGeneration,Test::MissingByte,Test::ExtraByte] {
                run(bits,k,0,action);rejected+=1;
            }
            if k<4 {
                for action in [Test::Fail,Test::Zero] {run(bits,k,0,action);terminated+=1;}
                for short in 1..=4-k {
                    run(bits,k,short,Test::Deliver);suffixes+=1;if short<4-k {shorts+=1;}delivered+=1;
                }
            }
        }
    }
    let mut pairs=0;
    for (right,k) in [(256,3usize),(1,4usize)] {
        let left=run(0,k,0,Test::Deliver);
        let real=run(right,k,0,Test::Deliver);
        delivered+=2;
        let end=Some(88+k);
        assert!(b::stopped_tester::verdict(&left,end,0,k) && b::stopped_tester::verdict(&real,end,right,k));
        assert_eq!(&left[88..88+k-1],&real[88..88+k-1]);assert_ne!(left[88+k-1],real[88+k-1]);
        let mut guessed=real.clone();guessed[88..88+k].copy_from_slice(&left[88..88+k]);
        let votes=b::stopped_tester::verdict(&left,end,0,k) as usize
            + b::stopped_tester::verdict(&guessed,end,right,k) as usize;
        assert_eq!(votes,1);
        assert!(!b::stopped_tester::verdict(&real,Some(88+k-1),right,k));
        pairs+=1;
    }
    let (slots,late)=capture_cases();
    println!("{{\"deliveries\":{},\"stopped_before_bind\":{},\"stopped_after_bind\":{},\"terminal_returns\":{},\"rejected_binds\":{},\"suffix_returns\":{},\"short_writes\":{},\"interleaved_slots\":{},\"rejected_histories\":{},\"paired_deadlines\":{}}}",
        delivered,before,after,terminated,rejected,suffixes,shorts,slots,late,pairs);
}
