use driver_guard::{start,guarded,Action,Command,Feedback,Input,arguments::{Arguments,Buffers},witness::Witness};
use Input::*;

fn run(bit:bool, response:usize, short_flight:bool) {
    let (mut driver, mut queue)=start(1,1);
    let mut port=Witness::new(bit);
    let mut stopped=false;
    let mut next=|cmd,n| {
        let before=queue.calls.len();
        let output=guarded(&mut stopped,&mut driver,&mut queue,&mut port,cmd,Buffers{
            key:[13;32],first:vec![76;n],second:vec![],third:vec![],counter:7,original:true},0);
        assert_eq!(queue.calls.len(),port.seen.len());
        if let Some((Action::Forward(call),_))=output {
            assert_eq!(queue.calls.last(),Some(&call));
            match &port.seen.last().unwrap().2 {
                Arguments::Receive(c,b)=>{assert_eq!(*c,7);assert_eq!(b.as_slice(),vec![76;n]);}
                Arguments::Peer(k,b)=>{assert_eq!(k,&[13;32]);assert_eq!(b.as_slice(),vec![76;n]);}
                _=>()
            }
        } else {assert_eq!(queue.calls.len(),before);}
        output
    };
    // Ineligible command does not close the run or expose its buffer.
    assert_eq!(next(Command::Ask(InitiatorReceive,0),61467),Some((Action::Refused,None)));
    assert!(matches!(next(Command::Ask(Start,0),0),Some((Action::Forward(_),_))));
    next(Command::Feedback(Start,0,Feedback::Output),0);
    next(Command::Epoch,0);
    for ch in [Context,Prologue] {
        assert!(matches!(next(Command::Ask(ch,0),0),Some((Action::Forward(_),_))));
        next(Command::Feedback(ch,0,Feedback::Output),0);
    }
    next(Command::Attempt(0),0);
    for (ch,n) in [(ResponderFlight,16),(InitiatorFirst,0),(InitiatorFinish,if short_flight{15}else{16}),(InitiatorSend,17)] {
        let answer=next(Command::Ask(ch,0),n);
        if short_flight && ch==InitiatorFinish {
            assert!(answer.is_none());
            assert!(next(Command::Ask(InitiatorFinish,0),16).is_none());
            return;
        }
        assert!(matches!(answer,Some((Action::Forward(_),_))));
        next(Command::Feedback(ch,0,Feedback::Output),0);
    }
    let answer=next(Command::Ask(InitiatorReceive,0),response);
    if response==61466 {assert!(matches!(answer,Some((Action::Forward(_),None))));}
    else {assert!(answer.is_none());assert!(next(Command::Ask(InitiatorReceive,0),26).is_none());}
}
fn main(){for bit in [false,true]{run(bit,61466,false);run(bit,61467,false);run(bit,61466,true);}
    println!("two arms: 61466 forwarded with silent reply, 61467 stopped, 15-byte second flight stopped, oversized unavailable receive refused");}
