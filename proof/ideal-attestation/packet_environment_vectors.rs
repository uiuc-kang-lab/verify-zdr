use packet_environment::{arguments::{Arguments,Buffers}, start, dispatch};
use query_driver::{Action, Call, Command, Feedback, Input};
use Input::*;

fn arm(bit:bool)->usize {
    let (mut d,mut q)=start(2,2);
    let mut port=packet_environment::witness::Witness::new(bit);
    let mut step=|cmd| {
        let size=q.calls.len();
        let (action,answer)=dispatch(&mut d,&mut q,&mut port,cmd,Buffers {
            key:[31;32], first:vec![17],second:vec![18],third:vec![19],original:true,counter:0,
        },0);
        assert_eq!(q.calls,port.seen.iter().map(|r| r.0).collect::<Vec<_>>());
        if let Action::Forward(_) = action {
            let (call,address,input)=port.seen.last().unwrap();
        assert_eq!(*address,call.address());
        match (call.channel,input) {
            (Start|Context|InitiatorFirst,Arguments::Unit)=>(),
            (Prologue,Arguments::Prologue(p,c,o))=>assert_eq!((p,c,o),(&vec![17],&vec![18],&vec![19])),
            (ResponderFlight|InitiatorFinish,Arguments::Peer(k,b))=>assert_eq!((k,b),(&[31;32],&vec![17])),
            (ResponderSend|InitiatorSend,Arguments::Send(b,orig,n))=>assert_eq!((b,orig,n),(&vec![17],&true,&0)),
            (ResponderReceive|InitiatorReceive,Arguments::Receive(n,b))=>assert_eq!((n,b),(&0,&vec![17])),
            _=>panic!("wrong packet arguments"),
        }

        }
        assert_eq!(q.calls.len()-size,usize::from(matches!(action,Action::Forward(_))));
        (action,answer)
    };
    assert!(matches!(step(Command::Ask(InitiatorSend,0)),(Action::Refused,None)));
    let (_,first)=step(Command::Ask(Start,0));
    // The local environment retains the observation privately. Both arms send
    // the same public signal; its next registration depends on that private byte.
    let context=first.unwrap()[0] as usize;
    step(Command::Feedback(Start,0,Feedback::Output));
    assert_eq!(step(Command::Epoch).0,Action::Enrolled(0));
    if context==1 {assert_eq!(step(Command::Epoch).0,Action::Enrolled(1));}
    assert_eq!(step(Command::Attempt(context)).0,Action::Enrolled(0));
    for ch in [Context,Prologue,InitiatorFirst,InitiatorFinish,InitiatorSend,InitiatorReceive,
               ResponderFlight,ResponderReceive,ResponderSend] {
        let client=matches!(ch,InitiatorFirst|InitiatorFinish|InitiatorSend|InitiatorReceive);
        let lane=if client {0} else {context};
        let (action,answer)=step(Command::Ask(ch,lane));
        assert_eq!(action,Action::Forward(Call{channel:ch,context,session:0}));
        if ch==ResponderReceive {assert_eq!(answer,None);}
        else {
            let feedback=if answer.is_none() {Feedback::Abandon} else {Feedback::Output};
            assert_eq!(step(Command::Feedback(ch,lane,feedback)).0,Action::Recorded);
        }
        assert_eq!(step(Command::Ask(ch,lane)),(Action::Refused,None));
    }
    q.calls.len()
}
fn main() {
    assert_eq!((arm(false),arm(true)),(10,10));
    println!("two fixed arms; private adaptive context 0/1; 10 typed routed submissions per arm; silent returns charged; retries refused");
}
