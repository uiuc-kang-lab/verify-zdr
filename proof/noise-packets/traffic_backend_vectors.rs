//! Run the erased, verified recorder through the ordinary scheduling API.
use traffic_backend_witness::{Identity, Recorder};
use traffic_backend_witness::scheduler::{AppResult, In, Out, Publication, Sessions};
use traffic_backend_witness::scheduler::first_read_pool::flight_stream::{Transfer};
use traffic_backend_witness::scheduler::first_read_pool::flight_stream::flight_history::FirstFlight;
use traffic_backend_witness::scheduler::first_read_pool::flight_stream::flight_history::query_driver::{
    Action, Call, Command, Feedback, Input,
};

type Machine = Sessions<Recorder, Identity>;

fn setup(s: &mut Machine, port: Input, id: usize) {
    assert!(matches!(s.control(Command::Ask(port, id)), Action::Forward(_)));
    assert_eq!(s.control(Command::Feedback(port, id, Feedback::Output)), Action::Recorded);
}

fn configured() -> Machine {
    let mut s = Machine::new(Recorder::new(), 2, 3);
    setup(&mut s, Input::Start, 0);
    for ctx in 0..2 {
        assert_eq!(s.control(Command::Epoch), Action::Enrolled(ctx));
        setup(&mut s, Input::Context, ctx);
        setup(&mut s, Input::Prologue, ctx);
    }
    for (id, ctx) in [1, 0, 1].into_iter().enumerate() {
        assert_eq!(s.control(Command::Attempt(ctx)), Action::Enrolled(id));
    }
    s
}

fn published(s: &mut Machine, attempt: usize) {
    assert!(matches!(s.publish(attempt), Publication::Started(_, _)));
    assert_eq!(s.control(Command::Feedback(Input::InitiatorFirst, attempt, Feedback::Output)), Action::Recorded);
}

fn responder(s: &mut Machine, ctx: usize, feedback: Feedback) {
    assert!(s.open(ctx));
    assert!(s.receive(ctx, Transfer::Progress(&48u32.to_be_bytes())));
    assert!(s.receive(ctx, Transfer::Progress(&[0xa5;48])));
    let r = s.dispatch(ctx).unwrap();
    assert_eq!(r.reply, Some(0xa5));
    assert_eq!(s.control(Command::Feedback(Input::ResponderFlight,ctx,feedback)), Action::Recorded);
}

fn second(tag: u8) -> In {
    In::Finish(FirstFlight { key: [0x81;32], tag: [tag;16] })
}

fn call(s: &mut Machine, id: usize, input: In, expected: Call, log: &mut usize) -> Out {
    let Some(AppResult { call, output }) = s.application(id,input) else { panic!("refused {expected:?}") };
    assert_eq!(call,expected);
    *log += 1;
    output
}

fn at(channel: Input, context: usize, session: usize) -> Call { Call { channel, context, session } }

fn main() {
    let mut forwarded = 0;
    for keep in [false,true] {
        for first in [0,1] {
            let mut s = configured();
            for i in 0..3 { published(&mut s,i); }
            assert!(s.application(3,second(0xf1)).is_none());
            assert!(s.application(0,In::Request(vec![1],keep)).is_none());
            assert!(s.application(0,In::ReceiveRequest(vec![3])).is_none());

            for id in [first,1-first] {
                let ctx = 1-id;
                let reply = call(&mut s,id,second(0xf1),at(Input::InitiatorFinish,ctx,id), &mut forwarded);
                assert!(matches!(reply,Out::FinishOk));
                assert!(s.application(id,second(0xf1)).is_none());
            }
            assert!(matches!(call(&mut s,2,second(0),at(Input::InitiatorFinish,1,2),&mut forwarded),Out::Silent));
            assert!(s.application(2,In::Request(vec![0xff],keep)).is_none());
            assert_eq!(s.control(Command::Feedback(Input::InitiatorFinish,2,Feedback::Output)),Action::Refused);
            for id in [1-first,first] {
                let ctx = 1-id;
                assert!(s.application(id,In::ReceiveResponse(vec![9])).is_none());
                let out = call(&mut s,id,In::Request(vec![7,8],keep),at(Input::InitiatorSend,ctx,id),&mut forwarded);
                let Out::Ciphertext(bytes) = out else { panic!("expected ciphertext") };
                assert_eq!(bytes,vec![7,8,keep as u8,ctx as u8,id as u8]);
                let input = if id == 0 { vec![0xc7] } else { Vec::new() };
                let out = call(&mut s,id,In::ReceiveResponse(input),at(Input::InitiatorReceive,ctx,id),&mut forwarded);
                if id == 0 {
                    assert!(matches!(out,Out::Receipt(hash) if hash == [0xc7;32]));
                } else {
                    assert!(matches!(out,Out::Silent));
                }
                assert!(s.application(id,In::ReceiveResponse(vec![2])).is_none());
            }
            responder(&mut s,0,Feedback::Leaked);
            assert!(s.application(0,In::ReceiveRequest(vec![11])).is_none());
            responder(&mut s,1,Feedback::Output);
            assert!(s.application(1,In::Response(vec![0x80],keep)).is_none());
            assert!(matches!(call(&mut s,1,In::ReceiveRequest(vec![0x73]),at(Input::ResponderReceive,1,0),&mut forwarded),Out::Silent));
            assert_eq!(s.control(Command::Feedback(Input::ResponderReceive,1,Feedback::Output)),Action::Refused);
            let out = call(&mut s,1,In::Response(vec![10],keep),at(Input::ResponderSend,1,0),&mut forwarded);
            assert!(matches!(out,Out::Ciphertext(b) if b == [10,keep as u8,1,0]));
            assert!(s.application(1,In::Response(Vec::new(),keep)).is_none());
        }
    }
    assert_eq!(forwarded,36);
    println!("4 schedules, 36 addressed calls, both pass-through flags and both receive outcomes");
}
