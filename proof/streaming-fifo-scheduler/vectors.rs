use application_scheduler::{Cursor,Fifo,FifoBoard,Streaming,Movement,fifo_turn,Choice,Mark,Owner};

fn render_turn(turn:Turn<FirstFlight>) -> String {
    match turn {
        Turn::Wait => "wait".into(),
        Turn::Served(id,true) => format!("serve{id}"),
        Turn::Delivered(id,Some(answer)) if id<2 => {
            let lane=1-id;
            assert_eq!(packet(answer,lane),SECOND[lane]);
            format!("reply{id}")
        }
        Turn::Delivered(2,Some(Some(PublicStep::Setup(Action::Refused)))) => "refuse2".into(),
        _ => panic!("stalled or incorrect original reply"),
    }
}

fn closed(seed:u64, streamed:bool) -> Vec<String> {
    let (mut q,log)=initial(false,None);
    for &(lane,part,_) in GROUPS {group(&mut q,lane,part);}
    let mut result=Vec::new();
    let mut drive=|mut turn:Box<dyn FnMut()->Turn<FirstFlight>+'_>| {
        for _ in 0..7 {result.push(render_turn(turn()));}
    };
    if streamed {
        let mut board=Streaming::new(q,seed);
        assert_eq!(board.release(Scheduled::Respond(1)),Some(0));
        assert_eq!(board.release(Scheduled::Respond(1)),None);
        assert_eq!(board.release(Scheduled::Respond(0)),Some(1));
        assert_eq!(board.release(Scheduled::Setup(Command::Epoch)),Some(2));
        drive(Box::new(||board.turn()));
    } else {
        let mut c=Causal::<_,_,_,Fifo>::new(q,seed);
        assert_eq!(c.release(Scheduled::Respond(1)),Some(0));
        assert_eq!(c.release(Scheduled::Respond(1)),None);
        assert_eq!(c.release(Scheduled::Respond(0)),Some(1));
        assert_eq!(c.release(Scheduled::Setup(Command::Epoch)),Some(2));
        drive(Box::new(||fifo_turn(&mut c)));
    }
    assert_eq!(log.try_iter().collect::<Vec<_>>(),[1,0]);
    result
}

fn split_blocked() {
    let (started,entered)=channel();
    let (release,held)=channel();
    let (mut q,log)=initial(false,Some(Gate{lane:0,started,release:held}));
    for &(lane,part,_) in GROUPS {group(&mut q,lane,part);}
    let mut board=FifoBoard::new(1); let mut worker=W::new(q);
    assert_eq!(board.release(Scheduled::Respond(1)),Some(0));
    assert_eq!(board.release(Scheduled::Respond(0)),Some(1));
    let Movement::Work(j0)=board.advance() else {panic!()};
    board.finish(worker.execute(j0));
    let Movement::Work(j1)=board.advance() else {panic!()};
    let pending=thread::spawn(move||{let ready=worker.execute(j1); (worker,ready)});
    assert_eq!(entered.recv().unwrap().context,0);
    assert_eq!(board.release(Scheduled::Setup(Command::Epoch)),Some(2));
    assert_eq!(board.release(Scheduled::Respond(0)),None);
    let Movement::Reply(0,value)=board.advance() else {panic!()};
    assert_eq!(packet(value,1),SECOND[1]);
    assert!(matches!(board.advance(),Movement::Wait));
    assert!(!pending.is_finished());
    release.send(()).unwrap();
    let (mut worker,ready)=pending.join().unwrap();
    board.finish(ready);
    let Movement::Work(j2)=board.advance() else {panic!()};
    board.finish(worker.execute(j2));
    let Movement::Reply(1,value)=board.advance() else {panic!()};
    assert_eq!(packet(value,0),SECOND[0]);
    assert!(matches!(board.advance(),Movement::Reply(2,Some(PublicStep::Setup(Action::Refused)))));
    assert!(matches!(board.advance(),Movement::Wait));
    assert_eq!(log.try_iter().collect::<Vec<_>>(),[1,0]);
    assert_eq!(worker.counts(),[0,0,0,0,2,2,0]);
}

fn extra_cases() {
    let (seen,_log)=channel();
    let q=Q::new(Backend{seen,probe:None,stateful:None},2,2,[0;7],Some(0));
    let mut board=FifoBoard::new(0); let mut worker=W::new(q);
    assert_eq!(board.release(Scheduled::Initiate(0)),Some(0));
    assert!(matches!(board.closed_turn(&mut worker),Turn::Served(0,true)));
    assert!(matches!(board.closed_turn(&mut worker),Turn::Delivered(0,Some(None))));
    assert!(matches!(board.closed_turn(&mut worker),Turn::Wait));
    let wrong=[Mark::Release(0,Owner::Control),Mark::Release(1,Owner::Client(9)),Mark::Select(1),Mark::Store(1)];
    let mut streaming=Cursor::new(0);
    for (i,&m) in wrong.iter().enumerate() {
        streaming.observe(m);
        let replay=Cursor::replay(0,&wrong[..=i]);
        assert_eq!(streaming.next(),replay.next());
        assert_eq!(streaming.admitted(),i<2);
        assert_eq!(streaming.admitted(),replay.admitted());
    }
    assert_eq!(streaming.next(),Choice::Wait);
}

pub fn run_fifo_vectors() {
    for seed in [0,1] {
        let original=closed(seed,false);
        assert_eq!(original,closed(seed,true));
        println!("{{\"seed\":{seed},\"turns\":{:?}}}",original);
    }
    split_blocked();
    extra_cases();
    println!("{{\"pending\":[\"release2\",\"deliver0\",\"wait\"],\"quota_stop\":true,\"wrong_handle_rejected\":true}}");
}
