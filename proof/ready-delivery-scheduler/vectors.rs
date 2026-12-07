use application_scheduler::{ReadyPriority,ReadyBoard,Movement,Selector,Owner,Mark,Choice};

fn wire_hex(b:&[u8])->String {b.iter().map(|x|format!("{x:02x}")).collect()}

// Release at the original last public first-flight write, while the other receiver can
// still be consuming its frame. Q and its completed protocol state then pass to one Worker.
fn archived_case(profile:&str) {
    let (mut q,log)=initial(false,None);
    let mut board=ReadyBoard::new();let mut released=Vec::new();
    for &(lane,part,done) in GROUPS {
        group(&mut q,lane,part);
        if done {
            let id=board.release(Scheduled::Respond(lane)).unwrap();
            assert_eq!(id,released.len());
            assert!(board.release(Scheduled::Respond(lane)).is_none());
            released.push(lane);
        }
    }
    let mut worker=W::new(q);
    assert!(matches!(board.closed_turn(&mut worker),Turn::Served(0,true)));
    assert!(matches!(board.closed_turn(&mut worker),Turn::Served(1,true)));
    let mut replies=Vec::new();let mut wires=Vec::new();
    for _ in 0..2 {
        let Turn::Delivered(id,Some(answer))=board.closed_turn(&mut worker) else {panic!()};
        let lane=released[id];
        let bytes=packet(answer,lane);
        assert_eq!(bytes,SECOND[lane]);
        replies.push(lane);wires.push(wire_hex(&bytes));
    }
    assert!(matches!(board.closed_turn(&mut worker),Turn::Wait));
    let backend:Vec<_>=log.try_iter().collect();
    assert_eq!(backend,released);
    assert_eq!(worker.counts(),[0,0,0,0,2,2,0]);
    println!("{{\"profile\":{profile:?},\"release\":{released:?},\"service\":{backend:?},\"reply\":{replies:?},\"wires\":{wires:?}}}");
}

// The original closed arbiter retains its own worker. Also test the other release order.
fn causal(reversed:bool) {
    let (mut q,log)=initial(false,None);
    for &(lane,part,_) in GROUPS {group(&mut q,lane,part);}
    let lanes=if reversed {[1,0]} else {[0,1]};
    let mut c=Causal::<_,_,_,ReadyPriority>::new(q,7);
    for (id,lane) in lanes.iter().copied().enumerate() {
        assert_eq!(c.release(Scheduled::Respond(lane)),Some(id));
    }
    assert!(matches!(c.turn(),Turn::Served(0,true)));
    assert!(matches!(c.turn(),Turn::Served(1,true)));
    let Turn::Delivered(id,Some(ans))=c.turn() else {panic!()};
    assert_eq!(lanes[id],0);
    assert_eq!(packet(ans,0),SECOND[0]);
    // This control owner would have higher priority than either server if its response
    // were already ready; admitting it cannot interrupt the current pair.
    assert_eq!(c.release(Scheduled::Setup(Command::Epoch)),Some(2));
    let Turn::Delivered(id,Some(ans))=c.turn() else {panic!()};
    assert_eq!(lanes[id],1);
    assert_eq!(packet(ans,1),SECOND[1]);
    assert!(matches!(c.turn(),Turn::Served(2,true)));
    assert!(matches!(c.turn(),Turn::Delivered(2,Some(Some(PublicStep::Setup(Action::Refused))))));
    assert!(matches!(c.turn(),Turn::Wait));
    assert_eq!(log.try_iter().collect::<Vec<_>>(),lanes);
}

fn blocked_case() {
    let (started,entered)=channel();let (release,held)=channel();
    let (mut q,log)=initial(false,Some(Gate{lane:0,started,release:held}));
    for &(lane,part,_) in GROUPS {group(&mut q,lane,part);}
    let mut board=ReadyBoard::new();let mut worker=W::new(q);
    assert_eq!(board.release(Scheduled::Respond(1)),Some(0));
    assert_eq!(board.release(Scheduled::Respond(0)),Some(1));
    let Movement::Work(old)=board.advance() else {panic!()};board.finish(worker.execute(old));
    let Movement::Work(job)=board.advance() else {panic!()};
    let task=thread::spawn(move||{let answer=worker.execute(job);(worker,answer)});
    assert_eq!(entered.recv().unwrap().context,0);
    assert!(board.release(Scheduled::Respond(0)).is_none());
    let Movement::Reply(0,reply)=board.advance() else {panic!()};
    assert_eq!(packet(reply,1),SECOND[1]);
    assert!(matches!(board.advance(),Movement::Wait));
    assert!(!task.is_finished());
    release.send(()).unwrap();
    let (mut worker,answer)=task.join().unwrap();board.finish(answer);
    let Movement::Reply(1,reply)=board.advance() else {panic!()};
    assert_eq!(packet(reply,0),SECOND[0]);
    assert!(matches!(board.closed_turn(&mut worker),Turn::Wait));
    assert_eq!(log.try_iter().collect::<Vec<_>>(),[1,0]);
}

fn quota_and_silence() {
    let (seen,_log)=channel();
    let q=Q::new(Backend{seen,probe:None,stateful:None},2,2,[0;7],Some(0));
    let mut b=ReadyBoard::new();let mut worker=W::new(q);
    assert_eq!(b.release(Scheduled::Initiate(0)),Some(0));
    assert!(matches!(b.closed_turn(&mut worker),Turn::Served(0,true)));
    assert!(matches!(b.closed_turn(&mut worker),Turn::Delivered(0,Some(None))));
    assert!(matches!(b.closed_turn(&mut worker),Turn::Wait));
    let untouched:Vec<Mark>=vec![];
    assert_eq!(ReadyPriority::select(0,&untouched),Choice::Wait);
    let bad=[Mark::Release(0,Owner::Server(1)),Mark::Store(0),Mark::Release(1,Owner::Server(0))];
    assert_eq!(ReadyPriority::select(0,&bad),Choice::Wait);
}

pub fn run_case(profile:&str) {
    match profile {
        "max"|"cortex-a53"=>archived_case(profile),
        "controls"=>{
            causal(true);causal(false);blocked_case();quota_and_silence();
            println!("{{\"blocked_reply_lanes\":[1,0],\"opposite_release_reply_lanes\":[0,1],\"original_causal_both_orders\":true,\"late_higher_owner_waited\":true,\"genuine_quota_stop\":true}}");
        }
        _=>panic!("unknown profile"),
    }
}
