use application_scheduler::{CostBoard,Movement};

type Meter=CostBoard<'static,FirstFlight>;
fn triangles(n:usize)->usize {n*n.saturating_sub(1)/2}

fn ordinary() {
    let (mut q,events)=initial(false,None);
    let mut b=Meter::new();
    assert_eq!(b.retained_lengths(),(0,0));
    assert!(matches!(b.advance(),(Movement::Wait,0)));
    let mut scans=Vec::new();let mut reads=Vec::new();
    for &(lane,bytes,done) in GROUPS {
        group(&mut q,lane,bytes);
        if done {
            let (id,v)=b.release(Scheduled::Respond(lane));
            assert_eq!(id,Some(scans.len()));scans.push(v);
        }
    }
    let (id,v)=b.release(Scheduled::Respond(0));assert!(id.is_none());scans.push(v);
    let mut worker=W::new(q);
    for _ in 0..2 {
        let (Movement::Work(j),v)=b.advance() else {panic!()};reads.push(v);
        b.finish(worker.execute(j));
    }
    let (Movement::Reply(1,ans),v)=b.advance() else {panic!()};reads.push(v);
    assert_eq!(packet(ans,0),SECOND[0]);
    assert_eq!(b.retained_lengths(),(2,7)); // D=1, two choice reads already charged.
    let (id,v)=b.release(Scheduled::Setup(Command::Epoch));assert_eq!(id,Some(2));scans.push(v);
    let (Movement::Reply(0,ans),v)=b.advance() else {panic!()};reads.push(v);
    assert_eq!(packet(ans,1),SECOND[1]);
    let (Movement::Work(j),v)=b.advance() else {panic!()};reads.push(v);
    b.finish(worker.execute(j));
    let (Movement::Reply(2,Some(PublicStep::Setup(Action::Refused))),v)=b.advance() else {panic!()};reads.push(v);
    for _ in 0..13 {assert!(matches!(b.advance(),(Movement::Wait,0)));}
    assert_eq!(events.try_iter().collect::<Vec<_>>(),[1,0]);
    let (r,m)=b.retained_lengths();
    println!("{{\"case\":\"archived_pair\",\"scan_rows\":{scans:?},\"choice_owner_reads\":{reads:?},\"waits\":14,\"rows\":{r},\"marks\":{m},\"prior_slots\":[{},{}]}}",triangles(r),triangles(m));
}

fn blocked() {
    let (started,entered)=channel();let (release,held)=channel();
    let (mut q,log)=initial(false,Some(Gate{lane:0,started,release:held}));
    for &(lane,bytes,_) in GROUPS {group(&mut q,lane,bytes);}
    let mut b=Meter::new();let mut worker=W::new(q);
    assert_eq!(b.release(Scheduled::Respond(1)),(Some(0),0));
    assert_eq!(b.release(Scheduled::Respond(0)),(Some(1),1));
    let (Movement::Work(j),0)=b.advance() else {panic!()};b.finish(worker.execute(j));
    let (Movement::Work(j),0)=b.advance() else {panic!()};
    let task=thread::spawn(move||{let r=worker.execute(j);(worker,r)});
    assert_eq!(entered.recv().unwrap().context,0);
    let (Movement::Reply(0,ans),0)=b.advance() else {panic!()};
    assert_eq!(packet(ans,1),SECOND[1]);
    assert_eq!(b.release(Scheduled::Respond(0)),(None,2));
    for _ in 0..37 {assert!(matches!(b.advance(),(Movement::Wait,0)));}
    assert!(!task.is_finished());
    let cutoff=b.retained_lengths();assert_eq!(cutoff,(2,6));
    release.send(()).unwrap();let (_worker,r)=task.join().unwrap();b.finish(r);
    let (Movement::Reply(1,ans),0)=b.advance() else {panic!()};
    assert_eq!(packet(ans,0),SECOND[0]);
    assert_eq!(log.try_iter().collect::<Vec<_>>(),[1,0]);
    println!("{{\"case\":\"blocked\",\"inflight_at_cut\":1,\"waits_at_cut\":37,\"choice_owner_reads_at_cut\":0,\"retained_at_cut\":[{},{}],\"latest_refused_scan\":2}}",cutoff.0,cutoff.1);
}

fn backlog() {
    let mut b=Meter::new();let mut successful=0usize;let mut refused=0usize;
    for lane in 0..32 {
        let (id,v)=b.release(Scheduled::Respond(lane));
        assert_eq!(id,Some(lane));assert_eq!(v,lane);successful+=v;
    }
    for _ in 0..17 {
        let (id,v)=b.release(Scheduled::Respond(31));
        assert!(id.is_none());assert_eq!(v,32);refused+=v;
    }
    let (r,m)=b.retained_lengths();
    println!("{{\"case\":\"unserved_backlog\",\"accepted\":32,\"refused\":17,\"accepted_scans\":{successful},\"refused_scans\":{refused},\"rows\":{r},\"marks\":{m}}}");
}

pub fn cost_vectors(){ordinary();blocked();backlog();}
