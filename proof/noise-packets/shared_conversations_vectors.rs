use application_scheduler::{SharedConversations, SharedOp, SharedOutcome};
struct Personal(u8);
impl Handler for Personal {
    fn invoke(&mut self,body:&[u8],dest:&mut[u8])->Completion {
        assert_eq!(body,[self.0]);
        dest[0]=self.0;
        Completion::Complete(1)
    }
}
type Shared=SharedConversations<SnowGame,Cofactor,Sha,noise::Primitives,Personal>;

fn send_piece(v:&mut Shared,index:usize,side:Side,data:&mut Vec<u8>)->bool {
    let mut access=v.public(index);
    let Some(n)=access.next(side,true) else{return false};
    let (Outcome::Bytes(bytes),None)=access.wire(side,Event::Write(Transfer::Progress(n.min(3)))) else{panic!("write")};
    data.extend(bytes);
    true
}
fn send_both(v:&mut Shared,side:Side)->[Vec<u8>;2] {
    let mut out=[vec![],vec![]];
    loop {
        let b=send_piece(v,1,side,&mut out[1]);
        let a=send_piece(v,0,side,&mut out[0]);
        if !a && !b {return out}
    }
}
fn read_both(v:&mut Shared,side:Side,packets:&[Vec<u8>;2]) {
    let mut bytes=[0usize;2];
    loop {
        let mut read=false;
        for i in [0,1] {
            let mut access=v.public(i);
            if let Some(n)=access.next(side,false) {
                let end=bytes[i]+n.min(4);
                let slice=&packets[i][bytes[i]..end];
                assert!(matches!(access.wire(side,Event::Read(Transfer::Progress(slice))),(Outcome::Applied(true),None)));
                bytes[i]=end;
                read=true;
            }
        }
        if !read {break;}
    }
    assert_eq!(bytes,[packets[0].len(),packets[1].len()]);
}
fn flush(v:&mut Shared,i:usize,side:Side,ok:bool) {
    let (out,report)=v.public(i).wire(side,Event::Flush(ok));
    assert!(report.is_none());
    if ok {assert!(matches!(out,Outcome::Applied(true)));}
}
fn run(fail_one:bool) {
    let mut pool=Pool::new();
    let m=bootstrap(&mut pool,&[1,0],false);
    let mut v=Shared::new(m);
    let ids=[*b"second-B",*b"first--A"];
    // Park attempt 1 first, so slot indices differ from attempt numbers.
    assert_eq!(v.admit(&mut pool,1,0,Personal(42),ids[0],32,8),Some(0));
    for (a,c) in [(1,1),(0,0),(1,0),(9,9)] {
        assert_eq!(v.admit(&mut pool,a,c,Personal(0),[0;8],32,8),None);
    }
    assert!(pool.fresh_ref(0).is_some());
    assert_eq!(v.admit(&mut pool,0,1,Personal(27),ids[1],32,8),Some(1));
    assert!(pool.fresh_ref(1).is_none() && pool.fresh_ref(0).is_none());
    assert!(matches!(v.public(9).wire(Side::Client,Event::Dispatch),(Outcome::Unavailable,None)));
    for (i,body) in [(1,27),(0,42)] {
        assert!(matches!(v.apply(i,SharedOp::Request(&[body])),SharedOutcome::Request(Outcome::Applied(true))));
    }
    let q=send_both(&mut v,Side::Client);
    for i in [1,0] {flush(&mut v,i,Side::Client,true);}
    read_both(&mut v,Side::Server,&q);
    for i in [0,1] {assert!(matches!(v.apply(i,SharedOp::Serve(ReleaseMode::Record)),SharedOutcome::Progress));}
    let r=send_both(&mut v,Side::Server);
    for i in [1,0] {flush(&mut v,i,Side::Server,true);}
    read_both(&mut v,Side::Client,&r);
    for i in [0,1] {v.public(i).finish();assert!(v.deliver(i).is_none());}
    let receipts=send_both(&mut v,Side::Client);
    flush(&mut v,1,Side::Client,!fail_one);
    assert!(v.deliver(0).is_none());
    if fail_one {assert!(v.deliver(1).is_none());}
    flush(&mut v,0,Side::Client,true);
    read_both(&mut v,Side::Server,&receipts);
    for i in [1,0] {
        let (Outcome::Applied(true),Some(work))=v.public(i).wire(Side::Server,Event::Dispatch) else{panic!("receipt")};
        assert_eq!(work.hashed_bytes,r[i].len()-4);
        assert!(work.compared);
        assert!(matches!(v.public(i).wire(Side::Server,Event::Dispatch),(_,None)));
    }
    for (i,body) in [(1,27),(0,42)] {
        let delivered=v.deliver(i);
        if fail_one && i==1 {assert!(delivered.is_none());continue;}
        let d=delivered.unwrap();
        assert_eq!(d.record,[&[2u8][..],&ids[i],&[0,body]].concat());
        assert!(v.deliver(i).is_none());
        assert!(matches!(v.apply(i,SharedOp::Request(&[body])),SharedOutcome::Unavailable));
    }
}
fn main(){run(false);run(true);println!("two shared schedulers, four admitted private rows, three one-shot deliveries, one failed receipt flush");}
