// Used twice, once against the predecessor's erased crate and once against the joined crate.
use application_scheduler::flight_sessions::{In,Out,TrafficOracle};
use application_scheduler::flight_sessions::first_read_pool::flight_stream::flight_history::{
    FirstFlight,HandshakeOracle,query_driver::{Call,Input},
};
use std::cell::RefCell;
use std::sync::mpsc::{channel,Receiver,Sender,TryRecvError};
use std::thread;

enum Notice {
    Issue(Call),
    Return(Call,bool),
    Completed(Call,[usize;7]),
    Finished([usize;7]),
}

struct Link {
    notices: Sender<Notice>,
    release: Receiver<()>,
}

thread_local! { static LINK:RefCell<Option<Link>> = const { RefCell::new(None) }; }

struct Observed<G>(G);

fn entered(c:Call) {
    LINK.with(|slot| {
        if let Some(link)=slot.borrow().as_ref() {
            link.notices.send(Notice::Issue(c)).unwrap();
            link.release.recv().unwrap();
        }
    });
}
fn returned(c:Call, present:bool) {
    LINK.with(|slot| {
        if let Some(link)=slot.borrow().as_ref() {
            link.notices.send(Notice::Return(c,present)).unwrap();
        }
    });
}
fn completed(c:Call, counts:[usize;7]) {
    LINK.with(|slot| {
        if let Some(link)=slot.borrow().as_ref() {
            link.notices.send(Notice::Completed(c,counts)).unwrap();
        }
    });
}

impl<G:HandshakeOracle> HandshakeOracle for Observed<G> {
    type Reply = G::Reply;
    fn first(&mut self, c:Call) -> Option<FirstFlight> {
        entered(c);
        let a=self.0.first(c);
        returned(c,a.is_some());
        a
    }
    fn respond(&mut self, c:Call, f:FirstFlight) -> Option<Self::Reply> {
        entered(c);
        let a=self.0.respond(c,f);
        returned(c,a.is_some());
        a
    }
}
impl<G:TrafficOracle> TrafficOracle for Observed<G> {
    fn apply(&mut self, c:Call, input:In) -> Out {
        entered(c);
        let a=self.0.apply(c,input);
        returned(c,!matches!(a,Out::Silent));
        a
    }
}

fn start(failed:bool) -> (thread::JoinHandle<()>,Receiver<Notice>,Sender<()>) {
    let (notices,observed)=channel();
    let (release,wait)=channel();
    let worker=thread::spawn(move || {
        LINK.with(|slot| *slot.borrow_mut()=Some(Link{notices:notices.clone(),release:wait}));
        notices.send(Notice::Finished(fixture::mixed(failed))).unwrap();
    });
    (worker,observed,release)
}

fn ordinal(input:Input) -> usize {
    let names=["c_N_init_recv","c_N_init_send_config","c_N_resp_recv","c_N_resp_send_config",
               "c_config_initiator","c_init2resp_recv","c_resp2init_recv"];
    names.iter().position(|p| *p==input.port_name()).unwrap()
}

fn exercise(failed:bool) {
    let baseline=fixture::mixed(failed);
    let (worker,observed,release)=start(failed);
    let mut issue_counts=[0usize;7];
    let mut complete_counts=[0usize;7];
    let mut silent=[0usize;7];
    let mut order=Vec::new();
    loop {
        match observed.recv().unwrap() {
            Notice::Issue(c) => {
                let port=ordinal(c.channel);
                order.push((port,c.context,c.session));
                issue_counts[port]+=1;
                assert_eq!(issue_counts[port],complete_counts[port]+1);
                assert!(matches!(observed.try_recv(),Err(TryRecvError::Empty)));
                release.send(()).unwrap();
                let Notice::Return(r,present)=observed.recv().unwrap() else {panic!("missing backend return")};
                assert_eq!(r,c);
                let Notice::Completed(r,actual)=observed.recv().unwrap() else {panic!("missing scheduler completion")};
                assert_eq!(r,c);
                if !present {silent[port]+=1;}
                complete_counts[port]+=1;
                assert_eq!(actual,issue_counts);
                assert_eq!(actual,complete_counts);
            }
            Notice::Finished(counts) => { assert_eq!(baseline,counts); assert_eq!(counts,issue_counts); break; }
            _ => panic!("return without a pending call"),
        }
    }
    worker.join().unwrap();
    let expected_order=if failed {vec![4,4,4,5,5,6]} else {vec![4,4,4,5,5,6,1,2,3,0]};
    assert_eq!(order.iter().map(|(p,_,_)| *p).collect::<Vec<_>>(),expected_order);
    let expected_silent=if failed {[0,0,0,0,1,1,1]} else {[0,0,1,0,1,1,0]};
    assert_eq!(silent,expected_silent);
    println!("resumed {order:?} silent {silent:?} counters {complete_counts:?}");
}

// The parent exits with the worker blocked at the real second first-flight call.
fn truncate() {
    let (_worker,observed,release)=start(false);
    let Notice::Issue(first)=observed.recv().unwrap() else {panic!()};
    assert_eq!(first.channel,Input::InitiatorFirst);
    assert_eq!(first.session,0);
    release.send(()).unwrap();
    assert!(matches!(observed.recv().unwrap(),Notice::Return(c,true) if c==first));
    assert!(matches!(observed.recv().unwrap(),Notice::Completed(c,[0,0,0,0,1,0,0]) if c==first));
    let Notice::Issue(second)=observed.recv().unwrap() else {panic!()};
    assert_eq!(second.channel,Input::InitiatorFirst);
    assert_eq!(second.session,1);
    assert!(matches!(observed.try_recv(),Err(TryRecvError::Empty)));
    // Keep the sender live through process exit. No release or fictional reply is injected.
    std::mem::forget(release);
    println!("truncated after first(0) returned and first(1) entered; issued 2 completed 1");
}

fn main() { exercise(false); exercise(true); truncate(); }
