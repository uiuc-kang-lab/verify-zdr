#[allow(dead_code)]
mod vectors {
    include!("application_scheduler_vectors.rs");
    use application_scheduler::flight_sessions::first_read_pool::flight_stream::flight_history::Origin;

    pub fn run() {
        let (mut s,journal)=configured(&[1,1]);
        let first=first_wire(&mut s,0,true);
        first_wire(&mut s,1,true);
        first_read(&mut s,1,&first,true);
        let second=drain(&mut s,Server,1,true);
        body(&mut s,Client,0,&second);
        body(&mut s,Client,1,&second);
        let mut requests=Vec::new();
        for id in 0..2 {
            let i=journal.borrow().len();
            applied(&mut s,Client,id,Event::SendRecord(vec![0x41;17],true),true);
            let wire=drain(&mut s,Client,id,true);
            let label=journal.borrow()[i].call;
            assert_eq!((label.context,label.session),(1,id));
            assert_eq!(s.classified_origin(i),None);
            requests.push(wire);
        }
        assert_eq!(requests[0],requests[1]);
        let req=journal.borrow().len();
        body(&mut s,Server,1,&requests[0]);
        assert_eq!(s.classified_origin(req),Some(Origin::Ambiguous));
        let send=journal.borrow().len();
        applied(&mut s,Server,1,Event::SendRecord(vec![0x52;10],true),true);
        let wire=drain(&mut s,Server,1,true);
        let i=journal.borrow().len();
        body(&mut s,Client,0,&wire);
        assert_eq!(s.classified_origin(i),Some(Origin::Unique(send)));
        let mut changed=wire.clone();
        changed[4]^=128;
        let j=journal.borrow().len();
        body(&mut s,Client,1,&changed);
        assert_eq!(s.classified_origin(j),Some(Origin::Missing));
        let count=journal.borrow().len();
        assert!(!matches!(s.step(Server,1,Event::SendRecord(vec![0x52;10],true)),Outcome::Applied(true)));
        assert_eq!(journal.borrow().len(),count);
        assert_eq!(s.classified_origin(count),None);
    }
}
fn main(){
    vectors::run();
    println!("same-context request collision from attempts 0 and 1; response unique, missing, and refusal");
}
