#[allow(dead_code)]
mod vectors {
    include!("application_scheduler_vectors.rs");
    use application_scheduler::flight_sessions::first_read_pool::flight_stream::flight_history::Origin;

    pub fn run() {
        let (mut scheduler, journal) = configured(&[0,1]);
        for ctx in 0..2 {
            let flight = first_wire(&mut scheduler,ctx,true);
            first_read(&mut scheduler,ctx,&flight,true);
            let answer = drain(&mut scheduler,Server,ctx,true);
            body(&mut scheduler,Client,ctx,&answer);
            applied(&mut scheduler,Client,ctx,Event::SendRecord(vec![0x41;17],true),true);
            let request = drain(&mut scheduler,Client,ctx,true);
            body(&mut scheduler,Server,ctx,&request);
        }
        let first_send = journal.borrow().len();
        applied(&mut scheduler,Server,0,Event::SendRecord(vec![0x52;10],true),true);
        let first_wire = drain(&mut scheduler,Server,0,true);
        let early = journal.borrow().len();
        body(&mut scheduler,Client,1,&first_wire);
        assert_eq!(scheduler.classified_origin(early),Some(Origin::Missing));
        let later = journal.borrow().len();
        applied(&mut scheduler,Server,1,Event::SendRecord(vec![0x52;10],true),true);
        let second_wire = drain(&mut scheduler,Server,1,true);
        assert_eq!(first_wire,second_wire);
        assert!(first_send<early && early<later);
        assert_eq!(scheduler.classified_origin(early),Some(Origin::Missing));
        let end = journal.borrow().len();
        body(&mut scheduler,Client,0,&first_wire);
        assert_eq!(scheduler.classified_origin(end),Some(Origin::Unique(first_send)));
        assert_eq!(journal.borrow()[early].call.context,1);
        assert_eq!(journal.borrow()[end].call.context,0);
    }
}
fn main() {
    vectors::run();
    println!("two contexts: earlier foreign publication, later equal local publication, stable Missing, local Unique");
}
