#[allow(dead_code)]
mod tests {
    include!("receipt_fixture.rs");
    use application_scheduler::application_lane::{ReceiptOperations, ReceiptWork};
    use application_scheduler::InstrumentedScheduler;

    #[derive(Debug,PartialEq)]
    enum Observed { Hash(Vec<u8>), Compare(Vec<u8>,[u8;32]) }
    thread_local! {static TRACE:RefCell<Vec<Observed>>=const {RefCell::new(Vec::new())};}
    struct RecordingHash;
    impl Digest for RecordingHash {
        fn digest(v:&[u8])->[u8;32] { TestDigest::digest(v) }
    }
    impl ReceiptOperations for RecordingHash {
        fn start()->Self {Self}
        fn hash_response(&mut self,v:&[u8])->[u8;32] {
            TRACE.with(|t|t.borrow_mut().push(Observed::Hash(v.to_vec())));
            Self::digest(v)
        }
        fn compare_receipt(&mut self,b:&[u8],d:&[u8;32])->bool {
            TRACE.with(|t|t.borrow_mut().push(Observed::Compare(b.to_vec(),*d)));
            b == d
        }
    }

    fn ready(n:usize,flush:bool)->(Machine,Journal,Vec<u8>) {
        let (mut s,seen) = configured(&[0]);
        let wire = first_wire(&mut s,0,true);
        first_read(&mut s,0,&wire,true);
        drain(&mut s,Server,0,true);
        body(&mut s,Server,0,&framed(&[0x95;25]));
        applied(&mut s,Server,0,Event::SendRecord(vec![0x82;n],true),true);
        let response = drain(&mut s,Server,0,flush);
        assert_eq!(response.len(),4+n+16);
        (s,seen,response[4..].to_vec())
    }

    fn observe(s:&mut Machine,id:usize,event:Event)->(Outcome,Option<ReceiptWork>) {
        let mut result = Some(ReceiptWork {hashed_bytes:usize::MAX,compared:true});
        let outcome = s.observed_step(Server,id,event,&mut result);
        (outcome,result)
    }

    pub fn completed(n:usize,wrong:bool,plaintext:usize) {
        let (mut s,journal,response) = ready(plaintext,true);
        let count = journal.borrow().len();
        let digest = RecordingHash::digest(&response);
        let mut received = digest[..n].to_vec();
        if wrong {received[n-1] ^= 0x80;}
        let wire = framed(&received);
        for chunk in [&wire[..2],&wire[2..4],&wire[4..5],&wire[5..]] {
            if chunk.is_empty() {continue;}
            assert!(observe(&mut s,0,Event::Dispatch).1.is_none());
            assert!(observe(&mut s,0,Event::Read(Transfer::Interrupted)).1.is_none());
            assert!(observe(&mut s,0,Event::Read(Transfer::Progress(chunk))).1.is_none());
        }
        assert!(observe(&mut s,1,Event::Dispatch).1.is_none());
        TRACE.with(|t|assert!(t.borrow().is_empty()));
        assert_eq!(s.next_read(Server,0),None);
        assert_eq!(s.status(Server,0),Position::Application(Stage::Reading(application_scheduler::application_frame::Phase::Receipt)));
        let (out,work) = observe(&mut s,0,Event::Dispatch);
        assert!(matches!(out,Outcome::Applied(true)));
        assert_eq!(work,Some(ReceiptWork{hashed_bytes:response.len(),compared:n==32}));
        assert_eq!(s.status(Server,0),Position::Application(if n==32 && !wrong {Stage::Done} else {Stage::Closed}));
        for _ in 0..3 {
            assert!(observe(&mut s,0,Event::Dispatch).1.is_none());
            assert!(observe(&mut s,0,Event::Read(Transfer::Progress(&wire[..4]))).1.is_none());
        }
        let mut expected = vec![Observed::Hash(response)];
        if n==32 {expected.push(Observed::Compare(received,digest));}
        TRACE.with(|t|assert_eq!(t.take(),expected));
        assert_eq!(count,journal.borrow().len());
    }

    pub fn fails(mode:usize) {
        let (mut s,seen,_) = ready(32,mode!=0);
        let n = seen.borrow().len();
        match mode {
            0 => {},
            1 => {observe(&mut s,0,Event::Read(Transfer::Progress(&[0;4])));},
            2 => {observe(&mut s,0,Event::Read(Transfer::Progress(&[0,0,0,33])));},
            3 => {observe(&mut s,0,Event::Read(Transfer::Stopped));},
            4 => {
                observe(&mut s,0,Event::Read(Transfer::Progress(&[0,0,0,7])));
                observe(&mut s,0,Event::Read(Transfer::Progress(&[1,2])));
                observe(&mut s,0,Event::Read(Transfer::Stopped));
            },
            _ => unreachable!(),
        }
        assert_eq!(s.status(Server,0),Position::Application(Stage::Closed));
        assert!(observe(&mut s,0,Event::Dispatch).1.is_none());
        TRACE.with(|t|assert!(t.borrow().is_empty()));
        assert_eq!(n,seen.borrow().len());
    }
}

fn main() {
    for n in 1..32 {tests::completed(n,false,if n==31 {61450} else {10+n});}
    tests::completed(32,false,10);
    tests::completed(32,true,61450);
    for mode in 0..5 {tests::fails(mode);}
    println!("31 short receipts, full match and mismatch, 5 no-work failures, exact private inputs and 99 repeated dispatches");
}
