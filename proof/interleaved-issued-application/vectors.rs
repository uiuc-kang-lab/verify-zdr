use interleaved::{
    dispatch::{Action, Phase},
    endpoint::{self, Entry, Return, Waiting},
    relay::Relay,
};

type E = Entry<noise::Primitives, HashChoiceOnly, ExampleHandler, Pipe, Pipe>;
type R = Return<noise::Primitives, HashChoiceOnly, ExampleHandler>;

struct Tap {
    journal: Relay,
    ops: Vec<(usize,bool,bool,Vec<u8>)>,
}
impl Tap {
    fn new() -> Self { Self { journal:Relay::new(), ops:Vec::new() } }
    fn write(&mut self,id:usize,to_service:bool,bytes:&[u8]) {
        let (n,_) = interleaved::physical::commit(&mut self.journal,id,to_service,bytes,bytes.len());
        assert_eq!(n,bytes.len());
        self.ops.push((id,to_service,true,bytes.to_vec()));
    }
    fn read(&mut self,id:usize,to_service:bool,bytes:&[u8]) {
        let mut observed = vec![0;bytes.len()];
        let (n,_) = interleaved::physical::receive(&mut self.journal,id,to_service,&mut observed,bytes.len());
        assert_eq!(n,bytes.len());
        assert_eq!(observed,bytes);
        self.ops.push((id,to_service,false,observed));
    }
    fn emitted(&self,id:usize,d:bool) -> Vec<u8> {
        self.ops.iter().filter(|x|x.0==id && x.1==d && x.2)
            .flat_map(|x|x.3.iter().copied()).collect()
    }
}

fn prepare(owner:usize,generation:usize,bits:u16,tap:Rc<RefCell<Tap>>)
    ->(E,Rc<RefCell<Bus>>,Rc<RefCell<usize>>) {
    // PARENT_ENROLLMENT
    bus.borrow_mut().tap=Some((owner,tap));
    let waiting=Waiting { service:live,peer:private,packet:wire,out:io };
    (Entry::enroll(generation,owner,h,waiting),bus,calls)
}

fn send(bank:&mut[E],slot:usize,generation:usize,phase:Phase)->R {
    endpoint::recorded_turn::<_,_,_,_,_,TestHash>(bank,Action{address:(slot,generation),phase})
}

fn run(first_closes:bool,fail_flush:bool) {
    let tap=Rc::new(RefCell::new(Tap::new()));
    let (a,abus,acalls)=prepare(19,7,1,tap.clone());
    let (b,bbus,bcalls)=prepare(23,5,255,tap.clone());
    abus.borrow_mut().fail_receipt=fail_flush;
    let mut bank=vec![a,b];
    assert!(matches!(send(&mut bank,0,7,Phase::Checkpoint(2)),R::Checkpoint(_)));
    assert!(matches!(send(&mut bank,1,5,Phase::Checkpoint(3)),R::Checkpoint(_)));
    let saved=tap.borrow().ops.clone();
    assert!(matches!(send(&mut bank,0,8,Phase::Finish(false)),R::Quiet));
    assert!(matches!(send(&mut bank,4,7,Phase::Finish(false)),R::Quiet));
    assert!(matches!(send(&mut bank,0,7,Phase::Checkpoint(1)),R::Quiet));
    assert_eq!(tap.borrow().ops,saved);
    // The host receives one explicit decision bit from the private environment.
    // Other than the private environment's choice, the next action sees public data.
    let b_reply=send(&mut bank,1,5,Phase::Finish(false));
    let record=match b_reply {
        R::End(Outcome::Complete(s),_)=>s.private.into_private_record(),
        _=>panic!("wrong recipient or incomplete reply"),
    };
    assert_eq!(record,[&[2][..],&ID,&[0],RETURN].concat());
    let signal=first_closes && record[9]==0;
    assert_eq!(tap.borrow().emitted(19,true),saved[0].3);
    let a_reply=send(&mut bank,0,7,Phase::Finish(signal));
    if signal {
        assert!(matches!(a_reply,R::End(Outcome::Stopped,_)));
        assert_eq!(tap.borrow().emitted(19,true),saved[0].3);
    } else if fail_flush {
        assert!(matches!(a_reply,R::End(Outcome::Incomplete,_)));
    } else {
        let result=match a_reply {R::End(Outcome::Complete(s),_)=>s.private.into_private_record(),_=>panic!("no reply")};
        assert_eq!(result,record);
    }
    let before=tap.borrow().ops.len();
    assert!(matches!(send(&mut bank,0,7,Phase::Finish(false)),R::Quiet));
    assert!(matches!(send(&mut bank,1,5,Phase::Finish(false)),R::Quiet));
    assert_eq!(tap.borrow().ops.len(),before);
    assert_eq!(*acalls.borrow(),usize::from(!signal));
    assert_eq!(*bcalls.borrow(),1);
    for (id,bus,full) in [(19,abus,!signal),(23,bbus,true)] {
        let bus=bus.borrow();
        assert_eq!(tap.borrow().emitted(id,true),bus.input[88..]);
        let response=tap.borrow().emitted(id,false);
        if full {
            assert!(response.len()>=30);
            assert!(bus.output.ends_with(&response));
            assert_eq!(&bus.input[bus.input.len()-36..],frame(&digest(&response[4..])));
        } else {assert!(response.is_empty());}
    }
}

fn main() {
    run(true,false);
    run(false,false);
    run(false,true);
    println!("3 schedules; 6 checkpoints; 4 private records; 1 stopped session; 1 failed receipt flush; 15 quiet turns; all addressed FIFO bytes matched");
}
