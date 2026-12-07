// In-memory lanes. A's first short return is visible before B's subsequent
// interrupt/retry. The old checkpoint quota entry is never called on these lanes.
use b::endpoint::returned::{self as bank,Lane,Progress};
type LaneT=Lane<noise::Primitives,HashChoiceOnly,ExampleHandler,Pipe,ReturnedRaw,Watch>;

fn returned_lane(owner:usize,generation:usize,bits:u16,tap:Rc<RefCell<Tap>>,plan:&[Step])
    ->(LaneT,Rc<RefCell<Bus>>,Rc<RefCell<usize>>,Events){
    let (h,service,peer,packet,pipe,bus,calls)=parts(owner,tap,bits);
    let events=Rc::new(RefCell::new(Vec::new()));
    let writer=Checked::new(ReturnedRaw{pipe,plan:plan.iter().copied().collect(),trace:events.clone(),barrier:false});
    let row=Entry::enroll(generation,owner,h,Waiting{service,peer,packet,out:writer});
    let lane=Lane::open(row,Watch(events.clone())).ok().unwrap();
    (lane,bus,calls,events)
}

fn returned_schedule(stop_a:bool){
    let tap=Rc::new(RefCell::new(Tap::new()));
    let (a,ab,ac,ae)=returned_lane(19,7,1,tap.clone(),&[Step::Progress(1),Step::Progress(1)]);
    let (b,bb,bc,be)=returned_lane(23,5,255,tap.clone(),&[Step::Interrupted,Step::Progress(3)]);
    let (ka,kb)=((0,7),(1,5));
    let mut rows=vec![a,b];
    assert!(matches!(bank::advance_at(&mut rows,ka),Progress::Again(Step::Progress(1))));
    assert!(matches!(bank::advance_at(&mut rows,kb),Progress::Again(Step::Interrupted)));
    assert!(matches!(bank::advance_at(&mut rows,ka),Progress::Again(Step::Progress(1))));
    assert!(matches!(bank::advance_at(&mut rows,kb),Progress::Again(Step::Progress(3))));
    let wa=257u32.to_be_bytes();let wb=511u32.to_be_bytes();
    assert_eq!(*ae.borrow(),[Moment::Issue(19,4),Moment::Raw(wa.to_vec()),Moment::Return(19,Step::Progress(1)),
        Moment::Issue(19,3),Moment::Raw(wa[1..].to_vec()),Moment::Return(19,Step::Progress(1))]);
    assert_eq!(*be.borrow(),[Moment::Issue(23,4),Moment::Raw(wb.to_vec()),Moment::Return(23,Step::Interrupted),
        Moment::Issue(23,4),Moment::Raw(wb.to_vec()),Moment::Return(23,Step::Progress(3))]);
    let before=tap.borrow().ops.clone();
    assert!(matches!(bank::finish_at::<_,_,_,_,_,_,TestHash>(&mut rows,ka,false),R::Quiet));
    assert!(bank::install_at(&mut rows,(0,8)).is_none());
    assert!(bank::install_at(&mut rows,(4,7)).is_none());
    let bmon=bank::install_at(&mut rows,kb).unwrap();
    assert!(Rc::ptr_eq(&bmon.0,&be));
    assert!(matches!(bank::advance_at(&mut rows,kb),Progress::Quiet));
    let amon=bank::install_at(&mut rows,ka).unwrap();
    assert!(Rc::ptr_eq(&amon.0,&ae));
    assert!(bank::install_at(&mut rows,ka).is_none());
    assert!(matches!(bank::finish_at::<_,_,_,_,_,_,TestHash>(&mut rows,(1,6),false),R::Quiet));
    assert_eq!(tap.borrow().ops,before);
    assert_eq!(tap.borrow().emitted(19,true),wa[..2]);
    assert_eq!(tap.borrow().emitted(23,true),wb[..3]);
    let answer=match bank::finish_at::<_,_,_,_,_,_,TestHash>(&mut rows,kb,false){
        R::End(Outcome::Complete(s),_)=>s.private.into_private_record(),_=>panic!("B did not complete")
    };
    assert_eq!(answer,[&[2][..],&ID,&[0],RETURN].concat());
    assert_eq!(tap.borrow().emitted(19,true),wa[..2]);
    let a_end=bank::finish_at::<_,_,_,_,_,_,TestHash>(&mut rows,ka,stop_a && answer[9]==0);
    if stop_a{assert!(matches!(a_end,R::End(Outcome::Stopped,_)));}else{
        let second=match a_end{R::End(Outcome::Complete(s),_)=>s.private.into_private_record(),_=>panic!("A did not complete")};
        assert_eq!(second,answer);
    }
    assert!(matches!(bank::finish_at::<_,_,_,_,_,_,TestHash>(&mut rows,kb,false),R::Quiet));
    assert_eq!((*ac.borrow(),*bc.borrow()),(usize::from(!stop_a),1));
    for (id,bus,word,done) in [(19,ab,wa,!stop_a),(23,bb,wb,true)]{
        let bytes=tap.borrow().emitted(id,true);assert_eq!(bytes,bus.borrow().input[88..]);
        if done{
            assert_eq!(&bytes[..4],word);
            let response=tap.borrow().emitted(id,false);
            assert!(!response.is_empty());assert_eq!(&bytes[bytes.len()-36..],frame(&digest(&response[4..])));
        }else{assert_eq!(bytes,word[..2]);}
    }
}
fn returned_terminal(){
    for step in [Step::Progress(0),Step::Failed,Step::Progress(4)]{
        let tap=Rc::new(RefCell::new(Tap::new()));
        let (one,_,calls,events)=returned_lane(19,7,1,tap.clone(),&[step]);
        let mut rows=vec![one];let out=bank::advance_at(&mut rows,(0,7));
        match step{
            Step::Progress(4)=>{
                assert!(matches!(out,Progress::Done(Step::Progress(4))));
                let before=tap.borrow().ops.clone();
                assert!(matches!(bank::advance_at(&mut rows,(0,7)),Progress::Quiet));
                assert!(bank::install_at(&mut rows,(0,7)).is_some());
                assert_eq!(tap.borrow().ops,before);
                assert!(matches!(bank::finish_at::<_,_,_,_,_,_,TestHash>(&mut rows,(0,7),true),R::End(Outcome::Stopped,_)));
            },
            _=>{
                let m=match out{Progress::Failed(result,_writer,m)=>{assert_eq!(result,step);m},_=>panic!("lost terminal writer")};
                assert!(Rc::ptr_eq(&m.0,&events));assert!(bank::install_at(&mut rows,(0,7)).is_none());
                assert!(matches!(bank::finish_at::<_,_,_,_,_,_,TestHash>(&mut rows,(0,7),false),R::Quiet));
                assert!(tap.borrow().emitted(19,true).is_empty());
            },
        }
        assert_eq!(*calls.borrow(),0);
    }
}
