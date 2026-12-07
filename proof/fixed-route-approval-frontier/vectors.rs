// Only previously published test keys and an intentionally invalid issuer are used.
use b::route_deadline::{self as deadline, Budget, Choice, Result as GateResult};
fn deadline_cases(){
    // Each budget dimension is checked before the actual one-use service is consumed.
    for index in 0..8 {
        let (route,trace,handler)=wired(Mode::Ordinary,3,1);
        let mut left=[3;8];left[index]=1;let mut fixed=deadline::Fixed::mount(3,route,Budget{left});
        let mut denied=[1;8];denied[index]=2;let mut policy=Forward::new(Some(Stage::Challenge));
        let before=(trace.borrow().frames,trace.borrow().read,*handler.borrow());
        assert!(matches!(fixed.step(&denied,Choice::Forward,&mut policy),GateResult::BudgetStop));
        assert_eq!(fixed.remaining(),left);assert_eq!(before,(trace.borrow().frames,trace.borrow().read,*handler.borrow()));
        // A later cheaper quote cannot revive the closed controller.
        assert!(matches!(fixed.step(&[0;8],Choice::Forward,&mut policy),GateResult::BudgetStop));
        assert_eq!(fixed.remaining(),left);
        assert_eq!(before,(trace.borrow().frames,trace.borrow().read,*handler.borrow()));
    }
    for present in [false,true] {
        let (enrolled,trace,handler)=wired(Mode::NoAuthority,3,1);
        let route=if present{enrolled}else{Route::<Mounted>::unavailable(1)};
        let mut fixed=deadline::Fixed::mount(3,route,Budget{left:[4;8]});let mut policy=Forward::new(None);
        let wait=fixed.step(&[1;8],Choice::Wait,&mut policy);
        assert!(matches!(wait,GateResult::Returned(Outcome::Waiting)));
        assert_eq!(fixed.remaining(),[3;8]);assert_eq!((trace.borrow().frames,trace.borrow().read),(0,0));
        let answer=fixed.step(&[2;8],Choice::Forward,&mut policy);
        if present{assert!(matches!(answer,GateResult::Returned(Outcome::Service(End::Refused(Stage::Challenge)))));
            assert_eq!((trace.borrow().frames,trace.borrow().read),(0,36));
        }else{assert!(matches!(answer,GateResult::Returned(Outcome::Unavailable)));}
        assert_eq!(fixed.remaining(),[1;8]);assert_eq!(*handler.borrow(),0);
    }
    let mut stock=b::nitro_client::Attested{authority:Audit,noise:HashChoiceOnly};
    let policy=b::policy::Policy{platform:b"aws-nitro-enclaves-v1",measurement:&[0;48],deployment:&[[0;32];4]};
    let (accepted,_)=b::route_gap::test(&mut stock,policy,&NONCE,&[],Ghost::assume_new(),Ghost::assume_new());
    assert!(!accepted);
}

struct Scripted {stop:Option<Stage>,calls:Vec<(usize,Stage,bool)>}
impl b::transparent_driver::Policy for Scripted{
    fn calls(&self)->Seq<(usize,Stage,bool)>{unreachable!()}
    fn next(&mut self,owner:usize,stage:Stage)->bool{let yes=self.stop!=Some(stage);self.calls.push((owner,stage,yes));yes}
}
fn paired_deadlines(){
    for (mode,stop,terminal) in [(Mode::Ordinary,None,End::Matched),
        (Mode::ShortReceipt,None,End::Refused(Stage::Receipt)),
        (Mode::Ordinary,Some(Stage::First),End::Stopped(Stage::First)),
        (Mode::NoAuthority,None,End::Refused(Stage::Challenge))]{
        let run=||{
            let (work,t,handler)=wired(mode,3,1);let mut peer=deadline::Fixed::mount(3,work,Budget{left:[5;8]});
            let mut policy=Scripted{stop,calls:vec![]};
            assert!(matches!(peer.step(&[1;8],Choice::Wait,&mut policy),GateResult::Returned(Outcome::Waiting)));
            assert!(policy.calls.is_empty());assert!(t.borrow().wire.is_empty());assert!(t.borrow().delivered.is_empty());
            assert!(matches!(peer.step(&[2;8],Choice::Forward,&mut policy),GateResult::Returned(Outcome::Service(s)) if s==terminal));
            let calls=policy.calls.clone();
            assert!(matches!(peer.step(&[1;8],Choice::Forward,&mut policy),GateResult::Returned(Outcome::NoCredit)));
            assert!(calls==policy.calls);assert_eq!(peer.remaining(),[1;8]);
            let trace=t.borrow();let h=*handler.borrow();assert_eq!(trace.read,trace.delivered.len());
            if trace.frames>0{assert!(trace.marker_rejected);}
            (trace.wire.clone(),trace.delivered.clone(),trace.read,trace.frames,trace.verified_answer,h,calls,peer.remaining())
        };
        let left=run();let right=run();assert!(left==right);
    }
}
