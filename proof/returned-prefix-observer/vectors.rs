use interleaved::{journal::Journal,observed,sensor::{self,Listener,Notice,Sensor}};
type BusJournal=Rc<RefCell<Vec<(Address,Notice)>>>;
struct ListenerFixture{shared:BusJournal, original:Events}
impl Listener for ListenerFixture{
    fn word(&self)->Seq<(Address,Notice)>{unreachable!()}
    fn observe(&mut self,at:Address,n:Notice){
        self.shared.borrow_mut().push((at,n));
        self.original.borrow_mut().push(match n {
            Notice::Issue(id,d)=>Moment::Issue(id,d),Notice::Return(id,k)=>Moment::Return(id,k)
        });
    }
}
struct InCall{raw:ReturnedRaw,shared:BusJournal, at:Address,id:usize,live:Rc<RefCell<usize>>}
impl Raw for InCall {
    fn observed(&self)->Seq<u8>{unreachable!()}
    fn received(&self)->Seq<u8>{unreachable!()}
    fn read_once(&mut self,b:&mut[u8])->Step{self.raw.read_once(b)}
    fn write_once(&mut self,b:&[u8])->Step{
        if let Some(n)=sensor::issued(self.shared.borrow().as_slice(),self.at,self.id){
            assert_eq!(n,b.len());
            if *self.live.borrow()==0{
                let calls=self.shared.borrow();
                assert_eq!(observed::nominated(&[],&calls,self.at,self.id,0),Some(vec![]));
                assert_eq!(observed::nominated(&[],&calls,self.at,self.id,1),None);
                assert_eq!(observed::nominated(&[],&calls,(self.at.0,self.at.1+1),self.id,0),None);
            }
            assert!(sensor::issued(self.shared.borrow().as_slice(),(self.at.0,self.at.1+1),self.id).is_none());
            *self.live.borrow_mut()+=1;
        }
        self.raw.write_once(b)
    }
    fn flush_once(&mut self)->bool{self.raw.flush_once()}
}
type SignalLane=Lane<noise::Primitives,HashChoiceOnly,ExampleHandler,Pipe,InCall,Sensor<ListenerFixture>>;
type Actual=Journal<noise::Primitives,HashChoiceOnly,ExampleHandler,Pipe,InCall,Sensor<ListenerFixture>,TestHash>;
fn real_lane(at:Address,id:usize,bits:u16,plan:&[Step],tap:Rc<RefCell<Tap>>,shared:BusJournal,live:Rc<RefCell<usize>>)
    ->(SignalLane,Rc<RefCell<Bus>>){
    let (h,service,peer,packet,pipe,bus,_)=parts(id,tap,bits);
    let events=Rc::new(RefCell::new(Vec::new()));
    let raw=ReturnedRaw{pipe,plan:plan.iter().copied().collect(),trace:events.clone(),barrier:false};
    let writer=Checked::new(InCall{raw,shared:shared.clone(),at,id,live});
    let entry=Entry::enroll(at.1,id,h,Waiting{service,peer,packet,out:writer});
    let monitor=Sensor::new(at,ListenerFixture{shared,original:events});
    (Lane::open(entry,monitor).ok().unwrap(),bus)
}
fn compare(j:&Actual,at:Address,real:&[u8]){
    for k in 0..=4{
        let want=if k<=real.len(){Some(real[..k].to_vec())}else{None};
        assert_eq!(j.wire_prefix(at,k),want);
        assert_eq!(observed::latch(j.transfer_rows(),at,k),want);
    }
}
fn two_live(incomplete:bool,tracking_b:bool) {
    let a=(0,7);let b=(1,5);
    let shared=Rc::new(RefCell::new(Vec::new()));let live=Rc::new(RefCell::new(0));
    let tap=Rc::new(RefCell::new(Tap::new()));
    let (la,abus)=real_lane(a,19,1,&[Step::Progress(1),Step::Progress(1)],tap.clone(),shared.clone(),live.clone());
    let (lb,_)=real_lane(b,23,255,&[Step::Interrupted,Step::Progress(3)],tap.clone(),shared.clone(),live.clone());
    let d=interleaved::driver::Driver::open(vec![la,lb],if tracking_b{b}else{a},0);
    let mut j=Actual::start(d);
    assert_eq!(j.private_status(),Some(false));assert_eq!(j.whole_cut(),Some(false));
    compare(&j,a,&[]);compare(&j,b,&[]);
    assert_eq!(observed::nominated(j.transfer_rows(),&[],a,19,0),None);
    assert_eq!(j.raw((0,8)),None);assert!(shared.borrow().is_empty());
    for (at,id,n) in [(a,19,1),(b,23,0),(a,19,1),(b,23,3)]{
        let old=tap.borrow().emitted(id,true).len();
        let expected=if n==0{Step::Interrupted}else{Step::Progress(n)};
        assert_eq!(j.raw(at),Some(expected));
        assert_eq!(observed::nominated(j.transfer_rows(),&[],at,id,0),Some(vec![]));
        assert_eq!(observed::nominated(j.transfer_rows(),&[],(at.0,at.1+1),id,0),None);
        let bytes=tap.borrow().emitted(id,true);
        let r=j.transfer_rows().last().unwrap();assert_eq!(r.address,at);assert_eq!(r.result,expected);
        assert_eq!(r.bytes,bytes[old..]);
        compare(&j,a,&tap.borrow().emitted(19,true));compare(&j,b,&tap.borrow().emitted(23,true));
        compare(&j,(at.0,at.1+1),&[]);
        assert_eq!(j.private_status(),Some(false));assert_eq!(j.whole_cut(),None);
        assert_eq!(sensor::issued(shared.borrow().as_slice(),at,id),None);
    }
    assert_eq!(*live.borrow(),4);
    let pre=tap.borrow().ops.len();
    assert!(matches!(j.control(b,Op::Install,&[0]),Out::Installed));assert_eq!(pre,tap.borrow().ops.len());
    let answer=match j.control(b,Op::Finish(false),&[0]){Out::Delivered(r)=>r,_=>panic!("wrong B return")};
    assert_eq!(answer[9],0);assert_eq!(j.private_status(),Some(tracking_b));assert_eq!(j.whole_cut(),None);
    assert!(matches!(j.control(a,Op::Install,&[1]),Out::Installed));assert_eq!(j.whole_cut(),Some(tracking_b));
    assert_eq!(j.transfer_rows().len(),4);
    abus.borrow_mut().fail_receipt=incomplete;
    let result=j.control(a,Op::Finish(!incomplete),&[1]);
    if incomplete{
        assert!(matches!(result,Out::Incomplete));assert_eq!(j.private_status(),if tracking_b{Some(true)}else{None});assert_eq!(j.whole_cut(),None);
    }else{
        assert!(matches!(result,Out::Stopped));assert_eq!(j.private_status(),Some(true));
    }
    assert_eq!(j.raw(a),None);assert_eq!(j.transfer_rows().len(),4);
}
fn partial_error(k:usize,error:Step){
    let at=(0,7);let shared=Rc::new(RefCell::new(Vec::new()));let live=Rc::new(RefCell::new(0));
    let tap=Rc::new(RefCell::new(Tap::new()));
    let mut plan=vec![];if k>0{plan.push(Step::Progress(k));}plan.push(error);
    let (lane,_)=real_lane(at,19,1,&plan,tap.clone(),shared.clone(),live.clone());
    let mut j=Actual::start(interleaved::driver::Driver::open(vec![lane],at,0));
    if k>0{assert_eq!(j.raw(at),Some(Step::Progress(k)));}
    assert_eq!(j.raw(at),Some(error));assert_eq!(j.transfer_rows().last().unwrap().bytes.len(),0);
    assert_eq!(j.raw(at),None);assert_eq!(j.whole_cut(),None);assert_eq!(j.private_status(),Some(false));
    let committed=tap.borrow().emitted(19,true);assert_eq!(committed.len(),k);compare(&j,at,&committed);
    assert_eq!(*live.borrow(),plan.len());assert_eq!(sensor::issued(shared.borrow().as_slice(),at,19),None);
}
fn complete_before_install(){
    let a=(0,7);let b=(1,5);let shared=Rc::new(RefCell::new(Vec::new()));let live=Rc::new(RefCell::new(0));
    let tap=Rc::new(RefCell::new(Tap::new()));
    let (la,_)=real_lane(a,19,1,&[Step::Progress(4)],tap.clone(),shared.clone(),live.clone());
    let (lb,_)=real_lane(b,23,255,&[Step::Progress(4)],tap.clone(),shared.clone(),live.clone());
    let mut j=Actual::start(interleaved::driver::Driver::open(vec![la,lb],b,0));
    assert_eq!(j.raw(b),Some(Step::Progress(4)));compare(&j,a,&[]);
    assert_eq!(j.raw(a),Some(Step::Progress(4)));
    let x=tap.borrow().emitted(19,true);let y=tap.borrow().emitted(23,true);
    assert_ne!(x,y);compare(&j,a,&x);compare(&j,b,&y);
    assert_eq!(j.whole_cut(),None);assert_eq!(j.private_status(),Some(false));assert_eq!(*live.borrow(),2);
    assert_eq!(j.raw(a),None);assert_eq!(j.transfer_rows().len(),2);
}
fn prefix_vectors(){
    complete_before_install();
    two_live(false,true);two_live(true,true);two_live(true,false);
    for k in 0..4{partial_error(k,Step::Progress(0));partial_error(k,Step::Failed);}
    std::fs::write("returned-prefix-result.txt","4 overlapping schedules; 8 terminal prefixes; 28 witnessed unreturned calls; 1 preserved earlier match and 1 unresolved failed finish\n").unwrap();
}
