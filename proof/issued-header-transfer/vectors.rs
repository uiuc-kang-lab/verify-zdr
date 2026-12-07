use b::header::{Monitor,TransferEvent};
use b::header_lockstep::{self as transfer,Opened,SessionRound as Round};
use b::stream::{Checked,Raw,Step};
#[derive(Debug,PartialEq,Eq,Clone)]
enum Moment { Issue(usize,usize), Raw(Vec<u8>), Return(usize,Step) }
type Events=Rc<RefCell<Vec<Moment>>>;
struct Watch(Events);
impl Monitor for Watch {
    fn events(&self)->Seq<TransferEvent>{unreachable!()}
    fn issue(&mut self,o:usize,n:usize){self.0.borrow_mut().push(Moment::Issue(o,n));}
    fn returned(&mut self,o:usize,s:Step){self.0.borrow_mut().push(Moment::Return(o,s));}
}
struct Tap{pipe:Pipe,plan:VecDeque<Step>,trace:Events,barrier:bool}
impl Raw for Tap {
    fn observed(&self)->Seq<u8>{unreachable!()}
    fn received(&self)->Seq<u8>{unreachable!()}
    fn read_once(&mut self,_:&mut[u8])->Step{panic!("client writer read")}
    fn write_once(&mut self,offered:&[u8])->Step{
        self.trace.borrow_mut().push(Moment::Raw(offered.to_vec()));
        if self.barrier{
            self.barrier=false;
            let remaining=offered.len();
            let snapshot=self.trace.borrow().clone();
            std::thread::scope(|scope|{
                let (send,recv)=std::sync::mpsc::sync_channel(0);
                scope.spawn(move||{
                    assert_eq!(snapshot,vec![Moment::Issue(19,remaining),Moment::Raw(offered.to_vec())]);
                    send.send(()).unwrap();
                });
                recv.recv().unwrap();
            });
        }
        let step=self.plan.pop_front().unwrap_or(Step::Progress(offered.len()));
        if let Step::Progress(n)=step{assert!(self.pipe.write_all(&offered[..n]));}
        step
    }
    fn flush_once(&mut self)->bool{self.pipe.flush()}
}
fn grant<S,I:Io,H:Handler>(s:bridge::Local<S,I,H>,owner:usize)->bridge::Grant<S,I,H>{
    match bridge::poll(s,owner,false){bridge::Poll::Ready(r)=>r,_=>panic!("address")}
}
fn run(bits:u16,plan:&[Step],stop:bool,barrier:bool){
    // PREPARE_AUTHENTICATED_TICKET
    let word=(256+bits as u32).to_be_bytes();
    let reference=Rc::new(RefCell::new(Vec::new()));
    let raw=Tap{pipe:Pipe{bus:Rc::new(RefCell::new(Bus{input:bus.borrow().input.clone(),..Bus::default()})),server:false},
        plan:plan.iter().copied().collect(),trace:reference.clone(),barrier:false};
    let (ref_ok,_)=transfer::original(raw,&word);
    let mut active=match opened{Opened::Ready(s)=>s,_=>panic!("missing attributed edge")};
    let mut offset=0;
    for (index,&expected) in plan.iter().enumerate(){
        let (next,actual,_)=active.advance();
        assert_eq!(actual,expected);
        let e=trace.borrow();
        assert_eq!(e[3*index],Moment::Issue(owner,4-offset));
        assert_eq!(&e[3*index+1],&reference.borrow()[index]);
        assert_eq!(e[3*index+1],Moment::Raw(word[offset..].to_vec()));
        assert_eq!(e[3*index+2],Moment::Return(owner,actual));
        if let Step::Progress(n)=actual{offset+=n;}
        assert_eq!(&bus.borrow().input[88..],&word[..offset]);
        active=match next{
            Round::Again(a)=>{assert!(offset<4);a},
            Round::Done(a)=>{assert_eq!(offset,4);assert_eq!(index+1,plan.len());a},
            Round::Failed(mut io,monitor)=>{
                assert!(Rc::ptr_eq(&monitor.0,&trace));assert!(io.flush());assert_eq!(bus.borrow().flushes,1);
                assert!(!ref_ok);assert_eq!(index+1,plan.len());assert_eq!(*calls.borrow(),0);return;
            }
        };
    }
    assert!(ref_ok);
    let before_cut=trace.borrow().len();
    let (end,_,_)=active.resume::<_,_,_,TestHash,_>(stop,live,private,wire);
    if stop{assert!(matches!(end,Outcome::Stopped));assert_eq!(*calls.borrow(),0);
        assert_eq!(&bus.borrow().input[88..],&word[..offset]);assert_eq!(trace.borrow().len(),before_cut);return;}
    if offset<4{assert_eq!(trace.borrow()[before_cut],Moment::Raw(word[offset..].to_vec()));}
    let delivered=match end{Outcome::Complete(v)=>v,_=>panic!("missing private delivery")};
    assert_eq!(*calls.borrow(),1);
    assert_eq!(delivered.private.into_private_record(),[&[2][..],&ID,&[0],RETURN].concat());
    assert_eq!(bus.borrow().flushes,2);
}
fn main(){
    use Step::{Progress as N,Interrupted as I,Failed as F};
    for bits in [0,1,255,256,8191]{
        for plan in [vec![],vec![I,I],vec![N(1)],vec![N(2)],vec![N(3)],vec![N(4)],vec![I,N(1),I,N(2),N(1)]]{
            for stop in [false,true]{run(bits,&plan,stop,bits==1 && plan==vec![N(1)]);}
        }
        for plan in [vec![N(0)],vec![F],vec![I,N(1),F],vec![N(2),I,N(0)]]{run(bits,&plan,false,false);}
    }
    println!("35 private deliveries, 35 stops, 20 terminal returns, 2 in-call barriers");
}
