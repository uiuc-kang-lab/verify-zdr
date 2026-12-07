use driver_guard::{start,dispatch,Action,Command,Feedback,Input,witness::Witness,arguments::{Arguments,Buffers},prefixes::{execute,Caller},source_dummy::{Role,from_length}};
use Input::*;
#[derive(Clone,Copy)]
enum Case { Min, Max, Bad(Input,bool), Two, Adaptive, Early }
struct Script { case:Case, index:usize, public_start:bool, rows:Vec<(Command,Action,Option<Vec<u8>>)> }
fn commands()->Vec<Command> {
    use Command::*;
    let mut c=vec![Ask(InitiatorSend,0),Ask(Start,0),Feedback(Start,0,self::Feedback::Output),Epoch];
    for ch in [Context,Prologue] {c.extend([Ask(ch,0),Feedback(ch,0,self::Feedback::Output)]);}
    c.push(Attempt(0));
    for ch in [ResponderFlight,InitiatorFirst,InitiatorFinish,InitiatorSend] {
        c.extend([Ask(ch,0),Feedback(ch,0,self::Feedback::Output)]);
    }
    c.extend([Ask(InitiatorReceive,0),Ask(ResponderReceive,0),Ask(ResponderSend,0)]);
    c
}
fn sizes(ch:Input)->(usize,usize) {
    match ch {InitiatorSend=>(9,16401),ResponderSend=>(10,61450),InitiatorReceive=>(26,61466),
        ResponderReceive=>(25,16417),InitiatorFinish|ResponderFlight=>(16,16),_=>(0,0)}
}
impl Script {
    fn new(case:Case)->Self {Self{case,index:0,public_start:false,rows:vec![]}}
    fn sample(&self)->Option<(Command,Buffers)> {
        if matches!(self.case,Case::Early) && self.index==1 {return None;}
        let cmd=*commands().get(self.index)?;
        let ch=match cmd {Command::Ask(ch,_)=>ch,_=>Start};
        let (lo,hi)=sizes(ch);
        let n=if self.index==0 {16402} else {match self.case {
            Case::Max=>hi,Case::Bad(target,large) if target==ch=>if large {hi+1} else {lo-1},
            Case::Two if ch==InitiatorSend||ch==ResponderSend=>hi+1,
            Case::Adaptive if self.public_start && ch==ResponderSend=>hi+1,_=>lo,
        }};
        Some((cmd,Buffers{key:[31;32],first:vec![73;n],second:vec![],third:vec![],original:!self.public_start,counter:0}))
    }
    fn offered(&mut self,cmd:Command,action:Action,answer:Option<Vec<u8>>) {
        if matches!(cmd,Command::Ask(Start,0)) {self.public_start=answer.as_deref()==Some(&[1]);}
        self.rows.push((cmd,action,answer));
        self.index+=1;
    }
}
impl Caller for Script {
    type Local=();
    fn choose(&self,_word:u64)->Option<(Command,Buffers)> {self.sample()}
    fn observe(&mut self,_word:u64,cmd:Command,action:Action,answer:Option<Vec<u8>>) {self.offered(cmd,action,answer)}
}
type Summary=(Input,usize,Option<bool>,Option<u64>);
fn entries(p:&Witness)->Vec<Summary> {
    p.seen.iter().map(|(c,_,a)| match a {
        Arguments::Send(b,k,n)=>(c.channel,b.len(),Some(*k),Some(*n)),
        Arguments::Receive(n,b)=>(c.channel,b.len(),None,Some(*n)),
        Arguments::Peer(_,b)=>(c.channel,b.len(),None,None),
        _=>(c.channel,0,None,None)
    }).collect()
}
fn run(case:Case,bit:bool)->(bool,bool,bool,bool,bool) {
    let (mut d,mut q)=start(1,1);let mut p=Witness::new(bit);let mut raw=Script::new(case);
    while let Some((cmd,b))=raw.sample() {
        let (a,ans)=dispatch(&mut d,&mut q,&mut p,cmd,b,0);raw.offered(cmd,a,ans);
    }
    let (mut d2,mut q2)=start(1,1);let mut p2=Witness::new(bit);let mut guarded=Script::new(case);
    let tape=vec![(0,0);30];
    let (n,cut)=execute(&mut guarded,&mut d2,&mut q2,&mut p2,&tape);
    assert_eq!(&raw.rows[..n],&guarded.rows);assert_eq!(q2.calls.as_slice(),&q.calls[..q2.calls.len()]);
    let entered=entries(&p2);let original=entries(&p);
    assert_eq!(entered,original[..entered.len()]);
    assert_eq!(guarded.rows[0].1,Action::Refused);
    let expected=matches!(case,Case::Bad(_,_)|Case::Two) || matches!(case,Case::Adaptive) && bit;
    assert_eq!(cut,expected);
    if cut {
        let rejected=&original[entered.len()];let (lo,hi)=sizes(rejected.0);
        assert!(rejected.1<lo || hi<rejected.1);assert!(matches!(raw.rows[n].1,Action::Forward(_)));
    } else {assert_eq!(n,raw.rows.len());assert_eq!(q.calls,q2.calls);}
    if matches!(case,Case::Min|Case::Max) {
        for ch in [InitiatorSend,ResponderSend,InitiatorReceive,ResponderReceive,ResponderFlight,InitiatorFinish] {
            let r=entered.iter().find(|r|r.0==ch).unwrap();let z=sizes(ch);
            assert_eq!(r.1,if matches!(case,Case::Max) {z.1}else{z.0});
            if ch==InitiatorSend||ch==ResponderSend {
                assert_eq!(r.2,Some(!bit));assert_eq!(r.3,Some(0));
                let role=if ch==InitiatorSend {Role::Request}else{Role::Response};
                let dummy=from_length(role,r.1);assert_eq!(dummy.len(),r.1);
                assert_eq!(dummy[0],if ch==InitiatorSend {1}else{2});
            }
        }
    }
    let vote=|s:&Script,stopped:bool| !stopped && s.rows.iter().any(|x| matches!(x.1,Action::Forward(c) if c.channel==ResponderSend));
    let over=|s:&Script| matches!(s.case,Case::Adaptive) && s.public_start
        && s.rows.iter().any(|x| matches!(x.1,Action::Forward(c) if c.channel==ResponderSend));
    (vote(&raw,false),vote(&guarded,cut),cut,over(&raw),over(&guarded))
}
fn main() {
    for bit in [false,true] {
        for ch in [InitiatorSend,ResponderSend,InitiatorReceive,ResponderReceive,ResponderFlight,InitiatorFinish] {
            for large in [false,true] {run(Case::Bad(ch,large),bit);}
        }
        run(Case::Max,bit);
        let (mut a,mut b,mut c)=(0,0,0);
        for (case,w) in [(Case::Min,3),(Case::Two,2),(Case::Adaptive,5),(Case::Early,1)] {
            let (raw,guarded,cut,_,_)=run(case,bit);a+=w*(raw as usize);b+=w*(guarded as usize);c+=w*(cut as usize);
        }
        assert_eq!((a,b,c),if bit {(10,3,7)}else{(10,8,2)});
        println!("primary {} {} {} {} {}",bit,11,a,b,c);
        let (mut a,mut b,mut c)=(0,0,0);
        for (case,w) in [(Case::Min,3),(Case::Early,1),(Case::Adaptive,5)] {
            let (_,_,cut,raw,guarded)=run(case,bit);a+=w*(raw as usize);b+=w*(guarded as usize);c+=w*(cut as usize);
        }
        assert_eq!((a,b,c),if bit {(5,0,5)}else{(0,0,0)});
        println!("tight {} {} {} {} {}",bit,9,a,b,c);
    }
}
