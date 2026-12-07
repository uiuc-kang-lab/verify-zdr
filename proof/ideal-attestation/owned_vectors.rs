// The selected service provider and resolver run here. Only evidence issuance
// and the workload are fixtures; the separate Verus theorem uses Producer.
use confined_boundary::{composition::Handler,effects::{self,Io,measured_prelude::{self as public,owned}},
                        preimage,Completion};
use confined_tee::{channel,noise::Primitives};
use sha2::{Digest,Sha256};
use snow::resolvers::DefaultResolver;
use std::{cell::RefCell,collections::VecDeque,rc::Rc};

fn frame(body:&[u8])->Vec<u8> {[(body.len() as u32).to_be_bytes().as_slice(),body].concat()}
struct Evidence;
impl channel::EvidenceProvider for Evidence {
    fn evidence(&mut self,binding:[u8;32])->Result<Vec<u8>,channel::Error>{Ok(binding.to_vec())}
}
#[derive(Clone,Copy)]
enum Mode {Success,Rejected,Cancelled,Failed,Oversize}
struct Function {calls:Rc<RefCell<Vec<Vec<u8>>>>,mode:Mode}
impl Handler for Function {
    fn invoke(&mut self,request:&[u8],out:&mut[u8])->Completion {
        self.calls.borrow_mut().push(request.to_vec());
        out.fill(0xd3);
        match self.mode {
            Mode::Success=>{for (a,b) in out.iter_mut().zip(request.iter().rev()){*a=*b;}Completion::Complete(request.len())},
            Mode::Rejected=>Completion::Rejected,Mode::Cancelled=>Completion::Cancelled,
            Mode::Failed=>Completion::Failed,Mode::Oversize=>Completion::Complete(out.len()+1),
        }
    }
}
struct HandshakeIo {
    input:VecDeque<u8>, write:Vec<u8>, peer:Option<owned::Peer<Primitives>>,
    pending:Option<owned::Pending<Primitives>>,ticket:Option<owned::Ticket<Primitives>>,
    id:[u8;8],body:Vec<u8>,
}
impl Io for HandshakeIo {
    fn read_exact(&mut self,out:&mut[u8])->bool {
        for b in out {match self.input.pop_front(){Some(v)=>*b=v,None=>return false}}true
    }
    fn write_all(&mut self,input:&[u8])->bool {self.write.extend(input);true}
    fn flush(&mut self)->bool {
        let msg=std::mem::take(&mut self.write);
        assert_eq!(msg[..4],((msg.len()-4) as u32).to_be_bytes());
        let body=&msg[4..];
        if let Some(p)=self.peer.take() {
            assert_eq!(&body[..4],b"ZTO1");
            let mut first=[0u8;48];
            let key=body[4..36].try_into().unwrap();
            let binding=body[176..].try_into().unwrap();
            self.pending=owned::begin(p,key,binding,&mut first);
            assert!(self.pending.is_some());self.input.extend(frame(&first));
        } else {
            self.ticket=owned::register(self.pending.take().unwrap(),body.try_into().unwrap(),self.id,&self.body);
        }
        true
    }
}
type Ready=owned::Ready<Primitives,Function>;
type Ticket=owned::Ticket<Primitives>;
type Calls=Rc<RefCell<Vec<Vec<u8>>>>;
fn session(roster:&mut owned::Roster,who:usize,mode:Mode,id:[u8;8],body:&[u8])->Option<(Ready,Ticket,Calls)> {
    let mut attest=Evidence;
    let server=channel::server_primitives(&mut attest,Box::new(DefaultResolver)).unwrap();
    let mut deployment=[[0xa1;32];4];
    deployment[3]=Sha256::digest(preimage::configuration(64,64)).into();
    let ep=public::provision(server,deployment,64,64);
    let local=Primitives::new(Box::new(DefaultResolver)).unwrap();
    let calls=Rc::new(RefCell::new(Vec::new()));
    let (enrolled,peer)=owned::enroll(roster,who,ep,local,Function{calls:calls.clone(),mode})?;
    let mut io=HandshakeIo{input:frame(&[0x48;32]).into(),write:vec![],peer:Some(peer),pending:None,ticket:None,id,body:body.to_vec()};
    let ready=owned::connect(enrolled,&mut io).result.unwrap();
    assert!(io.input.is_empty() && io.write.is_empty());
    io.ticket.map(|ticket|(ready,ticket,calls))
}
struct Stream {input:VecDeque<u8>,output:Vec<u8>,cap:usize,flush:bool}
impl Io for Stream {
    fn read_exact(&mut self,out:&mut[u8])->bool {
        for b in out {match self.input.pop_front(){Some(v)=>*b=v,None=>return false}}true
    }
    fn write_all(&mut self,input:&[u8])->bool {
        let accepted=input.len().min(self.cap.saturating_sub(self.output.len()));
        self.output.extend_from_slice(&input[..accepted]);accepted==input.len()
    }
    fn flush(&mut self)->bool {self.flush}
}
fn stream(frame:Vec<u8>,cap:usize,flush:bool)->Stream {Stream{input:frame.into(),output:vec![],cap,flush}}
fn main(){
    let mut roster=owned::Roster::new(vec![false,true,true]);
    let id=[1,2,3,4,5,6,7,8];
    let input=b"registered bytes";
    for owner in [0,3,usize::MAX] {assert!(session(&mut roster,owner,Mode::Success,id,input).is_none());}
    assert!(session(&mut roster,1,Mode::Success,id,&[1;65]).is_none());
    let mut completed=0;let mut cuts=0;let mut bad=0;
    for body in [&[][..],&input[..],&[0xf1;64][..]] {
        for (mode,status) in [(Mode::Success,0),(Mode::Rejected,1),(Mode::Cancelled,2),(Mode::Failed,3),(Mode::Oversize,3)] {
            let (mut r,ticket,log)=session(&mut roster,1,mode,id,body).unwrap();
            let mut io=stream(frame(ticket.ciphertext()),usize::MAX,true);
            let reply=owned::relay(&mut r,ticket,&mut io).completed.unwrap();
            assert_eq!(io.output,frame(reply.ciphertext()));
            let (label,plain)=reply.receive().unwrap();
            assert_eq!(label.client,1);
            let mut expected=vec![2];expected.extend(id);expected.push(status);
            if status==0 {expected.extend(body.iter().rev());}
            assert_eq!(plain,expected);
            assert_eq!(&*log.borrow(),&[body.to_vec()]);completed+=1;
        }
    }
    for (cap,flush) in [(0,true),(1,true),(3,true),(4,true),(5,true),(29,true),(45,true),(usize::MAX,false)] {
        let (mut r,ticket,log)=session(&mut roster,2,Mode::Success,id,input).unwrap();
        let mut io=stream(frame(ticket.ciphertext()),cap,flush);
        assert!(owned::relay(&mut r,ticket,&mut io).completed.is_none());
        let length=4+26+input.len();
        assert_eq!(io.output.len(),cap.min(length));assert_eq!(&*log.borrow(),&[input.to_vec()]);cuts+=1;
    }
    for change in 0..8 {
        let (mut r,ticket,log)=session(&mut roster,1,Mode::Success,id,input).unwrap();
        let mut wire=frame(ticket.ciphertext());
        match change {0=>wire.clear(),1=>wire.truncate(2),2=>wire.truncate(4),3=>{wire.pop();},
           4=>wire[0]=0xff,5=>wire[4]^=1,6=>*wire.last_mut().unwrap()^=1,_=>wire[3]=0}
        let mut io=stream(wire,usize::MAX,true);
        assert!(owned::relay(&mut r,ticket,&mut io).completed.is_none());
        assert!(log.borrow().is_empty() && io.output.is_empty());bad+=1;
    }
    // Cross owners, two distinct attempts of one owner, and distinct
    // provisioning roots intentionally issuing the same numerical label.
    for mode in 0..3 {
        let mut own=owned::Roster::new(vec![false,true,true]);
        let mut twin=owned::Roster::new(vec![false,true,true]);
        let (mut r,a,log)=session(&mut own,1,Mode::Success,id,input).unwrap();
        let other=if mode==2 {&mut twin} else {&mut own};
        let (_,b,_)=session(other,if mode==0{2}else{1},Mode::Success,id,input).unwrap();
        let mut io=stream(frame(b.ciphertext()),usize::MAX,true);
        assert!(owned::relay(&mut r,b,&mut io).completed.is_none());
        assert!(log.borrow().is_empty() && io.output.is_empty());
        let mut retry=stream(frame(a.ciphertext()),usize::MAX,true);
        assert!(owned::relay(&mut r,a,&mut retry).completed.is_none());
        assert!(log.borrow().is_empty() && retry.output.is_empty());bad+=2;
    }
    println!("{{\"authorized_deliveries\":{completed},\"partial_or_failed_writes\":{cuts},\"rejected_wire_or_reuse\":{bad},\"roster_rejections\":3,\"oversize_registrations_rejected\":1}}");
}
