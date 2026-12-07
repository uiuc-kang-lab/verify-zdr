//! Release a buffered fixed response on the measured worker's addressed writer call.
use confined_boundary::{composition::Transport,freshness::Nonces,effects::{self,Io},handshake::Endpoint,noise_nk::{Channel,Primitives}};
use roster::{stock,Direction};
use vstd::prelude::*;

verus! {
// Image-relative instruction addresses in the selected service.
pub const ENTER_RECORD:usize=0x19f6a;
pub const BEFORE_SEAL:usize=0x1ac0c;
pub const BEFORE_WRITE:usize=0x19f8b;
pub enum Phase { Waiting, InRecord, Buffered, Closed }
pub struct Response<P:Primitives,I:Io>{
    worker:usize, channel:Channel<P>, stream:I, phase:Phase, buffer:Vec<u8>,
}
pub open spec fn operand()->Seq<u8>{stock::public_operand(Direction::Responder,61440)}
impl<P:Primitives,I:Io> Response<P,I>{
    pub closed spec fn stream(&self)->I{self.stream}
    pub closed spec fn owner(&self)->usize{self.worker}
    pub closed spec fn state(&self)->Phase{self.phase}
    pub closed spec fn transport(&self)->Channel<P>{self.channel}
    pub closed spec fn bytes(&self)->Seq<u8>{self.buffer@}
    pub open spec fn expected(&self)->Seq<u8>{P::seal_model(self.transport().send_key(),0,seq![],operand())}
    pub open spec fn valid(&self)->bool{
        self.transport().endpoint()==Endpoint::Server &&
        (self.state() is Buffered ==> self.bytes()==self.expected() && self.bytes().len()==61470)
    }
    pub fn enroll(worker:usize,channel:Channel<P>,stream:I)->(s:Self)
        requires channel.endpoint()==Endpoint::Server,
        ensures s.valid(),s.owner()==worker,s.transport()==channel,s.stream()==stream,s.state() is Waiting,
    {Self{worker,channel,stream,phase:Phase::Waiting,buffer:Vec::new()}}

    // Some reports the result of a writer call. Sealing has no I/O argument.
    pub fn observe(&mut self,worker:usize,pc:usize)->(result:Option<bool>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).owner()==old(self).owner(),
            final(self).transport().send_key()==old(self).transport().send_key(),
            final(self).transport().session()==old(self).transport().session(),
            ({
                let mine=worker==old(self).owner();
                let enter=mine && pc==ENTER_RECORD && old(self).state() is Waiting;
                let prepare=mine && pc==BEFORE_SEAL && old(self).state() is InRecord;
                let write=mine && pc==BEFORE_WRITE && old(self).state() is Buffered;
                &&& !enter && !prepare && !write ==> *final(self)==*old(self)
                &&& enter ==> final(self).state() is InRecord
                &&& prepare ==> final(self).transport().send_used() &&
                        final(self).transport().seal_calls()==old(self).transport().seal_calls()+1 &&
                        (final(self).state() is Buffered || final(self).state() is Closed)
                &&& !prepare ==> final(self).transport()==old(self).transport()
                &&& !write ==> final(self).stream()==old(self).stream() && result.is_none()
                &&& write ==> final(self).state() is Closed && result.is_some() &&
                    effects::extension(old(self).stream().observed(),final(self).stream().observed(),effects::frame(old(self).expected()))
                &&& result==Some(true) ==> final(self).stream().observed()==old(self).stream().observed()+effects::frame(old(self).expected())
            }),
    {
        if worker!=self.worker{return None;}
        match self.phase{
            Phase::Waiting if pc==ENTER_RECORD=>{self.phase=Phase::InRecord;}
            Phase::InRecord if pc==BEFORE_SEAL=>{
                self.phase=Phase::Closed;
                let plain=stock::dummy(Direction::Responder,61440);
                let mut out=vec![0u8;61470];
                if let Ok(n)=self.channel.seal_once(&plain,&mut out){
                    if n==out.len(){
                        proof{assert(out@.take(n as int) =~= out@);old(self).transport().packet_operations(out@,plain@);}
                        self.buffer=out;self.phase=Phase::Buffered;
                    }
                }
            }
            Phase::Buffered if pc==BEFORE_WRITE=>{
                self.phase=Phase::Closed;
                return Some(effects::write_frame(&mut self.stream,&self.buffer,61470).is_ok());
            }
            _=>{}
        }
        None
    }
    // Replay a stopped prefix of the instruction notices in arrival order.
    pub fn replay(&mut self,notices:&[(usize,usize)])->(written:Option<bool>)
        requires old(self).valid(),old(self).state() is Waiting,
        ensures final(self).valid(),final(self).owner()==old(self).owner(),
            final(self).expected()==old(self).expected(),
            final(self).transport().seal_calls()<=old(self).transport().seal_calls()+1,
            written.is_none() ==> final(self).stream()==old(self).stream(),
            written.is_some() ==> final(self).state() is Closed &&
                effects::extension(old(self).stream().observed(),final(self).stream().observed(),effects::frame(old(self).expected())) &&
                exists|i:int,j:int,k:int| 0<=i<j<k<notices.len() &&
                    notices[i]==(old(self).owner(),ENTER_RECORD) &&
                    notices[j]==(old(self).owner(),BEFORE_SEAL) &&
                    notices[k]==(old(self).owner(),BEFORE_WRITE),
            written==Some(true) ==> final(self).stream().observed()==old(self).stream().observed()+effects::frame(old(self).expected()),
    {
        let mut i=0usize;
        let mut written=None;
        let ghost mut entered=0int;
        let ghost mut prepared=0int;
        let ghost mut published=0int;
        while i<notices.len()
            invariant i<=notices.len(),self.valid(),self.owner()==old(self).owner(),self.expected()==old(self).expected(),
                self.transport().seal_calls()<=old(self).transport().seal_calls()+1,
                self.state() is Waiting || self.state() is InRecord ==> self.transport().seal_calls()==old(self).transport().seal_calls(),
                !(self.state() is Waiting) ==> 0<=entered<i && notices[entered]==(self.owner(),ENTER_RECORD),
                self.state() is Buffered || written.is_some() ==> entered<prepared<i &&
                    notices[prepared]==(self.owner(),BEFORE_SEAL),
                written.is_none() ==> self.stream()==old(self).stream(),
                written.is_some() ==> self.state() is Closed && prepared<published<i &&
                    notices[published]==(self.owner(),BEFORE_WRITE) &&
                    effects::extension(old(self).stream().observed(),self.stream().observed(),effects::frame(self.expected())),
                written==Some(true) ==> self.stream().observed()==old(self).stream().observed()+effects::frame(self.expected()),
            decreases notices.len()-i,
        {
            let (worker,pc)=notices[i];
            let ghost previous=self.state();
            let result=self.observe(worker,pc);
            proof{
                if previous is Waiting && self.state() is InRecord{entered=i as int;}
                if previous is InRecord && self.state() is Buffered{prepared=i as int;}
                if result.is_some(){published=i as int;}
            }
            if result.is_some(){written=result;}
            i+=1;
        }
        written
    }

}
}
