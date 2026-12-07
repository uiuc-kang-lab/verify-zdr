//! The registered peer completes from its own addressed receive buffer.
use application_frame::{self as frame, FrameRead, Phase, ReadStatus, Transfer};
use confined_boundary::{effects::measured_prelude::owned::{ExternalClient,ExternalInitiator},noise_nk as nk};
#[cfg(verus_keep_ghost)] use confined_boundary::composition::Transport as _;
use vstd::prelude::*;

verus! {
pub open spec fn active(state:ReadStatus)->bool {state is Need || state is Ready}
pub open spec fn body48(wire:Seq<u8>)->[u8;48] {
    choose|b:[u8;48]| b@==wire.skip(4)
}
pub open spec fn ready_to_complete<'run,K:nk::Primitives>(
    initiator:ExternalInitiator<'run,K>,ctx:usize,state:ReadStatus,wire:Seq<u8>,
)->bool {
    let (origin,key,first)=initiator.delivery();
    &&& ctx==origin && state==ReadStatus::Ready
    &&& initiator.will_complete(ctx,key,first,body48(wire))
}

pub struct PeerReader<'run,K:nk::Primitives>{
    ctx:usize,length:usize,frame:FrameRead,peer:Option<ExternalInitiator<'run,K>>,start:Ghost<ExternalInitiator<'run,K>>,
}
impl<'run,K:nk::Primitives> PeerReader<'run,K>{
    pub closed spec fn address(&self)->usize {self.ctx}
    pub closed spec fn origin(&self)->ExternalInitiator<'run,K> {self.start@}
    pub closed spec fn prefix(&self)->Seq<u8>{self.frame.prefix()}
    pub closed spec fn state(&self)->ReadStatus{self.frame.state()}
    pub closed spec fn armed(&self)->bool{self.peer.is_some()}
    pub open spec fn eligible(&self,ctx:usize)->bool{
        ready_to_complete(self.origin(),ctx,self.state(),self.prefix())
    }
    pub closed spec fn valid(&self)->bool {
        &&& self.frame.valid() && self.frame.phase()==Phase::SecondFlight
        &&& self.ctx==self.start@.address().0 && self.ctx==self.start@.delivery().0 && self.start@.start().generated()
        &&& self.length==self.prefix().len() && self.start@.delivery().1==self.start@.start().binding().key
        &&& self.start@.delivery().2@==self.start@.start().flight()
        &&& self.armed()==active(self.state()) && (self.armed() ==> self.peer==Some(self.start@))
        &&& active(self.state()) ==> self.state()==frame::cut(Phase::SecondFlight,self.prefix())
    }
    pub fn new(peer:ExternalInitiator<'run,K>)->(r:Self)
        requires peer.start().generated(),
        ensures r.valid(),r.origin()==peer,r.address()==peer.address().0,r.address()==peer.delivery().0,
            r.state()==ReadStatus::Need(4),r.prefix().len()==0,r.armed(),
    {
        let (ctx,_,_)=peer.delivery_binding();
        let start=Ghost(peer);
        Self{ctx,length:0,frame:FrameRead::new(Phase::SecondFlight),peer:Some(peer),start}
    }
    pub fn context(&self)->(ctx:usize) ensures ctx==self.address(),{self.ctx}
    /// Number of bytes accepted at the receiving endpoint, including after its frame has been taken.
    pub fn received_len(&self)->(n:usize)
        requires self.valid(),ensures n==self.prefix().len() && n<=52,
    {proof{self.frame.bounds();}self.length}
    pub fn status(&self)->(out:ReadStatus) requires self.valid(),
        ensures out==self.state(),self.armed()==active(out),self.prefix().len()<=52,
            self.armed() ==> out==frame::cut(Phase::SecondFlight,self.prefix()),
    {
        proof{self.frame.bounds();}
        self.frame.status()
    }
    /// A blocked or foreign operation leaves the current receive prefix and peer unchanged.
    pub fn receive(&mut self,ctx:usize,delivery:Transfer<&[u8]>)->(accepted:bool)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).origin()==old(self).origin(),final(self).address()==old(self).address(),
            accepted==(ctx==old(self).address() && old(self).state() is Need),
            !accepted ==> *final(self)==*old(self),
            accepted ==> ({let n=old(self).state()->Need_0;
                match delivery {
                    Transfer::Interrupted=>*final(self)==*old(self),
                    Transfer::Stopped=>final(self).prefix()==old(self).prefix() && final(self).state()==ReadStatus::Stopped && !final(self).armed(),
                    Transfer::Progress(b)=>if 0<b.len()<=n {
                        final(self).prefix()==old(self).prefix()+b@ && final(self).state()==frame::cut(Phase::SecondFlight,old(self).prefix()+b@)
                    }else{final(self).prefix()==old(self).prefix() && final(self).state()==ReadStatus::Stopped && !final(self).armed()},
                }
            }),
            final(self).armed()==active(final(self).state()),
    {
        if ctx!=self.ctx{return false;}
        let count=match (&delivery,self.frame.status()){
            (Transfer::Progress(bytes),ReadStatus::Need(n)) if 0<bytes.len() && bytes.len()<=n=>bytes.len(),
            _=>0,
        };
        let applied=self.frame.receive(delivery);
        if count!=0 {proof{self.frame.bounds();}self.length+=count;}
        if applied && !matches!(self.frame.status(),ReadStatus::Need(_)|ReadStatus::Ready){
            self.peer=None;
        }
        applied
    }

    /// A complete but unauthentic packet consumes this peer's one attempt.
    pub fn complete(&mut self,ctx:usize)->(out:Option<([u8;32],[u8;32],ExternalClient<'run,K>)>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).address()==old(self).address(),
            final(self).origin()==old(self).origin(),final(self).prefix()==old(self).prefix(),
            out.is_some()==old(self).eligible(ctx),
            if ctx==old(self).address() && old(self).state()==ReadStatus::Ready {
                final(self).state()==ReadStatus::Taken && !final(self).armed() && old(self).prefix().len()==52
                && old(self).prefix()==frame::frame(body48(old(self).prefix())@)
            }else{*final(self)==*old(self)},
            out matches Some((send,receive,c)) ==> ({let p=old(self).origin();let (_,key,first)=p.delivery();let b=body48(old(self).prefix());
                &&& ctx==old(self).address() && old(self).prefix().len()==52
                &&& ctx==p.address().0 && old(self).state()==ReadStatus::Ready && b@==old(self).prefix().skip(4)
                &&& c.ready() && c.originated() && c.address()==p.address() && c.limit()==p.start().limit()
                &&& c.link()==(p.start().binding(),seq![first@,b@]) && p.start().binding().key==key
                &&& c.local().send_key()==send@ && c.local().receive_key()==receive@
            }),
    {
        if ctx!=self.ctx{return None;}
        let Some(body)=self.frame.take() else{return None;};
        let mut packet=[0u8;48];
        packet.copy_from_slice(body.as_slice());
        proof{
            let wire=old(self).prefix();
            assert(packet@==wire.skip(4));
            assert(exists|b:[u8;48]| b@==wire.skip(4));
            assert(body48(wire) =~= packet);
        }
        let peer=self.peer.take().unwrap();
        let (address,key,first)=peer.delivery_binding();
        peer.complete(address,&key,&first,&packet)
    }

    pub proof fn prefix_status(&self,wire:Seq<u8>,n:int)
        requires self.valid(),self.armed(),native_second_wire(wire),0<=n<=52,self.prefix()==wire.take(n),
        ensures self.state()==native_read_cut(n),n<52 ==> !self.eligible(self.address()),
    {cursor_cut(wire,n);}

    /// A complete issued body is eligible under the matching measured channel and primitive correctness law.
    pub proof fn accepts_issued_body(&self,server:nk::Channel<K>,second:[u8;48])
        requires self.valid(),self.state()==ReadStatus::Ready,self.prefix()==frame::frame(second@),
            self.origin().start().binding()==server.session(),server.transcript()==seq![self.origin().start().flight(),second@],
            nk::issued_split(server),nk::peer_correctness::<K>(),
        ensures self.eligible(self.address()),
    {
        let p=self.origin();let (ctx,key,first)=p.delivery();
        assert(self.prefix().skip(4) =~= second@);
        assert(exists|b:[u8;48]| b@==self.prefix().skip(4));
        assert(body48(self.prefix()) =~= second);
        p.accepts_issued(server,ctx,key,first,second);
    }

    pub proof fn stopped_is_terminal(&self,ctx:usize)
        requires self.valid(),!active(self.state()),
        ensures !self.armed(), !self.eligible(ctx),
    {}
}
}
