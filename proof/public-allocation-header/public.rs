use vstd::prelude::*;
use alloc::vec::Vec;
use crate::{bridge::{Live,Local},composition::{Handler,Transport},effects::{Hash,Io},header::{self,Header,Monitor},
    header_lockstep::{Session,SessionRound},header_source::Call,issued_experiment::{self as ex,Dated},
    layout_capture::Permit,nitro_client::Initiator,noise_nk::Primitives,private_peer::PrivateWait,
    stream::{Checked,Raw,Step}};

verus! {
pub struct Public<S:Raw,M:Monitor> { session:Session<S,M>,generation:u64 }
pub enum Advance<S:Raw,M:Monitor> { Again(Public<S,M>),Done(Public<S,M>),Failed(Checked<S>,M) }
pub struct Posted<S:Raw,M:Monitor> { cut:Dated,wire:Vec<u8>,io:Checked<S>,monitor:M }
pub enum Bind<S:Raw,M:Monitor> { Accepted(Posted<S,M>),Rejected(Checked<S>,M) }

impl<S:Raw,M:Monitor> Public<S,M> {
    pub closed spec fn head(&self)->Header {self.session.ticket().head()}
    pub closed spec fn generation(&self)->u64 {self.generation}
    pub closed spec fn log(&self)->Seq<Call> {self.session.ticket().log()}
    pub closed spec fn writer(&self)->Checked<S> {self.session.writer()}
    pub closed spec fn monitor(&self)->M {self.session.recorder()}
    pub closed spec fn valid(&self)->bool {self.session.valid() && self.head().packet()==Seq::<u8>::empty()}
    pub fn open(grant:Permit,io:Checked<S>,monitor:M)->(p:Self)
        ensures p.valid(),p.head().owner()==grant.owner(),p.generation()==grant.generation(),
            p.head().wire()==crate::offer::word_bytes(grant.size()),p.head().size()==grant.size(),p.head().done()==0,
            p.log().len()==0,p.writer()==io,p.monitor()==monitor,
    {
        let (owner,generation,size)=grant.parts();
        let h=header::from_extent(owner,size,&io);
        Public{session:Session::open(h,io,monitor),generation}
    }
    pub fn advance(self)->(r:(Advance<S,M>,Step,Ghost<Seq<Call>>))
        requires self.valid(),self.head().done()<4,
        ensures ({
            let c=crate::header_lockstep::issued(self.head(),r.1);let history=self.log().push(c);
            &&& r.2@==history
            &&& c.demand==4-self.head().done() && c.accepted==self.head().wire().subrange(self.head().done() as int,
                self.head().done() as int+crate::header_source::amount(r.1))
            &&& match r.0 {
                Advance::Failed(io,m)=>!crate::header_lockstep::live(r.1) && io.observed()==self.writer().observed()
                    && m.events()==self.monitor().events().push(header::TransferEvent::Issue(self.head().owner(),c.demand as usize))
                        .push(header::TransferEvent::Return(self.head().owner(),r.1)),
                Advance::Again(p)|Advance::Done(p)=>p.valid() && p.generation()==self.generation()
                    && header::same_header(self.head(),p.head()) && p.log()==history
                    && p.head().done()==self.head().done()+c.accepted.len() && ((r.0 is Done) <==> p.head().done()==4)
                    && p.writer().observed()==self.writer().observed()+c.accepted
            }
        }),
    {
        proof {crate::header_lockstep::views(self.session);}
        let (r,step,history)=self.session.advance();
        let out=match r {
            SessionRound::Again(session)=>{proof {crate::header_lockstep::views(session);} Advance::Again(Public{session,generation:self.generation})},
            SessionRound::Done(session)=>{proof {crate::header_lockstep::views(session);} Advance::Done(Public{session,generation:self.generation})},
            SessionRound::Failed(io,m)=>Advance::Failed(io,m),
        };
        (out,step,history)
    }
    pub fn stop(self)->(r:(Checked<S>,M))
        requires self.valid(),ensures r==(self.writer(),self.monitor()),
    {let (_,io,m)=self.session.checkpoint();(io,m)}

    /// Binding happens after this public prefix. The public API checks
    /// ownership, incarnation and length and retains the supplied packet.
    pub fn bind(self,owner:usize,generation:u64,wire:Vec<u8>)->(r:Bind<S,M>)
        requires self.valid(),
        ensures (r is Accepted)==(owner==self.head().owner() && generation==self.generation() && wire.len()==self.head().size()),
            match r {
                Bind::Rejected(io,m)=>io==self.writer() && m==self.monitor(),
                Bind::Accepted(p)=>p.valid() && p.writer()==self.writer() && p.recorder()==self.monitor()
                    && p.cut().header().owner()==owner && p.cut().k()==self.head().done() && p.packet()==wire@
                    && p.cut().header().size()==self.head().size() && p.cut().header().wire()==self.head().wire()
                    && p.cut().header().base()==self.head().base(),
            },
    {
        let (cut,io,monitor)=self.session.checkpoint();
        let head=cut.into_head();
        if generation!=self.generation || !header::matches_public(&head,owner,wire.len()) {return Bind::Rejected(io,monitor);}
        let head=header::bind_posted(head,&wire);
        let dated=ex::returned_checkpoint(head,&io);
        Bind::Accepted(Posted{cut:dated,wire,io,monitor})
    }
}
impl<S:Raw,M:Monitor> Posted<S,M>{
    pub closed spec fn cut(&self)->Dated {self.cut}
    pub closed spec fn packet(&self)->Seq<u8> {self.wire@}
    pub closed spec fn writer(&self)->Checked<S> {self.io}
    pub closed spec fn recorder(&self)->M {self.monitor}
    pub closed spec fn valid(&self)->bool {self.cut.valid() && self.cut.word()==self.io.observed() && self.cut.header().packet()==self.wire@}

    /// Honest-world continuation using the existing private recipient and the
    /// separately established responder. Neither participates in public::open.
    pub fn resume<P:Primitives,N:Initiator,H:Handler,D:Hash,I:Io>(mut self,stop:bool,live:Local<Live<P,N>,I,H>,
        wait:PrivateWait<P>)->(r:(ex::End<P,N,H>,Checked<S>,M))
        requires self.valid(),wait.valid(),self.packet()==wait.cipher(),live.state().tied(live.owner()),live.handler().ready(),
        ensures (r.0 is Stopped)==stop,stop ==> r.1.observed()==self.writer().observed(),
            r.2==self.recorder(), r.0 matches ex::End::Complete(s) ==> ({
                &&& ex::public_done::<P,N,H,D>(self.cut(),s.audit@,r.1.observed())
                &&& s.audit@.call().before==live.handler() && s.audit@.call().after.calls().len()==live.handler().calls().len()+1
                &&& crate::issued_joint::peers(wait,s.audit@) ==> crate::issued_joint::private_result(wait,s.audit@,s.private)
            }),
    {
        let end=ex::resume::<P,N,H,D,I,Checked<S>>(self.cut,stop,live,wait,self.wire,&mut self.io);
        (end,self.io,self.monitor)
    }
}
}
