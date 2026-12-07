// This module is placed inside the original endpoint module to unwrap its
// private Fresh slot and reinstall its actual Held representation atomically.
pub mod returned {
use super::{Cursor,Entry,Return,Waiting,summarizes};
use alloc::vec::Vec;
use vstd::prelude::*;
use confined_boundary::{
    bridge::{Live,Local},composition::Handler,effects::{Hash,Io},header::{self,Monitor,TransferEvent},
    header_lockstep::{self as lock,Session,SessionRound},header_source::Call,issued_experiment::Dated,
    nitro_client::Initiator,noise_nk::Primitives,private_peer::PrivateWait,stream::{Raw,Checked,Step},
};
use crate::{dispatch::{Phase,Cell},joint::Address};

verus! {
pub struct Assets<P:Primitives,N:Initiator,H:Handler,I:Io>{
    service:Local<Live<P,N>,I,H>,peer:PrivateWait<P>,packet:Vec<u8>,
}
impl<P:Primitives,N:Initiator,H:Handler,I:Io> Assets<P,N,H,I>{
    pub closed spec fn service(&self)->Local<Live<P,N>,I,H>{self.service}
    pub closed spec fn peer(&self)->PrivateWait<P>{self.peer}
    pub closed spec fn packet(&self)->Seq<u8>{self.packet@}
    pub open spec fn qualified(&self,id:usize)->bool{
        self.peer().valid() && self.peer().owner()==id && self.packet()==self.peer().cipher()
        && self.service().owner()==id && self.service().state().tied(id) && self.service().handler().ready()
    }
}

struct Pending<P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor>{
    session:Session<S,M>,assets:Assets<P,N,H,I>,full:bool,
}
pub struct Lane<P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor>{
    entry:Entry<P,N,H,I,Checked<S>>,pending:Option<Pending<P,N,H,I,S,M>>,
}
pub enum Progress<S:Raw,M:Monitor>{Quiet,Again(Step),Done(Step),Failed(Step,Checked<S>,M)}

impl<P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor> Lane<P,N,H,I,S,M>{
    pub closed spec fn starting(e:Entry<P,N,H,I,Checked<S>>)->Option<(Cursor,Waiting<P,N,H,I,Checked<S>>)> {e.inner}
    pub closed spec fn original(&self)->Entry<P,N,H,I,Checked<S>>{self.entry}
    pub closed spec fn active(&self)->Option<Session<S,M>>{match self.pending{Some(p)=>Some(p.session),None=>None}}
    pub closed spec fn assets(&self)->Option<Assets<P,N,H,I>>{
        match self.pending{Some(p)=>Some(p.assets),None=>match self.entry.inner{Some((_,w))=>
            Some(Assets{service:w.service,peer:w.peer,packet:w.packet}),None=>None}}
    }
    pub closed spec fn writer(&self)->Option<Checked<S>>{
        match self.pending{Some(p)=>Some(p.session.writer()),None=>match self.entry.inner{Some((_,w))=>Some(w.out),None=>None}}
    }
    pub open spec fn generation(&self)->usize{self.original().generation()}
    pub open spec fn owner(&self)->usize{self.original().id()}
    pub open spec fn cell(&self)->Option<Cell>{self.original().cell()}
    pub closed spec fn valid(&self)->bool{
        self.entry.valid() && (self.pending matches Some(p) ==> {
            let s=p.session;let h=s.ticket().head();
            &&& self.entry.inner.is_none() && s.valid()
            &&& p.full==(h.done()==4) && h.done()<=4
            &&& h.owner()==self.owner() && p.assets.qualified(self.owner())
            &&& h.packet()==p.assets.packet()
        })
    }

    // The input is the genuine existing bank slot, with all roles already
    // co-enrolled. No separately supplied header, session, writer or packet.
    pub fn open(mut entry:Entry<P,N,H,I,Checked<S>>,monitor:M)->(r:Result<Self,(Entry<P,N,H,I,Checked<S>>,M)>)
        requires entry.valid(),
        ensures match r{
            Err((old,m))=>!(entry.cell() matches Some(Cell::Fresh(_))) && old==entry && m==monitor,
            Ok(l)=>{let s=l.active().unwrap();let w=Self::starting(entry).unwrap().1;
                &&& l.valid() && l.owner()==entry.id() && l.generation()==entry.generation()
                &&& entry.cell()==Some(Cell::Fresh(l.owner())) && l.cell().is_none() && l.active().is_some()
                &&& l.assets().is_some() && l.assets().unwrap().service()==w.service && l.assets().unwrap().peer()==w.peer
                &&& l.assets().unwrap().packet()==w.packet@ && l.writer()==Some(w.out)
                &&& s.writer()==w.out && s.recorder()==monitor && s.ticket().head()==Self::starting(entry).unwrap().0->Fresh_0
                &&& s.ticket().log().len()==0 && s.ticket().head().done()==0
            }
        },
    {
        if !matches!(entry.inner.as_ref(),Some((Cursor::Fresh(_),_))){return Err((entry,monitor));}
        let (head,w)=entry.inner.take().unwrap();
        let h=match head{Cursor::Fresh(h)=>h,Cursor::Held(_)=>unreachable!()};
        let session=Session::open(h,w.out,monitor);
        let assets=Assets{service:w.service,peer:w.peer,packet:w.packet};
        Ok(Self{entry,pending:Some(Pending{session,assets,full:false})})
    }

    fn advance(&mut self,generation:usize)->(r:Progress<S,M>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).original()==old(self).original(),
            progress(*old(self),*final(self),generation,r),
    {
        if generation!=self.entry.generation || self.pending.is_none() || self.pending.as_ref().unwrap().full{
            return Progress::Quiet;
        }
        let p=self.pending.take().unwrap();
        let (next,step,_)=p.session.advance();
        match next{
            SessionRound::Failed(io,m)=>Progress::Failed(step,io,m),
            SessionRound::Again(s)=>{self.pending=Some(Pending{session:s,assets:p.assets,full:false});Progress::Again(step)},
            SessionRound::Done(s)=>{self.pending=Some(Pending{session:s,assets:p.assets,full:true});Progress::Done(step)},
        }
    }

    // No IO trait or monitor method is invoked by this conversion. checkpoint
    // returns the affine outputs owned by Session, including its exact writer.
    fn install(&mut self,generation:usize)->(m:Option<M>)
        requires old(self).valid(),
        ensures final(self).valid(),installed(*old(self),*final(self),generation,m),
    {
        if generation!=self.entry.generation || self.pending.is_none(){return None;}
        let p=self.pending.take().unwrap();
        let (cut,out,monitor)=p.session.checkpoint();
        let a=p.assets;
        self.entry.inner=Some((Cursor::Held(cut),Waiting{service:a.service,peer:a.peer,packet:a.packet,out}));
        Some(monitor)
    }

    fn finish<D:Hash>(&mut self,generation:usize,stop:bool)->(r:Return<P,N,H>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).generation()==old(self).generation(), final(self).owner()==old(self).owner(),
            final(self).active()==old(self).active(),
            summarizes::<P,N,H,D>(old(self).cell(),final(self).cell(),generation==old(self).generation(),Phase::Finish(stop),r),
            r is Quiet ==> *final(self)==*old(self),
    {
        self.entry.turn::<D>(generation,Phase::Finish(stop))
    }
}

pub open spec fn progress<P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor>(before:Lane<P,N,H,I,S,M>,
    after:Lane<P,N,H,I,S,M>,generation:usize,r:Progress<S,M>)->bool{
    let a=before.active();let s=a.unwrap();let h=s.ticket().head();
    &&& (r is Quiet)==(generation!=before.generation() || a.is_none() || h.done()==4)
    &&& match r{
        Progress::Quiet=>before==after,
        Progress::Failed(step,io,m)=>a.is_some() && !lock::live(step) && after.assets().is_none()
            && after.active().is_none() && io.observed()==s.observed()
            && m.events()==s.events().push(TransferEvent::Issue(h.owner(),(4-h.done()) as usize)).push(TransferEvent::Return(h.owner(),step)),
        Progress::Again(step)|Progress::Done(step)=>{let n=after.active().unwrap();let c=lock::issued(h,step);
            &&& a.is_some() && after.active().is_some() && after.assets()==before.assets()
            &&& header::same_header(h,n.ticket().head()) && n.ticket().log()==s.ticket().log().push(c)
            &&& n.observed()==s.observed()+c.accepted && n.ticket().head().done()==h.done()+c.accepted.len()
            &&& n.events()==s.events().push(TransferEvent::Issue(h.owner(),c.demand as usize)).push(TransferEvent::Return(h.owner(),step))
            &&& (r is Done)==(n.ticket().head().done()==4)
        },
    }
}
pub open spec fn installed<P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor>(before:Lane<P,N,H,I,S,M>,
    after:Lane<P,N,H,I,S,M>,gen:usize,m:Option<M>)->bool {
    let a=before.active();
    &&& m.is_some()==(gen==before.generation() && a.is_some())
    &&& match m{None=>after==before,Some(rec)=>{
        let s=a.unwrap();let cut=after.cell().unwrap()->Held_1;
        &&& s.valid() && s.ticket().head().owner()==before.owner()
        &&& after.generation()==before.generation() && after.owner()==before.owner()
        &&& after.cell()==Some(Cell::Held(before.owner(),cut)) && after.active().is_none()
        &&& after.assets()==before.assets() && after.writer()==Some(s.writer()) && rec==s.recorder()
        &&& cut.valid() && cut.header()==s.ticket().head() && cut.word()==s.observed()
        &&& cut.k()==s.ticket().head().done() && cut.word()==cut.header().base()+cut.header().wire().take(cut.k() as int)
        &&& lock::legal(cut.header().wire(),cut.header().base().len(),s.ticket().log())
    }}
}
pub fn advance_at<P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor>(
    bank:&mut [Lane<P,N,H,I,S,M>],at:Address)->(r:Progress<S,M>)
    requires forall|i:int| 0<=i<old(bank).len() ==> #[trigger] old(bank)@[i].valid(),
    ensures final(bank).len()==old(bank).len(),
        forall|i:int| 0<=i<old(bank).len() && i!=at.0 ==> #[trigger] final(bank)@[i]==old(bank)@[i],
        at.0>=old(bank).len() ==> r is Quiet,
        at.0<old(bank).len() ==> final(bank)@[at.0 as int].valid()
            && progress(old(bank)@[at.0 as int],final(bank)@[at.0 as int],at.1,r)
            && final(bank)@[at.0 as int].original()==old(bank)@[at.0 as int].original(),
{
    if at.0>=bank.len(){return Progress::Quiet;}bank[at.0].advance(at.1)
}
pub fn install_at<P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor>(
    bank:&mut [Lane<P,N,H,I,S,M>],at:Address)->(r:Option<M>)
    requires forall|i:int| 0<=i<old(bank).len() ==> #[trigger] old(bank)@[i].valid(),
    ensures final(bank).len()==old(bank).len(),
        forall|i:int| 0<=i<old(bank).len() && i!=at.0 ==> #[trigger] final(bank)@[i]==old(bank)@[i],
        at.0>=old(bank).len() ==> r.is_none(),
        at.0<old(bank).len() ==> final(bank)@[at.0 as int].valid()
            && installed(old(bank)@[at.0 as int],final(bank)@[at.0 as int],at.1,r),
{
    if at.0>=bank.len(){return None;}bank[at.0].install(at.1)
}
pub fn finish_at<P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor,D:Hash>(
    bank:&mut [Lane<P,N,H,I,S,M>],at:Address,stop:bool)->(r:Return<P,N,H>)
    requires forall|i:int| 0<=i<old(bank).len() ==> #[trigger] old(bank)@[i].valid(),
    ensures final(bank).len()==old(bank).len(),
        forall|i:int| 0<=i<old(bank).len() && i!=at.0 ==> #[trigger] final(bank)@[i]==old(bank)@[i],
        at.0>=old(bank).len() ==> r is Quiet,
        at.0<old(bank).len() ==> ({
            let i=at.0 as int;let b=old(bank)@[i];let f=final(bank)@[i];
            &&& f.valid() && f.generation()==b.generation() && f.owner()==b.owner() && f.active()==b.active()
            &&& summarizes::<P,N,H,D>(b.cell(),f.cell(),at.1==b.generation(),Phase::Finish(stop),r)
            &&& r is Quiet ==> f==b
        }),
{
    if at.0>=bank.len(){return Return::Quiet;}bank[at.0].finish::<D>(at.1,stop)
}
}
}
