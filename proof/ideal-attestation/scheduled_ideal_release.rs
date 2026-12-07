// The public observer contains no model, private record, or hidden expected length.
use super::*;
use core::marker::PhantomData;
use confined_boundary::effects::measured_prelude::dummy_epoch;
use ideal_private_completion::{Checkpoint, Flush, Owner, Pending, ResponseLength, Selection};
use confined_boundary::{artifact_loader::Primitives as Loader, effects::{Error,Io},noise_nk};
use scheduled_source::{ReleasedHeader,Scheduler,Outcome,SecondReply,application_frame::Transfer,
    application_lane::Digest,flight_sessions::{TrafficOracle,first_read_pool::flight_stream::flight_history::PublicProjection}};
extern crate alloc;
use alloc::vec::Vec;

verus! {
pub type Address=(usize,usize);
type Brand<'r>=PhantomData<&'r mut &'r ()>;
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub struct Seat<'r>{row:usize,owner:Address,worker:u64,brand:Brand<'r>}
impl Seat<'_>{
    pub closed spec fn owner(&self)->Address{self.owner}
    pub closed spec fn worker_id(&self)->u64{self.worker}
    pub closed spec fn index(&self)->usize{self.row}
    pub fn address(&self)->(a:Address) ensures a==self.owner(), {self.owner}
    pub fn row(&self)->(r:usize) ensures r==self.index(),{self.row}
}
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub enum State {Waiting,Issued,Stopped}
#[derive(Clone,Copy)]
pub struct Row{pub owner:Address,pub worker:u64,pub state:State}
pub struct Permit<'r>{seat:Seat<'r>,body:usize}
impl<'r> Permit<'r>{
    pub closed spec fn seat(&self)->Seat<'r>{self.seat}
    pub closed spec fn body(&self)->usize{self.body}
    pub fn public_body(&self)->(n:usize) ensures n==self.body(), {self.body}
}
pub struct Board<'r>{rows:Vec<Row>,brand:Brand<'r>}
pub open spec fn fits<'r>(rows:Seq<Row>,seat:Seat<'r>)->bool{
    seat.index()<rows.len() && rows[seat.index() as int].owner==seat.owner() && rows[seat.index() as int].worker==seat.worker_id()
}
pub open spec fn available(row:Row,attempt:usize,ctx:usize,worker:u64)->bool{
    row.worker!=worker && row.owner.0!=attempt && row.owner.1!=ctx
}
pub open spec fn outside(before:Seq<Row>,after:Seq<Row>,k:usize)->bool{
    before.len()==after.len() && forall|i:int|0<=i<before.len() && i!=k ==> #[trigger] after[i]==before[i]
}
impl<'r> Board<'r>{
    pub closed spec fn rows(&self)->Seq<Row>{self.rows@}
    // A board represents one generation of physical workers and client attempts.
    fn register(&mut self,attempt:usize,context:usize,worker:u64)->(out:Option<Seat<'r>>)
        ensures out.is_some() == (forall|i:int|0<=i<old(self).rows().len() ==>
                    #[trigger] available(old(self).rows()[i],attempt,context,worker)),
            out.is_none() ==> final(self).rows()==old(self).rows(),
            out matches Some(seat) ==> seat.owner()==(attempt,context) && seat.index()==old(self).rows().len()
                && seat.worker_id()==worker && final(self).rows()==old(self).rows().push(Row{owner:seat.owner(),worker,state:State::Waiting})
                && fits(final(self).rows(),seat),
    {
        let mut i=0usize;
        while i<self.rows.len()
            invariant i<=self.rows.len(),self.rows()==old(self).rows(),
                forall|j:int|0<=j<i ==> #[trigger] available(self.rows()[j],attempt,context,worker),
            decreases self.rows.len()-i,
        {
            let row=self.rows[i];
            assert(row==self.rows()[i as int]);
            if row.worker==worker || row.owner.0==attempt || row.owner.1==context{
                assert(!available(self.rows()[i as int],attempt,context,worker));
                return None;
            }
            assert forall|j:int|0<=j<i+1 implies #[trigger] available(self.rows()[j],attempt,context,worker) by {
                if j<i {assert(available(self.rows()[j],attempt,context,worker));}else{assert(row==self.rows()[j]);}
            }
            i+=1;
        }
        let row=self.rows.len();let owner=(attempt,context);
        self.rows.push(Row{owner,worker,state:State::Waiting});
        Some(Seat{row,owner,worker,brand:PhantomData})
    }
    pub fn cancel(&mut self,seat:Seat<'r>,worker:u64)->(changed:bool)
        requires fits(old(self).rows(),seat),
        ensures fits(final(self).rows(),seat),outside(old(self).rows(),final(self).rows(),seat.index()),
            {let r=old(self).rows()[seat.index() as int];
             &&& changed==(worker==r.worker && r.state==State::Waiting)
             &&& final(self).rows()[seat.index() as int]==if changed{Row{state:State::Stopped,..r}}else{r}},
    {
        let r=self.rows[seat.row];
        if r.worker!=worker || !matches!(r.state,State::Waiting){return false;}
        self.rows.set(seat.row,Row{state:State::Stopped,..r});true
    }
    fn header(&mut self,seat:Seat<'r>,h:ReleasedHeader)->(out:Option<Permit<'r>>)
        requires fits(old(self).rows(),seat),h.valid(),
        ensures fits(final(self).rows(),seat),outside(old(self).rows(),final(self).rows(),seat.index()),
            {let r=old(self).rows()[seat.index() as int];
             &&& out.is_some()==(h.epoch()==seat.owner().1 && r.state!=State::Issued && r.state!=State::Stopped)
             &&& out matches Some(p) ==> p.seat()==seat && p.body()+26==h.ciphertext_size()
                && final(self).rows()[seat.index() as int]==Row{state:State::Issued,..r}
             &&& out.is_none() ==> final(self).rows()==old(self).rows()
            },
    {
        let r=self.rows[seat.row];
        let (epoch,n)=h.open();
        if epoch!=seat.owner.1 || matches!(r.state,State::Issued|State::Stopped){return None;}
        self.rows.set(seat.row,Row{state:State::Issued,..r});
        Some(Permit{seat,body:n-26})
    }
}
pub struct Source<'r,G:TrafficOracle,P:PublicProjection,H:Digest> where G::Reply:SecondReply {
    core:Scheduler<G,P,H>,brand:Brand<'r>,
}
impl<'r,G:TrafficOracle,P:PublicProjection,H:Digest> Source<'r,G,P,H> where G::Reply:SecondReply {
    pub closed spec fn core(&self)->Scheduler<G,P,H>{self.core}
    pub fn enroll(&self,board:&mut Board<'r>,attempt:usize,worker:u64)->(out:Option<Seat<'r>>)
        ensures out.is_none() ==> final(board).rows()==old(board).rows(),
            out.is_some()==(attempt<self.core().enrollment().contexts.len()
                && forall|i:int|0<=i<old(board).rows().len() ==> #[trigger] available(old(board).rows()[i],attempt,self.core().enrollment().contexts[attempt as int],worker)),
            out matches Some(seat) ==> fits(final(board).rows(),seat)
                && seat.owner()==(attempt,self.core().enrollment().contexts[attempt as int])
                && seat.index()==old(board).rows().len() && seat.worker_id()==worker
                && final(board).rows()==old(board).rows().push(Row{owner:seat.owner(),worker,state:State::Waiting}),
    {
        let ctx=self.core.assigned_context(attempt)?;
        board.register(attempt,ctx,worker)
    }
    pub fn write(&mut self,board:&mut Board<'r>,seat:Seat<'r>,t:Transfer<usize>)->(v:(Outcome,Option<Permit<'r>>))
        requires old(self).core().valid(),fits(old(board).rows(),seat),
        ensures final(self).core().valid(),final(self).core().enrollment()==old(self).core().enrollment(),fits(final(board).rows(),seat),outside(old(board).rows(),final(board).rows(),seat.index()),
            {let state=old(board).rows()[seat.index() as int].state;
             let at=final(self).core().position(scheduled_source::application_lane::Side::Server,seat.owner().1);
             &&& v.1.is_some()==(state!=State::Issued && state!=State::Stopped
                && (v.0 matches Outcome::Bytes(b) && b.len()>0)
                && at==scheduled_source::Position::Application(scheduled_source::application_lane::Stage::Writing(scheduled_source::application_frame::Phase::Response))
                && final(self).core().prefix(scheduled_source::application_lane::Side::Server,seat.owner().1).len()==4)
             &&& v.1.is_none() ==> final(board).rows()==old(board).rows()},
            v.1 matches Some(p) ==> p.seat()==seat && p.body()<=61440
                && old(self).core().prefix(scheduled_source::application_lane::Side::Server,seat.owner().1).len()<4
                && scheduled_source::application_frame::header_has(final(self).core().prefix(scheduled_source::application_lane::Side::Server,seat.owner().1),(p.body()+26) as usize)
                && (v.0 matches Outcome::Bytes(b) && b.len()>0) && final(board).rows()[seat.index() as int].state==State::Issued,
    {
        let (out,h)=self.core.write_with_header(seat.owner.1,t);
        let p=match h {Some(header)=>board.header(seat,header),None=>None};
        (out,p)
    }
}
pub struct Private<'r,'a,L:Loader,K:Selection>{pending:Pending<'a,L,K>,saved:ResponseLength,seat:Seat<'r>}
impl<'r,'a,L:Loader,K:Selection> Private<'r,'a,L,K>{
    pub closed spec fn pending(&self)->Pending<'a,L,K>{self.pending}
    pub closed spec fn held(&self)->nat{self.saved.value() as nat}
    pub closed spec fn seat(&self)->Seat<'r>{self.seat}
    pub open spec fn valid(&self)->bool{self.pending().valid() && self.pending().answer().address==self.seat().owner()
        && self.held()+10==self.pending().answer().record@.len()}
    pub fn submit<F:FnMut()->bool>(seat:Seat<'r>,owner:Owner<'a,K>,checkpoint:&Checkpoint<L,K>,id:[u8;8],body:&[u8],
        cache:&mut[u32],buffers:text::Buffers<'_>,cancelled:F)->(out:Option<(Self,ideal_private_completion::Length<'a>)>)
        requires checkpoint.valid(),confined_inference::native_float::native_model(),forall|f:F| f.requires(()),
        ensures out matches Some((v,l)) ==> v.valid() && v.seat()==seat && v.pending().claim().request==seq![1u8]+id@+body@
            && v.pending().claim().source==checkpoint.bytes() && l.address()==seat.owner() && l.value()==body.len(),
    {
        let (attempt,epoch)=owner.registered_address();
        if seat.owner.0!=attempt || seat.owner.1!=epoch{return None;}
        let (p,l)=owner.submit(checkpoint,id,body,cache,buffers,cancelled)?;
        let saved=p.response_length();
        Some((Private{pending:p,saved,seat},l))
    }
    pub fn finish(self,f:Flush<'a>)->(v:Option<ideal_private_completion::Answer>)
        ensures v==if self.pending().answer().address==f.address() && self.pending().length()==f.length(){Some(self.pending().answer())}else{None},
    {self.pending.release(f)}
    pub proof fn agrees(&self,permit:&Permit<'r>)
        requires self.valid(),permit.seat()==self.seat(),permit.body()+10==self.pending().answer().record@.len(),
        ensures permit.body()==self.held(),
    {}
}
pub struct Peer<'r,C:noise_nk::Primitives>{seat:Seat<'r>,ready:dummy_epoch::Ready<C>}
impl<'r> Board<'r>{
    pub fn bind<C:noise_nk::Primitives>(&self,seat:Seat<'r>,ready:dummy_epoch::Ready<C>)->(p:Peer<'r,C>)
        requires fits(self.rows(),seat),ensures p.seat()==seat && p.ready()==ready,
    {Peer{seat,ready}}
}
impl<'r,C:noise_nk::Primitives> Peer<'r,C>{
pub closed spec fn seat(&self)->Seat<'r>{self.seat}
pub closed spec fn ready(&self)->dummy_epoch::Ready<C>{self.ready}
pub fn answer<I:Io>(self,permit:Permit<'r>,io:&mut I)
    ->(out:Result<(),Error>)
    ensures permit.seat()!=self.seat() ==> out is Err && final(io).observed()==old(io).observed() && final(io).received()==old(io).received(),
        out is Ok ==> permit.seat()==self.seat() && final(io).observed()==old(io).observed()+dummy_epoch::response(self.ready(),permit.body() as nat),
{
    let seat=self.seat;
    if permit.seat.row!=seat.row || permit.seat.worker!=seat.worker || permit.seat.owner.0!=seat.owner.0 || permit.seat.owner.1!=seat.owner.1{return Err(Error::Protocol);}
    dummy_epoch::answer(self.ready,io,permit.body)
}
}
}
#[cfg(not(verus_keep_ghost))]
pub fn with_source<G:TrafficOracle,P:PublicProjection,H:Digest,R>(core:Scheduler<G,P,H>,
    run:impl for<'r> FnOnce(Board<'r>,Source<'r,G,P,H>)->R)->R where G::Reply:SecondReply {
    run(Board{rows:Vec::new(),brand:PhantomData},Source{core,brand:PhantomData})
}
