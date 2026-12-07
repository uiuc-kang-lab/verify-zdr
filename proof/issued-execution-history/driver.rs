use alloc::{vec,vec::Vec};
use core::marker::PhantomData;
use vstd::prelude::*;
use confined_boundary::{composition::Handler,effects::{Io,Hash},header::Monitor,
    nitro_client::Initiator,noise_nk::Primitives,stream::Raw};
use crate::{capture::{self as c,Book,Op,Out},endpoint::returned::Lane,joint::Address,tape};

verus! {
// Own the actual lanes and evidence together, so a caller cannot substitute
// an equal-looking endpoint or a different digest between activations.
pub struct Driver<P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor,D:Hash>{
    lanes:Vec<Lane<P,N,H,I,S,M>>,pending:Vec<bool>,book:Book<P,N,H>,digest:PhantomData<D>,
}
impl<P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor,D:Hash> Driver<P,N,H,I,S,M,D>{
    pub closed spec fn ledger(&self)->Book<P,N,H>{self.book}
    pub closed spec fn lanes(&self)->Seq<Lane<P,N,H,I,S,M>>{self.lanes@}
    pub closed spec fn ready_cut(&self)->bool {
        self.ledger().failure().is_none() && forall|i:int| 0<=i<self.lanes().len()
            && (#[trigger] self.lanes()[i].active()).is_some() ==> self.lanes()[i].active().unwrap().ticket().log().len()==0
    }
    pub closed spec fn valid(&self)->bool {
        let b=self.ledger();self.pending.len()==self.lanes().len()
           && (forall|i:int| 0<=i<self.lanes().len() ==> #[trigger] self.pending@[i]==(self.lanes()[i].active().is_some()
                  && self.lanes()[i].active().unwrap().ticket().log().len()>0))
           && c::legal(self.lanes()) && b.valid() && c::current(self.lanes(),b.fine())
           && (b.failure().is_none() ==> c::represents(self.lanes(),b.state()))
    }
    pub fn open(lanes:Vec<Lane<P,N,H,I,S,M>>,target:Address,status:u8)->(s:Self)
        requires c::legal(lanes@),c::current(lanes@,Seq::empty()),
            forall|i:int|0<=i<lanes.len() ==> (#[trigger] lanes@[i].active()).is_some(),
        ensures s.valid(),s.ready_cut(),s.lanes()==lanes@,s.ledger().initial()==c::setup(lanes@),
            s.ledger().target()==target,s.ledger().status()==status,s.ledger().failure().is_none(),
            s.ledger().history().len()==0,s.ledger().fine().len()==0,
    {
        let book=Book::open(lanes.as_slice(),target,status);
        let pending=vec![false;lanes.len()];
        proof {
            assert forall|i:int|0<=i<lanes.len() && (#[trigger] lanes@[i].active()).is_some() implies
                lanes@[i].active().unwrap().ticket().log().len()==0 by{
                assert(c::local(Seq::empty(),(i as usize,lanes@[i].generation()),lanes@[i].owner()).len()==0);
            }
        }
        Self{lanes,pending,book,digest:PhantomData}
    }
    pub proof fn covered(&self) requires self.valid(),self.ready_cut(),
        ensures self.ledger().failure().is_none(),self.ledger().valid(),
            forall|i:int|0<=i<self.lanes().len() && (#[trigger] self.lanes()[i].active()).is_some() ==>
                self.lanes()[i].active().unwrap().ticket().log().len()==0,
    {}
    pub fn run(&mut self,at:Address,op:Op,signal:&[u8])->(v:Out)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).ledger().initial()==old(self).ledger().initial(),
            final(self).ledger().target()==old(self).ledger().target(),final(self).ledger().status()==old(self).ledger().status(),
            forall|i:int| 0<=i<old(self).lanes().len() && i!=at.0 ==> #[trigger] final(self).lanes()[i]==old(self).lanes()[i],
            old(self).ledger().failure().is_some() ==> v is Quiet && final(self).lanes()==old(self).lanes()
                && final(self).ledger()==old(self).ledger(),
            v is Installed ==> final(self).ledger().history().last().public.client==crate::returned_journal::accepted(
                c::local(old(self).ledger().fine(),at,old(self).lanes()[at.0 as int].owner())),
            v is Delivered ==> final(self).ledger().history().last().private==seq![
                crate::joint::PrivateReply{address:at,reply:crate::joint::Reply::Record(v->Delivered_0@)}],
            matches!(v,Out::Stopped|Out::Installed|Out::Delivered(_)) ==>
                final(self).ledger().history().drop_last()==old(self).ledger().history() &&
                final(self).ledger().history().last().signal==signal@ && final(self).ledger().history().last().public.address==at,
            v is Header ==> final(self).ledger().fine().drop_last()==old(self).ledger().fine()
                && final(self).ledger().fine().last().address==at && final(self).ledger().fine().last().returned.result==v->Header_0,
    {
        let ghost prior=self.lanes@;
        let out=c::turn::<P,N,H,I,S,M,D>(self.lanes.as_mut_slice(),&mut self.book,at,op,signal);
        match &out {
            Out::Installed=>self.pending.set(at.0,false),
            Out::Header(k)=>{
                let live=match k{confined_boundary::stream::Step::Interrupted=>true,
                    confined_boundary::stream::Step::Progress(n)=>*n>0,_=>false};
                self.pending.set(at.0,live);
            },
            _=>{},
        }
        proof {
            assert forall|i:int|0<=i<self.lanes.len() implies #[trigger] self.pending@[i]==
               (self.lanes@[i].active().is_some() && self.lanes@[i].active().unwrap().ticket().log().len()>0) by{
                if i!=at.0{assert(self.lanes@[i]==prior[i]);}
            }
        }
        out
    }
    pub fn observed(&self)->(r:Option<bool>)
        requires self.valid(),
        ensures r==if !self.ready_cut(){None}else{Some(tape::vote(
                    self.ledger().history(),self.ledger().target(),self.ledger().status()))},
    {
        let vote=c::tested(&self.book);
        if vote.is_none(){return None;}
        let mut i=0;
        while i<self.pending.len()
            invariant self.valid(), self.ledger().failure().is_none(),
                vote==Some(tape::vote(self.ledger().history(),self.ledger().target(),self.ledger().status())),
                i<=self.pending.len(),forall|j:int|0<=j<i ==> !#[trigger] self.pending@[j],
            decreases self.pending.len()-i,
        {
            if self.pending[i]{
                proof{assert(self.pending@[i as int]);assert(self.lanes()[i as int].active().is_some());}
                return None;
            }
            i+=1;
        }
        proof{assert forall|i:int|0<=i<self.lanes().len() && (#[trigger] self.lanes()[i].active()).is_some() implies
                     self.lanes()[i].active().unwrap().ticket().log().len()==0 by{assert(!self.pending@[i]);}}
        vote
    }
}
}
