//! Persistent addressed state for interleaved padded private receipts.
use crate::{addressed::{self,Address},experiment as e,private_return as ret};
use alloc::vec::Vec;
use confined_boundary::{effects::{Hash,Io},noise_nk::Primitives};
use vstd::prelude::*;
verus! {
pub struct Seat<P:Primitives>{owner:Address,used:bool,held:Option<ret::Held<P>>}
pub struct Registry<P:Primitives>{seats:Vec<Seat<P>>,state:Ghost<e::State<()>>}
impl<P:Primitives> Registry<P> {
    pub closed spec fn seats(&self)->Seq<Seat<P>>{self.seats@}
    pub closed spec fn state(&self)->e::State<()>{self.state@}
    pub closed spec fn pending(&self,a:Address)->bool {
        a.socket<self.seats.len() && self.seats@[a.socket as int].owner==a && self.seats@[a.socket as int].held.is_some()
    }
    pub closed spec fn ready(&self,a:Address)->bool {
        a.socket<self.seats.len() && self.seats@[a.socket as int].owner==a && !self.seats@[a.socket as int].used
    }
    pub closed spec fn valid(&self)->bool {
        let s=self.state@;
        &&& e::coherent(s)
        &&& forall|k:e::Address| #[trigger] s.0.used.contains(k) ==> k.socket<self.seats.len()
        &&& forall|i:int|0<=i<self.seats.len() ==> ({
            let row=#[trigger] self.seats@[i];let k=addressed::key(row.owner);
            &&& row.owner.socket==i && row.used==s.0.used.contains(k)
            &&& row.held matches Some(h) ==> h.owner()==row.owner && h.client().valid() &&
                row.used && s.0.awaiting_receipt.contains_key(k) && s.0.awaiting_receipt[k].record==h.bytes()
        })
    }
    pub fn new()->(r:Self) ensures r.valid(),r.state()==e::fresh(()),r.seats().len()==0 {
        proof { e::empty_start(()); }
        Registry{seats:Vec::new(),state:Ghost(e::fresh(()))}
    }
    pub fn enroll(&mut self,context:usize,attempt:usize)->(a:Address)
        requires old(self).valid(),old(self).seats().len()<usize::MAX,
        ensures final(self).valid(),final(self).ready(a),a.socket==old(self).seats().len(),
            a.context==context,a.attempt==attempt,final(self).state()==old(self).state(),
            final(self).seats().take(a.socket as int)==old(self).seats(),
    {
        let a=Address{context,attempt,socket:self.seats.len()};
        self.seats.push(Seat{owner:a,used:false,held:None});
        assert(self.seats@.take(a.socket as int) =~= old(self).seats@);
        a
    }
    pub fn install(&mut self,h:ret::Held<P>)->(rejected:Option<ret::Held<P>>)
        requires old(self).valid(),h.client().valid(),
        ensures final(self).valid(),rejected.is_none()==old(self).ready(h.owner()),
            rejected.is_some() ==> rejected==Some(h) && *final(self)==*old(self),
            rejected.is_none() ==> final(self).pending(h.owner()) &&
                final(self).state()==ret::queued(old(self).state(),h.owner(),h.bytes()),
            forall|i:int|0<=i<old(self).seats().len() && i!=h.owner().socket ==>
                #[trigger] final(self).seats()[i]==old(self).seats()[i],
    {
        let a=h.address();
        if a.socket>=self.seats.len() {return Some(h);}
        let row=&self.seats[a.socket];
        if row.owner.context!=a.context || row.owner.attempt!=a.attempt || row.used {return Some(h);}
        let ghost s=self.state@;
        assert(row.owner==a);
        proof {ret::publication(s,a,h.bytes());}
        self.state=Ghost(ret::queued(s,a,h.bytes()));
        self.seats[a.socket]=Seat{owner:a,used:true,held:Some(h)};
        assert forall|i:int|0<=i<self.seats.len() && i!=a.socket implies
            addressed::key(#[trigger] self.seats@[i].owner)!=addressed::key(a) by {
            assert(old(self).seats@[i].owner.socket==i);
        }
        None
    }
    pub fn complete<I:Io,D:Hash>(&mut self,a:Address,io:&mut I,wire:&[u8],scratch:&mut[u8],dest:&mut[u8])
        ->(out:Option<Vec<u8>>)
        requires old(self).valid(),
        ensures final(self).valid(),!final(self).pending(a),
            !old(self).pending(a) ==> *final(self)==*old(self) && out.is_none() && *final(io)==*old(io),
            final(self).state()==addressed::poll(old(self).state(),a,out.is_some()).0,
            final(self).state().1==old(self).state().1,
            out matches Some(m) ==> addressed::poll(old(self).state(),a,true).2==seq![addressed::reply(a,m@)],
            forall|i:int|0<=i<old(self).seats().len() && i!=a.socket ==>
                #[trigger] final(self).seats()[i]==old(self).seats()[i],
    {
        if a.socket>=self.seats.len(){return None;}
        let row=&self.seats[a.socket];
        if row.owner.context!=a.context || row.owner.attempt!=a.attempt || row.held.is_none(){return None;}
        assert(row.owner==a);
        let ghost s=self.state@;
        let row=&mut self.seats[a.socket];
        let h=row.held.take().unwrap();
        let out=ret::complete::<P,I,D>(h,a,io,wire,scratch,dest,Ghost(s));
        self.state=Ghost(addressed::poll(s,a,out.is_some()).0);
        assert forall|i:int|0<=i<self.seats.len() && i!=a.socket implies
            addressed::key(#[trigger] self.seats@[i].owner)!=addressed::key(a) by {
            assert(old(self).seats@[i].owner.socket==i);
        }
        out
    }
}
}
