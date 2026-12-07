//! Serve tagged application reads from one retained, approved Noise session.
use vstd::prelude::*;
use confined_boundary::{noise_nk::Primitives,effects::{Io,Hash,self}};
use crate::{activation::Buffer,flights::{Second,session::{self,Request,Response}},port::{self,Read,Reply,Part}};
#[cfg(verus_keep_ghost)] use confined_boundary::composition::Transport;
verus! {
pub struct Lane<P:Primitives>{owner:usize,request:Option<Request<P>>,response:Option<Response<P>>}
impl<P:Primitives> Lane<P>{
    pub closed spec fn owner(&self)->usize {self.owner}
    pub closed spec fn request(&self)->Option<Request<P>> {self.request}
    pub closed spec fn response(&self)->Option<Response<P>> {self.response}
    pub open spec fn valid(&self)->bool {
        &&& self.request().is_none() || self.response().is_none()
        &&& self.request() matches Some(q) ==> q.valid() && q.buffer().owner()==self.owner()
        &&& self.response() matches Some(r) ==> r.valid() && r.buffer().owner()==self.owner()
    }
    pub open spec fn active(&self,phase:u8)->Option<Buffer>{
        if phase==3 {match self.request(){Some(q)=>Some(q.buffer()),None=>None}}
        else if phase==4 {match self.response(){Some(r)=>Some(r.buffer()),None=>None}}
        else{None}
    }
    pub fn start(s:Second<P>)->(out:Option<Self>)
        requires s.approved().valid(),s.kept().session()==s.approved().session(),
            s.kept().transcript()==seq![s.approved().first(),s.packet()],
        ensures out matches Some(l) ==> l.valid() && l.owner()==s.flight().socket() && l.request().is_some()
            && l.request().unwrap().right().channel()==Some(s.kept()) && l.request().unwrap().buffer().offset()==0
            && l.request().unwrap().left().approval()==s.approved().approval()
            && !l.request().unwrap().buffer().ended() && s.flight().bytes().len()==52,
    {
        let q=session::start(s)?;let owner=q.wire.session_owner();Some(Self{owner,request:Some(q),response:None})
    }
    pub open spec fn advance(&self,k:Read)->bool {
        k.socket==self.owner() && k.phase==4 && k.offset==0 && k.budget>0 && session::reached(self.request(),k.socket)
    }
    pub open spec fn current(&self,k:Read)->bool {
        self.active(k.phase) matches Some(b) && b.owner()==k.socket && b.offset()==k.offset && !b.ended() && k.budget>0
    }
    pub fn read(&mut self,k:Read)->(out:Reply)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).owner()==old(self).owner(),
            !old(self).advance(k) && !old(self).current(k) ==> *final(self)==*old(self) && port::result(k,Some(out)).is_none(),
            old(self).current(k) ==> ({
                let before=old(self).active(k.phase).unwrap();let after=final(self).active(k.phase);
                &&& after.is_some() && after.unwrap().wire()==before.wire()
                &&& port::result(k,Some(out))==Some(port::slice(before.wire(),k))
                &&& after.unwrap().ended()==(before.wire().len()-k.offset<k.budget)
                &&& after.unwrap().offset()==if before.wire().len()-k.offset<k.budget {before.wire().len()}else{(k.offset+k.budget) as nat}
            }),
            old(self).current(k) && k.phase==3 ==> {
                let q=old(self).request().unwrap();let after=final(self).request().unwrap();
                &&& q.left()==after.left() && q.right()==after.right() && q.waiting()==after.waiting()
            },
            old(self).current(k) && k.phase==4 ==> {
                let r=old(self).response().unwrap();let after=final(self).response().unwrap();
                &&& r.source()==after.source() && r.waiting()==after.waiting()
            },
            old(self).advance(k) ==> final(self).request().is_none() && match final(self).response(){
                Some(r)=>r.source()==old(self).request().unwrap() && port::result(k,Some(out))==Some(port::slice(r.buffer().wire(),k))
                    && r.waiting()==r.source().waiting() && r.buffer().ended()==(r.buffer().wire().len()<k.budget)
                    && r.buffer().offset()==if r.buffer().wire().len()<k.budget{r.buffer().wire().len()}else{k.budget as nat},
                None=>port::result(k,Some(out)).is_none()
            },
    {
        if k.socket!=self.owner || k.budget==0{return Reply::Fragment(k,Part::Pending);}
        if k.phase==3 {if let Some(q)=self.request.as_mut(){return port::app(&mut q.wire,k);}}
        if k.phase==4 {
            if self.response.is_none() && k.offset==0 {self.response=session::respond(&mut self.request,k.socket);}
            if let Some(r)=self.response.as_mut(){return port::app(&mut r.wire,k);}
        }
        Reply::Fragment(k,Part::Pending)
    }
    pub fn receipt<I:Io,D:Hash>(&mut self,owner:usize,io:&mut I)->(out:Option<bool>)
        requires old(self).valid(),
        ensures final(self).valid() && final(self).request()==old(self).request() && final(self).owner()==old(self).owner(),
            out.is_some()==(old(self).response() matches Some(r) && r.waiting().pending().is_some() && r.buffer().ended() && owner==old(self).owner()),
            out.is_none() ==> *final(self)==*old(self) && final(io).observed()==old(io).observed(),
            out.is_some() ==> final(self).response().unwrap().waiting().pending().is_none() && effects::extension(old(io).observed(),final(io).observed(),
                effects::frame(D::digest(old(self).response().unwrap().buffer().wire().skip(4))@)),
    {
        let r=self.response.as_mut()?;r.receipt::<I,D>(owner,io)
    }
}
}
