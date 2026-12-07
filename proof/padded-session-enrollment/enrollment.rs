//! One owned slot from public issuance through role-local application reads.
use vstd::prelude::*;
use confined_boundary::{noise_nk::{Primitives,Handshake},policy};
#[cfg(verus_keep_ghost)] use confined_boundary::{composition::Transport,handshake::Session};
use crate::{flights::{self,First,Second,session::lane::Lane},nitro_client::{Attested,Authority,Initiator},
            port::{self,Part,Read,Reply},provider::Held,read,server,session_row};
use issued_outputs::AnswerView;
use confined_boundary::effects::{self,Io,Hash};

verus! {
pub enum Stage<P:Primitives> {
    Offered(Held<Handshake<P>>), First(First<P>), Second(Second<P>), Application(Lane<P>), Closed,
}
pub struct Entry<'a,P:Primitives> {
    address:usize, policy:policy::Policy<'a>, nonce:[u8;32], q:u32, r:u32,
    origin:Ghost<Option<Held<Handshake<P>>>>, stage:Stage<P>,
}
impl<'a,P:Primitives> Entry<'a,P> {
    pub closed spec fn socket(&self)->usize {self.address}
    pub closed spec fn state(&self)->Stage<P> {self.stage}
    pub closed spec fn issued(&self)->Option<Held<Handshake<P>>> {self.origin@}
    pub closed spec fn valid<S:server::Primitives<Handshake=Handshake<P>>>(&self)->bool {
        &&& self.issued() matches Some(h) ==> server::bound::<S>(h.kept(),&self.nonce,self.policy.deployment,self.q,self.r) && h.kept().encoded(h.body())
        &&& match self.state() {
            Stage::Closed=>true,
            Stage::Offered(h)=>self.issued()==Some(h),
            Stage::First(f)=>self.issued().is_some() && f.held()==self.issued().unwrap().kept()
                && f.authorized() && f.flight().socket()==self.socket() && f.flight().phase()==1,
            Stage::Second(s)=>self.issued().is_some() && s.approved().valid()
                && s.kept().session()==self.issued().unwrap().kept().session() && s.kept().session()==s.approved().session()
                && s.kept().transcript()==seq![s.approved().first(),s.packet()] && s.flight().socket()==self.socket() && s.flight().phase()==2,
            Stage::Application(l)=>self.issued().is_some() && l.valid() && l.owner()==self.socket() &&
                ((l.request().is_some() || l.response().is_some()) ==>
                session_row::original(l).right().channel().unwrap().session()==self.issued().unwrap().kept().session()),
        }
    }
    pub fn issue<S:server::Primitives<Handshake=Handshake<P>>>(service:&mut S, address:usize, context:usize,
        nonce:[u8;32], policy:policy::Policy<'a>, q:u32,r:u32)->(out:(Self,Reply))
        ensures out.0.socket()==address && out.0.valid::<S>(), match out.0.issued() {
            Some(h)=>out.0.state()==Stage::Offered(h) && port::offer(Some(out.1))==Some(Some((address,context,nonce,AnswerView::Ready(h.body())))),
            None=>out.0.state()==Stage::Closed && port::offer(Some(out.1))==Some(Some((address,context,nonce,AnswerView::Refused))),
        },
    {
        let (held,out)=port::issue(service,address,context,nonce,policy.deployment,q,r);
        let ghost origin=held;
        let stage=match held {Some(h)=>Stage::Offered(h),None=>Stage::Closed};
        (Self{address,nonce,policy,q,r,origin:Ghost(origin),stage},out)
    }
    pub open spec fn eligible(&self,k:Read)->bool {
        k.socket==self.socket() && k.budget>0 && k.offset==0 && match self.state() {
            Stage::Offered(_)=>k.phase==1,Stage::First(_)=>k.phase==2,Stage::Second(_)=>k.phase==3,_=>false,
        }
    }
    pub closed spec fn fixed(&self,other:Self)->bool {
        self.socket()==other.socket() && self.issued()==other.issued() && self.nonce==other.nonce &&
        self.policy==other.policy && self.q==other.q && self.r==other.r
    }
    // No issue-provider object is available after issue. Each reached flight is
    // consumed exactly once at the transition to its successor.
    pub fn handshake<S:server::Primitives<Handshake=Handshake<P>>, A:Authority,I:Initiator<Handshake=Handshake<P>>,R:read::Stop>(
        &mut self,k:Read,peer:&mut Attested<A,I>,rule:&R)->(out:Reply)
        requires old(self).valid::<S>(), forall|b:Seq<u8>| #[trigger] I::digest(b)==S::digest(b),
        ensures final(self).valid::<S>() && final(self).fixed(*old(self)),
            old(self).eligible(k) && k.phase==1 ==> final(self).state() is First || final(self).state()==Stage::Closed,
            old(self).eligible(k) && k.phase==2 ==> final(self).state() is Second || final(self).state()==Stage::Closed,
            !(old(self).eligible(k) && (k.phase==1 || k.phase==2)) ==> *final(self)==*old(self),
            k.socket!=old(self).socket() || k.budget==0 ==> out==Reply::Fragment(k,Part::Pending),
            final(self).state() matches Stage::First(f) ==> (k.phase==1 && k.socket==old(self).socket() && k.budget>0 && k.offset<=f.flight().bytes().len()
                ==> port::result(k,Some(out))==Some(port::slice(f.flight().bytes(),k))),
            final(self).state() matches Stage::Second(s) ==> (k.phase==2 && k.socket==old(self).socket() && k.budget>0 && k.offset<=s.flight().bytes().len()
                ==> port::result(k,Some(out))==Some(port::slice(s.flight().bytes(),k))),
    {
        if k.socket!=self.address || k.budget==0 {return Reply::Fragment(k,Part::Pending);}
        if k.offset==0 && ((k.phase==1 && matches!(self.stage,Stage::Offered(_))) ||
                          (k.phase==2 && matches!(self.stage,Stage::First(_)))) {
            let mut previous=Stage::Closed;core::mem::swap(&mut self.stage,&mut previous);
            match previous {
                Stage::Offered(h)=>{
                    let policy=policy::Policy{platform:self.policy.platform,measurement:self.policy.measurement,deployment:self.policy.deployment};
                    if let Some(f)=flights::approve::<P,S,A,I,R>(h,peer,policy,&self.nonce,self.q,self.r,self.address,rule){
                        self.stage=Stage::First(f);
                    }
                },
                Stage::First(f)=>{if let Some(s)=flights::respond(f,rule){self.stage=Stage::Second(s);}},
                _=>{},
            }
        }
        match &self.stage{
            Stage::First(f) if k.phase==1=>port::flight(f.public(),k),
            Stage::Second(s) if k.phase==2=>port::flight(s.public(),k),
            _=>Reply::Fragment(k,Part::Pending),
        }
    }
    pub fn application<S:server::Primitives<Handshake=Handshake<P>>>(&mut self,k:Read)->(out:Reply)
        requires old(self).valid::<S>(),
        ensures final(self).valid::<S>() && final(self).fixed(*old(self)),
            (k.socket!=old(self).socket() || k.budget==0 || !(k.phase==3 || k.phase==4)) ==>
                *final(self)==*old(self) && out==Reply::Fragment(k,Part::Pending),
            old(self).state()==Stage::Closed ==> *final(self)==*old(self) && out==Reply::Fragment(k,Part::Pending),
            old(self).state() is Second && !(old(self).eligible(k)) ==> *final(self)==*old(self) && out==Reply::Fragment(k,Part::Pending),
            old(self).eligible(k) && k.phase==3 ==> final(self).state() is Application || final(self).state()==Stage::Closed,
            old(self).state() is Application ==> final(self).state() is Application,
            old(self).state() matches Stage::Application(l) ==> (l.current(k) ==> port::result(k,Some(out)).is_some()),
            port::result(k,Some(out)).is_some() ==> final(self).state() is Application,
            final(self).state() matches Stage::Application(l) ==> (port::result(k,Some(out)).is_some() ==>
                l.active(k.phase).is_some() && l.active(k.phase).unwrap().owner()==k.socket &&
                port::result(k,Some(out))==Some(port::slice(l.active(k.phase).unwrap().wire(),k))),
            old(self).state() matches Stage::Second(s) ==> (final(self).state() matches Stage::Application(l) ==>
                l.request().is_some() && l.request().unwrap().right().channel()==Some(s.kept()) &&
                l.request().unwrap().left().approval()==s.approved().approval()),
    {
        if k.socket!=self.address || k.budget==0 || (k.phase!=3 && k.phase!=4) { return Reply::Fragment(k,Part::Pending); }
        if k.phase==3 && k.offset==0 && matches!(self.stage,Stage::Second(_)) {
            let mut previous=Stage::Closed;core::mem::swap(&mut self.stage,&mut previous);
            if let Stage::Second(s)=previous {
                if let Some(l)=Lane::start(s){self.stage=Stage::Application(l);}
            }
        }
        if let Stage::Application(l)=&mut self.stage {l.read(k)}else{Reply::Fragment(k,Part::Pending)}
    }
}

pub struct Registry<'a,P:Primitives> {entries:Vec<Entry<'a,P>>}
impl<'a,P:Primitives> Registry<'a,P> {
    pub closed spec fn entries(&self)->Seq<Entry<'a,P>> { self.entries@ }
    pub open spec fn valid<S:server::Primitives<Handshake=Handshake<P>>>(&self)->bool {
        forall|i:int| 0<=i<self.entries().len() ==> (#[trigger] self.entries()[i]).valid::<S>() && self.entries()[i].socket()==i
    }
    pub fn new()->(t:Self) ensures t.entries().len()==0, {Self{entries:Vec::new()}}
    // A refused issuance still occupies its ordinal. No later launch reuses it.
    pub fn launch<S:server::Primitives<Handshake=Handshake<P>>>(&mut self, service:&mut S,ctx:usize,
        nonce:[u8;32],policy:policy::Policy<'a>,q:u32,r:u32)->(out:Reply)
        requires old(self).valid::<S>(), old(self).entries().len()<usize::MAX,
        ensures final(self).valid::<S>(), final(self).entries().len()==old(self).entries().len()+1,
            final(self).entries().drop_last()==old(self).entries(),
            ({
                let i=old(self).entries().len() as usize;let e=final(self).entries().last();
                match e.issued() {
                    Some(h)=>e.state()==Stage::Offered(h) && port::offer(Some(out))==Some(Some((i,ctx,nonce,AnswerView::Ready(h.body())))),
                    None=>e.state()==Stage::Closed && port::offer(Some(out))==Some(Some((i,ctx,nonce,AnswerView::Refused))),
                }
            }),
    {
        let i=self.entries.len();
        let (e,r)=Entry::issue(service,i,ctx,nonce,policy,q,r);
        self.entries.push(e);
        assert(self.entries@.drop_last() =~= old(self).entries());
        r
    }
    pub open spec fn stable(&self,was:Self,k:Read)->bool {
        &&& self.entries().len()==was.entries().len()
        &&& forall|j:int| 0<=j<was.entries().len() && j!=k.socket ==> #[trigger] self.entries()[j]==was.entries()[j]
        &&& k.socket<was.entries().len() ==> self.entries()[k.socket as int].fixed(was.entries()[k.socket as int])
    }
    pub fn read<S:server::Primitives<Handshake=Handshake<P>>,A:Authority,I:Initiator<Handshake=Handshake<P>>,R:read::Stop>(
        &mut self,k:Read,peer:&mut Attested<A,I>,rule:&R)->(out:Reply)
        requires old(self).valid::<S>(), forall|b:Seq<u8>| #[trigger] I::digest(b)==S::digest(b),
        ensures final(self).valid::<S>() && final(self).stable(*old(self),k),
            k.socket>=old(self).entries().len() ==> *final(self)==*old(self) && out==Reply::Fragment(k,Part::Pending),
            k.phase==3 || k.phase==4 ==> *final(peer)==*old(peer),
            k.socket<old(self).entries().len() ==> ({
                let before=old(self).entries()[k.socket as int];
                let after=final(self).entries()[k.socket as int];
                &&& before.eligible(k) && k.phase==1 ==> after.state() is First || after.state()==Stage::Closed
                &&& before.eligible(k) && k.phase==2 ==> after.state() is Second || after.state()==Stage::Closed
                &&& before.eligible(k) && k.phase==3 ==> after.state() is Application || after.state()==Stage::Closed
                &&& before.state() matches Stage::Application(l) ==> (l.current(k) ==> port::result(k,Some(out)).is_some())
            }),
            k.socket<old(self).entries().len() && (k.phase==3 || k.phase==4) && port::result(k,Some(out)).is_some() ==>
                match final(self).entries()[k.socket as int].state() {
                    Stage::Application(l)=>l.active(k.phase).is_some() && l.active(k.phase).unwrap().owner()==k.socket &&
                        port::result(k,Some(out))==Some(port::slice(l.active(k.phase).unwrap().wire(),k)),_=>false,
                },
    {
        if k.socket>=self.entries.len(){return Reply::Fragment(k,Part::Pending);}
        let e=&mut self.entries[k.socket];
        if k.phase==1 || k.phase==2 {e.handshake::<S,A,I,R>(k,peer,rule)}else{e.application::<S>(k)}
    }
    pub open spec fn ready(&self,i:usize)->bool {
        i<self.entries().len() && match self.entries()[i as int].state() {
            Stage::Application(l)=>l.response() matches Some(r) && r.waiting().pending().is_some() && r.buffer().ended(),
            _=>false,
        }
    }
    pub open spec fn response(&self,i:usize)->Seq<u8> {
        match self.entries()[i as int].state() {
            Stage::Application(l)=>l.response().unwrap().buffer().wire(),_=>seq![],
        }
    }
    pub fn receipt<S:server::Primitives<Handshake=Handshake<P>>,I:Io,D:Hash>(
        &mut self,i:usize,io:&mut I)->(out:Option<bool>)
        requires old(self).valid::<S>(),
        ensures final(self).valid::<S>(),final(self).entries().len()==old(self).entries().len(),
            forall|j:int| 0<=j<old(self).entries().len() && j!=i ==> #[trigger] final(self).entries()[j]==old(self).entries()[j],
            out.is_some()==old(self).ready(i), !final(self).ready(i),
            out.is_none() ==> final(self).entries()==old(self).entries() && final(io).observed()==old(io).observed(),
            out.is_some() ==> final(self).entries()[i as int].fixed(old(self).entries()[i as int]) &&
                effects::extension(old(io).observed(),final(io).observed(),effects::frame(D::digest(old(self).response(i).skip(4))@)),
            out==Some(true) ==> final(io).observed()==old(io).observed()+effects::frame(D::digest(old(self).response(i).skip(4))@),
    {
        if i>=self.entries.len() {return None;}
        let e=&mut self.entries[i];
        if let Stage::Application(l)=&mut e.stage {l.receipt::<I,D>(i,io)}else{None}
    }

}

// Bind a reached registry reply to the sampled application slot without
// assuming that all future sockets were present when the first one launched.
pub proof fn row<P:Primitives,S:server::Primitives<Handshake=Handshake<P>>>(
    e:Entry<P>, l:Lane<P>, worker:crate::workers::Worker, h:crate::workers::Views, j:nat, k:Read, out:Reply,
)
    requires e.valid::<S>(), e.state()==Stage::Application(l), k.socket==e.socket(), k.phase==3 || k.phase==4,
        l.active(k.phase).is_some(), port::result(k,Some(out))==Some(port::slice(l.active(k.phase).unwrap().wire(),k)),
        if k.phase==3 {session_row::request(session_row::original(l),worker,h,j)}
        else {session_row::response(session_row::original(l),worker,h,j)},
    ensures port::worker_part(crate::workers::view::<P>(worker,h,j,false),k,port::result(k,Some(out))),
        e.issued().is_some() && session_row::original(l).right().channel().unwrap().session()==e.issued().unwrap().kept().session(),
{
    let req=session_row::original(l);
    if k.phase==3 {session_row::first(req,worker,h,j);}else{session_row::second(req,worker,h,j);}
}
}
