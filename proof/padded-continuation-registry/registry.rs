//! One append-only enrollment registry owns the measured provider and all subsequent flights.
use super::{self as split,Lane};
use crate::{flights::{self,First,Second},nitro_client::{Attested,Authority,Initiator},provider,server,wire_port as wire};
use confined_boundary::{composition::Transport,effects::Io,noise_nk::{Handshake,Primitives},policy};
use roster::read::Stop;
use vstd::prelude::*;
verus! {
pub const Q:u32=16392;
pub const R:u32=61440;
enum Phase<P:Primitives>{Offer(provider::Held<Handshake<P>>),One(First<P>),Two(Second<P>)}
pub struct Seat<P:Primitives>{
    nonce:[u8;32],phase:Option<Phase<P>>,lane:Lane<P>,
    issued:Ghost<Option<provider::Held<Handshake<P>>>>,transferred:Ghost<Option<Second<P>>>,
}
impl<P:Primitives> Seat<P>{
    pub closed spec fn root(&self)->Option<provider::Held<Handshake<P>>>{self.issued@}
    pub closed spec fn handed(&self)->Option<Second<P>>{self.transferred@}
    pub closed spec fn live(&self)->Lane<P>{self.lane}
    pub closed spec fn first(&self)->Option<First<P>>{match self.phase{Some(Phase::One(f))=>Some(f),_=>None}}
    pub closed spec fn second(&self)->Option<Second<P>>{match self.phase{Some(Phase::Two(s))=>Some(s),_=>None}}
    pub closed spec fn offered(&self)->bool {self.phase matches Some(Phase::Offer(_))}
    pub closed spec fn challenge(&self)->[u8;32]{self.nonce}
    pub open spec fn second_at(&self,s:Second<P>,idx:int)->bool {
        &&& self.root().is_some() && s.approved().valid() && s.flight().socket()==idx && s.flight().phase()==2
        &&& s.kept().session()==s.approved().session() && s.kept().session()==self.root().unwrap().kept().session()
        &&& s.kept().transcript()==seq![s.approved().first(),s.packet()]
    }
    pub closed spec fn ready(&self,idx:int)->bool {
        &&& self.live().valid()
        &&& self.phase.is_some() ==> self.root().is_some() && self.handed().is_none() && self.live().buffer().is_none()
        &&& self.phase matches Some(Phase::Offer(h)) ==> self.root()==Some(h)
        &&& self.first() matches Some(f) ==> f.authorized() && f.held()==self.root().unwrap().kept() && f.flight().socket()==idx && f.flight().phase()==1
        &&& self.second() matches Some(s) ==> self.second_at(s,idx)
        &&& self.handed() matches Some(s) ==> self.phase.is_none() && self.second_at(s,idx)
        &&& self.live().buffer() matches Some(b) ==> self.handed().is_some() && b.owner()==idx
            && self.live().epoch().unwrap().right().channel()==Some(self.handed().unwrap().kept())
    }
}
#[verifier::reject_recursive_types(P)]
pub struct Registry<'a,P:Primitives,S:server::Primitives<Handshake=Handshake<P>>,I:Io,J:Io>{
    provider:S,policy:policy::Policy<'a>,limit:usize,rows:Vec<Seat<P>>,sockets:Vec<(I,J)>,
}
impl<'a,P:Primitives,S:server::Primitives<Handshake=Handshake<P>>,I:Io,J:Io> Registry<'a,P,S,I,J>{
    pub closed spec fn sockets(&self)->Seq<(I,J)>{self.sockets@}
    pub closed spec fn seats(&self)->Seq<Seat<P>>{self.rows@}
    pub closed spec fn policy(&self)->policy::Policy<'a>{self.policy}
    pub closed spec fn limit(&self)->usize{self.limit}
    pub closed spec fn resource(&self)->S{self.provider}
    pub open spec fn genuine(&self,row:Seat<P>)->bool {
        row.root() matches Some(h) ==> {
            let state=h.kept();let offered=h.body();
            &&& server::bound::<S>(state,&row.challenge(),self.policy().deployment,Q,R)
            &&& state.encoded(offered) && S::issued(offered.skip(176),state.session().binding)
        }
    }
    pub open spec fn valid(&self)->bool {
        self.seats().len()==self.sockets().len() && self.seats().len()<=self.limit() && forall|i:int|0<=i<self.seats().len() ==> {
            let s=#[trigger] self.seats()[i];s.ready(i) && self.genuine(s)
        }
    }
    pub open spec fn local(&self,before:&Self,id:usize)->bool {
        &&& self.limit()==before.limit() && self.policy()==before.policy() && self.resource()==before.resource()
        &&& self.seats().len()==before.seats().len()
        &&& forall|j:int|0<=j<before.seats().len() && j!=id ==> #[trigger] self.seats()[j]==before.seats()[j]
        &&& forall|j:int|0<=j<before.sockets().len() && j!=id ==> #[trigger] self.sockets()[j]==before.sockets()[j]
        &&& id<before.seats().len() ==> self.seats()[id as int].root()==before.seats()[id as int].root()
            && self.seats()[id as int].challenge()==before.seats()[id as int].challenge()
    }
    pub fn new(provider:S,expected:policy::Policy<'a>,limit:usize)->(r:Self)
        ensures r.valid(),r.seats().len()==0,r.policy()==expected,r.limit()==limit,r.resource()==provider,
    {Self{provider,policy:expected,limit,rows:Vec::new(),sockets:Vec::new()}}
    pub fn issue(&mut self,nonce:[u8;32],client:I,service:J)->(out:Option<(usize,Option<Vec<u8>>)>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).policy()==old(self).policy(),final(self).limit()==old(self).limit(),
            out.is_none()==(old(self).seats().len()==old(self).limit()),out.is_none() ==> *final(self)==*old(self),
            out matches Some((id,bytes)) ==> {
                let seat=final(self).seats()[id as int];
                &&& id==old(self).seats().len() && final(self).seats()==old(self).seats().push(seat)
                &&& final(self).sockets()==old(self).sockets().push((client,service))
                &&& seat.challenge()==nonce && seat.root().is_some()==bytes.is_some() && seat.offered()==bytes.is_some()
                &&& bytes matches Some(b) ==> seat.root().unwrap().body()==b@
            },
    {
        if self.rows.len()>=self.limit{return None;}
        let id=self.rows.len();
        let held=provider::fresh(&mut self.provider,&nonce,self.policy.deployment,Q,R);
        let ghost root=held;let ghost none:Option<Second<P>>=None;
        let (phase,bytes)=match held {
            Some(h)=>{let offered=h.advertised();let mut body=Vec::new();body.extend_from_slice(offered);(Some(Phase::Offer(h)),Some(body))},
            None=>(None,None),
        };
        let seat=Seat{nonce,phase,lane:Lane::empty(),issued:Ghost(root),transferred:Ghost(none)};
        self.rows.push(seat);self.sockets.push((client,service));Some((id,bytes))
    }
    pub fn approve<A:Authority,N:Initiator<Handshake=Handshake<P>>,T:Stop>(&mut self,id:usize,peer:&mut Attested<A,N>,cut:&T)->(ok:bool)
        requires old(self).valid(),forall|bytes:Seq<u8>| #[trigger] N::digest(bytes)==S::digest(bytes),
        ensures final(self).valid(),final(self).local(old(self),id),
            (id>=old(self).seats().len() || !old(self).seats()[id as int].offered()) ==> *final(self)==*old(self) && !ok,
            id<old(self).seats().len() && old(self).seats()[id as int].offered() ==> {
                let seat=final(self).seats()[id as int];!seat.offered() && seat.first().is_some()==ok
            },
    {
        if id>=self.rows.len(){return false;}
        if !matches!(self.rows[id].phase,Some(Phase::Offer(_))){return false;}
        let seat=&mut self.rows[id];
        let Some(Phase::Offer(h))=seat.phase.take() else{return false;};
        let expected=policy::Policy{platform:self.policy.platform,measurement:self.policy.measurement,deployment:self.policy.deployment};
        let Some(f)=flights::approve::<P,S,A,N,T>(h,peer,expected,&seat.nonce,Q,R,id,cut) else{return false;};
        seat.phase=Some(Phase::One(f));true
    }
    pub fn reply<T:Stop>(&mut self,id:usize,cut:&T)->(ok:bool)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).local(old(self),id),
            (id>=old(self).seats().len() || old(self).seats()[id as int].first().is_none()) ==> *final(self)==*old(self) && !ok,
            id<old(self).seats().len() && old(self).seats()[id as int].first().is_some() ==> {
                let f=old(self).seats()[id as int].first().unwrap();let seat=final(self).seats()[id as int];
                &&& seat.first().is_none() && seat.second().is_some()==ok
                &&& ok ==> seat.second().unwrap().approved()==f.approved() && seat.second().unwrap().kept().session()==f.held().session()
            },
    {
        if id>=self.rows.len(){return false;}
        if !matches!(self.rows[id].phase,Some(Phase::One(_))){return false;}
        let seat=&mut self.rows[id];
        let Some(Phase::One(f))=seat.phase.take() else{return false;};
        let Some(s)=flights::respond(f,cut) else{return false;};
        seat.phase=Some(Phase::Two(s));true
    }
    pub fn handoff(&mut self,id:usize)->(live:bool)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).local(old(self),id),
            (id>=old(self).seats().len() || old(self).seats()[id as int].second().is_none()) ==>
                *final(self)==*old(self) && !live,
            id<old(self).seats().len() && old(self).seats()[id as int].second().is_some() ==> {
                let oldrow=old(self).seats()[id as int];let row=final(self).seats()[id as int];
                &&& row.second().is_none() && row.handed()==oldrow.second() && row.live().buffer().is_some()==live
                &&& live ==> row.live().epoch().unwrap().right().channel()==Some(oldrow.second().unwrap().kept())
                    && final(self).sockets()[id as int].0.observed()==old(self).sockets()[id as int].0.observed()+row.live().sent()
                &&& final(self).sockets()[id as int].1==old(self).sockets()[id as int].1
            },
    {
        if id>=self.rows.len(){return false;}
        if !matches!(self.rows[id].phase,Some(Phase::Two(_))){return false;}
        let seat=&mut self.rows[id];
        let Some(Phase::Two(s))=seat.phase.take() else{return false;};
        seat.transferred=Ghost(Some(s));seat.lane=split::handoff(s,&mut self.sockets[id].0);
        matches!(seat.lane.active,Some(_))
    }
    pub fn service(&mut self,id:usize)->(sent:bool)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).local(old(self),id),
            id>=old(self).seats().len() ==> *final(self)==*old(self) && !sent,
            id<old(self).seats().len() ==> ({
                let before=old(self).seats()[id as int];let after=final(self).seats()[id as int];
                &&& after.handed()==before.handed() && final(self).sockets()[id as int].0==old(self).sockets()[id as int].0
                &&& !split::due(before.live(),id) ==> after==before
                &&& sent ==> after.live().epoch()==before.live().epoch() && after.live().buffer().unwrap().phase()==4
                    && final(self).sockets()[id as int].1.observed()==old(self).sockets()[id as int].1.observed()+after.live().sent()
            }),
    {
        if id>=self.rows.len(){return false;}
        split::service(&mut self.rows[id].lane,id,&mut self.sockets[id].1)
    }
    pub open spec fn saved_flight(&self,k:wire::Read)->Option<flights::Flight> {
        if k.socket>=self.seats().len() {None} else {
            let seat=self.seats()[k.socket as int];
            if k.phase==1 {match seat.first(){Some(f)=>Some(f.flight()),None=>None}}
            else if k.phase==2 {match seat.second(){Some(s)=>Some(s.flight()),None=>None}} else {None}
        }
    }
    pub fn flight(&self,k:wire::Read)->(out:wire::Reply)
        requires self.valid(),
        ensures match self.saved_flight(k) {
            Some(f) if k.budget>0 && k.offset<=f.bytes().len()=>wire::result(k,Some(out))==Some(wire::slice(f.bytes(),k)),
            _=>wire::result(k,Some(out)).is_none(),
        },
    {
        if k.socket>=self.rows.len() || k.budget==0 {return wire::Reply::Fragment(k,wire::Part::Pending);}
        let f=match &self.rows[k.socket].phase {
            Some(Phase::One(f)) if k.phase==1=>f.public(),
            Some(Phase::Two(s)) if k.phase==2=>s.public(),
            _=>return wire::Reply::Fragment(k,wire::Part::Pending),
        };
        proof {assert(self.saved_flight(k)==Some(*f));assert(f.socket()==k.socket && f.phase()==k.phase);}
        let Some((bytes,end))=f.fragment(k.socket,k.phase,k.offset,k.budget) else{return wire::Reply::Fragment(k,wire::Part::Pending);};
        let mut copy=Vec::new();copy.extend_from_slice(bytes);
        proof {
            let rest=f.bytes().skip(k.offset as int);
            if end {assert(copy@ =~= rest);} else {assert(copy@ =~= rest.take(k.budget as int));}
            assert(end==(copy.len()<k.budget));assert(copy.len()<=k.budget);
        }
        wire::Reply::Fragment(k,wire::Part::Bytes(copy,end))
    }
    pub fn fragment(&mut self,k:wire::Read)->(out:wire::Reply)
        requires old(self).valid(),k.phase==3 || k.phase==4,
        ensures final(self).valid(),final(self).local(old(self),k.socket),final(self).sockets()==old(self).sockets(),
            k.socket>=old(self).seats().len() ==> *final(self)==*old(self) && wire::result(k,Some(out)).is_none(),
            k.socket<old(self).seats().len() ==> ({
                let before=old(self).seats()[k.socket as int];let after=final(self).seats()[k.socket as int];
                &&& after.handed()==before.handed()
                &&& split::after(before.live(),after.live(),k,out)
            }),
    {
        if k.socket>=self.rows.len(){return wire::Reply::Fragment(k,wire::Part::Pending);}
        split::application(&mut self.rows[k.socket].lane,k)
    }
}
}
