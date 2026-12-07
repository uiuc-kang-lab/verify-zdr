//! Checked return on the same owned request sockets.
use super::{Route,ClientPeer,ServicePeer,enroll};
use crate::{registry::Exchange,addressed::Address,private_return};
use confined_boundary::{composition::Handler,effects::{self,Hash,Io},noise_nk::Primitives};
#[cfg(verus_keep_ghost)] use confined_boundary::composition;
use alloc::{vec,vec::Vec};
use vstd::prelude::*;

verus! {
#[derive(PartialEq,Eq)]
pub enum Stage { RequestStopped, PublicationStopped, ResponseWriteStopped, ResponseReadStopped, ReceiptStopped, Released }
pub struct Run<I:Io,J:Io>{route:Route<I,J>,stage:Stage,wire:[u8;61474],reply:Option<Vec<u8>>}
pub struct Confirmation<I:Io,J:Io>{route:Route<I,J>,eligible:bool,wire:[u8;61474]}
impl<I:Io,J:Io> Confirmation<I,J>{
    pub closed spec fn sockets(&self)->(I,J){self.route.sockets()}
    pub closed spec fn eligible(&self)->bool{self.eligible}
    pub closed spec fn frame(&self)->Seq<u8>{self.wire@}
    pub fn confirm<D:Hash>(mut self)->(out:(bool,J))
        requires self.frame().len()==61474,
        ensures out.1.observed()==self.sockets().1.observed(),
            self.sockets().1.received().is_prefix_of(out.1.received())
                && out.1.received().len()<=self.sockets().1.received().len()+36,
            !self.eligible() ==> !out.0 && out.1==self.sockets().1,
            out.0 ==> self.eligible() && out.1.received()==self.sockets().1.received()+effects::frame(D::digest(self.frame().skip(4))@),
    {
        let ok=self.eligible && crate::receipt::confirm::<J,D>(&mut self.route.service,&self.wire);
        (ok,self.route.service)
    }
}
impl<I:Io,J:Io> Run<I,J>{
    pub closed spec fn at(&self)->Stage{self.stage}
    pub closed spec fn owner(&self)->Address{self.route.owner()}
    pub closed spec fn sockets(&self)->(I,J){self.route.sockets()}
    pub closed spec fn frame(&self)->Seq<u8>{self.wire@}
    pub closed spec fn private(&self)->Option<Vec<u8>>{self.reply}
    pub fn split(self)->(parts:(Stage,Option<Vec<u8>>,Confirmation<I,J>))
        ensures parts.0==self.at() && parts.1==self.private() && parts.2.sockets()==self.sockets()
            && parts.2.frame()==self.frame() && parts.2.eligible()==matches!(self.at(),Stage::Released|Stage::ReceiptStopped|Stage::ResponseReadStopped),
    {
        let eligible=matches!(self.stage,Stage::Released|Stage::ReceiptStopped|Stage::ResponseReadStopped);
        (self.stage,self.reply,Confirmation{route:self.route,wire:self.wire,eligible})
    }
}

pub open spec fn traffic<I:Io,J:Io,D:Hash>(r:Route<I,J>,out:Run<I,J>)->bool {
    &&& (out.at()==Stage::ResponseWriteStopped ==> effects::extension(r.sockets().1.observed(),out.sockets().1.observed(),out.frame())
            && out.sockets().0.received()==r.sockets().0.received())
    &&& (matches!(out.at(),Stage::ResponseReadStopped|Stage::ReceiptStopped|Stage::Released) ==>
            out.sockets().1.observed()==r.sockets().1.observed()+out.frame())
    &&& (out.at()==Stage::ResponseReadStopped ==> out.sockets().0.observed()==r.sockets().0.observed()+r.wire()
            && r.sockets().0.received().len()<=out.sockets().0.received().len()<r.sockets().0.received().len()+61474)
    &&& (matches!(out.at(),Stage::ReceiptStopped|Stage::Released) ==> effects::extension(r.sockets().0.observed()+r.wire(),
        out.sockets().0.observed(),effects::frame(D::digest(out.frame().skip(4))@)))
}

fn drive<I:Io,J:Io,P:Primitives,H:Handler,D:Hash>(mut r:Route<I,J>,x:&mut Exchange<P>,h:&mut H)->(out:Run<I,J>)
    requires old(x).valid(),old(h).ready(),
    ensures final(x).valid(),final(x).requests().len()==old(x).requests().len(),
        out.owner()==r.owner() && out.frame().len()==61474 && out.private().is_some()==(out.at()==Stage::Released),
        final(h).calls()!=old(h).calls() ==> old(x).queued(r.owner()).is_some()
            && old(x).queued(r.owner()).unwrap().frame()==r.wire(),
        out.private() matches Some(m) ==> {
            let ev=final(h).calls().last();
            &&& old(x).queued(r.owner()).is_some() && old(h).allowed(ev.0,ev.1,ev.2)
            &&& composition::response_for(old(x).queued(r.owner()).unwrap().original(),ev.1,ev.2,m@,61440)
            &&& out.sockets().0.observed()==r.sockets().0.observed()+r.wire()+effects::frame(D::digest(out.frame().skip(4))@)
        },
        traffic::<I,J,D>(r,out),
{
    let a=r.address();
    let mut request=vec![0u8;16425];let mut wire=[0u8;61474];
    if !r.transfer(&mut request){return Run{route:r,stage:Stage::RequestStopped,wire,reply:None};}
    let Some(captured)=x.request_wire(a) else{return Run{route:r,stage:Stage::RequestStopped,wire,reply:None};};
    if !confined_boundary::policy::same_bytes(&request,captured){return Run{route:r,stage:Stage::RequestStopped,wire,reply:None};}
    let mut rx=vec![0u8;16405];let mut original=vec![0u8;16401];
    let mut response=vec![0u8;61450];let mut tx=vec![0u8;61454];
    let published=x.publish(a,h,&mut rx,&mut original,&mut response,&mut tx,&mut wire[..61474]);
    assert(wire.len()==61474);
    if !published{
        return Run{route:r,stage:Stage::PublicationStopped,wire,reply:None};
    }
    if !r.service.write_all(&wire) || !r.service.flush(){
        return Run{route:r,stage:Stage::ResponseWriteStopped,wire,reply:None};
    }
    let mut actual=[0u8;61474];
    if !r.client.read_exact(&mut actual[..61474]){return Run{route:r,stage:Stage::ResponseReadStopped,wire,reply:None};}
    assert(actual@.take(61474) =~= actual@);
    if !confined_boundary::policy::same_bytes(&actual,&wire){
        proof {assert(effects::frame(D::digest(wire@.skip(4))@).take(0) =~= Seq::<u8>::empty());}
        return Run{route:r,stage:Stage::ReceiptStopped,wire,reply:None};
    }
    let reply=x.poll::<I,D>(a,&mut r.client,&actual,&mut tx,&mut response);
    let stage=if reply.is_some(){Stage::Released}else{Stage::ReceiptStopped};
    Run{route:r,stage,wire,reply}
}

pub struct Pool<I:Io,J:Io,P:Primitives>{exchange:Exchange<P>,routes:Vec<Option<Route<I,J>>>}
impl<I:Io,J:Io,P:Primitives> Pool<I,J,P>{
    pub closed spec fn routes(&self)->Seq<Option<Route<I,J>>>{self.routes@}
    pub closed spec fn exchange(&self)->Exchange<P>{self.exchange}
    pub closed spec fn valid(&self)->bool{
        self.exchange.valid() && self.routes.len()==self.exchange.requests().len()
            && forall|i:int|0<=i<self.routes.len() ==> (#[trigger] self.routes@[i] matches Some(r) ==> r.owner().socket==i)
    }
    pub closed spec fn selected(&self,a:Address)->Option<Route<I,J>>{
        if a.socket<self.routes.len() && (self.routes@[a.socket as int] matches Some(r) && r.owner()==a) {self.routes@[a.socket as int]}else{None}
    }
    pub fn new()->(x:Self) ensures x.valid(),x.routes().len()==0 {Pool{routes:Vec::new(),exchange:Exchange::new()}}
    pub fn register(&mut self,context:usize,attempt:usize,c:ClientPeer<I,P>,s:ServicePeer<J,P>,body:&[u8])->(out:Option<Address>)
        requires old(self).valid(),old(self).routes().len()<usize::MAX,c.valid(),s.valid(),
        ensures final(self).valid(),out.is_some()==c.witness().same(&s.witness()),out.is_none() ==> *final(self)==*old(self),
            out matches Some(a) ==> a.socket==old(self).routes().len() && a.context==context && a.attempt==attempt
                && final(self).selected(a).unwrap().sockets()==(c.socket(),s.socket())
                && (final(self).exchange().queued(a) matches Some(o) ==> o.original()==confined_boundary::packet_game::request(crate::submission::id(),body@)),
    {
        let route=enroll(&mut self.exchange,context,attempt,c,s,body)?;
        let a=route.address();self.routes.push(Some(route));Some(a)
    }
    pub fn run<H:Handler,D:Hash>(&mut self,a:Address,h:&mut H)->(out:Option<Run<I,J>>)
        requires old(self).valid(),old(h).ready(),
        ensures final(self).valid(),out.is_some()==old(self).selected(a).is_some(),final(self).selected(a).is_none(),
            out.is_none() ==> *final(self)==*old(self) && *final(h)==*old(h),
            forall|i:int|0<=i<old(self).routes().len() && i!=a.socket ==> #[trigger] final(self).routes()[i]==old(self).routes()[i],
            out matches Some(v) ==> {
                let r=old(self).selected(a).unwrap();
                &&& traffic::<I,J,D>(r,v)
                &&& (final(h).calls()!=old(h).calls() ==> old(self).exchange().queued(a).is_some()
                    && old(self).exchange().queued(a).unwrap().frame()==r.wire())
                &&& v.owner()==a && v.frame().len()==61474 && v.private().is_some()==(v.at()==Stage::Released)
                &&& v.private() matches Some(m) ==> {
                    let ev=final(h).calls().last();
                    &&& old(self).exchange().queued(a).is_some() && old(h).allowed(ev.0,ev.1,ev.2)
                    &&& composition::response_for(old(self).exchange().queued(a).unwrap().original(),ev.1,ev.2,m@,61440)
                    &&& v.sockets().0.observed()==r.sockets().0.observed()+r.wire()+effects::frame(D::digest(v.frame().skip(4))@)
                    &&& v.sockets().1.observed()==r.sockets().1.observed()+v.frame()
                }
            },
    {
        if a.socket>=self.routes.len(){return None;}
        let r=self.routes[a.socket].as_ref()?;
        if r.address.context!=a.context || r.address.attempt!=a.attempt{return None;}
        assert(r.owner()==a);
        let r=self.routes[a.socket].take().unwrap();
        Some(drive::<I,J,P,H,D>(r,&mut self.exchange,h))
    }
}
}
