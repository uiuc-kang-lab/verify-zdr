//! Linear state of one issuer command received by the V2 raw port.
use crate::issuer_submission::{admit_context,admit_responder};
#[cfg(verus_keep_ghost)] use crate::issuer_submission::{context_shape,responder_shape};
use confined_boundary::{composition::Handler,effects::measured_prelude::owned,noise_nk as nk,server};
use issued_inputs::Submission;
use vstd::prelude::*;

verus! {
pub enum Command<'run,S:server::Primitives,K:nk::Primitives,H:Handler>{
    Empty,
    Issue(owned::SourceQueued<'run,S,H>),
    Issued(usize,Vec<u8>,owned::SourceSeat<'run>,owned::SourceWriting<'run,S,H>),
    Respond(usize,owned::SourceOffered<'run,S,H>),
    Responded(usize,owned::SourceSecond<'run,S,K,H>),
}
pub struct Mail<'run,S:server::Primitives,K:nk::Primitives,H:Handler>{
    state:Command<'run,S,K,H>,
}
impl<'run,S:server::Primitives<Handshake=nk::Handshake<K>>,K:nk::Primitives,H:Handler> Mail<'run,S,K,H>{
    pub closed spec fn mode(&self)->Command<'run,S,K,H>{self.state}
    pub fn new()->(m:Self) ensures m.mode() is Empty, {Self{state:Command::Empty}}
    pub fn arm_issue(&mut self,q:owned::SourceQueued<'run,S,H>)->(ok:bool)
        ensures ok==(old(self).mode() is Empty),
            ok ==> final(self).mode()==Command::Issue(q),!ok ==> *final(self)==*old(self),
    {
        if !matches!(&self.state,Command::Empty){return false;}
        self.state=Command::Issue(q);true
    }
    pub fn arm_peer(&mut self,ctx:usize,o:owned::SourceOffered<'run,S,H>)->(ok:bool)
        ensures ok==(old(self).mode() is Empty),
            ok ==> final(self).mode()==Command::Respond(ctx,o),!ok ==> *final(self)==*old(self),
    {
        if !matches!(&self.state,Command::Empty){return false;}
        self.state=Command::Respond(ctx,o);true
    }
    fn take(&mut self)->(cmd:Command<'run,S,K,H>)
        ensures cmd==old(self).mode(),final(self).mode() is Empty,
    {
        let mut cmd=Command::Empty;std::mem::swap(&mut self.state,&mut cmd);cmd
    }
    pub fn clear(&mut self)
        ensures final(self).mode() is Empty,
    {self.state=Command::Empty;}

    pub fn context(&mut self,raw:&Submission<'_>)->(out:Option<(usize,[u8;32],Option<Vec<u8>>)>)
        ensures out.is_some()==(context_shape(raw.event()) && old(self).mode() is Issue),
            out.is_none() ==> *final(self)==*old(self),
            out matches Some((ctx,ch,res)) ==> ({
                let e=old(self).mode()->Issue_0.enrolled();
                &&& raw.event().address==query_driver::Address::Context((ctx as int+1) as u128)
                &&& raw.event().value==issued_inputs::Value::Issue(crate::issuer_submission::previous(ctx),ch@)
                &&& match res {
                    None=>final(self).mode() is Empty,
                    Some(body)=>final(self).mode() matches Command::Issued(id,kept,seat,w) && id==ctx && kept@==body@ && seat.address()==(ctx,e.who())
                        && w.address()==seat.address() && w.prepared().valid() && w.prepared().encoded()==body@
                        && w.prepared().who()==e.who() && w.prepared().producer()==e.producer()
                        && w.prepared().origin()==(ch,e.configured().release(),e.configured().limits().0,e.configured().limits().1),
                }
            }),
    {
        let call=admit_context(raw)?;
        if !matches!(&self.state,Command::Issue(_)){return None;}
        let Command::Issue(queued)=self.take() else{unreachable!()};
        let (ctx,ch)=call.parts();
        match call.issue(queued) {
            Some((body,seat,writing))=>{self.state=Command::Issued(ctx,body.clone(),seat,writing);Some((ctx,ch,Some(body)))}
            None=>Some((ctx,ch,None)),
        }
    }
    pub fn take_issue(&mut self,ctx:usize,advertised:&[u8])->(out:Option<(owned::SourceSeat<'run>,owned::SourceWriting<'run,S,H>)>)
        ensures out.is_some()==(old(self).mode() matches Command::Issued(id,wire,_,_) && id==ctx && wire@==advertised@),
            out.is_none() ==> *final(self)==*old(self),
            out matches Some((seat,w)) ==> (old(self).mode() matches Command::Issued(id,wire,s,p)
                && id==ctx && wire@==advertised@ && seat==s && w==p && final(self).mode() is Empty),
    {
        let Command::Issued(id,wire,_,_)=&self.state else{return None;};
        if *id!=ctx || !confined_boundary::policy::same_bytes(wire,advertised){return None;}
        let Command::Issued(_,_,seat,w)=self.take() else{unreachable!()};Some((seat,w))
    }
    pub fn peer(&mut self,raw:&Submission<'_>)->(out:Option<(usize,[u8;48],[u8;48])>)
        requires old(self).mode() matches Command::Respond(_,o) ==> o.prepared().valid(),
        ensures out matches Some((ctx,first,second)) ==> ({
            let offered=old(self).mode()->Respond_1;
            &&& old(self).mode() is Respond && offered.address().0==ctx && old(self).mode()->Respond_0==ctx
            &&& responder_shape(raw.event()) && raw.event().address==query_driver::Address::Session((ctx as int+1) as u128,1)
            &&& raw.event().value==issued_inputs::Value::Peer(first@.take(32),first@.skip(32))
            &&& final(self).mode() matches Command::Responded(id,w) && id==ctx && w.address()==offered.address()
                && w.first()==first && w.flight()==second@ && w.original()==offered.prepared()
                && owned::source_record::<S,K,H>(w.original(),w.worker(),w.first(),w.flight())
        }),
        out.is_none() ==> (*final(self)==*old(self) || final(self).mode() is Empty),
        !(responder_shape(raw.event()) && (old(self).mode() matches Command::Respond(ctx,_)
            && raw.event().address==query_driver::Address::Session((ctx as int+1) as u128,1))) ==> *final(self)==*old(self),
    {
        let call=admit_responder(raw)?;
        let (ctx,first)=call.parts();
        if !matches!(&self.state,Command::Respond(id,_) if *id==ctx){return None;}
        let Command::Respond(_,offered)=self.take() else{unreachable!()};
        let (wire,w)=call.respond(offered)?;
        self.state=Command::Responded(ctx,w);
        Some((ctx,first,wire))
    }
    pub fn take_second(&mut self,ctx:usize)->(out:Option<owned::SourceSecond<'run,S,K,H>>)
        ensures out.is_some()==(old(self).mode() matches Command::Responded(id,_) && id==ctx),
            out.is_none() ==> *final(self)==*old(self),
            out matches Some(w) ==> old(self).mode()==Command::Responded(ctx,w) && final(self).mode() is Empty,
    {
        if !matches!(&self.state,Command::Responded(id,_) if *id==ctx){return None;}
        let Command::Responded(_,w)=self.take() else{unreachable!()};Some(w)
    }
}
}
