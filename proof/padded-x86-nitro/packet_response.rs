//! Receiver-side response bytes from addressed public VSOCK packet metadata.
use super::Flight;
use super::super::{Response,BEFORE_WRITE,BEFORE_SEAL,ENTER_RECORD};
use confined_boundary::{composition::Transport,effects::{self,Io},freshness::Nonces,handshake::Endpoint,noise_nk::{Channel,Primitives}};
use vstd::prelude::*;

verus! {
#[derive(Clone,Copy,PartialEq,Eq)]
pub struct Route {pub src_cid:u32,pub src_port:u32,pub dst_cid:u32,pub dst_port:u32}
pub type Notice=(Route,bool,usize);
pub open spec fn after(route:Route,start:usize,n:Notice)->usize{
    if route==n.0 && n.1 && n.2>0 && start+n.2<=61474{(start+n.2) as usize}else{start}
}
pub open spec fn frontier(route:Route,start:usize,ns:Seq<Notice>)->usize decreases ns.len(){
    if ns.len()==0{start}else{after(route,frontier(route,start,ns.drop_last()),ns.last())}
}
pub struct Receiver<I:Io>{route:Route,flight:Flight<I>,offset:usize}
impl<I:Io> Receiver<I>{
    pub closed spec fn route(&self)->Route{self.route}
    pub closed spec fn wire(&self)->Seq<u8>{self.flight.wire()}
    pub closed spec fn stream(&self)->I{self.flight.stream()}
    pub closed spec fn offset(&self)->usize{self.offset}
    pub open spec fn valid(&self)->bool{self.offset()<=self.wire().len()==61474}

    // Pay the cost of one seal on this exclusively owned, enrolled responder.
    // The three calls are local initialization; no guest PC feed is consumed.
    pub fn reserve<P:Primitives>(worker:usize,route:Route,channel:Channel<P>,stream:I)->(r:Self)
        requires channel.endpoint()==Endpoint::Server,!channel.failed(),!channel.send_used(),
        ensures r.valid(),r.offset()==0,r.route()==route,r.stream()==stream,
            r.wire()==effects::frame(P::seal_model(channel.send_key(),0,seq![],super::super::operand())),
    {
        let mut source=Response::enroll(worker,channel,stream);
        source.observe(worker,ENTER_RECORD);
        source.observe(worker,BEFORE_SEAL);
        proof{assert(source.transport().seal_calls()==channel.seal_calls()+1);}
        let f=source.begin_observable(worker,BEFORE_WRITE).ok().unwrap();
        Self{route,flight:f,offset:0}
    }

    // Starts at a known response boundary. len is the public RW payload
    // length, not the guest's sendto return count or the payload contents.
    pub fn packet(&mut self,route:Route,rw:bool,len:usize)->(out:Option<Vec<u8>>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).route()==old(self).route(),final(self).wire()==old(self).wire(),
            final(self).stream()==old(self).stream(),
            out.is_some()==(route==old(self).route() && rw && len>0 && old(self).offset()+len<=61474),
            out.is_none() ==> *final(self)==*old(self),
            out matches Some(v) ==> final(self).offset()==old(self).offset()+len &&
                v@==old(self).wire().subrange(old(self).offset() as int,final(self).offset() as int),
    {
        if route.src_cid!=self.route.src_cid || route.src_port!=self.route.src_port ||
            route.dst_cid!=self.route.dst_cid || route.dst_port!=self.route.dst_port || !rw || len==0 || len>self.flight.wire.len()-self.offset{return None;}
        let mut payload=Vec::new();
        let start=self.offset;
        let end=start+len;
        while self.offset<end
            invariant start<=self.offset<=end<=self.flight.wire.len(),
                payload@==self.flight.wire@.subrange(start as int,self.offset as int),
            decreases end-self.offset,
        {
            payload.push(self.flight.wire[self.offset]);
            proof{assert(self.flight.wire@.subrange(start as int,self.offset as int+1) =~=
                self.flight.wire@.subrange(start as int,self.offset as int).push(self.flight.wire@[self.offset as int]));}
            self.offset+=1;
        }
        Some(payload)
    }
    pub fn replay_packets(&mut self,ns:&[Notice])->(payload:Vec<u8>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).route()==old(self).route(),final(self).wire()==old(self).wire(),
            final(self).stream()==old(self).stream(),
            final(self).offset()==frontier(old(self).route(),old(self).offset(),ns@),
            payload@==old(self).wire().subrange(old(self).offset() as int,final(self).offset() as int),
    {
        let mut i=0usize;let mut payload=Vec::new();
        while i<ns.len()
            invariant i<=ns.len(),self.valid(),self.route()==old(self).route(),self.wire()==old(self).wire(),
                self.stream()==old(self).stream(),old(self).offset()<=self.offset(),
                self.offset()==frontier(self.route(),old(self).offset(),ns@.take(i as int)),
                payload@==self.wire().subrange(old(self).offset() as int,self.offset() as int),
            decreases ns.len()-i,
        {
            let (route,rw,len)=ns[i];
            let ghost prior=self.offset();
            if let Some(mut part)=self.packet(route,rw,len){
                payload.append(&mut part);
                proof{assert(self.wire().subrange(old(self).offset() as int,self.offset() as int) =~=
                    self.wire().subrange(old(self).offset() as int,prior as int)+self.wire().subrange(prior as int,self.offset() as int));}
            }
            proof{
                let next=ns@.take(i as int+1);
                assert(next.drop_last() =~= ns@.take(i as int));assert(next.last()==ns[i as int]);
            }
            i+=1;
        }
        proof{assert(ns@.take(i as int) =~= ns@);}
        payload
    }

}
}
