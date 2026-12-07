//! Appended in the qualified registry module so its protected registry can be encapsulated.
use crate::{client::Established,issued::Ready,submission::{self,Submitted}};
use confined_boundary::{noise_nk::Channel,composition::Handler};
#[cfg(verus_keep_ghost)]
use confined_boundary::{composition::{self,Transport},packet_game};

verus! {
pub struct Order<P:Primitives>{address:Address,submitted:Submitted<P>,server:Ready<P>}
impl<P:Primitives> Order<P> {
    pub closed spec fn owner(&self)->Address {self.address}
    pub closed spec fn original(&self)->Seq<u8> {self.submitted.input()}
    pub closed spec fn frame(&self)->Seq<u8> {self.submitted.frame()}
    pub closed spec fn session(&self)->Ready<P> {self.server}
}
pub struct Exchange<P:Primitives>{registry:Registry<P>,requests:Vec<Option<Order<P>>>}
impl<P:Primitives> Exchange<P> {
    pub closed spec fn requests(&self)->Seq<Option<Order<P>>> {self.requests@}
    pub closed spec fn state(&self)->e::State<()> {self.registry.state()}
    pub closed spec fn pending(&self,a:Address)->bool {self.registry.pending(a)}
    pub closed spec fn queued(&self,a:Address)->Option<Order<P>> {
        if a.socket<self.requests.len() && (self.requests@[a.socket as int] matches Some(o) && o.owner()==a) {
            self.requests@[a.socket as int]
        } else {None}
    }
    pub closed spec fn valid(&self)->bool {
        &&& self.registry.valid() && self.requests.len()==self.registry.seats().len()
        &&& forall|i:int| 0<=i<self.requests.len() ==> (#[trigger] self.requests@[i] matches Some(o) ==> {
            let c=o.submitted.client();let r=o.server;
            &&& o.address.socket==i && o.address==o.submitted.owner() && self.registry.ready(o.address) && c.valid()
            &&& r.transport().session()==c.transport().session() && r.transport().transcript()==c.transport().transcript()
            &&& r.request_limit()==16392 && r.response_limit()==61440 && c.approval().max_response==61440
        })
    }
    pub fn new()->(x:Self) ensures x.valid(),x.requests().len()==0,x.state()==e::fresh(()) {
        Exchange{registry:Registry::new(),requests:Vec::new()}
    }
    /// Assign the registry's next socket, consuming both endpoint capabilities.
    pub fn enroll(&mut self,context:usize,attempt:usize,c:Established<Channel<P>>,r:Ready<P>,body:&[u8])
        ->(result:(Address,bool))
        requires old(self).valid(),old(self).requests().len()<usize::MAX,c.valid(),
            r.transport().session()==c.transport().session(),r.transport().transcript()==c.transport().transcript(),
            r.request_limit()==16392 && c.approval().max_request==16392,
            r.response_limit()==61440 && c.approval().max_response==61440,
        ensures final(self).valid(),final(self).state()==old(self).state(),
            final(self).requests().len()==old(self).requests().len()+1,
            final(self).requests().take(result.0.socket as int)==old(self).requests(),
            result.0.socket==old(self).requests().len() && result.0.context==context && result.0.attempt==attempt,
            (final(self).queued(result.0).is_some()==result.1),
            forall|b:Address| b.socket<old(self).requests().len() ==>
                (#[trigger] final(self).pending(b))==old(self).pending(b),
            final(self).queued(result.0) matches Some(o) ==> o.owner()==result.0 && o.session()==r
                && o.original()==packet_game::request(submission::id(),body@)
                && o.frame()==packet_game::packet_frame(P::seal_model(c.transport().send_key(),0,Seq::empty(),submission::public_plain(16392))),
    {
        let a=self.registry.enroll(context,attempt);
        let s=submission::submit(a,c,body);
        let ok=s.is_some();
        let item=match s {Some(submitted)=>Some(Order{address:a,submitted,server:r}),None=>None};
        self.requests.push(item);
        assert(self.requests@.take(a.socket as int) =~= old(self).requests@);
        (a,ok)
    }
    pub fn request_wire(&self,a:Address)->(out:Option<&[u8]>)
        requires self.valid(),
        ensures out.is_some()==self.queued(a).is_some(),
            out matches Some(bytes) ==> bytes@==self.queued(a).unwrap().frame(),
    {
        if a.socket>=self.requests.len(){return None;}
        let o=self.requests[a.socket].as_ref()?;
        if o.address.context!=a.context || o.address.attempt!=a.attempt{return None;}
        Some(o.submitted.wire())
    }
    /// A public selector can name an order, but cannot supply its enrollment or replace either endpoint.
    pub fn publish<H:Handler>(&mut self,a:Address,h:&mut H,rx:&mut[u8],opened:&mut[u8],
        response:&mut[u8],tx:&mut[u8],wire:&mut[u8])->(ok:bool)
        requires old(self).valid(),old(h).ready(),
        ensures final(self).valid(),!final(self).queued(a).is_some(),
            old(self).queued(a).is_none() ==> !ok && *final(self)==*old(self) && *final(h)==*old(h) && final(wire)@==old(wire)@,
            !ok ==> final(self).state()==old(self).state(),
            final(h).calls()!=old(h).calls() ==> old(self).queued(a).is_some()
                && final(h).calls().last().0==old(self).queued(a).unwrap().original().skip(9),
            ok ==> ({
                let m=final(self).state().0.awaiting_receipt[addressed::key(a)].record;
                let event=final(h).calls().last();
                &&& old(self).queued(a).is_some() && final(self).pending(a)
                &&& final(self).state()==ret::queued(old(self).state(),a,m)
                &&& old(h).allowed(event.0,event.1,event.2)
                &&& composition::response_for(old(self).queued(a).unwrap().original(),event.1,event.2,m,61440)
            }),
            forall|b:Address| b.socket!=a.socket ==> (#[trigger] final(self).pending(b))==old(self).pending(b),
            forall|i:int|0<=i<old(self).requests().len() && i!=a.socket ==> #[trigger] final(self).requests()[i]==old(self).requests()[i],
    {
        if a.socket>=self.requests.len(){return false;}
        let Some(o)=&self.requests[a.socket] else{return false;};
        if o.address.context!=a.context || o.address.attempt!=a.attempt{return false;}
        assert(o.address==a);
        let order=self.requests[a.socket].take().unwrap();
        let Some(held)=order.submitted.publish(order.server,h,rx,opened,response,tx,wire) else{return false;};
        let refused=self.registry.install(held);
        assert(refused.is_none());
        true
    }
    pub fn poll<I:Io,D:Hash>(&mut self,a:Address,io:&mut I,frame:&[u8],scratch:&mut[u8],dest:&mut[u8])->(out:Option<Vec<u8>>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).requests()==old(self).requests(),!final(self).pending(a),
            !old(self).pending(a) ==> out.is_none() && *final(self)==*old(self) && *final(io)==*old(io),
            final(self).state()==addressed::poll(old(self).state(),a,out.is_some()).0,
            out.is_none() ==> final(self).state()==old(self).state(),
            forall|b:Address| b.socket!=a.socket ==> (#[trigger] final(self).pending(b))==old(self).pending(b),
            out matches Some(m) ==> addressed::poll(old(self).state(),a,true).2==seq![addressed::reply(a,m@)],
    {self.registry.complete::<I,D>(a,io,frame,scratch,dest)}
}
}
