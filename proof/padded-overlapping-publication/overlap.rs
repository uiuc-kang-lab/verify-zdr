//! One outstanding native send on a registered stock request or response.
use super::{Active,Physical,Prefix,ReadEvent,WriteEvent,Writer,Peer};
use crate::{forward::PublicPort,relay::{self,Relay},wire_port::Read};
use confined_boundary::{noise_nk::Primitives,stream::{Raw,Step}};
use vstd::prelude::*;

verus! {

pub enum Completion<P:Primitives,W:Raw,R:Raw>{
    Pending(Flight<P,W,R>),Matched(Physical<P,W,R>,Relay,Step),Conflict(W,R,Relay,Step),
}
pub struct Flight<P:Primitives,W:Raw,R:Raw>{
    source:Physical<P,W,R>, relay:Relay, kernel:usize, seen:usize, start:usize,
    consistent:bool,
}
impl<P:Primitives,W:Raw,R:Raw> Flight<P,W,R>{
    pub closed spec fn physical(&self)->Physical<P,W,R>{self.source}
    pub closed spec fn history(&self)->Seq<relay::Byte>{self.relay.history()}
    pub closed spec fn kernel(&self)->usize{self.kernel}
    pub closed spec fn seen(&self)->usize{self.seen}
    pub closed spec fn consistent(&self)->bool{self.consistent}
    pub closed spec fn valid(&self)->bool{
        let s=self.source;let b=s.buffer();let id=b.owner();let d=b.phase()==3;
        &&& self.consistent && s.valid() && s.state()==Writer::Writing
        &&& relay::legal(self.history())
        &&& self.start==b.offset() && self.start<=self.seen<=self.kernel<=b.wire().len()
        &&& s.accepted()<=self.kernel
        &&& relay::writes(self.history(),id,d)==s.initial()+b.wire().take(self.kernel as int)
        &&& relay::reads(self.history(),id,d)==s.initial()+b.wire().take(self.seen as int)
        &&& s.streams().1.received()==relay::reads(self.history(),id,d)
    }
    pub fn begin(s:Physical<P,W,R>, relay:Relay)->(f:Self)
        requires s.valid(),s.state()==Writer::Writing,s.peer()==Peer::Open,relay::legal(relay.history()),
            s.streams().1.received()==relay::reads(relay.history(),s.buffer().owner(),s.buffer().phase()==3),
            relay::writes(relay.history(),s.buffer().owner(),s.buffer().phase()==3)==s.streams().0.observed(),
            relay::reads(relay.history(),s.buffer().owner(),s.buffer().phase()==3)==s.initial()+s.buffer().wire().take(s.buffer().offset() as int),
        ensures f.valid(),f.physical()==s,f.kernel()==s.accepted(),f.seen()==s.buffer().offset(),f.history()==relay.history(),
    {
        let b=match &s.endpoint{Active::Request(q)=>&q.wire,Active::Response(a)=>&a.wire};
        let start=b.physical_offset();
        let kernel=s.accepted;
        Flight{source:s,relay,kernel,seen:start,start,consistent:true}
    }

    pub proof fn frontier(&self)
        requires self.valid(),
        ensures self.physical().accepted()<=self.kernel()<=self.physical().buffer().wire().len(),
            self.physical().buffer().offset()<=self.seen()<=self.kernel(),
            relay::legal(self.history()),
            relay::writes(self.history(),self.physical().buffer().owner(),self.physical().buffer().phase()==3)
                ==self.physical().initial()+self.physical().buffer().wire().take(self.kernel() as int),
            relay::reads(self.history(),self.physical().buffer().owner(),self.physical().buffer().phase()==3)
                ==self.physical().streams().1.received(),
            self.physical().streams().1.received()==self.physical().initial()+self.physical().buffer().wire().take(self.seen() as int),
            self.physical().streams().1.received().is_prefix_of(self.physical().streams().0.observed()
                +self.physical().buffer().wire().skip(self.physical().accepted() as int).take((self.kernel()-self.physical().accepted()) as int)),
    {
        let s=self.physical();let b=s.buffer();let d=b.phase()==3;
        relay::directional(self.history(),b.owner(),d);
        let peer=s.streams().1.received();let extra=(self.kernel()-s.accepted()) as nat;
        super::pending_cut(s,peer,extra);
        assert(b.wire().take(self.kernel() as int) =~= b.wire().take(s.accepted() as int)
            +b.wire().skip(s.accepted() as int).take(extra as int));
        let reached=s.streams().0.observed()+b.wire().skip(s.accepted() as int).take(extra as int);
        assert(reached =~= relay::writes(self.history(),b.owner(),d));
        assert forall|i:int|0<=i<peer.len() implies #[trigger] peer[i]==reached[i] by {
            assert(peer==reached.take(peer.len() as int));
        }
    }

    // A reached internal transport step. The pending native return is unavailable here.
    pub fn accept(&mut self,id:usize,phase:u8,offset:usize,budget:usize)->(out:Option<usize>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).physical()==old(self).physical(),final(self).seen()==old(self).seen(),
            out.is_some()==(old(self).physical().selected(id,phase) && offset==old(self).kernel()),
            out matches Some(n) ==> n<=budget && final(self).kernel()==offset+n &&
                relay::batch(old(self).history(),final(self).history(),id,phase==3,true,
                    old(self).physical().buffer().wire().subrange(offset as int,(offset+n) as int)),
            out.is_none() ==> *final(self)==*old(self),
    {
        let b=match &self.source.endpoint{Active::Request(q)=>&q.wire,Active::Response(a)=>&a.wire};
        let (a,p,wire)=b.physical_frame();
        if a!=id || p!=phase || offset!=self.kernel{return None;}
        let d=phase==3;
        let n=self.relay.send(id,d,&wire[offset..],budget);
        proof {
            let oldh=old(self).history();let h=self.relay.history();
            let part=wire@.skip(offset as int).take(n as int);
            assert(wire@.skip(offset as int) =~= wire@.subrange(offset as int,wire.len() as int));
            relay::batch_projection(oldh,h,id,d,true,part,id,d,true);
            relay::batch_projection(oldh,h,id,d,true,part,id,d,false);
            assert(part =~= wire@.subrange(offset as int,(offset+n) as int));
            assert(wire@.take((offset+n) as int) =~= wire@.take(offset as int)+part);
            assert(relay::writes(h,id,d) =~= self.source.initial()+wire@.take((offset+n) as int));
        }
        self.kernel=offset+n;
        Some(n)
    }
    pub fn read<H:PublicPort<Command=Prefix>>(&mut self,h:&mut H,k:Read,returned:bool,
        mut data:Vec<u8>,mut scratch:Vec<u8>)->(e:ReadEvent)
        requires old(self).valid(),data.len()==k.budget,scratch.len()==k.budget,
        ensures *final(h)==*old(h),final(self).kernel()==old(self).kernel(),
            final(self).physical().accepted()==old(self).physical().accepted(),
            final(self).physical().streams().0==old(self).physical().streams().0,
            (e is Refused || e is Pending) ==> *final(self)==*old(self),
            !old(self).physical().selected(k.socket,k.phase) || old(self).seen()!=k.offset || k.budget==0 || old(self).physical().peer()!=Peer::Open ==> e is Refused,
            old(self).physical().selected(k.socket,k.phase) && old(self).seen()==k.offset && k.budget>0 && old(self).physical().peer()==Peer::Open && !returned ==> e is Pending,
            old(self).physical().selected(k.socket,k.phase) && old(self).seen()==k.offset && k.budget>0 &&
                old(self).physical().peer()==Peer::Open && returned ==> !(e is Pending) && !(e is Refused),
            e matches ReadEvent::Bytes(bytes) ==> old(self).physical().selected(k.socket,k.phase) && final(self).valid() && 0<bytes.len()<=k.budget &&
                final(self).seen()==k.offset+bytes.len() &&
                final(self).physical().streams().1.received()==old(self).physical().streams().1.received()+bytes@ &&
                bytes@==old(self).physical().buffer().wire().subrange(k.offset as int,(k.offset+bytes.len()) as int) &&
                relay::batch(old(self).history(),final(self).history(),k.socket,k.phase==3,false,bytes@),
            e is Interrupted ==> final(self).valid() && final(self).seen()==old(self).seen(),
            e is Unmatched ==> !final(self).consistent(),
            e is Eof ==> final(self).valid() && final(self).physical().peer()==Peer::Eof,
            e is Error ==> final(self).valid() && final(self).physical().peer()==Peer::Failed,
            e matches ReadEvent::Unmatched(bytes) ==> final(self).physical().streams().1.received()==old(self).physical().streams().1.received()+bytes@,
    {
        let b=match &self.source.endpoint{Active::Request(q)=>&q.wire,Active::Response(a)=>&a.wire};
        let (id,p,wire)=b.physical_frame();
        if id!=k.socket || p!=k.phase || self.seen!=k.offset || k.budget==0 || !matches!(self.source.peer,Peer::Open){return ReadEvent::Refused;}
        if !returned{return ReadEvent::Pending;}
        let d=p==3;
        match self.source.rx.read_once(&mut data){
            Step::Interrupted=>ReadEvent::Interrupted,
            Step::Failed=>{self.source.peer=Peer::Failed;ReadEvent::Error},
            Step::Progress(0)=>{self.source.peer=Peer::Eof;ReadEvent::Eof},
            Step::Progress(n)=>{
                proof {assert(data@.take(n as int)==data@.subrange(0,n as int));}
                data.truncate(n);
                let m=self.relay.receive(id,d,&mut scratch,n);
                if m!=n || data.as_slice()!=&scratch[..m]{
                    self.consistent=false;return ReadEvent::Unmatched(data);
                }
                proof {
                    let oldh=old(self).history();let h=self.relay.history();let part=scratch@.take(m as int);
                    assert(part =~= data@);
                    relay::batch_projection(oldh,h,id,d,false,part,id,d,true);
                    relay::batch_projection(oldh,h,id,d,false,part,id,d,false);
                    relay::directional(h,id,d);
                    let len=self.source.initial().len();
                    let w=relay::writes(h,id,d);let r=relay::reads(h,id,d);
                    assert(r.len()==len+k.offset+n);
                    assert(r.subrange((len+k.offset) as int,r.len() as int) =~= data@);
                    assert(r.subrange((len+k.offset) as int,r.len() as int) =~= w.subrange((len+k.offset) as int,r.len() as int));
                    assert(data@ =~= wire@.subrange(k.offset as int,(k.offset+n) as int));
                    assert(r =~= self.source.initial()+wire@.take((k.offset+n) as int));
                    assert(self.source.rx.received() =~= r);
                }
                self.seen=k.offset+n;
                ReadEvent::Bytes(data)
            },
        }
    }

    pub fn read_addressed<H:PublicPort<Command=Prefix>>(&mut self,h:&mut H,k:Read,returned:bool,data:Vec<u8>,scratch:Vec<u8>,
        Ghost(v):Ghost<roster::workers::Views>,Ghost(c):Ghost<Seq<roster::routing::Cursor>>)->(e:ReadEvent)
        requires old(self).valid(),data.len()==k.budget,scratch.len()==k.budget,k.socket<v.len(),k.socket<c.len(),
            c[k.socket as int].phase==k.phase,c[k.socket as int].offset==k.offset,
            roster::routing::slot(v[k.socket as int],k.phase as nat)==roster::routing::Slot::Present(old(self).physical().buffer().wire()),
        ensures *final(h)==*old(h), final(self).kernel()==old(self).kernel(),
            final(self).physical().accepted()==old(self).physical().accepted(),
            e matches ReadEvent::Bytes(bytes) ==> {
                let q=roster::routing::Read{address:k.socket as nat,budget:bytes.len() as nat};
                &&& final(self).valid() && final(self).seen()==k.offset+bytes.len() && 0<bytes.len()<=k.budget
                &&& roster::routing::answer(v,c,q)==roster::routing::Answer::Bytes(bytes@,false)
                &&& roster::routing::next(c,q,roster::routing::answer(v,c,q))[k.socket as int].offset==final(self).seen()
            },
    {
        let event=self.read(h,k,returned,data,scratch);
        proof {
            if let ReadEvent::Bytes(bytes)=&event {
                let b=old(self).physical().buffer();
                assert(k.phase==3 || k.phase==4);
                super::address_cut(v,c,k,b.wire(),bytes@,bytes.len() as nat);
            }
        }
        event
    }
    // Returning the send charges its original suffix exactly once. The relay
    // already contains kernel-accepted bytes, including any observed by the peer.
    pub fn complete<H:PublicPort<Command=Prefix>>(mut self,h:&mut H,returned:bool)->(out:Completion<P,W,R>)
        requires self.valid(),
        ensures *final(h)==*old(h),out is Pending == !returned,
            out matches Completion::Pending(f) ==> f==self,
            out matches Completion::Matched(s,j,step) ==> {
                &&& s.valid() && s.peer()==self.physical().peer() && s.initial()==self.physical().initial()
                &&& s.accepted()==self.kernel() && s.buffer().offset()==self.seen()
                &&& s.buffer().wire()==self.physical().buffer().wire() && j.history()==self.history()
                &&& s.streams().0.observed()==relay::writes(j.history(),s.buffer().owner(),s.buffer().phase()==3)
                &&& s.streams().1==self.physical().streams().1
                &&& s.streams().0.observed()==self.physical().streams().0.observed()+
                    s.buffer().wire().subrange(self.physical().accepted() as int,self.kernel() as int)
                &&& match step {
                    Step::Progress(n)=> self.physical().accepted()+n==self.kernel()
                        && s.state()==if n==0{Writer::Stopped}else if self.kernel()==s.buffer().wire().len(){Writer::AwaitFlush}else{Writer::Writing},
                    Step::Interrupted=>self.physical().accepted()==self.kernel() && s.state()==Writer::Writing,
                    Step::Failed=>self.physical().accepted()==self.kernel() && s.state()==Writer::Stopped,
                }
            },
            out matches Completion::Conflict(w,r,j,step) ==> {
                &&& j.history()==self.history() && r==self.physical().streams().1
                &&& w.observed()!=relay::writes(j.history(),self.physical().buffer().owner(),self.physical().buffer().phase()==3)
                &&& match step {Step::Progress(n)=>self.physical().accepted()+n!=self.kernel(),
                    _=>self.physical().accepted()!=self.kernel()}
            },
    {
        if !returned{return Completion::Pending(self);}
        let b=match &self.source.endpoint{Active::Request(q)=>&q.wire,Active::Response(a)=>&a.wire};
        let (id,p,_)=b.physical_frame();let prior=self.source.accepted;
        let ghost before=self.source;
        let event=self.source.write(h,id,p,prior,true);
        let step=match event{WriteEvent::Transfer(s)=>s,_=>unreachable!()};
        if self.source.accepted!=self.kernel {
            proof {
                let w=self.source.tx.observed();let b=before.buffer();
                assert(w.len()==before.initial().len()+self.source.accepted);
                assert(relay::writes(self.history(),id,p==3).len()==before.initial().len()+self.kernel);
            }
            return Completion::Conflict(self.source.tx,self.source.rx,self.relay,step);
        }
        let b=match &mut self.source.endpoint{Active::Request(q)=>&mut q.wire,Active::Response(a)=>&mut a.wire};
        if self.start<self.seen {
            let _=b.read(id,p,self.seen-self.start);
        }
        proof {
            assert(b.offset()==self.seen);
            assert(self.source.tx.observed() =~= before.streams().0.observed()+
                b.wire().subrange(prior as int,self.kernel as int));
        }
        Completion::Matched(self.source,self.relay,step)
    }
    // Stop with the last reached history even if no sender return will occur.
    pub fn stop(self)->(out:(W,R,Relay,usize,usize))
        ensures out.0==self.physical().streams().0 && out.1==self.physical().streams().1,
            out.2.history()==self.history() && out.3==self.kernel() && out.4==self.seen(),
    {(self.source.tx,self.source.rx,self.relay,self.kernel,self.seen)}
}
}
