//! Ordered application wire cuts between the individual native writes and flush.
use super::{Active,Lane,Prefix};
use super::super::{Request,Response};
use crate::{activation::Buffer,forward::PublicPort,wire_port::Read};
use confined_boundary::{noise_nk::Primitives,stream::{Raw,Step}};
use vstd::prelude::*;

verus! {
#[derive(Copy,Clone,PartialEq,Eq)]
pub enum Writer {Writing,AwaitFlush,Published,Stopped}
#[derive(Copy,Clone,PartialEq,Eq)]
pub enum Peer {Open,Eof,Failed}
pub enum WriteEvent {Refused,Pending,Transfer(Step),Flush(bool)}
pub enum ReadEvent {Refused,Pending,Interrupted,Eof,Error,Bytes(Vec<u8>),Unmatched(Vec<u8>)}

// The issuer's typed prefix operations cannot appear in this application's
// transfer commands. Only the source raw port supplies a returned byte count.
pub struct Physical<P:Primitives,W:Raw,R:Raw>{
    endpoint:Active<P>, tx:W,rx:R, initial:Ghost<Seq<u8>>,accepted:usize,writer:Writer,peer:Peer,
}
impl<P:Primitives,W:Raw,R:Raw> Physical<P,W,R>{
    pub closed spec fn buffer(&self)->Buffer {match self.endpoint{Active::Request(q)=>q.buffer(),Active::Response(s)=>s.buffer()}}
    pub closed spec fn emitted(&self)->Seq<u8>{self.tx.observed().skip(self.initial@.len() as int)}
    pub closed spec fn accepted(&self)->usize{self.accepted}
    pub closed spec fn state(&self)->Writer{self.writer}
    pub closed spec fn peer(&self)->Peer{self.peer}
    pub closed spec fn streams(&self)->(W,R){(self.tx,self.rx)}
    pub closed spec fn initial(&self)->Seq<u8>{self.initial@}
    pub closed spec fn valid(&self)->bool{
        let b=self.buffer();
        &&& match self.endpoint {Active::Request(q)=>q.valid(),Active::Response(s)=>s.valid()}
        &&& !b.ended()
        &&& b.offset()<=self.accepted<=b.wire().len()
        &&& self.tx.observed()==self.initial@+b.wire().take(self.accepted as int)
        &&& self.writer==Writer::Writing ==> self.accepted<b.wire().len()
        &&& matches!(self.writer,Writer::AwaitFlush|Writer::Published) ==> self.accepted==b.wire().len()
    }
    pub fn request(q:Request<P>,tx:W,rx:R)->(out:Self)
        requires q.valid(),q.buffer().wire().len()>0,q.buffer().offset()==0,!q.buffer().ended(),
        ensures out.valid(),out.buffer()==q.buffer(),out.state()==Writer::Writing && out.accepted()==0,
            out.peer()==Peer::Open && out.streams()==(tx,rx) && out.initial()==tx.observed(),
    {
        let ghost initial=tx.observed();
        assert(q.buffer().wire().take(0) =~= seq![]);
        Physical{endpoint:Active::Request(q),tx,rx,initial:Ghost(initial),accepted:0,writer:Writer::Writing,peer:Peer::Open}
    }
    pub fn response(s:Response<P>,tx:W,rx:R)->(out:Self)
        requires s.valid(),s.buffer().wire().len()>0,s.buffer().offset()==0,!s.buffer().ended(),
        ensures out.valid(),out.buffer()==s.buffer(),out.state()==Writer::Writing && out.accepted()==0,
            out.peer()==Peer::Open && out.streams()==(tx,rx) && out.initial()==tx.observed(),
    {
        let ghost initial=tx.observed();
        assert(s.buffer().wire().take(0) =~= seq![]);
        Physical{endpoint:Active::Response(s),tx,rx,initial:Ghost(initial),accepted:0,writer:Writer::Writing,peer:Peer::Open}
    }

    pub open spec fn selected(&self,socket:usize,phase:u8)->bool{
        self.buffer().owner()==socket && self.buffer().phase()==phase
    }
    pub fn write<H:PublicPort<Command=Prefix>>( &mut self,h:&mut H,socket:usize,phase:u8,offset:usize,returned:bool)->(e:WriteEvent)
        requires old(self).valid(),
        ensures *final(h)==*old(h),final(h).calls()==old(h).calls(),final(self).valid(),
            final(self).buffer()==old(self).buffer(),final(self).initial()==old(self).initial(),
            final(self).streams().1==old(self).streams().1 && final(self).peer()==old(self).peer(),
            final(self).emitted()==final(self).buffer().wire().take(final(self).accepted() as int),
            !old(self).selected(socket,phase) || offset!=old(self).accepted() ==> e is Refused,
            old(self).selected(socket,phase) && offset==old(self).accepted() &&
                matches!(old(self).state(),Writer::Writing|Writer::AwaitFlush) ==>
                    if !returned {e is Pending} else if old(self).state()==Writer::Writing {e is Transfer} else {e is Flush},
            match e {
                WriteEvent::Refused|WriteEvent::Pending=>*final(self)==*old(self),
                WriteEvent::Transfer(step)=>{
                    &&& old(self).selected(socket,phase) && old(self).state()==Writer::Writing
                    &&& match step {
                        Step::Progress(n)=>{
                            &&& final(self).accepted()==offset+n
                            &&& final(self).streams().0.observed()==old(self).streams().0.observed()
                                +old(self).buffer().wire().subrange(offset as int,(offset+n) as int)
                            &&& final(self).state()==if n==0 {Writer::Stopped}
                                else if offset+n==old(self).buffer().wire().len(){Writer::AwaitFlush}else{Writer::Writing}
                        },
                        Step::Interrupted=>final(self).accepted()==old(self).accepted() && final(self).state()==Writer::Writing,
                        Step::Failed=>final(self).accepted()==old(self).accepted() && final(self).state()==Writer::Stopped,
                    }
                },
                WriteEvent::Flush(ok)=>old(self).state()==Writer::AwaitFlush && final(self).accepted()==old(self).accepted()
                    && final(self).streams().0.observed()==old(self).streams().0.observed()
                    && final(self).state()==if ok {Writer::Published}else{Writer::Stopped},
            },
    {
        let b=match &self.endpoint{Active::Request(q)=>&q.wire,Active::Response(s)=>&s.wire};
        let (a,p,bytes)=b.physical_frame();
        let length=bytes.len();
        if a!=socket || p!=phase || self.accepted!=offset ||
             matches!(self.writer,Writer::Published|Writer::Stopped) {return WriteEvent::Refused;}
        if !returned{return WriteEvent::Pending;}
        let out=if matches!(self.writer,Writer::AwaitFlush) {
            let ok=self.tx.flush_once();self.writer=if ok{Writer::Published}else{Writer::Stopped};
            WriteEvent::Flush(ok)
        } else {
            // The operand and returned count are the original Raw::write_once contract.
            let step=self.tx.write_once(&bytes[offset..]);
            match step {
                Step::Progress(n)=>{
                    proof {
                        assert(bytes@.len()==length);
                        assert(n<=bytes@.len()-offset);
                    }
                    self.accepted=offset+n;
                    proof {
                        assert(bytes@.take((offset+n) as int) =~= bytes@.take(offset as int)
                            +bytes@.subrange(offset as int,bytes.len() as int).take(n as int));
                        assert(bytes@.subrange(offset as int,(offset+n) as int) =~=
                            bytes@.subrange(offset as int,bytes.len() as int).take(n as int));
                        assert(self.tx.observed() =~= self.initial@+bytes@.take(self.accepted as int));
                    }
                    if n==0 {self.writer=Writer::Stopped;} else if self.accepted==length{self.writer=Writer::AwaitFlush;}
                },
                Step::Failed=>self.writer=Writer::Stopped,
                Step::Interrupted=>{},
            }
            WriteEvent::Transfer(step)
        };
        proof {assert(self.emitted() =~= bytes@.take(self.accepted as int));}
        out
    }
    // Alternate whole-return view of the same original write_all + flush.
    // The lowered loop retains its actual cursor on every exit, including failure.
    pub fn drain<H:PublicPort<Command=Prefix>>(&mut self,h:&mut H)->(out:(bool,usize,bool))
        requires old(self).valid(),matches!(old(self).state(),Writer::Writing|Writer::AwaitFlush),
        ensures final(self).valid(),*final(h)==*old(h) && final(h).calls()==old(h).calls(),
            final(self).streams().1==old(self).streams().1 && final(self).buffer()==old(self).buffer(),
            final(self).accepted()==old(self).accepted()+out.1,
            final(self).streams().0.observed()==old(self).streams().0.observed()+
                old(self).buffer().wire().subrange(old(self).accepted() as int,final(self).accepted() as int),
            out.0==(final(self).accepted()==old(self).buffer().wire().len()),
            out.2 ==> out.0,final(self).state()==if out.2{Writer::Published}else{Writer::Stopped},
            final(self).emitted()==old(self).buffer().wire().take(final(self).accepted() as int),
    {
        let b=match &self.endpoint{Active::Request(q)=>&q.wire,Active::Response(s)=>&s.wire};
        let (_,_,bytes)=b.physical_frame();
        let len=bytes.len();
        let prior=self.accepted;
        let (written,n)=crate::counted_write::write_counted(&mut self.tx,&bytes[prior..]);
        self.accepted=prior+n;
        let flushed=written && self.tx.flush_once();
        self.writer=if flushed {Writer::Published}else{Writer::Stopped};
        proof {
            assert(bytes@.subrange(prior as int,len as int).take(n as int) =~=
                   bytes@.subrange(prior as int,(prior+n) as int));
            assert(bytes@.take((prior+n) as int) =~= bytes@.take(prior as int)+bytes@.subrange(prior as int,(prior+n) as int));
            assert(self.tx.observed() =~= self.initial@+bytes@.take(self.accepted as int));
            assert(self.emitted() =~= bytes@.take(self.accepted as int));
        }
        (written,n,flushed)
    }
    pub open spec fn readable(&self,k:Read)->bool{
        self.selected(k.socket,k.phase) && self.buffer().offset()==k.offset && k.budget>0 && self.peer()==Peer::Open
    }
    // A positive read that is not attributable to this accepted prefix is
    // returned as an unmatched physical observation and stops this projection.
    pub fn read<H:PublicPort<Command=Prefix>>(&mut self,h:&mut H,k:Read,returned:bool,mut data:Vec<u8>)->(e:ReadEvent)
        requires old(self).valid(),data.len()==k.budget,
        ensures final(self).valid(),*final(h)==*old(h),final(h).calls()==old(h).calls(),
            final(self).state()==old(self).state(),final(self).emitted()==old(self).emitted(),
            final(self).streams().0==old(self).streams().0,final(self).accepted()==old(self).accepted(),
            final(self).buffer().wire()==old(self).buffer().wire(),
            !old(self).readable(k) ==> e is Refused && *final(self)==*old(self),
            old(self).readable(k) && !returned ==> e is Pending && *final(self)==*old(self),
            old(self).readable(k) && returned ==> !(e is Refused) && !(e is Pending),
            match e {
                ReadEvent::Bytes(bytes)=>0<bytes.len()<=k.budget &&
                    final(self).streams().1.received()==old(self).streams().1.received()+bytes@ &&
                    final(self).buffer().offset()==k.offset+bytes.len() && final(self).peer()==Peer::Open &&
                    bytes@==old(self).emitted().subrange(k.offset as int,(k.offset+bytes.len()) as int),
                ReadEvent::Unmatched(bytes)=>final(self).peer()==Peer::Failed &&
                    final(self).streams().1.received()==old(self).streams().1.received()+bytes@ &&
                    final(self).buffer().offset()==old(self).buffer().offset() &&
                    (k.offset+bytes.len()>old(self).accepted() || bytes@!=old(self).emitted().subrange(k.offset as int,(k.offset+bytes.len()) as int)),
                ReadEvent::Eof=>final(self).peer()==Peer::Eof && final(self).streams().1.received()==old(self).streams().1.received(),
                ReadEvent::Interrupted=>final(self).peer()==Peer::Open && final(self).streams().1.received()==old(self).streams().1.received(),
                ReadEvent::Error=>final(self).peer()==Peer::Failed && final(self).streams().1.received()==old(self).streams().1.received(),
                _=>true,
            },
    {
        let b=match &mut self.endpoint{Active::Request(q)=>&mut q.wire,Active::Response(s)=>&mut s.wire};
        let (a,p,wire)=b.physical_frame();
        if a!=k.socket || p!=k.phase || !b.at(k.offset) || k.budget==0 || !matches!(self.peer,Peer::Open) {
            return ReadEvent::Refused;
        }
        if !returned {return ReadEvent::Pending;}
        proof {assert(b.offset()==k.offset);assert(self.accepted>=k.offset);}
        match self.rx.read_once(&mut data) {
            Step::Interrupted=>ReadEvent::Interrupted,
            Step::Failed=>{self.peer=Peer::Failed;ReadEvent::Error},
            Step::Progress(0)=>{self.peer=Peer::Eof;ReadEvent::Eof},
            Step::Progress(n)=>{
                proof {assert(data@.take(n as int)==data@.subrange(0,n as int));}
                data.truncate(n);
                if n>self.accepted-k.offset || data.as_slice()!=&wire[k.offset..k.offset+n] {
                    self.peer=Peer::Failed;return ReadEvent::Unmatched(data);
                }
                let ghost prior=*b;
                proof {assert(!b.ended());}
                let _=b.read(a,p,n);
                proof {
                    assert(prior.wire().skip(k.offset as int).take(n as int) =~= data@);
                    assert(old(self).emitted() =~= prior.wire().take(old(self).accepted() as int));
                    assert(data@ =~= old(self).emitted().subrange(k.offset as int,(k.offset+n) as int));
                }
                ReadEvent::Bytes(data)
            },
        }
    }
    pub fn read_addressed<H:PublicPort<Command=Prefix>>(&mut self,h:&mut H,k:Read,returned:bool,data:Vec<u8>,
        Ghost(v):Ghost<roster::workers::Views>,Ghost(c):Ghost<Seq<roster::routing::Cursor>>)->(out:ReadEvent)
        requires old(self).valid(),data.len()==k.budget,k.socket<v.len(),k.socket<c.len(),
            c[k.socket as int].phase==k.phase && c[k.socket as int].offset==k.offset,
            roster::routing::slot(v[k.socket as int],k.phase as nat)==roster::routing::Slot::Present(old(self).buffer().wire()),
        ensures final(self).valid(),*final(h)==*old(h) && final(h).calls()==old(h).calls(),
            final(self).state()==old(self).state() && final(self).accepted()==old(self).accepted(),
            !old(self).readable(k) ==> out is Refused && *final(self)==*old(self),
            old(self).readable(k) && !returned ==> out is Pending && *final(self)==*old(self),
            out matches ReadEvent::Bytes(bytes) ==> {
                let q=roster::routing::Read{address:k.socket as nat,budget:bytes.len() as nat};
                &&& 0<bytes.len()<=k.budget && final(self).streams().1.received()==old(self).streams().1.received()+bytes@
                &&& roster::routing::answer(v,c,q)==roster::routing::Answer::Bytes(bytes@,false)
                &&& roster::routing::next(c,q,roster::routing::answer(v,c,q))[k.socket as int].offset==final(self).buffer().offset()
            },
    {
        let event=self.read(h,k,returned,data);
        proof {
            if let ReadEvent::Bytes(bytes)=&event {
                let b=old(self).buffer();
                assert(k.phase==3 || k.phase==4);
                assert(old(self).emitted() =~= b.wire().take(old(self).accepted() as int));
                assert(bytes@ =~= b.wire().subrange(k.offset as int,(k.offset+bytes.len()) as int));
                address_cut(v,c,k,b.wire(),bytes@,bytes.len() as nat);
            }
        }
        event
    }
    // This is a publication gate, independent of the public reader's visibility.
    // A successful lane still has to pass the original service and receipt operations.
    pub fn finish(self)->(out:(W,R,Option<Lane<P>>))
        requires self.valid(),
        ensures out.0==self.streams().0 && out.1==self.streams().1,
            out.2.is_some()==(self.state()==Writer::Published && self.peer()==Peer::Open),
            out.2 matches Some(l) ==> l.valid() && l.buffer()==Some(self.buffer()) && l.sent()==self.emitted(),
    {
        if !matches!(self.writer,Writer::Published) || !matches!(self.peer,Peer::Open) {return (self.tx,self.rx,None);}
        proof {assert(self.emitted() =~= self.buffer().wire());}
        let ghost emitted=self.emitted();
        let lane=Lane{active:Some(self.endpoint),emitted:Ghost(emitted)};
        (self.tx,self.rx,Some(lane))
    }
}
// A single offered suffix can already be in the kernel before its return is
// observed. Only ordered peer evidence constrains the unknown accepted count.
pub proof fn pending_cut<P:Primitives,W:Raw,R:Raw>(s:Physical<P,W,R>,peer:Seq<u8>,n:nat)
    requires s.valid(),s.state()==Writer::Writing,
    ensures ({
        let before=s.streams().0.observed();let remaining=s.buffer().wire().skip(s.accepted() as int);
        let min=if peer.len()>before.len(){(peer.len()-before.len()) as nat}else{0nat};
        (n<=remaining.len() && peer.is_prefix_of(before+remaining.take(n as int)))
          == (peer.is_prefix_of(before+remaining) && min<=n<=remaining.len())
    }),
{
    let before=s.streams().0.observed();let bytes=s.buffer().wire().skip(s.accepted() as int);
    if n<=bytes.len() {
        let part=before+bytes.take(n as int);let full=before+bytes;
        assert(part =~= full.take((before.len()+n) as int));
        if peer.is_prefix_of(part) {
            assert forall|i:int|0<=i<peer.len() implies #[trigger] peer[i]==full[i] by {assert(peer[i]==part[i]);}
        }
        if peer.is_prefix_of(full) && peer.len()<=before.len()+n {
            assert forall|i:int|0<=i<peer.len() implies #[trigger] peer[i]==part[i] by {assert(peer[i]==full[i]);}
        }
    }
}
// A returned positive physical read with budget n matches the roster's
// addressed transfer at n. A larger outstanding caller budget stays separate.
pub proof fn address_cut(v:roster::workers::Views,c:Seq<roster::routing::Cursor>,k:Read,
    frame:Seq<u8>,bytes:Seq<u8>,n:nat)
    requires k.socket<v.len(),k.socket<c.len(),k.phase==3 || k.phase==4,
        c[k.socket as int].phase==k.phase && c[k.socket as int].offset==k.offset,
        roster::routing::slot(v[k.socket as int],k.phase as nat)==roster::routing::Slot::Present(frame),
        0<n<=k.budget && k.offset+n<=frame.len(),bytes==frame.subrange(k.offset as int,(k.offset+n) as int),
    ensures roster::routing::answer(v,c,roster::routing::Read{address:k.socket as nat,budget:n})==
        roster::routing::Answer::Bytes(bytes,false),
{
    assert(frame.skip(k.offset as int).take(n as int) =~= bytes);
}

}
