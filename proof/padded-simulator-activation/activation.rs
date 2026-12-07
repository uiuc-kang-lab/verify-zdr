//! Advance public padded frames on their enrolled socket before the next endpoint operation.
use vstd::prelude::*;
use confined_boundary::{noise_nk::{Channel,Primitives},effects::{Io,Hash}};
use roster::{Direction,stock};
use crate::generator;
verus! {
pub struct Buffer {owner:usize,phase:u8,wire:Vec<u8>,offset:usize,ended:bool}
impl Buffer {
    pub closed spec fn owner(&self)->usize {self.owner}
    pub closed spec fn phase(&self)->u8 {self.phase}
    pub closed spec fn wire(&self)->Seq<u8> {self.wire@}
    pub closed spec fn offset(&self)->usize {self.offset}
    pub closed spec fn ended(&self)->bool {self.ended}
    pub open spec fn valid(&self)->bool {self.offset()<=self.wire().len() && (self.ended() ==> self.offset()==self.wire().len())}
    fn new(owner:usize,phase:u8,wire:Vec<u8>)->(out:Self)
        ensures out.owner()==owner,out.phase()==phase,out.wire()==wire@,out.offset()==0,!out.ended(),out.valid(),
    {Self{owner,phase,wire,offset:0,ended:false}}
    pub fn read(&mut self,owner:usize,phase:u8,budget:usize)->(out:Option<(&[u8],bool)>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).owner()==old(self).owner(),final(self).phase()==old(self).phase(),
            final(self).wire()==old(self).wire(),
            out.is_some()==(owner==old(self).owner() && phase==old(self).phase() && !old(self).ended() && budget>0),
            out.is_none() ==> *final(self)==*old(self),
            out matches Some((b,end)) ==> {
                let bytes=old(self).wire().skip(old(self).offset() as int);
                &&& end==(bytes.len()<budget) && b@==(if end {bytes}else{bytes.take(budget as int)})
                &&& final(self).ended()==end && final(self).offset()==old(self).offset()+b.len()
            },
    {
        if self.owner!=owner || self.phase!=phase || self.ended || budget==0{return None;}
        let start=self.offset;
        let remaining=self.wire.len()-start;
        self.ended=remaining<budget;
        self.offset=if self.ended {self.wire.len()}else{start+budget};
        let end=self.ended;
        let slice=&self.wire.as_slice()[start..self.offset];
        proof {let tail=self.wire@.skip(start as int);
            if end {assert(slice@ =~= tail);} else {assert(slice@ =~= tail.take(budget as int));}}
        Some((slice,end))
    }
}
pub fn routed(b:&mut Buffer,owner:usize,phase:u8,budget:usize,
    Ghost(views):Ghost<roster::workers::Views>,Ghost(cs):Ghost<Seq<roster::routing::Cursor>>)
    ->(out:Option<(&[u8],bool)>)
    requires old(b).valid(),!old(b).ended(),budget>0,owner==old(b).owner(),phase==old(b).phase(),phase==3 || phase==4,
        owner<views.len(),owner<cs.len(),cs[owner as int].phase==phase,cs[owner as int].offset==old(b).offset(),
        roster::routing::slot(views[owner as int],phase as nat)==roster::routing::Slot::Present(old(b).wire()),
    ensures out.is_some() && roster::routing::answer(views,cs,roster::routing::Read{address:owner as nat,budget:budget as nat})
        ==roster::routing::Answer::Bytes(out.unwrap().0@,out.unwrap().1),
        final(b).valid() && final(b).wire()==old(b).wire() && final(b).ended()==out.unwrap().1
        && final(b).offset()==old(b).offset()+out.unwrap().0.len(),
{b.read(owner,phase,budget)}
pub struct Initiator<P:Primitives> {owner:usize,pending:Option<generator::Pending<P>>}
impl<P:Primitives> Initiator<P> {
    pub closed spec fn owner(&self)->usize {self.owner}
    pub closed spec fn pending(&self)->Option<generator::Pending<P>> {self.pending}
}
pub struct Responder<P:Primitives> {owner:usize,q:u32,r:u32,channel:Option<Channel<P>>}
impl<P:Primitives> Responder<P> {
    pub closed spec fn owner(&self)->usize {self.owner}
    pub closed spec fn channel(&self)->Option<Channel<P>> {self.channel}
    pub closed spec fn caps(&self)->(u32,u32) {(self.q,self.r)}
    pub fn enroll(owner:usize,channel:Channel<P>,q:u32,r:u32)->(out:Self)
        requires stock::supported(Direction::Initiator,q),stock::supported(Direction::Responder,r),
        ensures out.owner()==owner,out.channel()==Some(channel),out.caps()==(q,r),
    {Self{owner,q,r,channel:Some(channel)}}
}
pub fn request<P:Primitives>(owner:usize,client:Channel<P>,q:u32,r:u32)->(out:Option<(Buffer,Initiator<P>)>)
    requires stock::supported(Direction::Initiator,q),stock::supported(Direction::Responder,r),
    ensures out matches Some((buf,i)) ==> buf.valid() && buf.owner()==owner && buf.phase()==3 && buf.offset()==0 && !buf.ended()
        && buf.wire()==generator::frame::<P>(client.send_key(),Direction::Initiator,q) && i.owner()==owner && i.pending().is_some()
        && i.pending().unwrap().cap()==r,
{
    let (wire,pending)=generator::request(client,q,r)?;
    Some((Buffer::new(owner,3,wire),Initiator{owner,pending:Some(pending)}))
}
pub open spec fn ready(b:&Buffer,owner:usize,phase:u8)->bool {b.owner()==owner && b.phase()==phase && b.ended()}
pub fn respond<P:Primitives>(peer:&mut Responder<P>,b:&Buffer)->(out:Option<Buffer>)
    requires stock::supported(Direction::Initiator,old(peer).caps().0),stock::supported(Direction::Responder,old(peer).caps().1),b.valid(),
    ensures final(peer).owner()==old(peer).owner(),final(peer).caps()==old(peer).caps(),
        !ready(b,old(peer).owner(),3) ==> out.is_none() && *final(peer)==*old(peer),
        ready(b,old(peer).owner(),3) ==> final(peer).channel().is_none(),
        out matches Some(buf) ==> ready(b,old(peer).owner(),3) && old(peer).channel().is_some()
            && buf.owner()==b.owner() && buf.phase()==4 && buf.valid() && buf.offset()==0 && !buf.ended()
            && buf.wire()==generator::frame::<P>(old(peer).channel().unwrap().send_key(),Direction::Responder,old(peer).caps().1),
{
    if b.owner!=peer.owner || b.phase!=3 || !b.ended{return None;}
    let channel=peer.channel.take()?;
    let wire=generator::respond(channel,peer.q,peer.r,&b.wire)?;
    Some(Buffer::new(peer.owner,4,wire))
}
pub fn receipt<P:Primitives,I:Io,D:Hash>(client:&mut Initiator<P>,b:&Buffer,io:&mut I)->(out:Option<bool>)
    requires b.valid(),old(client).pending() matches Some(p) ==> p.cap()<=61440,
    ensures (!ready(b,old(client).owner(),4) || old(client).pending().is_none()) ==> out.is_none() && *final(client)==*old(client) && final(io).observed()==old(io).observed(),
        out.is_some()==(ready(b,old(client).owner(),4) && old(client).pending().is_some()),
        out.is_some() ==> final(client).pending().is_none() && confined_boundary::effects::extension(old(io).observed(),final(io).observed(),confined_boundary::effects::frame(D::digest(b.wire().skip(4))@)),
        out==Some(true) ==> final(io).observed()==old(io).observed()+confined_boundary::effects::frame(D::digest(b.wire().skip(4))@),
{
    if b.owner!=client.owner || b.phase!=4 || !b.ended{return None;}
    let pending=client.pending.take()?;
    Some(pending.finish::<I,D>(io,&b.wire))
}
}
