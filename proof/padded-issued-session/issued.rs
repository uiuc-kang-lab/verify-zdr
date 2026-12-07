//! Single-use responder phases for the staged fixed-cap profile.
use crate::{operations as op,server};
use confined_boundary::noise_nk::{Channel,Handshake,Primitives};
#[cfg(verus_keep_ghost)]
use confined_boundary::{composition::Transport,handshake::Endpoint,packet_game,records};
use vstd::prelude::*;

verus! {
pub struct Ready<P:Primitives> {
    channel:Channel<P>, request_cap:u32, response_cap:u32,
}
impl<P:Primitives> Ready<P> {
    pub closed spec fn transport(&self)->Channel<P>{self.channel}
    pub closed spec fn request_limit(&self)->u32{self.request_cap}
    pub closed spec fn response_limit(&self)->u32{self.response_cap}
}
pub struct Pending<P:Primitives> {
    channel:Channel<P>, response_cap:u32, id:[u8;8], request:Ghost<Seq<u8>>,
}
impl<P:Primitives> Pending<P> {
    pub closed spec fn transport(&self)->Channel<P>{self.channel}
    pub closed spec fn response_limit(&self)->u32{self.response_cap}
    pub closed spec fn identifier(&self)->[u8;8]{self.id}
    pub closed spec fn opened_record(&self)->Seq<u8>{self.request@}
    pub closed spec fn valid(&self)->bool {
        let m=self.opened_record();
        &&& 9<=m.len() && self.identifier()@==m.subrange(1,9)
        &&& self.transport().received().len()>0
        &&& self.transport().received().last().subrange(4,4+m.len() as int)==m
    }
}

pub fn finish<P:Primitives>(started:server::Started<Handshake<P>>,first:&[u8],second:&mut[u8;48])
    ->(out:Option<Ready<P>>)
    requires started.valid()
    ensures out matches Some(state) ==> {
        &&& state.transport().session()==started.session()
        &&& state.transport().endpoint()==Endpoint::Server
        &&& state.transport().transcript()==seq![first@,final(second)@]
        &&& state.transport().received().len()==0 && state.transport().sent().len()==0
        &&& state.request_limit()==started.request_limit()
        &&& state.response_limit()==started.response_limit()
    }
{
    let (channel,request_cap,response_cap)=started.finish(first,second)?;
    Some(Ready{channel,request_cap,response_cap})
}

pub fn open_request<P:Primitives>(state:Ready<P>,wire:&[u8],scratch:&mut[u8],dest:&mut[u8])
    ->(out:Option<(Pending<P>,usize)>)
    ensures op::zero(final(scratch)@),out.is_none() ==> op::zero(final(dest)@),
        out matches Some((next,n)) ==> {
            let m=final(dest)@.take(n as int);
            let padded=next.transport().received().last();
            &&& n<=final(dest).len() && records::request_valid(m,state.request_limit() as usize)
            &&& op::zero(final(dest)@.skip(n as int))
            &&& wire@==packet_game::packet_frame(wire@.skip(4))
            &&& wire.len()==4+op::plain(op::Kind::Request,state.request_limit())+16
            &&& P::open_model(state.transport().receive_key(),0,Seq::empty(),wire@.skip(4))==Some(padded)
            &&& padded.subrange(4,4+n as int)==m
            &&& next.transport().received()==state.transport().received().push(padded)
            &&& next.transport().session()==state.transport().session()
            &&& next.transport().endpoint()==state.transport().endpoint()
            &&& next.transport().transcript()==state.transport().transcript()
            &&& next.transport().sent()==state.transport().sent()
            &&& next.response_limit()==state.response_limit()
            &&& next.valid() && next.opened_record()==m && next.identifier()@==m.subrange(1,9)
        }
{
    let Ready{mut channel,request_cap,response_cap}=state;
    let n=op::open(&mut channel,&op::Kind::Request,request_cap,wire,scratch,dest)?;
    let ghost m=dest@.take(n as int);
    assert(9<=n);
    let mut id=[0u8;8];
    id.copy_from_slice(&dest[1..9]);
    assert(id@ =~= m.subrange(1,9));
    Some((Pending{channel,response_cap,id,request:Ghost(m)},n))
}

pub fn send_response<P:Primitives>(state:Pending<P>,record:&[u8],scratch:&mut[u8],wire:&mut[u8])->(ok:bool)
    requires state.valid()
    ensures op::zero(final(scratch)@),!ok ==> op::zero(final(wire)@),
        ok ==> {
            let c=final(wire)@.skip(4);
            &&& records::response_valid(record@,state.opened_record().subrange(1,9),state.response_limit() as usize)
            &&& c.len()==op::plain(op::Kind::Response(state.identifier()),state.response_limit())+16
            &&& final(wire)@==packet_game::packet_frame(c)
            &&& exists|p:Seq<u8>| p.len()==op::plain(op::Kind::Response(state.identifier()),state.response_limit())
                && p.subrange(4,4+record.len() as int)==record@
                && c==#[trigger] P::seal_model(state.transport().send_key(),0,Seq::empty(),p)
        }
{
    let ghost before=state.transport();
    let Pending{mut channel,response_cap,id,request:_}=state;
    let ok=op::send(&mut channel,&op::Kind::Response(id),response_cap,record,scratch,wire);
    if ok {
        proof {
            let p=channel.sent().last();
            let c=wire@.skip(4);
            assert(p.len()==op::plain(op::Kind::Response(id),response_cap));
            assert(p.subrange(4,4+record.len() as int)==record@);
            assert(c==P::seal_model(before.send_key(),0,Seq::empty(),p));
            assert(exists|p:Seq<u8>| p.len()==op::plain(op::Kind::Response(id),response_cap)
                && p.subrange(4,4+record.len() as int)==record@
                && c==#[trigger] P::seal_model(before.send_key(),0,Seq::empty(),p));
        }
    }
    ok
}
}
