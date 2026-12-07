//! Relate the classified game cut to the registered reader consuming its own second frame.
//! The synchronous and delayed clients below are proof witnesses for separate executions.
use application_frame::ReadStatus;
use issued_inputs::Event;
use issued_outputs::{AnswerView,PrivateView,Reply,interpret,peer_transport::PeerTransport};
use confined_boundary::effects::{Calls,Call};
#[cfg(verus_keep_ghost)] use confined_boundary::composition::Transport as _;
use confined_boundary::{effects::{self,measured_prelude::owned},noise_nk as nk};
use issued_outputs::registered_peer_reader::{PeerReader,body48,native_second_wire};
use vstd::prelude::*;

#[path="issued_delivery_cut.rs"]
pub mod cut;

verus! {

pub proof fn reader_at_cut<'run,K:nk::Primitives>(c:cut::Cut,reader:&PeerReader<'run,K>,second:[u8;48])
    requires cut::route(c,second@),reader.valid(),reader.armed(),reader.prefix()==c.received,
        reader.address()==reader.origin().delivery().0,
    ensures ({
        let (ctx,key,first)=reader.origin().delivery();
        &&& reader.eligible(ctx)==cut::ready(c,reader.origin(),ctx,key,first,second)
        &&& (reader.state()==ReadStatus::Ready) == (c.received.len()==52)
        &&& c.received.len()<52 ==> !reader.eligible(ctx)
        &&& reader.eligible(ctx) ==> c.received==effects::frame(second@) && c.sent==c.received
    }),
{
    let wire=effects::frame(second@);let n=c.received.len() as int;
    assert(confined_boundary::offer::word_bytes(48)==seq![0u8,0u8,0u8,48u8]) by(compute);
    assert(native_second_wire(wire));
    assert(c.received =~= wire.take(n));
    reader.prefix_status(wire,n);
    if n==52 {
        assert(c.received =~= wire);assert(c.sent =~= wire);
        assert(reader.prefix().skip(4) =~= second@);
        assert(exists|b:[u8;48]| b@==reader.prefix().skip(4));
        assert(body48(reader.prefix()) =~= second);
    }
}

pub open spec fn transport_cut<'run,K:nk::Primitives>(
    t:&PeerTransport<'run,K>,event:Event,raw:Option<Reply>,calls:Calls,second:[u8;48])->cut::Cut {
    cut::Cut{input:event,raw,calls,sent:t.source(),received:t.peer().prefix(),
        service_ok:calls==effects::committed(second@)}
}

// A returned publication may have been refused before any host call. For a real write, its
// success bit comes from the physical call transcript, separately from worker installation.
pub proof fn observed_transport<'run,K:nk::Primitives>(
    t:&PeerTransport<'run,K>,event:Event,raw:Option<Reply>,calls:Calls,second:[u8;48])
    requires t.valid(),t.peer().armed(),t.peer().address()==t.peer().origin().delivery().0,
        interpret(event,raw).0==AnswerView::External(second@),
        interpret(event,raw).1 matches Some(PrivateView::External(ctx,first,s,_,_))
            && ctx==t.peer().address() as int+1 && first==t.peer().origin().delivery().2@ && s==second@,
        owned::legal_transfers(calls),t.source()==owned::physical_bytes(calls),
        calls.len()>0 ==> owned::flight_return(Seq::empty(),calls,t.source(),second@,48,calls==effects::committed(second@)),
    ensures ({
        let c=transport_cut(t,event,raw,calls,second);
        let (ctx,key,first)=t.peer().origin().delivery();
        &&& (calls.len()>0)==cut::route(c,second@)
        &&& c.service_ok==(calls==effects::committed(second@))
        &&& calls.len()==0 ==> c.sent.len()==0 && c.received.len()==0 && !t.peer().eligible(ctx) && !c.service_ok
        &&& t.peer().eligible(ctx)==cut::ready(c,t.peer().origin(),ctx,key,first,second)
        &&& t.peer().eligible(ctx) ==> c.sent==effects::frame(second@) && c.received==c.sent
    }),
{
    let wire=effects::frame(second@);
    let c=transport_cut(t,event,raw,calls,second);
    if calls.len()==0 {
        assert(calls =~= Seq::<Call>::empty());
        assert(!cut::route(c,second@));
        assert(confined_boundary::offer::word_bytes(48)==seq![0u8,0u8,0u8,48u8]) by(compute);
        assert(native_second_wire(wire));assert(t.peer().prefix() =~= wire.take(0));
        t.peer().prefix_status(wire,0);
    } else {
        assert(calls.skip(0) =~= calls);
        if calls.len()==1 {
            let h=confined_boundary::offer::word_bytes(48);
            assert(calls[0]==Call::Write(h,t.source(),false));assert(owned::legal_transfer(calls[0]));
            assert(t.source() =~= wire.take(t.source().len() as int));
        } else {assert(t.source() =~= wire.take(t.source().len() as int));}
        assert(t.source().is_prefix_of(wire));assert(t.peer().prefix().is_prefix_of(t.source()));
        assert(cut::route(c,second@));
        reader_at_cut(c,&t.peer(),second);
    }
}

// Ghost cut witnesses supply no execution input or keys. Complete uses only the peer's own socket.
pub fn finish_at_cut<'run,K:nk::Primitives>(reader:&mut PeerReader<'run,K>,ctx:usize,
    Ghost(c):Ghost<cut::Cut>,Ghost(second):Ghost<[u8;48]>)
    ->(out:Option<([u8;32],[u8;32],owned::ExternalClient<'run,K>)>)
    requires old(reader).valid(),old(reader).armed(),cut::route(c,second@),
        old(reader).prefix()==c.received,ctx==old(reader).address(),ctx==old(reader).origin().delivery().0,
    ensures final(reader).valid(),final(reader).prefix()==old(reader).prefix(),
        ({let p=old(reader).origin();let (_,key,first)=p.delivery();
          &&& out.is_some()==cut::ready(c,p,ctx,key,first,second)
          &&& out matches Some((sent,got,client)) ==> ({
              &&& c.received==effects::frame(second@) && c.sent==c.received
              &&& final(reader).state()==ReadStatus::Taken && !final(reader).armed()
              &&& client.ready() && client.originated() && client.address()==p.address()
              &&& client.link()==(p.start().binding(),seq![first@,second@])
              &&& sent@==client.local().send_key() && got@==client.local().receive_key()
          })
        }),
{
    proof {reader_at_cut(c,reader,second);}
    let res=reader.complete(ctx);
    proof {if res.is_some() {assert(body48(c.received) =~= second);}}
    res
}

// Both real endpoint completions agree with the same measured NK transcript under its existing
// DH agreement assumption. No caller obtains a copy of the registered initiator.
pub proof fn agree_after_delivery<'a,'b,K:nk::Primitives>(
    c:cut::Cut,second:[u8;48],eager:owned::ExternalClient<'a,K>,received:owned::ExternalClient<'b,K>,
    service:nk::Channel<K>,rx:[u8;32],tx:[u8;32],from_peer:[u8;32],to_peer:[u8;32])
    requires cut::route(c,second@),c.received==effects::frame(second@),
        cut::keys(c.input,c.raw)==Some((rx,tx)),eager.originated(),received.originated(),
        eager.local().send_key()==rx@,eager.local().receive_key()==tx@,
        received.local().send_key()==from_peer@,received.local().receive_key()==to_peer@,
        eager.address()==received.address(),eager.link()==(service.session(),service.transcript()),received.link()==eager.link(),
        issued_outputs::interpret(c.input,c.raw).1 matches Some(issued_outputs::PrivateView::External(ctx,first,s,_,_))
            && ctx==eager.address().0 as int+1 && s==second@ && service.transcript()==seq![first,s],
        nk::issued_split(service),nk::dh_agreement::<K>(),
    ensures cut::keys(c.input,c.raw)==Some((from_peer,to_peer)),
        from_peer@==service.receive_key(),to_peer@==service.send_key(),
{
    eager.agrees_with_issuer(service);received.agrees_with_issuer(service);
    assert(rx =~= from_peer);assert(tx =~= to_peer);
}

}
