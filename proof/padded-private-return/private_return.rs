//! Fixed-width comparison-only return path. Held bytes belong to the functionality.
use crate::{addressed::{self, Address}, client::PaddedAwaiting, experiment as e, issued::Ready};
use confined_boundary::{composition::Handler,effects::{Hash,Io},noise_nk::Primitives};
#[cfg(verus_keep_ghost)]
use confined_boundary::{composition::{self,Transport},effects};
use alloc::vec::Vec;
use vstd::prelude::*;

verus! {
pub open spec fn dummy()->Seq<u8> {seq![2u8,0,0,0,0,0,0,0,0,0]}
pub open spec fn queued(s:e::State<()>,a:Address,m:Seq<u8>)->e::State<()> {
    let k=addressed::key(a);
    (e::Protected{used:s.0.used.insert(k),
        awaiting_receipt:s.0.awaiting_receipt.insert(k,e::Parked{owner:k,record:m}),..s.0},s.1)
}
pub struct Held<P:Primitives> {address:Address,record:Vec<u8>,frame:Vec<u8>,awaiting:PaddedAwaiting<P>,send_key:Ghost<Seq<u8>>,plaintext:Ghost<Seq<u8>>,request:Ghost<Seq<u8>>}
impl<P:Primitives> Held<P> {
    pub fn address(&self)->(a:Address) ensures a==self.owner() {self.address}
    pub closed spec fn plain(&self)->Seq<u8>{self.plaintext@}
    pub closed spec fn req(&self)->Seq<u8>{self.request@}
    pub closed spec fn client(&self)->PaddedAwaiting<P>{self.awaiting}
    pub closed spec fn wire(&self)->Seq<u8>{self.frame@}
    pub closed spec fn key(&self)->Seq<u8>{self.send_key@}
    pub closed spec fn owner(&self)->Address {self.address}
    pub closed spec fn bytes(&self)->Seq<u8>{self.record@}
}

pub fn publish<P:Primitives,H:Handler>(a:Address,ready:Ready<P>,awaiting:PaddedAwaiting<P>,h:&mut H,request_wire:&[u8],
    rx:&mut[u8],request:&mut[u8],response:&mut[u8],tx:&mut[u8],wire:&mut[u8])->(out:Option<Held<P>>)
    requires old(h).ready(),awaiting.valid(),ready.transport().session()==awaiting.transport().session(),
        ready.transport().transcript()==awaiting.transport().transcript(),
        ready.response_limit()==awaiting.approval().max_response,
    ensures out matches Some(held) ==> {
        let event=final(h).calls().last();
        &&& held.owner()==a && held.client()==awaiting && held.wire()==final(wire)@ && final(h).calls()==old(h).calls().push(event)
        &&& old(h).allowed(event.0,event.1,event.2)
        &&& held.req().subrange(9,held.req().len() as int)==event.0
        &&& composition::response_for(held.req(),event.1,event.2,held.bytes(),ready.response_limit() as usize)
        &&& final(wire).len()==ready.response_limit()+34
        &&& held.plain().len()==ready.response_limit()+14 && held.plain().subrange(4,14)==dummy()
        &&& final(wire)@.skip(4)==P::seal_model(held.key(),0,Seq::empty(),held.plain())
    },
{
    let (pending,n)=ready.process(h,request_wire,rx,request,response)?;
    let ghost req=pending.opened_record();
    let ghost send_key=pending.transport().send_key();
    let ghost cap=pending.response_limit();
    let stock=[2u8,0,0,0,0,0,0,0,0,0];
    assert(stock@ =~= dummy());
    if !crate::issued::send_response(pending,&stock,tx,wire){return None;}
    let mut bytes=Vec::new(); bytes.extend_from_slice(&response[..n]);
    let mut frame=Vec::new(); frame.extend_from_slice(wire);
    proof {
        assert(bytes@ =~= response@.take(n as int));
        assert(composition::response_for(req,h.calls().last().1,h.calls().last().2,bytes@,ready.response_limit() as usize));
    }
    let ghost p=choose|p:Seq<u8>| p.len()==crate::operations::plain(crate::operations::Kind::Response(pending.identifier()),cap)
            && p.subrange(4,4+stock@.len() as int)==stock@
            && wire@.skip(4)==#[trigger] P::seal_model(send_key,0,Seq::empty(),p);
    proof {
        assert(p.len()==cap+14 && p.subrange(4,14)==dummy());
        assert(wire@.len()==cap+34);
        assert(frame@==wire@);
    }
    Some(Held{address:a,record:bytes,frame,awaiting,send_key:Ghost(send_key),plaintext:Ghost(p),request:Ghost(req)})
}

pub fn complete<P:Primitives,I:Io,D:Hash>(held:Held<P>,a:Address,
    io:&mut I,wire:&[u8],scratch:&mut[u8],dest:&mut[u8],Ghost(s):Ghost<e::State<()>>)
    ->(out:Option<Vec<u8>>)
    requires held.client().valid(),e::coherent(s), s.0.awaiting_receipt.contains_key(addressed::key(held.owner())),
        s.0.awaiting_receipt[addressed::key(held.owner())].record==held.bytes(),
    ensures ({
        let v=addressed::poll(s,a,out.is_some());
        &&& v.0.1==s.1 && v.1==()
        &&& out.is_none() ==> v.0==s && v.2.len()==0
        &&& out matches Some(m) ==> {
            &&& a==held.owner() && wire@==held.wire() && m@==held.bytes() && v.2==seq![addressed::reply(a,m@)]
            &&& v.0.0.awaiting_receipt==s.0.awaiting_receipt.remove(addressed::key(a))
            &&& addressed::poll(v.0,a,true).2.len()==0
            &&& final(dest)@.take(10)==dummy()
            &&& final(io).observed()==old(io).observed()+effects::frame(D::digest(wire@.skip(4))@)
            &&& wire.len()==held.client().approval().max_response+34
            &&& P::open_model(held.client().transport().receive_key(),0,Seq::empty(),wire@.skip(4)).is_some()
        }
        &&& final(io).observed()!=old(io).observed()+effects::frame(D::digest(wire@.skip(4))@) ==> out.is_none()
    }),
{
    if held.address.attempt!=a.attempt || held.address.context!=a.context || held.address.socket!=a.socket || wire!=held.frame.as_slice() {return None;}
    assert(held.owner()==a);
    if held.awaiting.deliver::<I,D>(io,wire,scratch,dest)!=Some((0,10)) {return None;}
    let stock=[2u8,0,0,0,0,0,0,0,0,0];
    if dest[..10]!=stock[..] {return None;}
    assert(dest@.take(10) =~= dummy());
    proof {
        assert(wire@==held.wire());
        let v=addressed::poll(s,a,true);
        assert(s.0.awaiting_receipt.contains_key(addressed::key(a)));
        assert(s.0.awaiting_receipt[addressed::key(a)].record==held.bytes());
        assert(v.2==seq![addressed::reply(a,held.bytes())]);
        assert(!v.0.0.awaiting_receipt.contains_key(addressed::key(a)));
        assert(addressed::poll(v.0,a,true).2.len()==0);
        assert(io.observed()==old(io).observed()+effects::frame(D::digest(wire@.skip(4))@));
    }
    Some(held.record)
}

pub proof fn publication(s:e::State<()>,a:Address,m:Seq<u8>)
    requires e::coherent(s),!s.0.used.contains(addressed::key(a)),
    ensures e::coherent(queued(s,a,m)),queued(s,a,m).1==s.1,
        addressed::poll(queued(s,a,m),a,true).2==seq![addressed::reply(a,m)],
        addressed::poll(queued(s,a,m),a,false).0==queued(s,a,m),
        addressed::poll(queued(s,a,m),a,false).2.len()==0,
{}

pub proof fn differing_body(s:e::State<()>,a:Address,body:Seq<u8>)
    requires e::coherent(s),!s.0.used.contains(addressed::key(a)),body.len()>0,
    ensures ({
        let m=dummy()+body; let t=queued(s,a,m);
        &&& t.1==s.1 && m!=dummy()
        &&& addressed::poll(t,a,true).2==seq![addressed::reply(a,m)]
        &&& addressed::poll(t,a,true).2!=seq![addressed::reply(a,dummy())]
    }),
{
    publication(s,a,dummy()+body);
    assert((dummy()+body).len()>dummy().len());
    assert(addressed::reply(a,dummy()+body)!=addressed::reply(a,dummy()));
    assert(seq![addressed::reply(a,dummy()+body)][0]!=seq![addressed::reply(a,dummy())][0]);

}
}

verus! {
/// Single published order in an initially empty comparison functionality.
pub fn complete_fresh<P:Primitives,I:Io,D:Hash>(held:Held<P>,a:Address,io:&mut I,wire:&[u8],
    scratch:&mut[u8],dest:&mut[u8])->(out:Option<Vec<u8>>)
    requires held.client().valid(),
    ensures out matches Some(m) ==> held.bytes()==m@ && a==held.owner() && wire@==held.wire()
        && final(dest)@.take(10)==dummy() && final(io).observed()==old(io).observed()+effects::frame(D::digest(wire@.skip(4))@),
        ({
            let s=queued(e::fresh(()),held.owner(),held.bytes());
            let v=addressed::poll(s,a,out.is_some());
            &&& s.1.dom().is_empty() && v.0.1==s.1
            &&& v.2==match out {Some(m)=>seq![addressed::reply(a,m@)],None=>Seq::empty()}
            &&& (out.is_none() ==> v.0==s)
        }),
{
    proof {publication(e::fresh(()),held.owner(),held.bytes());}
    complete::<P,I,D>(held,a,io,wire,scratch,dest,Ghost(queued(e::fresh(()),held.owner(),held.bytes())))
}
}
