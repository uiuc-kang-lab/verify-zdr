//! Comparison-side protected submission for the zero-ID stock application.
use alloc::{vec,vec::Vec};
use crate::{addressed::Address,client::{Established,PaddedAwaiting}};
use confined_boundary::{noise_nk::{Channel,Primitives},records};
#[cfg(verus_keep_ghost)]
use confined_boundary::{composition::Transport,packet_game as packet};
use vstd::prelude::*;

verus! {
pub open spec fn id()->Seq<u8> {seq![0u8,0,0,0,0,0,0,0]}
pub open spec fn empty_prompt()->Seq<u8> {seq![90u8,78,82,49,0,0,0,1]}

pub open spec fn formatted(p:Seq<u8>,m:Seq<u8>,cap:u32)->bool {
    &&& p.len()==cap+13 && p[0]==0 && p[1]==0 && 256*(p[2] as int)+p[3] as int==m.len()
    &&& p.subrange(4,4+m.len() as int)==m
    &&& forall|i:int| 4+m.len()<=i<p.len() ==> #[trigger] p[i]==0
}
pub open spec fn public_plain(cap:u32)->Seq<u8> {
    crate::stock_submission::stock::public_operand(crate::stock_submission::Direction::Initiator,cap)
}

pub struct Submitted<P:Primitives> {
    address:Address,
    original:Vec<u8>,
    frame:Vec<u8>,
    awaiting:PaddedAwaiting<P>,
}
impl<P:Primitives> Submitted<P> {
    pub closed spec fn owner(&self)->Address {self.address}
    pub closed spec fn input(&self)->Seq<u8> {self.original@}
    pub closed spec fn frame(&self)->Seq<u8> {self.frame@}
    pub closed spec fn client(&self)->PaddedAwaiting<P> {self.awaiting}
    pub fn wire(&self)->(bytes:&[u8]) ensures bytes@==self.frame() {self.frame.as_slice()}
}

pub fn submit<P:Primitives>(address:Address,client:Established<Channel<P>>,body:&[u8])->(out:Option<Submitted<P>>)
    requires client.valid(),
    ensures out matches Some(s) ==> {
        &&& s.owner()==address && s.input()==packet::request(id(),body@)
        &&& records::inference_request_valid(body@,16384,256)
        &&& records::request_valid(s.input(),client.approval().max_request as usize)
        &&& s.client().valid() && s.client().approval()==client.approval()
        &&& s.client().transport().session()==client.transport().session()
        &&& s.client().transport().transcript()==client.transport().transcript()
        &&& s.client().request_record()==packet::request(id(),empty_prompt()) && s.client().request_id()==id()
        &&& s.client().transport().sent()[0]==public_plain(client.approval().max_request)
        &&& s.frame()==packet::packet_frame(P::seal_model(client.transport().send_key(),0,Seq::empty(),public_plain(client.approval().max_request)))
        &&& s.frame().len()==client.approval().max_request+33
        &&& s.frame().skip(4)==P::seal_model(client.transport().send_key(),0,Seq::empty(),s.client().transport().sent()[0])
    },
{
    let (limit,_)=client.limits();
    let cap=limit as usize;
    if body.len()>cap || records::inference_tokens(body,16384,256).is_none() {return None;}
    let zero=[0u8;8];
    let stock=[90u8,78,82,49,0,0,0,1];
    assert(zero@ =~= id()); assert(stock@ =~= empty_prompt());
    let mut record=vec![0u8;cap+9];
    let mut scratch=vec![0u8;cap+13];
    let mut frame=vec![0u8;cap+33];
    let awaiting=client.padded_send(&zero,&stock,&mut record,&mut scratch,&mut frame)?;
    proof {
        let p=awaiting.transport().sent()[0];
        let m=packet::request(id(),empty_prompt());
        assert(m.len()==17);
        assert(p[2]==0 && p[3]==17);
        assert forall|i:int| 0<=i<p.len() implies p[i]==#[trigger] public_plain(limit)[i] by {
            if 4<=i<21 {assert(p.subrange(4,21)[i-4]==m[i-4]);}
        }
        assert(p =~= public_plain(limit));
    }
    let mut original=vec![1u8]; original.extend_from_slice(&zero); original.extend_from_slice(body);
    proof {assert(original@ =~= packet::request(id(),body@));}
    Some(Submitted{address,original,frame,awaiting})
}
}

use crate::{issued::Ready, private_return::{self,Held},operations};
use confined_boundary::composition::Handler;
#[cfg(verus_keep_ghost)]
use confined_boundary::composition;

verus! {
impl<P:Primitives> Submitted<P> {
    /// Consume the captured order. The caller supplies neither a replacement
    /// original body, request frame, awaiting client, nor a second address.
    pub fn publish<H:Handler>(self,ready:Ready<P>,h:&mut H,rx:&mut[u8],opened:&mut[u8],
        response:&mut[u8],tx:&mut[u8],wire:&mut[u8])->(out:Option<Held<P>>)
        requires old(h).ready(),self.client().valid(),
            ready.transport().session()==self.client().transport().session(),
            ready.transport().transcript()==self.client().transport().transcript(),
            ready.request_limit()==16392,ready.response_limit()==61440,self.client().approval().max_response==61440,
        ensures operations::zero(final(response)@) && operations::zero(final(opened)@) && operations::zero(final(rx)@),
            out.is_none() ==> operations::zero(final(wire)@),
            final(h).calls()!=old(h).calls() ==> {
                let p=P::open_model(ready.transport().receive_key(),0,Seq::empty(),self.frame().skip(4));
                &&& p==Some(public_plain(16392)) && p.unwrap().subrange(4,21)==packet::request(id(),empty_prompt())
                &&& final(h).calls()==old(h).calls().push(final(h).calls().last())
                &&& final(h).calls().last().0==self.input().skip(9)
            },
            out matches Some(held) ==> {
                let event=final(h).calls().last();
                &&& held.owner()==self.owner() && held.client()==self.client()
                &&& held.wire()==final(wire)@ && held.req()==self.input()
                &&& old(h).allowed(event.0,event.1,event.2) && event.0==self.input().skip(9)
                &&& composition::response_for(self.input(),event.1,event.2,held.bytes(),61440)
                &&& final(wire).len()==61474 && held.plain().len()==61454 && held.plain().subrange(4,14)==private_return::dummy()
                &&& final(wire)@.skip(4)==P::seal_model(held.key(),0,Seq::empty(),held.plain())
            },
    {
        let mut original=self.original;
        let result=private_return::private_request::publish(self.address,ready,self.awaiting,h,&original,&self.frame,
            rx,opened,response,tx,wire);
        confined_boundary::composition::clear(original.as_mut_slice());
        result
    }
}
}
