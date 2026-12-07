//! Protected original request and fixed stock operands on the comparison channel.
use super::*;
use confined_boundary::{composition as cp,records,Gate,RequestDisposition};
use crate::{issued,operations};
#[cfg(verus_keep_ghost)]
use confined_boundary::packet_game as packet;
#[cfg(verus_keep_ghost)]
use crate::stock_submission::{Direction,stock};

verus! {
pub open spec fn stock_body()->Seq<u8>{seq![90u8,78,82,49,0,0,0,1]}
pub open spec fn stock_request()->Seq<u8>{packet::request(seq![0u8,0,0,0,0,0,0,0],stock_body())}

pub fn publish<P:Primitives,H:Handler>(a:Address,ready:Ready<P>,awaiting:PaddedAwaiting<P>,
    h:&mut H,original:&[u8],request_wire:&[u8],rx:&mut[u8],request:&mut[u8],
    response:&mut[u8],tx:&mut[u8],wire:&mut[u8])->(out:Option<Held<P>>)
    requires old(h).ready(),awaiting.valid(),ready.transport().session()==awaiting.transport().session(),
        ready.transport().transcript()==awaiting.transport().transcript(),
        ready.request_limit()==16392,ready.response_limit()==61440,awaiting.approval().max_response==61440,
    ensures operations::zero(final(response)@),operations::zero(final(request)@),operations::zero(final(rx)@),
        out.is_none() ==> operations::zero(final(wire)@),
        final(h).calls()!=old(h).calls() ==> {
            let p=P::open_model(ready.transport().receive_key(),0,Seq::empty(),request_wire@.skip(4));
            &&& p==Some(stock::public_operand(Direction::Initiator,16392))
            &&& p.unwrap().subrange(4,21)==stock_request()
            &&& records::request_valid(original@,16392) && original@.subrange(1,9)==seq![0u8,0,0,0,0,0,0,0]
            &&& final(h).calls()==old(h).calls().push(final(h).calls().last())
            &&& final(h).calls().last().0==original@.skip(9)
        },
        out matches Some(held) ==> {
            let event=final(h).calls().last();
            &&& held.owner()==a && held.client()==awaiting && held.req()==original@ && held.wire()==final(wire)@
            &&& final(h).calls()==old(h).calls().push(event) && old(h).allowed(event.0,event.1,event.2)
            &&& event.0==original@.skip(9) && cp::response_for(original@,event.1,event.2,held.bytes(),61440)
            &&& held.plain().len()==61454 && held.plain().subrange(4,14)==dummy()
            &&& final(wire).len()==61474 && final(wire)@.skip(4)==P::seal_model(held.key(),0,Seq::empty(),held.plain())
        },
{
    cp::clear(wire);cp::clear(tx);cp::clear(response);cp::clear(request);cp::clear(rx);
    if !records::validate_request(original,16392) || original[1..9]!=[0u8;8][..] || response.len()!=61450 {return None;}
    assert(original@.subrange(1,9) =~= seq![0u8,0,0,0,0,0,0,0]);
    let (pending,n)=issued::open_request(ready,request_wire,rx,request)?;
    let stock=[1u8,0,0,0,0,0,0,0,0,90,78,82,49,0,0,0,1];
    if request[..n]!=stock[..] {cp::clear(request);return None;}
    proof {assert(stock@ =~= stock_request());assert(pending.opened_record()==stock_request());}
    proof {
        let p=pending.transport().received().last();
        assert(p[2]==0 && p[3]==17);
        assert forall|i:int| 0<=i<p.len() implies
            p[i]==stock::public_operand(Direction::Initiator,16392)[i] by {
            if 4<=i<21 {assert(p.subrange(4,21)[i-4]==stock_request()[i-4]);}
        }
        assert(p =~= stock::public_operand(Direction::Initiator,16392));
    }
    cp::clear(request);
    let mut gate=Gate::new();
    let admitted=gate.admit(RequestDisposition::DecryptedAndWellFormed);
    let entered=gate.enter_handler();
    assert(admitted && entered);
    let result=h.invoke(&original[9..],&mut response[10..]);
    let ghost produced=response@.skip(10);
    let len=cp::encode_response(&mut gate,response,original,result);
    proof {
        assert(h.calls().last()==(original@.skip(9),produced,result));
        assert(cp::response_for(original@,produced,result,response@.take(len as int),61440));
    }
    let ghost send_key=pending.transport().send_key();
    let empty=[2u8,0,0,0,0,0,0,0,0,0];
    if !issued::send_response(pending,&empty,tx,wire) {cp::clear(response);return None;}
    let ghost p=choose|p:Seq<u8>| p.len()==operations::plain(operations::Kind::Response(pending.identifier()),61440)
        && p.subrange(4,4+empty@.len() as int)==empty@
        && wire@.skip(4)==#[trigger] P::seal_model(send_key,0,Seq::empty(),p);
    proof {assert(empty@ =~= dummy());assert(p.len()==61454 && p.subrange(4,14)==dummy());}
    let mut bytes=Vec::new();bytes.extend_from_slice(&response[..len]);
    assert(bytes@ =~= response@.take(len as int));
    cp::clear(response);
    let mut frame=Vec::new();frame.extend_from_slice(wire);
    Some(Held{address:a,record:bytes,frame,awaiting,send_key:Ghost(send_key),plaintext:Ghost(p),request:Ghost(original@)})
}
}
