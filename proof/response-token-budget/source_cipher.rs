//! Construct the issued response from an enrolled, live responder pair.
use crate::source_publication;
use confined_boundary::offer;
use ideal_port_boundary::{noise_nk::Primitives,source_transport_handoff::{Pair,Phase}};
#[cfg(verus_keep_ghost)]
use ideal_port_boundary::source_transport_handoff::primitive_laws;
use issued_inputs::{Fields,Submission};
use issued_outputs::Reply;
use query_driver::{Address,Input};
use std::rc::Rc;
use vstd::prelude::*;

verus! {

/// One invocation routes the original, addressed operand to the pair's
/// responder send and returns its ciphertext in the checked response frame.
pub fn respond<P:Primitives>(pair:&mut Pair<P>,context:usize,input:&Submission<'_>)->(reply:Option<Reply>)
    requires old(pair).valid(),old(pair).stage()==Phase::Response,
    ensures final(pair).valid(),final(pair).stable_keys(old(pair)),
        reply.is_some()==(input.event().value matches issued_inputs::Value::Send(m,false,0)
            && source_publication::addressed((input.event(),reply),context,m) && m.len()<=65519),
        reply.is_none() ==> *final(pair)==*old(pair),
        reply matches Some(Reply::Response(_,ct,_)) ==> ({
            let m=input.event().value->Send_0;
            &&& final(pair).stage()==Phase::ResponseOnWire
            &&& final(pair).on_wire()==Some((m,ct@))
            &&& source_publication::published_length(Some((input.event(),reply)),context,m)==Some(m.len()+16)
        }),
        reply.is_some() ==> reply.unwrap() is Response,
{
    proof {input.describes();}
    let operand=match (input.port,input.address,input.fields) {
        (Input::ResponderSend,Address::Message(c,1,1),Fields::Send(m,false,0))
            if c==context as u128+1=>m,
        _=>return None,
    };
    let ct=pair.send(operand)?;
    let mut frame=vec![0u8;4];
    offer::write_word(&mut frame,0,ct.len() as u32);
    let ghost header=frame@;
    frame.extend_from_slice(ct.as_slice());
    assert(frame@.skip(4) =~= ct@);
    assert(frame@.take(4) =~= header);
    Some(Reply::Response(0,Rc::new(ct),frame))
}

/// Execute both directions on a single handshake pair. The request received
/// by the responder and the response received by the client are returned
/// alongside the original raw-game reply.
pub fn exchange<P:Primitives>(pair:&mut Pair<P>,context:usize,request:&[u8],input:&Submission<'_>)
    ->(out:(Vec<u8>,Reply,Vec<u8>))
    requires old(pair).valid(),old(pair).stage()==Phase::Request,primitive_laws::<P>(),
        request.len()<=65519,input.event().value matches issued_inputs::Value::Send(m,false,0)
            && source_publication::addressed((input.event(),None),context,m) && m.len()<=65519,
    ensures final(pair).valid(),final(pair).stable_keys(old(pair)),final(pair).stage()==Phase::Done,
        out.0@==request@,out.2@==input.event().value->Send_0,
        out.1 is Response,
        P::open_model(old(pair).server().send_key(),0,Seq::empty(),out.1->Response_1@)==Some(out.2@),
        source_publication::published_length(Some((input.event(),Some(out.1))),context,out.2@)==Some(out.2@.len()+16),
{
    let request_cipher=pair.send(request).unwrap();
    let received=pair.open(&request_cipher).unwrap();
    let reply=respond(pair,context,input).unwrap();
    let ct=match &reply {Reply::Response(_,ct,_)=>ct,_=>unreachable!()};
    let opened=pair.open(ct.as_slice()).unwrap();
    (received,reply,opened)
}

}
