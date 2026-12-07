//! Verification-only composition of the real client driver with a matching
//! responder send. CryptoVerif supplies the event correspondence in its game.
use vstd::prelude::*;
use confined_boundary::{client, composition::Transport, effects::{self, Emission, Hash},
    handshake, policy, server, composition::Handler, transcript::{self, ClientRun}, Completion};
use confined_inference::text;
use crate::service::model_exchange;

verus! {

/// Projection of the receipt-origin game's shared event fields onto a source send
/// and receive. A matching digest by itself cannot supply this witness.
pub open spec fn matching_send<C:Transport,S:Transport>(client:C,server:Emission<S>,
    received:Seq<u8>,opened:Seq<u8>)->bool {
    match server {
        Emission::Public{..}=>false,
        Emission::Encrypted{before,ciphertext,plaintext}=>handshake::matching(client,before)
            && ciphertext==received && plaintext==opened,
    }
}

pub struct ModelSend<S:Transport> {
    pub event:Emission<S>, pub input:Seq<u8>,
    pub prior:Seq<(Seq<u8>,Seq<u8>,Completion)>, pub calls:Seq<(Seq<u8>,Seq<u8>,Completion)>,
    pub weights:Seq<f32>, pub shape:text::Shape, pub request_limit:usize, pub response_limit:usize,
}
impl<S:Transport> ModelSend<S> {
    pub open spec fn valid(self)->bool {
        model_exchange(self.event,self.input,self.prior,self.calls,self.weights,self.shape,
            self.request_limit,self.response_limit)
    }
}

pub open spec fn receipt_for_model<P:client::Primitives,D:Hash,S:Transport>(
    audit:ClientRun<effects::ClientTransport<P>>,send:ModelSend<S>,read_before:Seq<u8>,read_after:Seq<u8>,
    offer:Seq<u8>,expected:policy::Policy,nonce:&[u8;32],id:&[u8;8],incoming:Seq<u8>,plaintext:Seq<u8>)->bool {
    match audit.request {
        Some(r) => r.events.len()==2 ==> {
            let t=audit.approved.unwrap().transport();
            let opened=plaintext.take(r.received.len() as int-16);
            &&& audit.approved is Some && audit.approved.unwrap().valid()
            &&& r.valid::<D>() && r.events[1] is Public && r.events[1]->Public_kind==effects::PublicKind::Receipt
            &&& r.events[1].bytes()==D::digest(r.received)@
            &&& transcript::receipt_wire::<P>(read_before,read_after,offer,
                expected,nonce,audit.approved.unwrap(),r.received)
            &&& r.received==incoming.take(r.received.len() as int)
            &&& confined_boundary::records::response_valid(opened,id@,audit.approved.unwrap().approval().max_response as usize)
            &&& matching_send(t,send.event,r.received,opened) ==> {
                &&& r.events[1].bytes()==D::digest(send.event.bytes())@
                &&& exists|accepted:Seq<u8>,produced:Seq<u8>,completion:Completion|
                    send.event->Encrypted_before.incoming(send.input)==Some(accepted)
                    && send.calls==send.prior.push((accepted.skip(9),produced,completion))
                    && crate::permitted_response(send.weights,send.shape,accepted,produced,completion,
                        opened,send.response_limit)
            }
        },
        None=>true,
    }
}

/// Run approval, the real request, and the receipt write. On a receipt attempt,
/// the matching responder packet determines the invocation and model result
/// for the client's actual opened bytes, even if its receipt write was partial.
pub fn checked_model_receipt<I:effects::Io,P:client::Primitives,D:Hash,S:Transport>(
    io:&mut I,primitives:&mut P,expected:policy::Policy,nonce:&[u8;32],offer:&mut[u8],
    id:&[u8;8],body:&[u8],record:&mut[u8],encrypted:&mut[u8],incoming:&mut[u8],plaintext:&mut[u8],
    Ghost(send):Ghost<ModelSend<S>>)->(audit:Ghost<ClientRun<effects::ClientTransport<P>>>)
    requires send.valid(),
    ensures receipt_for_model::<P,D,S>(audit@,send,old(io).received(),final(io).received(),
        final(offer)@,expected,nonce,id,final(incoming)@,final(plaintext)@),
{
    let audit=transcript::checked_client_attempt::<I,P,D>(io,primitives,expected,nonce,offer,id,body,
        record,encrypted,incoming,plaintext);
    proof {
        if let Some(r)=audit@.request {
            if r.events.len()==2 {
                let n=choose|n:int| 26<=n<=incoming@.len() && r.received==#[trigger] incoming@.take(n)
                    && confined_boundary::records::response_valid(plaintext@.take(n-16),id@,
                        audit@.approved.unwrap().approval().max_response as usize)
                    && exists|before:effects::ClientTransport<P>| before.session()==audit@.approved.unwrap().transport().session()
                        && before.transcript()==audit@.approved.unwrap().transport().transcript()
                        && #[trigger] before.incoming(r.received)==Some(plaintext@.take(n-16));
                assert(r.received.len()==n);
            }
        }
    }
    audit
}


/// Run both endpoint operations on the supplied I/O streams. No model-output
/// predicate is required from the caller. The matching send/receive fields in
/// receipt_for_model identify which server send the client's receipt concerns.
pub fn checked_endpoint_pair<SI:effects::Io,SP:server::Primitives,F:FnMut()->bool,
    CI:effects::Io,CP:client::Primitives,D:Hash>(
    server_io:&mut SI,sp:&mut SP,producer:&mut crate::Producer<'_,F>,deployment:&[[u8;32];4],
    req:u32,resp:u32,offer_out:&mut[u8],packet_in:&mut[u8],request_buf:&mut[u8],
    response_buf:&mut[u8],packet_out:&mut[u8],
    client_io:&mut CI,cp:&mut CP,expected:policy::Policy,nonce:&[u8;32],offer_in:&mut[u8],id:&[u8;8],
    body:&[u8],record:&mut[u8],encrypted:&mut[u8],incoming:&mut[u8],plaintext:&mut[u8])
    ->(result:(Result<(),effects::Error>,
        Ghost<Option<(ModelSend<effects::ServerTransport<SP>>,ClientRun<effects::ClientTransport<CP>>)>>))
    requires old(producer).ready(), req<=61440, resp<=61440,
    ensures final(producer).ready(), (result.0 is Ok)==(result.1@ is Some),
        match result.1@ {
            Some((send,audit))=> {
                &&& send.valid() && send.prior==old(producer).calls() && send.calls==final(producer).calls()
                &&& send.weights==old(producer).weights() && send.shape==old(producer).shape()
                &&& send.request_limit==req && send.response_limit==resp
                &&& send.event is Encrypted && send.input==final(packet_in)@.take(send.input.len() as int)
                &&& exists|challenge:[u8;32],started:server::Started<SP::Handshake>|
                    #[trigger] server::bound::<SP>(started,&challenge,deployment,req,resp)
                    && started.session()==send.event->Encrypted_before.session()
                    && final(server_io).received()==effects::final_input_path(old(server_io).received(),
                        challenge@,send.event->Encrypted_before.transcript()[0],send.input,SP::digest(send.event.bytes())@)
                &&& receipt_for_model::<CP,D,effects::ServerTransport<SP>>(audit,send,old(client_io).received(),
                    final(client_io).received(),final(offer_in)@,expected,nonce,id,final(incoming)@,final(plaintext)@)
            },
            None=>final(client_io).received()==old(client_io).received()
                && final(client_io).observed()==old(client_io).observed(),
        },
{
    let report=crate::service::serve(server_io,sp,producer,deployment,req,resp,offer_out,packet_in,
        request_buf,response_buf,packet_out);
    if let Err(e)=report.result { return (Err(e),Ghost(None)); }
    let ghost event=report.events@[2];
    let ghost t=event->Encrypted_before;
    let ghost (challenge,started,n)=choose|challenge:[u8;32],started:server::Started<SP::Handshake>,n:int| {
        &&& 25<=n<=packet_in@.len()
        &&& #[trigger] server::bound::<SP>(started,&challenge,deployment,req,resp)
        &&& started.encoded(report.events@[0].bytes()) && started.session()==t.session()
        &&& t.transcript().len()==2 && t.transcript()[1]==report.events@[1].bytes()
        &&& server_io.received()==effects::final_input_path(old(server_io).received(),challenge@,t.transcript()[0],
            #[trigger] packet_in@.take(n),SP::digest(event.bytes())@)
        &&& model_exchange(event,packet_in@.take(n),old(producer).calls(),producer.calls(),
            old(producer).weights(),old(producer).shape(),req as usize,resp as usize)
    };
    let ghost send=ModelSend {event,input:packet_in@.take(n),prior:old(producer).calls(),calls:producer.calls(),
        weights:old(producer).weights(),shape:old(producer).shape(),request_limit:req as usize,response_limit:resp as usize};
    proof { assert(send.input.len()==n); }
    let audit=checked_model_receipt::<CI,CP,D,effects::ServerTransport<SP>>(client_io,cp,expected,nonce,
        offer_in,id,body,record,encrypted,incoming,plaintext,Ghost(send));
    (Ok(()),Ghost(Some((send,audit@))))
}
}
