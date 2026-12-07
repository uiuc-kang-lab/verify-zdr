//! Production composition from received ciphertext through the concrete model
//! to every attempted network write. Crypto and I/O primitives retain their
//! explicit contracts; this is not a computational real/ideal theorem.
use vstd::prelude::*;
use confined_boundary::{effects, composition::{Handler,Transport}, records, server, Completion};
use confined_inference::text;
use crate::Producer;

verus! {
/// A response was computed for the exact authenticated record in the actual
/// receive buffer, under the same transport that emitted its ciphertext.
pub open spec fn model_emission<T:Transport>(event:effects::Emission<T>,incoming:Seq<u8>,
    weights:Seq<f32>,shape:text::Shape,maximum:usize)->bool {
    match event {
        effects::Emission::Public{kind,bytes}=>true,
        effects::Emission::Encrypted{before,ciphertext,plaintext}=>
            before.outgoing(ciphertext,plaintext)
            && exists|n:int,request:Seq<u8>,produced:Seq<u8>,completion:Completion|
                25<=n<=incoming.len() && before.incoming(incoming.take(n))==Some(request)
                && crate::permitted_response(weights,shape,request,produced,completion,plaintext,maximum),
    }
}

/// One actual producer invocation, its permitted model result, and the sealed
/// response are all indexed by the same incoming packet.
pub open spec fn model_exchange<T:Transport>(event:effects::Emission<T>, packet:Seq<u8>,
    prior:Seq<(Seq<u8>,Seq<u8>,Completion)>, calls:Seq<(Seq<u8>,Seq<u8>,Completion)>,
    weights:Seq<f32>, shape:text::Shape, maximum_request:usize, maximum_response:usize)->bool {
    match event {
        effects::Emission::Public{..} => false,
        effects::Emission::Encrypted{before,ciphertext,plaintext} =>
            before.outgoing(ciphertext,plaintext)
            && exists|request:Seq<u8>, output:Seq<u8>, completion:Completion|
                before.incoming(packet)==Some(request)
                && records::request_valid(request,maximum_request)
                && calls==prior.push((request.skip(9),output,completion))
                && crate::permitted_response(weights,shape,request,output,completion,plaintext,maximum_response),
    }
}

/// The successful server read path ends in the digest of the very ciphertext
/// emitted for the model exchange. The digest alone identifies no peer.
pub open spec fn model_delivery<P:server::Primitives>(events:Seq<effects::Emission<effects::ServerTransport<P>>>,
    read_before:Seq<u8>, read_after:Seq<u8>, incoming:Seq<u8>,
    prior:Seq<(Seq<u8>,Seq<u8>,Completion)>, calls:Seq<(Seq<u8>,Seq<u8>,Completion)>,
    weights:Seq<f32>, shape:text::Shape, deployment:&[[u8;32];4], req:u32, resp:u32)->bool {
    &&& events.len()==3 && events[2] is Encrypted
    &&& exists|challenge:[u8;32], started:server::Started<P::Handshake>, n:int| {
        let t=events[2]->Encrypted_before;
        &&& 25<=n<=incoming.len()
        &&& #[trigger] server::bound::<P>(started,&challenge,deployment,req,resp)
        &&& started.encoded(events[0].bytes()) && started.session()==t.session()
        &&& t.transcript().len()==2 && t.transcript()[1]==events[1].bytes()
        &&& read_after==effects::final_input_path(read_before,challenge@,t.transcript()[0],
            #[trigger] incoming.take(n),P::digest(events[2].bytes())@)
        &&& model_exchange(events[2],incoming.take(n),prior,calls,weights,shape,req as usize,resp as usize)
    }
}

/// The Linux service calls this function with its actual concrete Producer.
/// All three permitted emissions, partial-write behavior, session binding,
/// single-invocation bound and model-response relation are checked together.
pub fn serve<I:effects::Io,P:server::Primitives,F:FnMut()->bool>(
    io:&mut I,primitives:&mut P,producer:&mut Producer<'_,F>,deployment:&[[u8;32];4],
    maximum_request:u32,maximum_response:u32,offer:&mut[u8],incoming:&mut[u8],
    request:&mut[u8],response:&mut[u8],encrypted:&mut[u8])
    ->(report:effects::Report<Result<(),effects::Error>,effects::ServerTransport<P>>)
    requires old(producer).ready(),maximum_request<=61440,maximum_response<=61440,
    ensures final(producer).ready(),
        old(producer).calls().len()<=final(producer).calls().len()<=old(producer).calls().len()+1,
        effects::permitted_trace(report.events@),
        effects::trace_of(old(io).observed(),final(io).observed(),report.events@),
        report.events@.len()<=3,
        report.events@.len()>0 ==> report.events@[0] is Public && report.events@[0]->Public_kind==effects::PublicKind::Offer,
        report.events@.len()>1 ==> report.events@[1] is Public && report.events@[1]->Public_kind==effects::PublicKind::Handshake,
        report.events@.len()>0 ==> effects::server_offer_origin::<P>(report.events@[0].bytes(),deployment,maximum_request,maximum_response),
        report.events@.len()>1 ==> exists|transport:effects::ServerTransport<P>|
            effects::server_handshake_origin::<P>(report.events@[0].bytes(),report.events@[1].bytes(),transport,
                deployment,maximum_request,maximum_response),
        report.events@.len()>2 ==> report.events@[2] is Encrypted &&
            effects::server_handshake_origin::<P>(report.events@[0].bytes(),report.events@[1].bytes(),
                report.events@[2]->Encrypted_before,deployment,maximum_request,maximum_response),
        report.result is Ok ==> model_delivery::<P>(report.events@,old(io).received(),final(io).received(),
            final(incoming)@,old(producer).calls(),final(producer).calls(),old(producer).weights(),
            old(producer).shape(),deployment,maximum_request,maximum_response),
        forall|i:int| 0<=i<report.events@.len() && report.events@[i] is Encrypted ==>
            exists|n:int| 25<=n<=final(incoming)@.len()
                && model_exchange(report.events@[i],#[trigger] final(incoming)@.take(n),
                    old(producer).calls(),final(producer).calls(),old(producer).weights(),
                    old(producer).shape(),maximum_request as usize,maximum_response as usize),
        forall|i:int| 0<=i<report.events@.len() ==> #[trigger]
            model_emission(report.events@[i],final(incoming)@,old(producer).weights(),old(producer).shape(),maximum_response as usize),
{
    let report=effects::serve(io,primitives,producer,deployment,maximum_request,maximum_response,
        offer,incoming,request,response,encrypted);
    proof {
        assert forall|i:int| 0<=i<report.events@.len() implies
            (model_emission(report.events@[i],incoming@,old(producer).weights(),old(producer).shape(),maximum_response as usize)
                && (report.events@[i] is Encrypted ==> exists|n:int| 25<=n<=incoming@.len()
                    && model_exchange(report.events@[i],#[trigger] incoming@.take(n),old(producer).calls(),
                        producer.calls(),old(producer).weights(),old(producer).shape(),
                        maximum_request as usize,maximum_response as usize))) by {
            if report.events@[i] is Encrypted {
                let (n,accepted,produced,completion)=choose|n:int,accepted:Seq<u8>,produced:Seq<u8>,completion:Completion|
                    25<=n<=incoming@.len()
                    && report.events@[i]->Encrypted_before.incoming(incoming@.take(n))==Some(accepted)
                    && confined_boundary::records::request_valid(accepted,maximum_request as usize)
                    && producer.calls()==old(producer).calls().push((accepted.subrange(9,accepted.len() as int),produced,completion))
                    && old(producer).allowed(accepted.subrange(9,accepted.len() as int),produced,completion)
                    && confined_boundary::composition::response_for(accepted,produced,completion,
                        report.events@[i]->Encrypted_plaintext,maximum_response as usize);
                assert(crate::permitted_response(old(producer).weights(),old(producer).shape(),accepted,produced,completion,
                    report.events@[i]->Encrypted_plaintext,maximum_response as usize));
                assert(report.events@[i].permitted());
                assert(model_exchange(report.events@[i],incoming@.take(n),old(producer).calls(),
                    producer.calls(),old(producer).weights(),old(producer).shape(),
                    maximum_request as usize,maximum_response as usize));
            }
        }
        if report.result is Ok {
            let event=report.events@[2];
            let t=event->Encrypted_before;
            let (challenge,started,n)=choose|challenge:[u8;32],started:server::Started<P::Handshake>,n:int| {
                &&& 25<=n<=incoming@.len()
                &&& #[trigger] server::bound::<P>(started,&challenge,deployment,maximum_request,maximum_response)
                &&& started.encoded(report.events@[0].bytes()) && started.session()==t.session()
                &&& t.transcript().len()==2 && t.transcript()[1]==report.events@[1].bytes()
                &&& io.received()==effects::final_input_path(old(io).received(),challenge@,t.transcript()[0],
                    #[trigger] incoming@.take(n),P::digest(event.bytes())@)
                &&& exists|accepted:Seq<u8>,produced:Seq<u8>,completion:Completion|
                    t.incoming(incoming@.take(n))==Some(accepted)
                    && records::request_valid(accepted,maximum_request as usize)
                    && producer.calls()==old(producer).calls().push((accepted.skip(9),produced,completion))
                    && old(producer).allowed(accepted.skip(9),produced,completion)
                    && confined_boundary::composition::response_for(accepted,produced,completion,
                        event->Encrypted_plaintext,maximum_response as usize)
            };
            let (accepted,produced,completion)=choose|accepted:Seq<u8>,produced:Seq<u8>,completion:Completion|
                t.incoming(incoming@.take(n))==Some(accepted)
                && records::request_valid(accepted,maximum_request as usize)
                && producer.calls()==old(producer).calls().push((accepted.skip(9),produced,completion))
                && old(producer).allowed(accepted.skip(9),produced,completion)
                && confined_boundary::composition::response_for(accepted,produced,completion,
                    event->Encrypted_plaintext,maximum_response as usize);
            assert(crate::permitted_response(old(producer).weights(),old(producer).shape(),accepted,
                produced,completion,event->Encrypted_plaintext,maximum_response as usize));
            assert(event.permitted());
            assert(model_exchange(event,incoming@.take(n),old(producer).calls(),producer.calls(),
                old(producer).weights(),old(producer).shape(),maximum_request as usize,maximum_response as usize));
            assert(model_delivery::<P>(report.events@,old(io).received(),io.received(),incoming@,
                old(producer).calls(),producer.calls(),old(producer).weights(),old(producer).shape(),
                deployment,maximum_request,maximum_response));
        }
    }
    report
}
}
