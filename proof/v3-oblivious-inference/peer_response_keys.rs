//! Directional response keys from the accepted offer and two recorded Noise flights.
use date_boundary::{client, effects, handshake::{Crypto,Endpoint}, noise_nk::{self,Channel,Handshake,Primitives},
    policy,server};
#[cfg(verus_keep_ghost)]
use date_boundary::composition::Transport;
use crate::{response_exchange as exchange,response_preparation as response,isolated_qwen as qwen,
    read_authenticated_body as reader};
use confined_inference::{decoder::Decoder,native_float,qwen3,v3_prompt,v3_wire};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
pub open spec fn paired<P:Primitives>(client:Channel<P>,server:Channel<P>)->bool {
    &&& client.session()==server.session() && client.transcript()==server.transcript()
    &&& client.send_key()==server.receive_key() && client.receive_key()==server.send_key()
}

// The server reads first_received. The client separately reads second_received.
// The two completions and their possible failures are independent.
pub fn complete<P:Primitives,C:client::Primitives<Handshake=Handshake<P>>,
    S:server::Primitives<Handshake=Handshake<P>>>(
    accepted:client::Accepted<Handshake<P>>,started:server::Started<Handshake<P>>,
    first_received:&[u8],second_emitted:&mut[u8;48],second_received:&[u8],nonce:&[u8;32],
    Ghost(expected):Ghost<policy::Policy>,Ghost(offer):Ghost<Seq<u8>>,Ghost(first_emitted):Ghost<Seq<u8>>,
    Ghost(limits):Ghost<(u32,u32)>)
    ->(out:(Option<client::Established<Channel<P>>>,Option<(Channel<P>,u32,u32)>))
    requires accepted.valid(),started.valid(),client::accepted::<C>(expected,offer,nonce,accepted,first_emitted),
        server::bound::<S>(started,nonce,expected.deployment,limits.0,limits.1), started.encoded(offer),
        ({
            let deployment=date_boundary::preimage::deployment_input(expected.deployment);
            let binding=date_boundary::preimage::binding_input(nonce,&started.session().key,&S::digest(deployment));
            C::digest(deployment)==S::digest(deployment) && C::digest(binding)==S::digest(binding)
        }),
    ensures out.0 matches Some(c) ==> {
            &&& c.valid() && c.transport().endpoint()==Endpoint::Client && c.transport().session()==accepted.session()
            &&& c.transport().transcript()==seq![first_emitted,second_received@]
            &&& !c.transport().failed() && !c.transport().send_used() && !c.transport().receive_used()
            &&& c.approval().max_request==limits.0 && c.approval().max_response==limits.1
        },
        out.1 matches Some((s,q,r)) ==> {
            &&& noise_nk::issued_split(s) && s.endpoint()==Endpoint::Server && s.session()==started.session()
            &&& s.transcript()==seq![first_received@,final(second_emitted)@]
            &&& !s.failed() && !s.send_used() && !s.receive_used() && (q,r)==limits
        },
        out.0.is_some() && out.1.is_some() && first_received@==first_emitted
            && second_received@==final(second_emitted)@ && noise_nk::dh_agreement::<P>() ==>
                paired(out.0.unwrap().transport(),out.1.unwrap().0),
{
    let server=started.finish(first_received,second_emitted);
    let client=accepted.finish(second_received);
    proof {
        client::accepted_binding::<C>(expected,offer,nonce,accepted,first_emitted);
        server::offered_binding::<S>(started,nonce,expected.deployment,limits.0,limits.1,offer);
        let ghost completed=client;
        if let Some(c)=completed {c.endpoint_binding();}
        let ghost outcomes=(client,server);
        if let (Some(c),Some((s,_,_)))=outcomes {
            if first_received@==first_emitted && second_received@==second_emitted@ && noise_nk::dh_agreement::<P>() {
                assert(accepted.session().key==started.session().key);
                client::approved_noise_inputs::<C>(expected,offer,nonce,accepted,first_emitted);
                accepted.state().registered_reply_keys(s,second_received@);
            }
        }
    }
    (client,server)
}

// Sending the request consumes the client send nonce and preserves its receive
// key. Keep the emitted request frame tied to the enrolled server's receive key.
pub fn send<P:Primitives,I:effects::Io>(client:client::Established<Channel<P>>,io:&mut I,
    id:&[u8;8],body:&[u8],original:&mut[u8],scratch:&mut[u8],wire:&mut[u8],Ghost(server):Ghost<Channel<P>>)
    ->(r:Result<client::PaddedAwaiting<P>,effects::Error>)
    requires client.valid(),paired(client.transport(),server),
    ensures r matches Ok(next) ==> {
        let req=date_boundary::packet_game::request(id@,body@);
        let m=date_boundary::operations::request_plain(req,client.approval().max_request);
        &&& next.valid() && next.request_record()==req && next.transport().receive_key()==server.send_key()
        &&& next.transport().session()==server.session() && next.transport().transcript()==server.transcript()
        &&& final(io).observed()==old(io).observed()+final(wire)@
        &&& final(wire)@==effects::frame(P::seal_model(server.receive_key(),0,Seq::empty(),m))
    },
{
    client.send_framed_request(io,id,body,original,scratch,wire)
}

// Apply primitive correctness solely to this emitted operand under the server
// key. No axiom asserting what the client's open returns is necessary.
pub proof fn reply_opens<P:Primitives>(server:Channel<P>,client:client::PaddedAwaiting<P>,
    request:Seq<u8>,body:Seq<u8>,frame:Seq<u8>)
    requires client.transport().receive_key()==server.send_key(),frame==exchange::reply(server,request,body),
        ({
            let m=response::plain(request,body);
            let k=server.send_key();
            P::open_model(k,0,Seq::empty(),P::seal_model(k,0,Seq::empty(),m))==Some(m)
        }),
    ensures P::open_model(client.transport().receive_key(),0,Seq::empty(),frame.skip(4))==Some(response::plain(request,body)),
{
    let m=response::plain(request,body);
    let cipher=P::seal_model(server.send_key(),0,Seq::empty(),m);
    assert(effects::frame(cipher).skip(4) =~= cipher);
}
// Run the existing exchange on its two streams. Only actual completion of the
// client frame-read and the primitive law for this one packet join the bodies.
#[verifier::rlimit(40)]
pub fn paired_exchange<P:Primitives,S:effects::Io,C:effects::Io,D:effects::Hash,F:FnMut()->bool>(
    server:&mut Channel<P>,peer:&mut S,local:&mut C,awaiting:client::PaddedAwaiting<P>,
    rx:&mut[u8],scratch:&mut[u8],dest:&mut[u8],decoder:&mut Decoder,logits:&mut[f32],cancelled:&mut F,
    tx:&mut[u8;30],sealed:&mut[u8;50],received:&mut[u8;50],opening:&mut[u8],output:&mut[u8],
    Ghost(session):Ghost<(date_boundary::handshake::Session,Seq<Seq<u8>>)>,Ghost(id):Ghost<Seq<u8>>,
    Ghost(user):Ghost<Seq<u8>>,Ghost(sent):Ghost<Seq<u8>>)->(r:exchange::Result)
    requires awaiting.valid(),awaiting.transport().receive_key()==old(server).send_key(),
        native_float::native_model(),old(decoder).valid(),old(decoder).limit()>=v3_prompt::PREFILL_SLOTS+2,
        old(logits).len()==qwen3::VOCAB,forall|f:F| f.requires(()),
    ensures exchange::attributed(*old(server),awaiting,session,id,user,old(server).receive_key(),sent,
        (old(rx)@.len(),old(scratch)@.len(),old(dest)@.len()),old(peer).received(),r.inbound@) ==> ({
            let req=awaiting.request_record();
            let body=qwen::evaluator(old(decoder).model_weights())(user,r.evaluated.unwrap().1);
            let plain=response::plain(req,body);
            let key=old(server).send_key();
            let cipher=P::seal_model(key,0,Seq::empty(),plain);
            &&& r.evaluated.is_some() && r.evaluated.unwrap().0
            &&& final(sealed)@==effects::frame(cipher)
            &&& final(local).received()==old(local).received()+final(sealed)@
                && P::open_model(key,0,Seq::empty(),cipher)==Some(plain) ==> ({
                &&& reader::candidate(r.client,final(output)@)==if r.client is Delivered {Some(body)} else {None}
                &&& r.client is Delivered ==> final(local).observed()==old(local).observed()+effects::frame(D::digest(cipher)@)
            })
        }),
{
    hide(exchange::attributed);
    hide(qwen::evaluator);
    hide(response::plain);
    hide(reader::candidate);
    let ghost key=server.receive_key();
    let r=exchange::exchange::<P,S,C,D,F>(server,peer,local,awaiting,rx,scratch,dest,decoder,logits,
        cancelled,tx,sealed,received,opening,output,Ghost(session),Ghost(id),Ghost(user),Ghost(key),Ghost(sent));
    proof {
        if exchange::attributed(*old(server),awaiting,session,id,user,key,sent,
            (old(rx)@.len(),old(scratch)@.len(),old(dest)@.len()),old(peer).received(),r.inbound@) {
            let req=awaiting.request_record();
            let body=qwen::evaluator(old(decoder).model_weights())(user,r.evaluated.unwrap().1);
            let plain=response::plain(req,body);
            let k=old(server).send_key();
            let cipher=P::seal_model(k,0,Seq::empty(),plain);
            assert(sealed@==exchange::reply(*old(server),req,body));
            assert(sealed@==effects::frame(cipher));
            assert(effects::frame(cipher).skip(4) =~= cipher);
            assert(effects::frame(sealed@.skip(4))==sealed@);
            if P::open_model(k,0,Seq::empty(),cipher)==Some(plain) {
                reply_opens::<P>(*old(server),awaiting,req,body,sealed@);
            }
        }
    }
    r
}

// The ordinary client prepares this prompt itself. Successful I/O supplies the
// frame and the enrollment witness consumed by the server's strict reader.
pub fn send_enrolled_prompt<P:Primitives,I:effects::Io>(session:client::Established<Channel<P>>,io:&mut I,id:&[u8;8],
    user:&str,original:&mut[u8],scratch:&mut[u8],frame:&mut[u8],Ghost(peer):Ghost<Channel<P>>)
    ->(out:Option<Result<client::PaddedAwaiting<P>,effects::Error>>)
    requires session.valid(),qwen::tables(),paired(session.transport(),peer),
        peer.endpoint()==date_boundary::handshake::Endpoint::Server && !peer.failed() && !peer.receive_used(),
        session.approval().max_request==v3_wire::REQUEST_BYTES as u32,
    ensures out.is_some()==(user.spec_bytes().len()<=v3_prompt::INPUT_BYTES),
        final(io).received()==old(io).received(),
        out.is_none() || out==Some(Err(effects::Error::Protocol)) ==> final(io).observed()==old(io).observed(),
        out==Some(Err(effects::Error::Io)) ==> date_boundary::effects::extension(old(io).observed(),final(io).observed(),final(frame)@),
        out matches Some(Ok(next)) ==> ({
            let cap=v3_wire::REQUEST_BYTES as u32;
            &&& final(io).observed()==old(io).observed()+final(frame)@
            &&& next.transport().receive_key()==peer.send_key() && !next.transport().failed()
            &&& next.transport().receive_used()==session.transport().receive_used()
            &&& crate::direct_preparation::enrolled_frame(peer,next,(peer.session(),peer.transcript()),id@,user.spec_bytes(),
                peer.receive_key(),final(frame)@,cap,33+cap as nat,13+cap as nat,9+cap as nat)
        }),
{
    let out=crate::direct_preparation::send_admitted(session,io,id,user,original,scratch,frame);
    proof {
        if let Some(Ok(next))=&out {
            let m=next.request_record();let body=m.skip(9);
            assert(qwen::request_for(user.spec_bytes(),body));
            assert(body.len()==v3_wire::REQUEST_BYTES);
            assert(m.len()==9+body.len());
        }
    }
    out
}

}
