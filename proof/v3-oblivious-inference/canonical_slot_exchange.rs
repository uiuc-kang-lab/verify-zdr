//! Join an actual canonical request write to the response exchange on that same
//! client stream. Private evaluation is independent and carries its own stop bit.
use crate::{canonical_client_send as send, checked_slot_reads as reads, direct_preparation as prep,
    isolated_qwen as qwen, peer_response_keys as keys, read_authenticated_body as reader,
    receipt_delivery as timing, response_exchange as exchange, response_preparation as response,
    response_slot_handoff as slot};
use confined_inference::{decoder::Decoder, native_float, qwen3, v3_prompt, v3_wire};
use date_boundary::{client::Established, composition::Transport, effects::{self, Error, Hash, Io},
    handshake::Endpoint, noise_nk::{Channel, Primitives}};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
pub struct Completed {
    pub exchange: exchange::Result,
    // An erased witness obtained from the returned one-use client token.
    pub request: Ghost<Seq<u8>>,
}

pub struct Outcome {
    pub network: Option<Result<Completed,Error>>,
    pub private: qwen::Answer,
}

// Conditions on the actual network and on only the two emitted operands.
pub open spec fn request_join<P:Primitives>(session:Established<Channel<P>>, server:Channel<P>,
    sent:Seq<u8>, record:Seq<u8>, sizes:(nat,nat,nat), before:Seq<u8>, inbound:Seq<u8>) -> bool {
    let cap = v3_wire::REQUEST_BYTES as u32;
    &&& keys::paired(session.transport(),server) && server.endpoint() == Endpoint::Server
    &&& !server.failed() && !server.receive_used() && !server.send_used()
    &&& session.approval().max_request == cap
    &&& sizes.0 == 33+cap && sizes.1 == 13+cap && sizes.2 >= 9+cap
    &&& inbound == before+sent && prep::round_trip::<P>(server.receive_key(),sent,record,cap)
}

pub open spec fn inverse<P:Primitives>(server:Channel<P>,record:Seq<u8>,body:Seq<u8>)->bool {
    let m = response::plain(record,body);
    let k = server.send_key();
    P::open_model(k,0,Seq::empty(),P::seal_model(k,0,Seq::empty(),m)) == Some(m)
}

#[verifier::rlimit(50)]
pub fn execute<P:Primitives,S:Io,C:Io,D:Hash,F:FnMut()->bool,G:FnMut()->bool,H>(
    session:Established<Channel<P>>, server:&mut Channel<P>, peer:&mut S, client:&mut C,
    id:&[u8;8], template:&mut[u8;136], length:usize, owner_accepts:bool,
    original:&mut[u8], sending:&mut[u8], request_wire:&mut[u8],
    rx:&mut[u8], scratch:&mut[u8], dest:&mut[u8], decoder:&mut Decoder,
    logits:&mut[f32], cancelled:&mut F, tx:&mut[u8;30], sealed:&mut[u8;50],
    received:&mut[u8;50], opening:&mut[u8], output:&mut[u8],
    private_text:&str, private:&mut Decoder, private_logits:&mut[f32], private_cancel:G,
    Ghost(pre):Ghost<Seq<prep::Cut>>, Ghost(c):Ghost<slot::Cutoff>, Ghost(ticks):Ghost<Seq<reads::Tick<H>>>)
    -> (out:Outcome)
    requires session.valid(), qwen::tables(), native_float::native_model(),
        old(decoder).valid(), old(decoder).limit() >= v3_prompt::PREFILL_SLOTS+2, old(logits).len()==qwen3::VOCAB,
        old(private).valid(), old(private).limit() >= v3_prompt::PREFILL_SLOTS+2, old(private_logits).len()==qwen3::VOCAB,
        forall|f:F| f.requires(()), forall|g:G| g.requires(()),
        forall|i:int| 0<=i<pre.len() ==> !(#[trigger] pre[i] is Ticket),
    ensures ({
        let user=if length<=64 {old(template)@.subrange(17,17+length as int)} else {Seq::empty()};
        let sent=final(request_wire)@;
        let written=old(client).observed()+sent;
        let before=old(peer).received();
        let response_frame=effects::frame(final(sealed)@.skip(4));
        let digest=effects::frame(D::digest(final(sealed)@.skip(4))@);
        &&& out.private.is_ok()==(private_text.spec_bytes().len()<=64)
        &&& out.private matches Ok((record,stop)) ==> record@==qwen::evaluator(old(private).model_weights())(private_text.spec_bytes(),stop)
        &&& out.network.is_some()==(owner_accepts && length<=64 && vstd::utf8::valid_utf8(user))
        &&& out.network.is_none() || out.network==Some(Err(Error::Protocol)) ==> final(client).observed()==old(client).observed()
        &&& out.network==Some(Err(Error::Io)) ==> effects::extension(old(client).observed(),final(client).observed(),sent)
        &&& !(out.network matches Some(Ok(_))) ==> final(client).received()==old(client).received() && final(output)@==old(output)@
        &&& out.network matches Some(Ok(completed)) ==> ({
            let r=completed.exchange;
            let req=completed.request@;
            let rr=reader::candidate(r.client,final(output)@);
            let cutoff=slot::genuine(r.client,final(output)@,c);
            let body=qwen::evaluator(old(decoder).model_weights())(user,r.evaluated.unwrap().1);
            let sizes=(old(rx)@.len(),old(scratch)@.len(),old(dest)@.len());
            &&& qwen::request_for(user,req.skip(9))
            &&& req==date_boundary::packet_game::request(id@,req.skip(9))
            &&& sent==effects::frame(P::seal_model(session.transport().send_key(),0,Seq::empty(),
                date_boundary::operations::request_plain(req,session.approval().max_request)))
            &&& (r.service is NoFrame)==!(r.evaluated matches Some((true,_)))
            &&& match r.service {
                exchange::Status::NoFrame => final(peer).observed()==old(peer).observed() && final(peer).received()==r.inbound@,
                exchange::Status::WriteFailed => effects::extension(old(peer).observed(),final(peer).observed(),response_frame) &&
                    final(peer).received()==r.inbound@,
                exchange::Status::Confirmed | exchange::Status::Unconfirmed => final(peer).observed()==old(peer).observed()+response_frame &&
                    ((r.service is Confirmed)==(final(peer).received()==r.inbound@+digest)),
            }
            &&& C::complete_by_count() ==> ((r.client is Delivered)==(final(client).observed().len()==written.len()+36))
            &&& !(r.client is Delivered) || final(client).received().len()<old(client).received().len()+50 ==> rr.is_none() && cutoff.is_none()
            &&& (r.service is Confirmed || r.service is Unconfirmed) && C::complete_by_count() &&
                final(client).received()==old(client).received()+response_frame &&
                final(peer).received()==r.inbound@+final(client).observed().skip(written.len() as int)
                ==> ((r.service is Confirmed)==(r.client is Delivered))
            // Cover custody and stopped reads also hold on unrelated or short network traffic.
            &&& out.private matches Ok((record,_)) ==> ({
                let frozen=slot::direct(pre,record@,r.client,c).frozen;
                let v=reads::run(ticks,frozen);
                &&& frozen.is_some() ==> frozen==Some(record@) && slot::reached(c) && slot::local(r.client,c)
                &&& reads::public_rows(v.history)==reads::public_events(ticks)
                &&& v.seen.len()>0 ==> frozen==Some(record@) && v.seen.is_prefix_of(reads::body(Some(record@)))
            })
            &&& request_join(session,*old(server),sent,req,sizes,before,r.inbound@) ==> ({
                &&& r.evaluated matches Some((true,_))
                &&& final(sealed)@==exchange::reply(*old(server),req,body)
                &&& final(client).received()==old(client).received()+final(sealed)@ &&
                    inverse(*old(server),req,body) ==> ({
                    &&& rr==if r.client is Delivered { Some(body) } else { None }
                    &&& cutoff==if r.client is Delivered && timing::on_time(c.registered,c.deadline) && slot::reached(c) {Some(body)} else {None}
                    &&& r.client is Delivered ==> final(client).observed()==written+digest
                    &&& out.private matches Ok((record,private_stop)) ==> ({
                        let frozen=slot::direct(pre,record@,r.client,c).frozen;
                        let v=reads::run(ticks,frozen);
                        &&& v.seen.len()>0 && old(decoder).model_weights()==old(private).model_weights() &&
                            user==private_text.spec_bytes() && private_stop==r.evaluated.unwrap().1 ==>
                            frozen==Some(body) && cutoff==Some(body) && v.seen.is_prefix_of(reads::body(Some(body)))
                    })
                })
            })
        })
    })
{
    // These two workers share no mutable computation or I/O. This composition
    // does not assign a native order to their observations or sample clocks.
    let answer=qwen::ordinary(private_text,private,private_logits,private_cancel);
    let ghost server_before=*server;
    let ghost session_id=(server.session(),server.transcript());
    let ghost key=server.receive_key();
    let ghost user=if length<=64 {template@.subrange(17,17+length as int)} else {Seq::empty()};
    let sent=send::send_read(session,client,id,template,length,owner_accepts,original,sending,request_wire,Ghost(server_before));
    let awaiting=match sent {
        None=>return Outcome{network:None,private:answer},
        Some(Err(e))=>return Outcome{network:Some(Err(e)),private:answer},
        Some(Ok(token))=>token,
    };
    let ghost req=awaiting.request_record();
    let ghost wire=request_wire@;
    let ghost sizes=(rx@.len(),scratch@.len(),dest@.len());
    let r=exchange::exchange::<P,S,C,D,F>(server,peer,client,awaiting,rx,scratch,dest,decoder,logits,cancelled,
        tx,sealed,received,opening,output,Ghost(session_id),Ghost(id@),Ghost(user),Ghost(key),Ghost(wire));
    proof {
        if let Ok((record,stop))=answer {
            slot::first_query(pre,record@,r.client,c);
            let frozen=slot::direct(pre,record@,r.client,c).frozen;
            reads::stopped_reads(ticks,frozen);
            if reads::run(ticks,frozen).seen.len()>0 {
                assert(frozen.is_some());
                assert(reads::run(ticks,frozen).seen.is_prefix_of(reads::body(frozen)));
            }
        }
        if request_join(session,server_before,wire,req,sizes,old(peer).received(),r.inbound@) {
            assert(exchange::attributed(server_before,awaiting,session_id,id@,user,key,wire,sizes,old(peer).received(),r.inbound@));
            let body=qwen::evaluator(old(decoder).model_weights())(user,r.evaluated.unwrap().1);
            if inverse(server_before,req,body) {keys::reply_opens(server_before,awaiting,req,body,sealed@);}

        }
    }
    Outcome{network:Some(Ok(Completed{exchange:r,request:Ghost(req)})),private:answer}
}
}
