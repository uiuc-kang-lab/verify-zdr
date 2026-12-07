//! Response write, client receipt write and server confirmation on two independent streams.
use crate::{direct_preparation as request, isolated_qwen as qwen, read_authenticated_body as reader,
    response_preparation as response};
use confined_inference::{decoder::Decoder,native_float,qwen3,v3_prompt,v3_wire};
use date_boundary::{client::{PaddedAwaiting,ReadResult},effects::{self,Io,Hash},handshake::Session,
    noise_nk::{Channel,Primitives}};
#[cfg(verus_keep_ghost)]
use date_boundary::composition::Transport;
use vstd::prelude::*;

verus! {
pub enum Status { NoFrame, WriteFailed, Unconfirmed, Confirmed }
pub struct Result {
    pub service:Status, pub client:ReadResult, pub evaluated:Option<(bool,bool)>,
    // Separates request reads from receipt reads on the same server stream.
    pub inbound:Ghost<Seq<u8>>,
}
pub open spec fn attributed<P:Primitives>(server:Channel<P>,awaiting:PaddedAwaiting<P>,
    session:(Session,Seq<Seq<u8>>),id:Seq<u8>,user:Seq<u8>,key:Seq<u8>,sent:Seq<u8>,
    sizes:(nat,nat,nat),before:Seq<u8>,inbound:Seq<u8>)->bool {
    &&& !server.send_used() && request::enrolled_frame(server,awaiting,session,id,user,key,sent,
        v3_wire::REQUEST_BYTES as u32,sizes.0,sizes.1,sizes.2)
    &&& request::round_trip::<P>(key,sent,awaiting.request_record(),v3_wire::REQUEST_BYTES as u32)
    &&& inbound==before+sent
}
pub open spec fn reply<P:Primitives>(server:Channel<P>,req:Seq<u8>,body:Seq<u8>)->Seq<u8> {
    effects::frame(P::seal_model(server.send_key(),0,Seq::empty(),response::plain(req,body)))
}

pub fn exchange<P:Primitives,S:Io,C:Io,D:Hash,F:FnMut()->bool>(server:&mut Channel<P>,
    peer:&mut S,client:&mut C,awaiting:PaddedAwaiting<P>,rx:&mut[u8],scratch:&mut[u8],dest:&mut[u8],
    decoder:&mut Decoder,logits:&mut[f32],cancelled:&mut F,tx:&mut[u8;30],sealed:&mut[u8;50],
    received:&mut[u8;50],opening:&mut[u8],output:&mut[u8],
    Ghost(session):Ghost<(Session,Seq<Seq<u8>>)>,Ghost(id):Ghost<Seq<u8>>,Ghost(user):Ghost<Seq<u8>>,
    Ghost(key):Ghost<Seq<u8>>,Ghost(sent):Ghost<Seq<u8>>)->(r:Result)
    requires awaiting.valid(),native_float::native_model(),old(decoder).valid(),
        old(decoder).limit()>=v3_prompt::PREFILL_SLOTS+2,old(logits).len()==qwen3::VOCAB,
        forall|f:F| f.requires(()),
    ensures ({
        let frame=effects::frame(final(sealed)@.skip(4));
        let written=final(client).observed().len() as int-old(client).observed().len();
        let digest=effects::frame(D::digest(final(sealed)@.skip(4))@);
        let kept=reader::candidate(r.client,final(output)@);
        &&& (r.service is NoFrame)==!(r.evaluated matches Some((true,_)))
        &&& match r.service {
            Status::NoFrame=>final(peer).observed()==old(peer).observed() && final(peer).received()==r.inbound@,
            Status::WriteFailed=>effects::extension(old(peer).observed(),final(peer).observed(),frame)
                && final(peer).received()==r.inbound@,
            Status::Unconfirmed | Status::Confirmed=>final(peer).observed()==old(peer).observed()+frame,
        }
        &&& S::complete_by_count() && !(r.service is NoFrame) ==>
            ((r.service is WriteFailed)==(final(peer).observed().len()<old(peer).observed().len()+50))
        &&& (r.service is Confirmed || r.service is Unconfirmed) ==>
            ((r.service is Confirmed)==(final(peer).received()==r.inbound@+digest))
        &&& C::complete_by_count() ==> ((r.client is Delivered)==(written==36))
        &&& !(r.client is Delivered) ==> kept.is_none()
        &&& final(client).received().len() < old(client).received().len()+50 ==> kept.is_none()
        &&& final(client).received().skip(old(client).received().len() as int).is_prefix_of(
                final(peer).observed().skip(old(peer).observed().len() as int))
            && final(peer).observed().len()<old(peer).observed().len()+50 ==> kept.is_none()
        // Only the observed traffic is joined; either transport can fail independently.
        &&& (r.service is Confirmed || r.service is Unconfirmed) && C::complete_by_count()
            && final(client).received()==old(client).received()+frame
            && final(peer).received()==r.inbound@+final(client).observed().skip(old(client).observed().len() as int)
            ==> ((r.service is Confirmed)==(r.client is Delivered))
        &&& attributed(*old(server),awaiting,session,id,user,key,sent,
            (old(rx)@.len(),old(scratch)@.len(),old(dest)@.len()),old(peer).received(),r.inbound@) ==> ({
            let stop=r.evaluated.unwrap().1;
            let req=awaiting.request_record();
            let body=qwen::evaluator(old(decoder).model_weights())(user,stop);
            &&& r.evaluated.is_some() && r.evaluated.unwrap().0
            &&& final(sealed)@==reply(*old(server),req,body) && frame==final(sealed)@
            &&& final(client).received()==old(client).received()+frame &&
                P::open_model(awaiting.transport().receive_key(),0,Seq::empty(),frame.skip(4))==
                    Some(response::plain(req,body)) ==> ({
                &&& kept==if r.client is Delivered {Some(body)} else {None}
                &&& r.client is Delivered ==> final(client).observed()==old(client).observed()+digest
            })
        })
    }),
{
    proof { decoder.model_weight_count(); }
    let ghost sizes=(rx@.len(),scratch@.len(),dest@.len());
    let evaluated=response::answer_received(server,peer,rx,scratch,dest,decoder,logits,cancelled,tx,sealed,
        Ghost(awaiting),Ghost(session),Ghost(id),Ghost(user),Ghost(key),Ghost(sent));
    let ghost inbound=peer.received();
    let ghost sealed_bytes=sealed@;
    let sent_ok=match evaluated {
        Some((true,_))=>effects::write_frame(peer,&sealed[4..],46).is_ok(),
        _=>false,
    };
    // A failed write or flush may already have exposed a full frame. Preserve
    // the client's own read result even when the server cannot confirm it.
    let result=reader::read::<P,C,D>(awaiting,client,received,opening,output);
    let service=match evaluated {
        Some((true,_)) if sent_ok=>{
            if date_boundary::receipt::confirm::<S,D>(peer,sealed) {Status::Confirmed} else {Status::Unconfirmed}
        },
        Some((true,_))=>Status::WriteFailed,
        _=>Status::NoFrame,
    };
    proof {
        let frame=effects::frame(sealed_bytes.skip(4));
        let receipt=effects::frame(D::digest(sealed_bytes.skip(4))@);
        let c0=old(client).observed();
        let back=client.observed().skip(c0.len() as int);
        assert(c0+back =~= client.observed());
        if sent_ok && C::complete_by_count() && client.received()==old(client).received()+frame &&
            peer.received()==inbound+back {
            if service is Confirmed {
                assert((inbound+back).skip(inbound.len() as int) =~= back);
                assert((inbound+receipt).skip(inbound.len() as int) =~= receipt);
            }
            if result is Delivered {
                let prior=old(client).received();
                assert((prior+frame).skip(prior.len() as int) =~= frame);
                assert((prior+received@).skip(prior.len() as int) =~= received@);
                assert(frame.skip(4) =~= sealed_bytes.skip(4));
                assert((c0+receipt).skip(c0.len() as int) =~= receipt);
            }
        }
        if attributed(*old(server),awaiting,session,id,user,key,sent,
            sizes,old(peer).received(),inbound) {
            let req=awaiting.request_record();
            let stop=evaluated.unwrap().1;
            let weights=old(decoder).model_weights();
            let body=qwen::evaluator(weights)(user,stop);
            let cipher=P::seal_model(old(server).send_key(),0,Seq::empty(),response::plain(req,body));
            assert(effects::frame(cipher).skip(4) =~= cipher);
            let frame=effects::frame(sealed_bytes.skip(4));
            if result is Delivered && client.received()==old(client).received()+frame {
                let start=old(client).received();
                assert((start+received@).skip(start.len() as int) =~= received@);
                assert((start+frame).skip(start.len() as int) =~= frame);
                if P::open_model(awaiting.transport().receive_key(),
                    0,Seq::empty(),frame.skip(4))==Some(response::plain(req,body)) {
                    response::candidate::<P>(awaiting.transport().receive_key(),frame,req,weights,body,stop,true);
                }
            }
        }
    }
    Result{service,client:result,evaluated,inbound:Ghost(inbound)}
}
}
