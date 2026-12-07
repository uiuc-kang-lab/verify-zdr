//! The three directed FIFO transfers of one canonical application exchange.
//! Each route names its own endpoints, receive baselines and observation cuts.
use crate::{canonical_request_fifo as fifo, canonical_slot_exchange as client,
    checked_slot_reads as reads, direct_preparation as prep, isolated_qwen as qwen,
    read_authenticated_body as reader, receipt_delivery as timing, response_exchange as ex,
    response_slot_handoff as slot};
use confined_inference::{decoder::Decoder,native_float,qwen3,v3_prompt};
use date_boundary::{client::Established,effects::{self,Hash,Io},noise_nk::{Channel,Primitives}};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
pub struct Hop<E> {pub flow:E,pub pending:Seq<u8>,pub events:Seq<fifo::Event<E>>}
pub struct Route<E> {pub relay_before:Seq<u8>,pub first:Hop<E>,pub last:Hop<E>}

pub open spec fn leg<E>(h:Hop<E>,before:Seq<u8>,operand:Seq<u8>)->Option<fifo::State> {
    fifo::run(before,h.pending,h.flow,operand,h.events)
}

// None distinguishes an uncertified or mismatched endpoint from a certified
// zero-byte receipt. The observed snapshot is never set to the expected frame.
pub open spec fn count<E>(path:Route<E>,operand:Seq<u8>,before:Seq<u8>,observed:Seq<u8>)->Option<nat> {
    match leg(path.first,path.relay_before,operand) {
        Some(a) if a.aligned && a.read.len()<=operand.len()=>
            match leg(path.last,before,a.read) {
                Some(b) if b.aligned && b.read.len()<=a.read.len() && b.received==observed=>Some(b.read.len()),
                _=>None,
            },
        _=>None,
    }
}

pub proof fn bytes<E>(path:Route<E>,operand:Seq<u8>,before:Seq<u8>,after:Seq<u8>,n:nat)
    requires count(path,operand,before,after)==Some(n)
    ensures n<=operand.len(), after==before+operand.take(n as int)
{
    let a=leg(path.first,path.relay_before,operand).unwrap();
    let b=leg(path.last,before,a.read).unwrap();
    fifo::prefix(path.relay_before,path.first.pending,path.first.flow,operand,path.first.events);
    fifo::prefix(before,path.last.pending,path.last.flow,a.read,path.last.events);
    assert(a.read =~= operand.take(a.read.len() as int));
    assert(b.read =~= a.read.take(n as int));
    assert(b.read =~= operand.take(n as int));
}

proof fn emitted(before:Seq<u8>,after:Seq<u8>,frame:Seq<u8>)
    requires effects::extension(before,after,frame)
    ensures after.skip(before.len() as int).is_prefix_of(frame),
        after==before+after.skip(before.len() as int)
{
    let k=choose|k:int|0<=k<=frame.len() && after==before+frame.take(k);
    assert(after.skip(before.len() as int) =~= frame.take(k));
}

#[verifier::rlimit(60)]
pub fn execute<P:Primitives,S:Io,C:Io,D:Hash,F:FnMut()->bool,G:FnMut()->bool,H,E>(
    session:Established<Channel<P>>,server:&mut Channel<P>,peer:&mut S,client_io:&mut C,
    id:&[u8;8],template:&mut[u8;136],length:usize,owner_accepts:bool,
    original:&mut[u8],sending:&mut[u8],request_wire:&mut[u8],rx:&mut[u8],scratch:&mut[u8],dest:&mut[u8],
    decoder:&mut Decoder,logits:&mut[f32],cancelled:&mut F,tx:&mut[u8;30],sealed:&mut[u8;50],
    received:&mut[u8;50],opening:&mut[u8],output:&mut[u8],
    private_text:&str,private:&mut Decoder,private_logits:&mut[f32],private_cancel:G,
    Ghost(pre):Ghost<Seq<prep::Cut>>,Ghost(c):Ghost<slot::Cutoff>,Ghost(ticks):Ghost<Seq<reads::Tick<H>>>,
    Ghost(request):Ghost<Route<E>>,Ghost(response):Ghost<Route<E>>,Ghost(receipt):Ghost<Route<E>>)
    ->(out:client::Outcome)
    requires session.valid(),qwen::tables(),native_float::native_model(),
        old(decoder).valid(),old(decoder).limit()>=v3_prompt::PREFILL_SLOTS+2,old(logits).len()==qwen3::VOCAB,
        old(private).valid(),old(private).limit()>=v3_prompt::PREFILL_SLOTS+2,old(private_logits).len()==qwen3::VOCAB,
        forall|f:F|f.requires(()),forall|g:G|g.requires(()),
        forall|i:int|0<=i<pre.len() ==> !(#[trigger] pre[i] is Ticket),
    ensures out.network matches Some(Ok(done)) ==> ({
        let r=done.exchange;
        let req=done.request@;
        let sent=final(request_wire)@;
        let client_base=old(client_io).observed()+sent;
        let server_delta=final(peer).observed().skip(old(peer).observed().len() as int);
        let client_delta=final(client_io).observed().skip(client_base.len() as int);
        let frame=effects::frame(final(sealed)@.skip(4));
        let digest=effects::frame(D::digest(final(sealed)@.skip(4))@);
        let n=count(request,sent,old(peer).received(),r.inbound@);
        let m=count(response,server_delta,old(client_io).received(),final(client_io).received());
        let k=if client_base.is_prefix_of(final(client_io).observed()) {
            count(receipt,client_delta,r.inbound@,final(peer).received())
        } else {None};
        let kept=reader::candidate(r.client,final(output)@);
        let cutoff=slot::genuine(r.client,final(output)@,c);
        let user=if length<=64 {old(template)@.subrange(17,17+length as int)} else {Seq::empty()};
        let body=qwen::evaluator(old(decoder).model_weights())(user,r.evaluated.unwrap().1);
        let caps=(old(rx)@.len(),old(scratch)@.len(),old(dest)@.len());
        &&& server_delta.is_prefix_of(frame) && server_delta.len()<=50
        &&& m.is_some() ==> m.unwrap()<=server_delta.len() &&
            final(client_io).received()==old(client_io).received()+frame.take(m.unwrap() as int)
        &&& m.is_some() && m.unwrap()<50 ==> kept.is_none() && cutoff.is_none()
        &&& k.is_some() && k.unwrap()<36 ==> !(r.service is Confirmed)
        &&& k.is_some() && (r.service is Confirmed || r.service is Unconfirmed) ==>
            ((r.service is Confirmed)==(client_delta.take(k.unwrap() as int)==digest))
        &&& n==Some(sent.len()) && client::request_join(session,*old(server),sent,req,caps,
            old(peer).received(),old(peer).received()+sent) && m==Some(50) &&
            client::inverse(*old(server),req,body) ==> ({
            &&& r.evaluated matches Some((true,_))
            &&& kept==if r.client is Delivered {Some(body)} else {None}
            &&& cutoff==if r.client is Delivered && slot::reached(c) && timing::on_time(c.registered,c.deadline)
                {Some(body)} else {None}
            &&& r.client is Delivered && k.is_some() ==> ({
                &&& client_delta==digest && k.unwrap()<=36
                &&& (r.service is Confirmed || r.service is Unconfirmed) ==> ((r.service is Confirmed)==(k==Some(36)))
            })
            &&& out.private matches Ok((record,stop)) ==> ({
                let frozen=slot::direct(pre,record@,r.client,c).frozen;
                let v=reads::run(ticks,frozen);
                v.seen.len()>0 && old(decoder).model_weights()==old(private).model_weights() &&
                    user==private_text.spec_bytes() && r.evaluated.unwrap().1==stop ==>
                    frozen==Some(body) && cutoff==Some(body) && v.seen.is_prefix_of(reads::body(Some(body)))
            })
        })
    })
{
    let ghost user=if length<=64 {template@.subrange(17,17+length as int)} else {Seq::empty()};
    let out=client::execute::<P,S,C,D,F,G,H>(session,server,peer,client_io,id,template,length,owner_accepts,
        original,sending,request_wire,rx,scratch,dest,decoder,logits,cancelled,tx,sealed,received,opening,output,
        private_text,private,private_logits,private_cancel,Ghost(pre),Ghost(c),Ghost(ticks));
    proof {
        let result = out.network;
        if let Some(Ok(done))=result {
            let r=done.exchange;
            let w=request_wire@;
            let p0=old(peer).observed();
            let c0=old(client_io).observed()+w;
            let resp=peer.observed().skip(p0.len() as int);
            let back=client_io.observed().skip(c0.len() as int);
            let frame=effects::frame(sealed@.skip(4));
            let digest=effects::frame(D::digest(sealed@.skip(4))@);
            let key=done.request@;
            let body=qwen::evaluator(old(decoder).model_weights())(user,r.evaluated.unwrap().1);
            let caps=(old(rx)@.len(),old(scratch)@.len(),old(dest)@.len());
            assert(frame.len()==50 && digest.len()==36);
            if r.service is NoFrame {
                assert(peer.observed()==p0+frame.take(0)) by {assert(frame.take(0) =~= Seq::<u8>::empty());}
            } else if !(r.service is WriteFailed) {
                assert(frame.take(frame.len() as int) =~= frame);
                assert(peer.observed()==p0+frame.take(frame.len() as int));
            }
            emitted(p0,peer.observed(),frame);
            if let Some(n)=count(request,w,old(peer).received(),r.inbound@) {
                bytes(request,w,old(peer).received(),r.inbound@,n);
                assert(w.take(w.len() as int) =~= w);
            }
            if let Some(m)=count(response,resp,old(client_io).received(),client_io.received()) {
                bytes(response,resp,old(client_io).received(),client_io.received(),m);
                assert(resp.take(m as int) =~= frame.take(m as int));
                if m==50 && client::request_join(session,*old(server),w,key,caps,old(peer).received(),r.inbound@) {
                    let payload=P::seal_model(old(server).send_key(),0,Seq::empty(),crate::response_preparation::plain(key,body));
                    assert(effects::frame(payload).skip(4) =~= payload);
                    assert(frame.take(50) =~= sealed@);
                }
            }
            if let Some(k)=count(receipt,back,r.inbound@,peer.received()) {
                bytes(receipt,back,r.inbound@,peer.received(),k);
                assert((r.inbound@+digest).skip(r.inbound@.len() as int) =~= digest);
                assert(peer.received().skip(r.inbound@.len() as int) =~= back.take(k as int));
                if client_io.observed()==c0+digest {
                    assert(back =~= digest);
                    assert(digest.take(36) =~= digest);
                }
            }
        }
    }
    out
}
}
