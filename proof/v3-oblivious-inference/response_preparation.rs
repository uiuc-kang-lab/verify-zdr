//! Exact-width authenticated request records at the running V3 handler cut.
use crate::{isolated_qwen as qwen, queue_publication, read_authenticated_body as reader,
    readiness_checkpoint};
use confined_inference::{decoder::Decoder, native_float, qwen3, v3_prompt, v3_wire};
use date_boundary::{composition, Gate, Completion, noise_nk::{Channel,Primitives}, operations as op};
#[cfg(verus_keep_ghost)]
use date_boundary::composition::Transport;
use vstd::prelude::*;

verus! {

// Canonical status-zero record in the fixed-width response plaintext.
pub open spec fn plain(request:Seq<u8>,body:Seq<u8>)->Seq<u8> {
    seq![0u8,0,0,26,2]+request.subrange(1,9)+seq![0u8]+body
}

pub fn answer<P:Primitives,F:FnMut()->bool>(peer:&mut Channel<P>,gate:&mut Gate,
    decoder:&mut Decoder,logits:&mut[f32],request:&[u8],cancelled:&mut F,
    tx:&mut[u8;30],wire:&mut[u8;50],Ghost(user):Ghost<Seq<u8>>)->(out:(bool,bool))
    requires old(gate).valid(),old(gate).running(),request.len()==9+v3_wire::REQUEST_BYTES,
        request[0]==1, native_float::native_model(),old(decoder).valid(),
        old(decoder).limit()>=v3_prompt::PREFILL_SLOTS+2,old(logits).len()==qwen3::VOCAB,
        forall|f:F| f.requires(()),
    ensures final(gate).terminal(),final(decoder).valid(),final(decoder).position()==0,
        final(decoder).model_weights()==old(decoder).model_weights(),
        final(peer).received()==old(peer).received(),op::zero(final(tx)@),
        !old(peer).failed() && !old(peer).send_used() ==> out.0,
        !out.0 ==> op::zero(final(wire)@),
        out.0 ==> ({
            let p=final(peer).sent().last();let body=p.subrange(14,30);
            &&& p==plain(request@,body)
            &&& final(wire)@==date_boundary::packet_game::packet_frame(
                P::seal_model(old(peer).send_key(),0,Seq::empty(),p))
            &&& v3_wire::genuine(old(decoder).model_weights(),request@.skip(9),body,out.1)
            &&& qwen::request_for(user,request@.skip(9)) ==>
                body==qwen::evaluator(old(decoder).model_weights())(user,out.1)
        }),
{
    let mut input=[0u8;v3_wire::REQUEST_BYTES];
    input.copy_from_slice(&request[9..]);
    assert(input@ =~= request@.skip(9));
    let (mut body,stop)=queue_publication::evaluate(decoder,logits,&input,cancelled);
    let mut response=[0u8;26];
    response[10..].copy_from_slice(&body);
    assert(response@.subrange(10,26) =~= body@);
    let n=composition::encode_response(gate,&mut response,request,Completion::Complete(16));
    let mut id=[0u8;8];
    id.copy_from_slice(&request[1..9]);
    let ghost m=response@.subrange(0,n as int);
    assert(composition::selected(Completion::Complete(16),body@,m[9],m.subrange(10,m.len() as int)));
    assert(m.subrange(10,m.len() as int).len()==16);
    assert(n==26);
    assert(m =~= response@);
    assert(m.subrange(10,26) =~= body@);
    assert(op::send_ready(op::Kind::Response(id),16,m,30,50));
    let ok=op::send(peer,&op::Kind::Response(id),16,&response[..n],tx,wire);
    proof {
        if ok {
            let p=peer.sent().last();
            assert(p[2]==0 && p[3]==26);
            assert(p.subrange(14,30) =~= body@);
            assert(p =~= plain(request@,body@)) by {
                assert forall|i:int| 0<=i<30 implies p[i]==#[trigger] plain(request@,body@)[i] by {
                    if 4<=i { assert(p.subrange(4,30)[i-4]==p[i]); }
                    if 5<=i<13 { assert(m[i-4]==id@[i-5]); }
                }
            }
            if qwen::request_for(user,input@) {qwen::implements(decoder.model_weights(),user,input@,body@,stop);}
        }
    }
    composition::clear(&mut input);composition::clear(&mut response);composition::clear(&mut body);
    (ok,stop)
}

// Compose the strict, full-width service branch. The sole request input is the
// peer's I/O stream. The ghost sender witness supplies no bytes at runtime.
pub fn answer_received<P:Primitives,I:date_boundary::effects::Io,F:FnMut()->bool>(
    peer:&mut Channel<P>,io:&mut I,rx:&mut[u8],scratch:&mut[u8],dest:&mut[u8],
    decoder:&mut Decoder,logits:&mut[f32],cancelled:&mut F,tx:&mut[u8;30],wire:&mut[u8;50],
    Ghost(next):Ghost<date_boundary::client::PaddedAwaiting<P>>,
    Ghost(channel):Ghost<(date_boundary::handshake::Session,Seq<Seq<u8>>)>,
    Ghost(id):Ghost<Seq<u8>>,Ghost(user):Ghost<Seq<u8>>,Ghost(key):Ghost<Seq<u8>>,
    Ghost(sent):Ghost<Seq<u8>>)->(out:Option<(bool,bool)>)
    requires native_float::native_model(),old(decoder).valid(),
        old(decoder).limit()>=v3_prompt::PREFILL_SLOTS+2,old(logits).len()==qwen3::VOCAB,
        forall|f:F| f.requires(()),
    ensures final(io).observed()==old(io).observed(),
        out.is_none() ==> op::zero(final(tx)@) && op::zero(final(wire)@),
        out matches Some((false,_)) ==> op::zero(final(wire)@),
        !old(peer).send_used() && crate::direct_preparation::enrolled_frame(*old(peer),next,
            channel,id,user,key,sent,v3_wire::REQUEST_BYTES as u32,old(rx)@.len(),
            old(scratch)@.len(),old(dest)@.len()) &&
            crate::direct_preparation::round_trip::<P>(key,sent,next.request_record(),v3_wire::REQUEST_BYTES as u32)
            && final(io).received()==old(io).received()+sent ==> ({
                &&& out.is_some() && out.unwrap().0
                &&& final(peer).sent().last()==plain(next.request_record(),
                    qwen::evaluator(old(decoder).model_weights())(user,out.unwrap().1))
                &&& v3_wire::genuine(old(decoder).model_weights(),next.request_record().skip(9),
                    qwen::evaluator(old(decoder).model_weights())(user,out.unwrap().1),out.unwrap().1)
                &&& final(wire)@==date_boundary::packet_game::packet_frame(
                    P::seal_model(old(peer).send_key(),0,Seq::empty(),final(peer).sent().last()))
            }),
{
    let result=crate::direct_preparation::read_sent_request(peer,io,v3_wire::REQUEST_BYTES as u32,
        rx,scratch,dest,Ghost(next),Ghost(channel),Ghost(id),Ghost(user),Ghost(key),Ghost(sent));
    if let crate::direct_preparation::PeerRead::Opened(n)=result {
        if n==9+v3_wire::REQUEST_BYTES {
            let record=&dest[..n];
            assert(record@ =~= dest@.take(n as int));
            assert(record@.skip(9) =~= dest@.subrange(9,n as int));
            let mut gate=Gate::new();
            gate.admit(date_boundary::RequestDisposition::DecryptedAndWellFormed);
            gate.enter_handler();
            return Some(answer(peer,&mut gate,decoder,logits,record,cancelled,tx,wire,Ghost(user)));
        }
    }
    composition::clear(tx);composition::clear(wire);
    None
}

// Specialize the enrolled client's existing authenticated read postcondition
// to this exact reply. Receipt completion remains an explicit observed cut.
pub proof fn candidate<P:Primitives>(key:Seq<u8>,frame:Seq<u8>,request:Seq<u8>,
    weights:Seq<f32>,body:Seq<u8>,stop:bool,delivered:bool)
    requires request.len()>=9,weights.len()>=155582464,
        v3_wire::genuine(weights,request.skip(9),body,stop),
        P::open_model(key,0,Seq::empty(),frame.skip(4))==Some(plain(request,body)),
    ensures reader::opened::<P>(key,frame,delivered)==if delivered {Some(body)} else {None},
{
    readiness_checkpoint::genuine_qualifies(weights,request.skip(9),body,stop);
    assert(plain(request,body).subrange(14,30) =~= body);
}
// Bind the client's actual full read to the peer's ciphertext, including the
// failure case in which the receipt never completes.
pub fn receive<P:Primitives,I:date_boundary::effects::Io,D:date_boundary::effects::Hash>(
    awaiting:date_boundary::client::PaddedAwaiting<P>,io:&mut I,wire:&mut[u8;50],
    scratch:&mut[u8],dest:&mut[u8],Ghost(sent):Ghost<Seq<u8>>,Ghost(request):Ghost<Seq<u8>>,
    Ghost(weights):Ghost<Seq<f32>>,Ghost(body):Ghost<Seq<u8>>,Ghost(stop):Ghost<bool>)
    ->(out:date_boundary::client::ReadResult)
    requires awaiting.valid(),request.len()>=9,weights.len()>=155582464,
        v3_wire::genuine(weights,request.skip(9),body,stop),
    ensures ({
        let kept=reader::candidate(out,final(dest)@);
        &&& !(out is Delivered) ==> kept.is_none()
        &&& out is Delivered ==> final(io).received()==old(io).received()+final(wire)@
        &&& final(io).received()==old(io).received()+sent &&
            P::open_model(awaiting.transport().receive_key(),0,Seq::empty(),sent.skip(4))==
                Some(plain(request,body)) ==> kept==if out is Delivered {Some(body)} else {None}
    }),
{
    let out=reader::read::<P,I,D>(awaiting,io,wire,scratch,dest);
    proof {
        if out is Delivered && io.received()==old(io).received()+sent {
            let prior=old(io).received();
            assert((prior+sent).skip(prior.len() as int) =~= sent);
            assert((prior+wire@).skip(prior.len() as int) =~= wire@);
            if P::open_model(awaiting.transport().receive_key(),0,Seq::empty(),sent.skip(4))==
                Some(plain(request,body)) {
                candidate::<P>(awaiting.transport().receive_key(),sent,request,weights,body,stop,true);
            }
        }
    }
    out
}

}
