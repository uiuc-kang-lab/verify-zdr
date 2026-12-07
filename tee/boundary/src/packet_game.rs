//! Byte interpretation of the public functions and left/right input checks in
//! proof/noise-packets. Challenge and attestation offer bytes are supplied by
//! their own experiment. The Noise model supplies the encrypted records.
use vstd::prelude::*;
use crate::{composition::{self, Failure, Handler, Transport}, effects::{self, Hash}, noise_nk::{self, Channel, Primitives},
    noise_encoding, offer, records, transcript::{self, Packet, PublicReport}, Gate, Completion};

verus! {
pub enum Export {
    Challenge(Seq<u8>), Offer(Seq<u8>),
    Handshake { public:Seq<u8>, tag:Seq<u8> },
    Record { ciphertext:Seq<u8> }, Receipt { received:Seq<u8> },
}

pub open spec fn packet_join(public:Seq<u8>,tag:Seq<u8>)->Seq<u8> { public+tag }
pub open spec fn packet_frame(payload:Seq<u8>)->Seq<u8> {
    offer::word_bytes(payload.len() as u32)+payload
}
pub open spec fn receipt_digest<D:Hash>(received:Seq<u8>)->Seq<u8> { D::digest(received)@ }

impl Export {
    pub open spec fn observed<D:Hash>(self)->Seq<u8> {
        match self {
            Export::Challenge(b)|Export::Offer(b)=>packet_frame(b),
            Export::Handshake {public,tag}=>packet_frame(packet_join(public,tag)),
            Export::Record {ciphertext}=>packet_frame(ciphertext),
            Export::Receipt {received}=>packet_frame(receipt_digest::<D>(received)),
        }
    }
    pub open spec fn packet(self)->Packet {
        match self {
            Export::Challenge(b)=>Packet::Challenge(b), Export::Offer(b)=>Packet::Offer(b),
            Export::Handshake {public,tag}=>Packet::Handshake(public+tag),
            Export::Record {ciphertext}=>Packet::Ciphertext(ciphertext),
            Export::Receipt {received}=>Packet::ReceiptFor(received),
        }
    }
}
pub open spec fn frames<D:Hash>(exports:Seq<Export>)->Seq<u8> decreases exports.len() {
    if exports.len()==0 {Seq::empty()} else {frames::<D>(exports.drop_last())+exports.last().observed::<D>()}
}
pub open spec fn projected(exports:Seq<Export>)->Seq<Packet> decreases exports.len() {
    if exports.len()==0 {Seq::empty()} else {projected(exports.drop_last()).push(exports.last().packet())}
}

/// The observer can stop in the length prefix, payload, or between frames.
pub proof fn export_report<D:Hash>(exports:Seq<Export>,cut:nat)
    requires cut<=frames::<D>(exports).len(),
    ensures ({
        let report=PublicReport {items:projected(exports),accepted:cut};
        report.writes::<D>()==frames::<D>(exports).take(cut as int)
    }),
{
    export_frames::<D>(exports);
}

pub proof fn export_frames<D:Hash>(exports:Seq<Export>)
    ensures transcript::wire::<D>(projected(exports))==frames::<D>(exports),
    decreases exports.len(),
{
    if exports.len()>0 {
        export_frames::<D>(exports.drop_last());
        let e=exports.last();
        assert(projected(exports).drop_last() =~= projected(exports.drop_last()));
        match e {
            Export::Challenge(_)=>{}, Export::Offer(_)=>{}, Export::Handshake {..}=>{},
            Export::Record {..}=>{}, Export::Receipt {..}=>{},
        }
    }
}

pub open spec fn request(id:Seq<u8>,body:Seq<u8>)->Seq<u8> { seq![1u8]+id+body }
pub open spec fn response(id:Seq<u8>,code:u8,body:Seq<u8>)->Seq<u8> { seq![2u8]+id+seq![code]+body }
pub open spec fn zero(bytes:Seq<u8>)->Seq<u8> { Seq::new(bytes.len(),|i:int| 0u8) }

pub proof fn zero_lengths(a:Seq<u8>,b:Seq<u8>)
    ensures (zero(a)==zero(b)) <==> a.len()==b.len(),
{
    assert(zero(a).len()==a.len());
    assert(zero(b).len()==b.len());
    if a.len()==b.len() { assert(zero(a) =~= zero(b)); }
}

pub proof fn request_challenges(id0:Seq<u8>,id1:Seq<u8>,left:Seq<u8>,right:Seq<u8>,maximum:usize)
    requires id0.len()==8,id1.len()==8,left.len()<=maximum,right.len()<=maximum,
    ensures records::request_valid(request(id0,left),maximum),records::request_valid(request(id1,right),maximum),
        (zero(request(id0,left))==zero(request(id1,right))) <==> left.len()==right.len(),
{
    zero_lengths(request(id0,left),request(id1,right));
}

/// Both challenge values pass the *same* recipient's ID/status/body check.
/// Equal-length success and error responses can also be paired with empty bodies.
pub proof fn response_challenges(id:Seq<u8>,code0:u8,code1:u8,left:Seq<u8>,right:Seq<u8>,maximum:usize)
    requires id.len()==8,code0<=3,code1<=3,code0==0 || left.len()==0,code1==0 || right.len()==0,
        left.len()<=maximum,right.len()<=maximum,
    ensures records::response_valid(response(id,code0,left),id,maximum),
        records::response_valid(response(id,code1,right),id,maximum),
        (zero(response(id,code0,left))==zero(response(id,code1,right))) <==> left.len()==right.len(),
{
    zero_lengths(response(id,code0,left),response(id,code1,right));
}

pub proof fn handshake_export<P:Primitives,D:Hash>(ck:Seq<u8>,h:Seq<u8>,secret:Seq<u8>,peer:Seq<u8>,
    packet:Seq<u8>,new_ck:Seq<u8>,new_h:Seq<u8>)
    requires noise_nk::write_relation::<P>(ck,h,secret,peer,packet,new_ck,new_h),
        P::public_model(secret).len()==32,packet.len()==48,
    ensures ({
        let public=P::public_model(secret);
        let shared=P::dh_model(secret,peer)->Some_0;
        let tag=P::seal_model(noise_encoding::derive::<P>(ck,shared).1,0,P::sha(h+public),Seq::empty());
        let e=Export::Handshake {public,tag};
        &&& tag.len()==16 && packet.take(32)==public && packet.subrange(32,48)==tag
        &&& e.observed::<D>()==effects::frame(packet)
        &&& e.observed::<D>().len()==52
    }),
{
    noise_encoding::emitted_packet_refines_schedule::<P>(ck,h,secret,peer,packet,new_ck,new_h);
    let public=P::public_model(secret);
    let shared=P::dh_model(secret,peer)->Some_0;
    let tag=P::seal_model(noise_encoding::derive::<P>(ck,shared).1,0,P::sha(h+public),Seq::empty());
    noise_encoding::packet_roundtrip(public,tag);
}

/// Exercise the production request constructor with its concrete one-shot channel.
pub fn send_request<P:Primitives,D:Hash>(channel:&mut Channel<P>,id:&[u8;8],body:&[u8],
    record:&mut[u8],out:&mut[u8],maximum:usize)->(result:Result<usize,Failure>)
    ensures match result {
        Ok(n)=>{
            let plain=request(id@,body@);
            let cipher=P::seal_model(old(channel).send_key(),0,Seq::empty(),plain);
            &&& final(record)@==plain && final(out)@.take(n as int)==cipher
            &&& n==25+body@.len() && n<=final(out)@.len()
            &&& (Export::Record {ciphertext:cipher}).observed::<D>()==effects::frame(final(out)@.take(n as int))
            &&& (Export::Record {ciphertext:cipher}).observed::<D>().len()==29+body@.len()
        }, Err(_)=>true,
    },
{
    let ghost before=*channel;
    let result=composition::send_request(channel,id,body,record,out,maximum);
    if let Ok(n)=result {
        proof {
            assert(record@ =~= request(id@,body@));
            assert(out@.take(n as int) =~= out@.subrange(0,n as int));
            before.packet_operations(out@.take(n as int),record@);
        }
    }
    result
}

/// The server seal input is precisely the selected handler result for the
/// authenticated request ID; the producer's unused capacity is excluded.
pub proof fn response_export<P:Primitives,D:Hash>(channel:Channel<P>,accepted:Seq<u8>,produced:Seq<u8>,
    completion:Completion,plain:Seq<u8>,cipher:Seq<u8>,maximum:usize)
    requires accepted.len()>=9,composition::response_for(accepted,produced,completion,plain,maximum),
        channel.outgoing(cipher,plain),cipher.len()==plain.len()+16,
    ensures ({
        let id=accepted.subrange(1,9);
        let body=plain.skip(10);
        let code=plain[9];
        &&& plain==response(id,code,body) && composition::selected(completion,produced,code,body)
        &&& cipher==P::seal_model(channel.send_key(),0,Seq::empty(),response(id,code,body))
        &&& (Export::Record {ciphertext:cipher}).observed::<D>()==effects::frame(cipher)
        &&& (Export::Record {ciphertext:cipher}).observed::<D>().len()==30+body.len()
        &&& (code!=0 ==> body.len()==0)
    }),
{
    channel.packet_operations(cipher,plain);
    assert(plain.skip(10) =~= plain.subrange(10,plain.len() as int));
    let id=accepted.subrange(1,9);
    let encoded=response(id,plain[9],plain.skip(10));
    assert forall|i:int| 0<=i<plain.len() implies plain[i]==encoded[i] by {
        if 1<=i<=8 { assert(plain[(i-1)+1]==id[i-1]); }
    }
    assert(plain =~= encoded);
}

/// Instantiate the production server path, including the concrete handler invocation.
pub fn serve<P:Primitives,D:Hash,H:Handler>(gate:&mut Gate,channel:&mut Channel<P>,handler:&mut H,
    incoming:&[u8],request_buf:&mut[u8],response_buf:&mut[u8],out:&mut[u8],
    maximum_request:usize,maximum_response:usize)->(result:Result<usize,Failure>)
    requires old(gate).valid(),old(handler).ready(),
    ensures match result {
        Ok(n)=>26<=n<=final(out)@.len() && n as int-16<=final(response_buf)@.len() && ({
            let plain=final(response_buf)@.subrange(0,n as int-16);
            let cipher=final(out)@.take(n as int);
            let body=plain.skip(10);
            &&& cipher==P::seal_model(old(channel).send_key(),0,Seq::empty(),plain)
            &&& (Export::Record {ciphertext:cipher}).observed::<D>().len()==30+body.len()
            &&& exists|accepted:Seq<u8>,produced:Seq<u8>,completion:Completion|
                P::open_model(old(channel).receive_key(),0,Seq::empty(),incoming@)==Some(accepted)
                && records::request_valid(accepted,maximum_request)
                && final(handler).calls()==old(handler).calls().push((accepted.skip(9),produced,completion))
                && old(handler).allowed(accepted.skip(9),produced,completion)
                && plain==response(accepted.subrange(1,9),plain[9],body)
                && composition::selected(completion,produced,plain[9],body)
        }), Err(_)=>true,
    },
{
    let ghost before=*channel;
    let ghost old_handler=*handler;
    let result=composition::serve(gate,channel,handler,incoming,request_buf,response_buf,out,
        maximum_request,maximum_response);
    if let Ok(n)=result {
        proof {
            let plain=response_buf@.subrange(0,n as int-16);
            let cipher=out@.take(n as int);
            assert(cipher =~= out@.subrange(0,n as int));
            let (accepted,produced,completion)=choose|accepted:Seq<u8>,produced:Seq<u8>,completion:Completion|
                before.incoming(incoming@)==Some(accepted)
                && records::request_valid(accepted,maximum_request)
                && handler.calls()==old_handler.calls().push((accepted.subrange(9,accepted.len() as int),produced,completion))
                && old_handler.allowed(accepted.subrange(9,accepted.len() as int),produced,completion)
                && channel.sent()==before.sent().push(plain)
                && composition::response_for(accepted,produced,completion,plain,maximum_response);
            assert(accepted.skip(9) =~= accepted.subrange(9,accepted.len() as int));
            before.packet_operations(incoming@,accepted);
            response_export::<P,D>(before,accepted,produced,completion,plain,cipher,maximum_response);
        }
    }
    result
}

pub proof fn receipt_export<P:Primitives,D:Hash>(channel:Channel<P>,received:Seq<u8>,plain:Seq<u8>,
    id:Seq<u8>,maximum:usize)
    requires channel.incoming(received)==Some(plain),records::response_valid(plain,id,maximum),
    ensures P::open_model(channel.receive_key(),0,Seq::empty(),received)==Some(plain),
        (Export::Receipt {received}).observed::<D>()==effects::frame(D::digest(received)@),
        (Export::Receipt {received}).observed::<D>().len()==36,
{
    channel.packet_operations(received,plain);
}
}
