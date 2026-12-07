// A faithful game export still needs both the sender and terminal receipt occurrence.
// This constructs the sender's data from the actual protected return, without taking a
// free witness for the send keys, response body, static identity or either first flight.
use vstd::prelude::*;
use crate::{bridge::Call,composition::{Handler,Transport},noise_nk::Primitives,nitro_client::Initiator,
    packet_events as cv,forwarded_receipt as prior};

verus! {
pub open spec fn sender<P:Primitives,N:Initiator,H:Handler>(c:Call<P,N,H>)->cv::Event {
    let t=c.live.channel();let f=t.transcript()[0];let s=t.transcript()[1];
    cv::Event{site:cv::Site::SendR,receipt:None,fields:cv::Fields{
        static_key:t.session().key@,prologue:t.session().binding@,
        ei:f.take(32),payload1:Seq::empty(),payload1_enc:f.skip(32),er:s.take(32),
        payload2:Seq::empty(),payload2_enc:s.skip(32),t1:t.receive_key(),t2:t.send_key(),
        counter:0,ciphertext:c.response,plaintext:c.record,
    }}
}

pub proof fn actual_operation<P:Primitives,N:Initiator,H:Handler>(c:Call<P,N,H>,owner:usize)
    requires c.authentic(),c.live.tied(owner),
    ensures ({
        let f=sender(c).fields;let r=c.live.returned().issue.offered.claim;
        &&& r.context==owner && f.static_key==r.key@ && f.prologue==r.binding@
        &&& f.ei+f.payload1_enc==c.live.channel().transcript()[0] && f.er+f.payload2_enc==c.live.channel().transcript()[1]
        &&& c.response==P::seal_model(f.t2,f.counter,Seq::empty(),f.plaintext)
        &&& exists|a:Seq<u8>,b:Seq<u8>,end:crate::Completion| P::open_model(f.t1,0,Seq::empty(),c.request)==Some(a)
            && crate::records::request_valid(a,r.request as usize) && c.before.allowed(a.skip(9),b,end)
            && c.after.calls()==c.before.calls().push((a.skip(9),b,end))
            && crate::composition::response_for(a,b,end,f.plaintext,r.response as usize)
    }),
{
    let t=c.live.channel();t.packet_operations(c.response,c.record);t.packet_operations(c.request,Seq::empty());
    let a=t.transcript()[0];let b=t.transcript()[1];
    assert(a.take(32)+a.skip(32) =~= a);assert(b.take(32)+b.skip(32) =~= b);
}

// The consumer supplies independently projected receiver fields, including split-key
// and empty-handshake agreement and the actual result of peer packet opening.
// No whole-run good-correspondence assumption is needed for this local matched case.
pub proof fn at_stopped_receipt<P:Primitives,N:Initiator,H:Handler>(c:Call<P,N,H>,owner:usize,
                            es:Seq<cv::Event>,cut:int,j:int,wire:Seq<u8>)
    requires c.authentic(),c.live.tied(owner),0<=cut<=j<es.len()-1,es[j]==sender(c),
        prior::observed(es,prior::Owner{key:c.live.returned().issue.offered.claim.key@,
              binding:c.live.returned().issue.offered.claim.binding@},c.live.channel().transcript()[0],c.response,wire),
        es.last().fields.er.len()==32,
        es.last().fields.er+es.last().fields.payload2_enc==c.live.channel().transcript()[1],
        es.last().fields.payload1.len()==0,es.last().fields.payload2.len()==0,
        es.last().fields.t1==c.live.channel().receive_key(),es.last().fields.t2==c.live.channel().send_key(),
        P::open_model(es.last().fields.t2,0,Seq::empty(),c.response)==Some(es.last().fields.plaintext),
        P::open_model(c.live.channel().send_key(),0,Seq::empty(),c.response)==Some(c.record),
    ensures prior::later(es,cut),es[j].fields==es.last().fields,
{
    let r=es.last().fields;let s=c.live.channel().transcript()[1];
    assert(s.take(32) =~= r.er);assert(s.skip(32) =~= r.payload2_enc);
    assert(r.payload1 =~= Seq::empty());assert(r.payload2 =~= Seq::empty());
    assert(es[j].fields==es.last().fields);
    assert(cv::sender(cv::Query::Receipt,es[j]));assert(prior::later(es,cut));
}
}
