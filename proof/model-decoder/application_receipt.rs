// The private client opening and the public attempted receipt have different values.
// The former is an application record. The latter contains the ciphertext digest.
use crate::{application_record as record, client_receipt::{matching_send, receipt_for_model, ModelSend}};
use confined_boundary::{client, composition::Transport, effects::{self, Hash, ClientTransport},
    finite_oracle::{self as finite, Law}, policy, records, receipt_attempts as attempts,
    receipt_channel_hybrid as channel, receipt_channel_trace as packets, receipt_experiment as experiment,
    transcript::{ClientRun, History, Lane}, Completion};
use confined_inference::{application_text as app, decoder::bf16_weights};
use vstd::prelude::*;

verus! {
pub struct Visit<'a,P:client::Primitives,S:Transport> {
    pub audit:ClientRun<ClientTransport<P>>, pub send:ModelSend<S>,
    pub before:Seq<u8>,pub after:Seq<u8>,pub offer:Seq<u8>,pub policy:policy::Policy<'a>,
    pub nonce:[u8;32],pub id:[u8;8],pub incoming:Seq<u8>,pub plaintext:Seq<u8>,
    pub source:experiment::Source<ClientTransport<P>>,pub history:History,pub lane:Lane,
    pub packet:Seq<u8>,pub model:Seq<u8>,pub trace:app::Trace,pub body:Seq<u8>,pub capacity:usize,
}

impl<'a,P:client::Primitives,S:Transport> Visit<'a,P,S> {
    pub open spec fn opened(self) -> Seq<u8> {
        self.plaintext.take(self.audit.request.unwrap().received.len() as int-16)
    }

    // Raw packet origin is charged separately, so it is deliberately absent here.
    pub open spec fn ready<D:Hash>(self) -> bool {
        let r=self.audit.request.unwrap();
        let attempt=experiment::actual(self.source,self.history,self.lane);
        &&& receipt_for_model::<P,D,S>(self.audit,self.send,self.before,self.after,self.offer,
            self.policy,&self.nonce,&self.id,self.incoming,self.plaintext)
        &&& self.audit.request is Some && r.events.len()==2 && self.opened()[9]==0
        &&& self.send.event is Encrypted &&
            self.send.event->Encrypted_before.incoming(self.send.input)==Some(self.packet)
        &&& self.send.weights==bf16_weights(self.model) && self.send.shape==app::shape()
        &&& self.send.response_limit==self.capacity && self.capacity<=61440
        &&& self.send.calls.last().1.len()==self.capacity
        &&& attempts::first(self.history,self.lane)<self.history.len()
        &&& attempt is Established && attempt->Established_report==r
        &&& self.model.len()==1192099840
        &&& records::request_valid(self.packet,61440) &&
            records::inference_request_valid(self.packet.skip(9),16384,256)
        &&& app::captured(self.model,self.packet.skip(17),records::token_count(self.packet.skip(9)) as usize,
            self.trace,self.body,self.capacity as nat)
    }

    pub open spec fn origin(self)->bool {
        matching_send(self.audit.approved.unwrap().transport(),self.send.event,
            self.audit.request.unwrap().received,self.opened())
    }

    pub open spec fn consistent<D:Hash>(self)->bool {
        let r=self.audit.request.unwrap();
        let visible=channel::packets(packets::collected::<ClientTransport<P>,D>(self.source,self.history),self.lane);
        &&& self.opened()==record::wire(self.packet,0,self.body)
        &&& self.opened().skip(10)==self.body && self.id@==self.packet.subrange(1,9)
        &&& r.events[1].bytes()==D::digest(self.send.event.bytes())@
        &&& r.writes()==(effects::frame(r.events[0].bytes())+effects::frame(D::digest(self.send.event.bytes())@))
            .take(r.public().accepted as int)
        &&& visible.receipt==Some(effects::frame(D::digest(self.send.event.bytes())@))
    }
}

pub proof fn matching_receipt<'a,P:client::Primitives,D:Hash,S:Transport>(v:Visit<'a,P,S>)
    requires v.ready::<D>(), v.origin(),
    ensures v.consistent::<D>(),
{
    let r=v.audit.request.unwrap();
    let send=v.send;
    let opened=v.opened();
    let (accepted,output,c)=choose|accepted:Seq<u8>,output:Seq<u8>,c:Completion|
        send.event->Encrypted_before.incoming(send.input)==Some(accepted)
            && send.calls==send.prior.push((accepted.skip(9),output,c))
            && crate::permitted_response(send.weights,send.shape,accepted,output,c,opened,send.response_limit);
    assert(accepted==v.packet);
    assert(send.calls.last()==(accepted.skip(9),output,c));
    record::request_record(v.model,v.packet,v.trace,v.body,v.capacity);
    let native=record::wire(v.packet,0,v.body);
    let workspace=app::workspace(v.body,v.capacity as nat);
    crate::response_independent_of_history(bf16_weights(v.model),app::shape(),v.packet,
        output,c,opened,workspace,Completion::Complete(v.body.len() as usize),native,v.capacity);
    assert forall|i:int| 0<=i<8 implies #[trigger] v.id@[i]==v.packet.subrange(1,9)[i] by {
        assert(opened[i+1]==v.id@[i]);
    }
    assert(v.id@ =~= v.packet.subrange(1,9));
    let frames=effects::framed(r.events);
    let written=choose|n:int| 0<=n<=frames.len() && r.after==r.before+frames.take(n);
    assert(r.writes() =~= frames.take(written));
    assert(r.events =~= seq![r.events[0],r.events[1]]);
    reveal_with_fuel(effects::framed,3);
    assert(frames == effects::frame(r.events[0].bytes())+effects::frame(r.events[1].bytes()));
    packets::recorded::<ClientTransport<P>,D>(v.source,v.history,v.lane);
}

// Counts visits with their supplied integer weights. A failed origin is counted
// even when its record happens to agree. Zero-weight rows impose no hypotheses.
pub proof fn wrong_receipt_mass<'a,P:client::Primitives,D:Hash,S:Transport>(visits:Law<Visit<'a,P,S>>)
    requires forall|i:int| 0<=i<visits.len() && visits[i].1>0 ==> #[trigger] visits[i].0.ready::<D>(),
    ensures finite::expectation(visits,|v:Visit<'a,P,S>| if v.consistent::<D>() {0nat} else {1nat}) <=
        finite::expectation(visits,|v:Visit<'a,P,S>| if v.origin() {0nat} else {1nat}),
    decreases visits.len(),
{
    if visits.len()>0 {
        let previous=visits.drop_last();
        assert forall|i:int| 0<=i<previous.len() && previous[i].1>0 implies #[trigger] previous[i].0.ready::<D>() by {
            assert(previous[i]==visits[i]);
        }
        wrong_receipt_mass::<P,D,S>(previous);
        let k=visits.len() as int-1;
        assert(visits[k]==visits.last());
        if visits[k].1>0 && visits[k].0.origin() {
            matching_receipt::<P,D,S>(visits[k].0);
        }
    }
}
}
