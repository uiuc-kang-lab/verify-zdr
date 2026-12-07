// One checkpoint is chosen independently of every observed inference visit.
use crate::{application_receipt::{self, Visit}, application_record as record, startup};
use confined_boundary::{
    artifact_loader::{self, Primitives as Loader}, client, composition::Transport, effects::{Emission, Hash, PublicKind},
    finite_oracle::{self as finite, Law}, Completion,
};
use confined_inference::{application_text as app, decoder::bf16_weights};
use vstd::prelude::*;

verus! {

pub open spec fn distinct_collision<L:Loader>(left:Seq<u8>,right:Seq<u8>)->bool {
    left!=right && L::hash_model(left)==L::hash_model(right)
}

// Use the original owned loader with the configured deployment's model field.
// Its private contents and the newly received suffix identify the same witness.
pub fn load_selected<L:Loader>(loader:&mut L, expected:usize, maximum:usize,
    deployment:&[[u8;32];4], Ghost(selected):Ghost<Seq<u8>>)
    ->(result:Result<artifact_loader::Authenticated<L::Buffer>,artifact_loader::Error<L::Error>>)
    requires L::hash_model(selected)==deployment@[1],
    ensures match result {
        Ok(a)=>{
            let actual=final(loader).received().skip(old(loader).received().len() as int);
            &&& a.contents()==actual && a.expected_digest()==deployment@[1] && final(loader).eof()
            &&& actual==selected || distinct_collision::<L>(actual,selected)
        },
        Err(_)=>true,
    },
{
    let result=artifact_loader::load(loader,expected,maximum,&deployment[1]);
    proof {
        if result is Ok {
            assert(loader.received().skip(old(loader).received().len() as int) =~= result->Ok_0.contents());
        }
    }
    result
}

pub open spec fn client_request<'a,P:client::Primitives,S:Transport>(v:Visit<'a,P,S>)->Seq<u8> {
    v.audit.request.unwrap().events[0]->Encrypted_plaintext
}

pub open spec fn same_model_field(issued:Seq<u8>, received:Seq<u8>)->bool {
    issued.subrange(68,100)==received.subrange(68,100)
}

// A frame read can leave arbitrary trailing bytes in the client's offer buffer.
pub proof fn delivered_offer(issued:Seq<u8>, received:Seq<u8>)
    requires 176<=issued.len()<=received.len(), issued==received.take(issued.len() as int),
    ensures same_model_field(issued,received),
{
    assert(issued.subrange(68,100) =~= received.subrange(68,100));
}

pub struct Session<'a,P:client::Primitives,S:Transport> {
    pub visit:Visit<'a,P,S>,
    pub loader_before:Seq<u8>,
    pub loader_after:Seq<u8>,
    pub server_events:Seq<Emission<S>>,
    pub send_index:nat,
}

impl<'a,P:client::Primitives,S:Transport> Session<'a,P,S> {
    pub open spec fn loaded(self)->Seq<u8> {
        self.loader_after.skip(self.loader_before.len() as int)
    }

    // The served loader's newly received suffix and advertised field are the
    // observations in load_and_serve. The applicable native capture describes
    // that suffix. Matching receipts must also agree on the request and the advertised model slot.
    pub open spec fn ready<L:Loader,D:Hash>(self, selected:Seq<u8>)->bool {
        let v=self.visit;
        let issued=self.server_events[0].bytes();
        &&& v.ready::<D>()
        &&& v.audit.request.unwrap().events[0] is Encrypted
        &&& v.origin() ==> v.send.event->Encrypted_before.incoming(v.send.input)==Some(client_request(v))
        &&& self.loader_after==self.loader_before+v.model
        &&& self.send_index<self.server_events.len() && self.server_events[self.send_index as int]==v.send.event
        &&& self.server_events[0] is Public && self.server_events[0]->Public_kind==PublicKind::Offer
        &&& 176<=issued.len() && issued.len()<=v.offer.len()
        &&& issued.subrange(68,100)==L::hash_model(self.loaded())@
        &&& v.origin() ==> same_model_field(issued,v.offer)
        &&& L::hash_model(selected)==v.policy.deployment@[1]
    }

    pub open spec fn checkpoint_collision<L:Loader>(self,selected:Seq<u8>)->bool {
        distinct_collision::<L>(self.loaded(),selected)
    }
}

// The client's actual private plaintext itself must be a successful response
// under the chosen model. Every other permitted success for those same public
// inputs must give that exact wire record, regardless of the earlier cache.
pub open spec fn checkpoint_response<'a,P:client::Primitives,S:Transport>(
    v:Visit<'a,P,S>, selected:Seq<u8>)->bool {
    let plaintext=v.opened();
    let bytes=plaintext.skip(10);
    let weights=bf16_weights(selected);
    let request=client_request(v);
    &&& crate::permitted_response(weights,app::shape(),request,app::workspace(bytes,v.capacity as nat),
            Completion::Complete(bytes.len() as usize),plaintext,v.capacity)
    &&& forall|alternative:Seq<u8>,c:Completion,reply:Seq<u8>|
        alternative.len()==v.capacity && reply[9]==0 &&
        #[trigger] crate::permitted_response(weights,app::shape(),request,alternative,c,reply,v.capacity)
        ==> reply==plaintext
}

// Apply client approval to the actual parsed prefix. Independent offers that
// happen to share a transport receive are never silently identified here.
pub proof fn actual_hash<'a,L:Loader,P:client::Primitives,S:Transport,D:Hash>(
    s:Session<'a,P,S>, selected:Seq<u8>)
    requires s.ready::<L,D>(selected), s.visit.origin(),
    ensures L::hash_model(s.loaded())==L::hash_model(selected),
{
    let v=s.visit;
    let a=v.audit.approved.unwrap().approval();
    let k=choose|k:int| 176<=k<=v.offer.len() &&
        client::approval_matches::<P>(v.policy,#[trigger] v.offer.take(k),&v.nonce,a);
    let encoded=v.offer.take(k);
    let issued=s.server_events[0].bytes();
    assert(encoded.subrange(68,100) =~= issued.subrange(68,100));
    startup::approved_model::<L,P>(s.loaded(),encoded,v.policy,&v.nonce,a);
}

pub proof fn checkpoint_agreement<'a,P:client::Primitives,S:Transport,D:Hash>(
    v:Visit<'a,P,S>, selected:Seq<u8>)
    requires v.ready::<D>(), v.origin(), v.model==selected, v.packet==client_request(v),
    ensures checkpoint_response::<P,S>(v,selected), v.consistent::<D>(),
{
    assert(client_request(v)==v.packet);
    application_receipt::matching_receipt::<P,D,S>(v);
    record::request_record(v.model,v.packet,v.trace,v.body,v.capacity);
    let primary=app::workspace(v.body,v.capacity as nat);
    let c=Completion::Complete(v.body.len() as usize);
    assert forall|other:Seq<u8>,d:Completion,r:Seq<u8>| other.len()==v.capacity && r[9]==0 &&
        #[trigger] crate::permitted_response(bf16_weights(selected),app::shape(),v.packet,other,d,r,v.capacity)
        implies r==v.opened() by {
        crate::response_independent_of_history(bf16_weights(selected),app::shape(),v.packet,
            primary,c,v.opened(),other,d,r,v.capacity);
    }
}

pub proof fn wrong_checkpoint<'a,L:Loader,P:client::Primitives,S:Transport,D:Hash>(
    s:Session<'a,P,S>, selected:Seq<u8>)
    requires s.ready::<L,D>(selected),
    ensures !checkpoint_response::<P,S>(s.visit,selected) ==> !s.visit.origin() || s.checkpoint_collision::<L>(selected),
{
    if s.visit.origin() {
        actual_hash::<L,P,S,D>(s,selected);
        assert(s.loaded() =~= s.visit.model);
        if s.loaded()==selected {checkpoint_agreement::<P,S,D>(s.visit,selected);}
    }
}

pub type Trial<'a,P,S> = Seq<Session<'a,P,S>>;

pub open spec fn scoped<'a,L:Loader,P:client::Primitives,S:Transport,D:Hash>(t:Trial<'a,P,S>,selected:Seq<u8>)->bool {
    forall|i:int| 0<=i<t.len() ==> #[trigger] t[i].ready::<L,D>(selected)
}
pub open spec fn wrong<'a,P:client::Primitives,S:Transport>(t:Trial<'a,P,S>,selected:Seq<u8>)->bool {
    exists|i:int| 0<=i<t.len() && !#[trigger] checkpoint_response::<P,S>(t[i].visit,selected)
}
pub open spec fn missing_origin<'a,P:client::Primitives,S:Transport>(t:Trial<'a,P,S>)->bool {
    exists|i:int| 0<=i<t.len() && !#[trigger] t[i].visit.origin()
}
pub open spec fn collision<'a,L:Loader,P:client::Primitives,S:Transport>(t:Trial<'a,P,S>,selected:Seq<u8>)->bool {
    exists|i:int| 0<=i<t.len() && #[trigger] t[i].checkpoint_collision::<L>(selected)
}

pub proof fn wrong_trial<'a,L:Loader,P:client::Primitives,S:Transport,D:Hash>(t:Trial<'a,P,S>,selected:Seq<u8>)
    requires scoped::<L,P,S,D>(t,selected),
    ensures wrong::<P,S>(t,selected) ==> missing_origin(t) || collision::<L,P,S>(t,selected),
{
    if wrong::<P,S>(t,selected) {
        let i=choose|i:int| 0<=i<t.len() && !#[trigger] checkpoint_response::<P,S>(t[i].visit,selected);
        wrong_checkpoint::<L,P,S,D>(t[i],selected);
    }
}

// A draw can contain any number of dependent sessions, including zero.
// The fixed selection remains outside the law. Only positive-mass draws
// require the observations; the union bound allows overlapping bad events.
pub proof fn wrong_mass<'a,L:Loader,P:client::Primitives,S:Transport,D:Hash>(
    draws:Law<Trial<'a,P,S>>, selected:Seq<u8>)
    requires forall|i:int| 0<=i<draws.len() && draws[i].1>0 ==> #[trigger] scoped::<L,P,S,D>(draws[i].0,selected),
    ensures
        finite::expectation(draws,|t:Trial<'a,P,S>| if wrong::<P,S>(t,selected) {1nat} else {0nat}) <=
        finite::expectation(draws,|t:Trial<'a,P,S>|
            if missing_origin(t) || collision::<L,P,S>(t,selected) {1nat} else {0nat}),
        finite::expectation(draws,|t:Trial<'a,P,S>| if wrong::<P,S>(t,selected) {1nat} else {0nat}) <=
        finite::expectation(draws,|t:Trial<'a,P,S>| if missing_origin(t) {1nat} else {0nat}) +
        finite::expectation(draws,|t:Trial<'a,P,S>| if collision::<L,P,S>(t,selected) {1nat} else {0nat}),
    decreases draws.len(),
{
    if draws.len()>0 {
        let pre=draws.drop_last();
        assert forall|i:int| 0<=i<pre.len() && pre[i].1>0 implies #[trigger] scoped::<L,P,S,D>(pre[i].0,selected) by {
            assert(draws[i]==pre[i]);
        }
        wrong_mass::<L,P,S,D>(pre,selected);
        let k=draws.len() as int-1;
        assert(draws[k]==draws.last());
        if draws[k].1>0 {wrong_trial::<L,P,S,D>(draws[k].0,selected);}
    }
}
}
