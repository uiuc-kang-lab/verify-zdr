// A sealed loader receipt and its single admission into the private ideal-event ledger.
use super::*;
use confined_boundary::{artifact_loader::{self,Primitives as Loader}, client,handshake::Session,
    policy, composition::Transport, noise_nk::Primitives as Noise,source_transport_handoff::pool::Pool};
use confined_inference::decoder::bf16_weights;
use event_scheduler::{SecondReply,application_lane::Digest,flight_sessions::{TrafficOracle,first_read_pool::flight_stream::flight_history::PublicProjection}};
use event_scheduler::private_ports::{Registrar,ideal_port_events::{Ledger,Connection,Event,Phase,Kind}};
use crate::startup;

verus! {
pub struct Loaded<L:Loader> {
    model:artifact_loader::Authenticated<L::Buffer>,
    before:Ghost<Seq<u8>>,after:Ghost<Seq<u8>>,eof:Ghost<bool>,
}
impl<L:Loader> Loaded<L> {
    pub closed spec fn bytes(&self)->Seq<u8>{self.model.contents()}
    pub closed spec fn digest(&self)->[u8;32]{self.model.expected_digest()}
    pub closed spec fn before(&self)->Seq<u8>{self.before@}
    pub closed spec fn after(&self)->Seq<u8>{self.after@}
    pub closed spec fn valid(&self)->bool {
        &&& self.eof@ && self.after()==self.before()+self.bytes()
        &&& self.bytes()==self.after().skip(self.before().len() as int)
        &&& L::hash_model(self.bytes())==self.digest()
    }
}
pub fn load<L:Loader>(loader:&mut L,expected:usize,maximum:usize,deployment:&[[u8;32];4])
    ->(result:Result<Loaded<L>,artifact_loader::Error<L::Error>>)
    ensures result matches Ok(m) ==> m.valid() && m.digest()==deployment@[1] && m.before()==old(loader).received()
        && m.after()==final(loader).received() && final(loader).eof() && m.bytes().len()==expected && expected<=maximum,
{
    let before=Ghost(loader.received());
    let model=artifact_loader::load(loader,expected,maximum,&deployment[1])?;
    assert(loader.received().skip(before@.len() as int) =~= model.contents());
    Ok(Loaded{model,before,after:Ghost(loader.received()),eof:Ghost(loader.eof())})
}

pub struct Admission<'p> {
    pub policy:policy::Policy<'p>,pub encoded:Seq<u8>,pub nonce:[u8;32],pub approval:client::Approval,
    pub resident:Session,pub transcript:Seq<Seq<u8>>,
    pub client_session:Session,pub client_transcript:Seq<Seq<u8>>,pub checked_first:Seq<u8>,pub checked_second:Seq<u8>,
    pub request_limit:usize,pub response_limit:usize,
}
impl<'p> Admission<'p> {
    pub open spec fn approved<C:client::Primitives>(&self)->bool {
        &&& client::approval_matches::<C>(self.policy,self.encoded,&self.nonce,self.approval)
        &&& self.resident.key==self.approval.key && self.resident.binding==self.approval.binding
        &&& self.client_session==self.resident && self.client_transcript==self.transcript
        &&& self.transcript==seq![self.checked_first,self.checked_second]
        &&& self.request_limit==self.approval.max_request && self.response_limit==self.approval.max_response
    }
}

pub struct Model<'m,'p,L:Loader,C:client::Primitives,F:FnMut()->bool> {
    producer:Producer<'m,F>,loaded:&'m Loaded<L>,admission:Ghost<Admission<'p>>,marker:Ghost<Option<C>>,
}
impl<'m,'p,L:Loader,C:client::Primitives,F:FnMut()->bool> Model<'m,'p,L,C,F> {
    pub closed spec fn loaded(&self)->Loaded<L>{*self.loaded}
    pub closed spec fn origin(&self)->Admission<'p>{self.admission@}
    pub closed spec fn weights(&self)->Seq<f32>{self.producer.weights()}
    pub closed spec fn shape(&self)->text::Shape{self.producer.shape()}
    pub open spec fn bound(&self)->bool {
        &&& self.loaded().valid() && self.origin().approved::<C>()
        &&& self.loaded().digest()==self.origin().policy.deployment@[1]
        &&& self.loaded().digest()@==self.origin().encoded.subrange(68,100)
        &&& self.weights()==bf16_weights(self.loaded().bytes())
    }
}
impl<'m,'p,L:Loader,C:client::Primitives,F:FnMut()->bool> Handler for Model<'m,'p,L,C,F> {
    closed spec fn ready(&self)->bool {self.bound() && self.producer.ready()}
    closed spec fn calls(&self)->Seq<(Seq<u8>,Seq<u8>,Completion)> {self.producer.calls()}
    closed spec fn allowed(&self,q:Seq<u8>,out:Seq<u8>,end:Completion)->bool {
        self.bound() && crate::allowed(self.weights(),self.shape(),q,out,end)
    }
    fn invoke(&mut self,request:&[u8],output:&mut[u8])->(c:Completion)
        ensures final(self).origin()==old(self).origin(),final(self).loaded()==old(self).loaded(),
            final(self).weights()==old(self).weights(),final(self).shape()==old(self).shape(),
    { self.producer.invoke(request,output) }
}

// Preserve the actual accepted handshake while the emitted first flight travels.
// Consuming this token at admission completes that very handshake.
pub struct Approved<'p,C:client::Primitives> {
    accepted:client::Accepted<C::Handshake>,policy:policy::Policy<'p>,nonce:[u8;32],
    encoded:Ghost<Seq<u8>>,digest:[u8;32],first:[u8;48],
}
impl<'p,C:client::Primitives> Approved<'p,C> {
    pub closed spec fn valid(&self)->bool {
        &&& self.accepted.valid() && self.accepted.first()==self.first@
        &&& client::approval_matches::<C>(self.policy,self.encoded@,&self.nonce,self.accepted.approval())
        &&& self.digest@==self.encoded@.subrange(68,100)
    }
    pub closed spec fn policy(&self)->policy::Policy<'p>{self.policy}
    pub closed spec fn offer(&self)->Seq<u8>{self.encoded@}
    pub closed spec fn challenge(&self)->[u8;32]{self.nonce}
    pub closed spec fn flight(&self)->Seq<u8>{self.first@}
    pub closed spec fn request_limit(&self)->u32{self.accepted.approval().max_request}
    pub closed spec fn approval(&self)->client::Approval{self.accepted.approval()}
}
pub fn approve<'p,C:client::Primitives>(client:&mut C,policy:policy::Policy<'p>,nonce:&[u8;32],
    encoded:&[u8],first:&mut[u8;48])->(result:Option<Approved<'p,C>>)
    ensures result matches Some(t) ==> t.valid() && t.policy()==policy && t.offer()==encoded@
        && t.challenge()==*nonce && t.flight()==final(first)@,
{
    let copy=policy::Policy{platform:policy.platform,measurement:policy.measurement,deployment:policy.deployment};
    let accepted=client::approve(client,copy,nonce,encoded,first)?;
    proof {
        client::accepted_binding::<C>(policy,encoded@,nonce,accepted,first@);
        client::checkpoint_first::<C>(policy,encoded@,nonce,accepted,first@);
    }
    if encoded.len()<100 {return None;}
    let mut digest=[0u8;32];
    digest.copy_from_slice(&encoded[68..100]);
    Some(Approved{accepted,policy,nonce:*nonce,encoded:Ghost(encoded@),digest,first:*first})
}

pub fn admit<'b,'m,'p,G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,
    L:Loader,C:client::Primitives,F:FnMut()->bool>(
    ledger:&mut Ledger<'b,G,P,D,X,Model<'m,'p,L,C,F>>,registrar:&Registrar<'b>,pool:&mut Pool<X>,
    slot:usize,context:usize,id:[u8;8],loaded:&'m Loaded<L>,cache:&'m mut[u32],buffers:text::Buffers<'m>,cancelled:F,
    token:Approved<'p,C>)
    ->(result:Option<Connection<'b>>) where G::Reply:SecondReply,
    requires old(ledger).valid(),old(pool).valid(),loaded.valid(),token.valid(),
        confined_inference::native_float::native_model(),forall|f:F| f.requires(()),
    ensures final(ledger).valid(),final(pool).valid(),match result {
        Some(conn)=> {
            let g=conn.client.grant();
            &&& g.address()==(slot,context) && g.request_id()==id@ && conn.service.binding()==g
            &&& conn.client.disciplined() && conn.client.phase()==Phase::Connected
            &&& conn.client.history()==seq![Kind::Connect] && conn.wire==g.seat()
            &&& conn.client.limit()==token.request_limit() && final(ledger).base().matches(g)
            &&& final(ledger).log().len()==old(ledger).log().len()+1
            &&& final(ledger).log().last() is Connect
            &&& client::approval_matches::<C>(token.policy(),token.offer(),&token.challenge(),token.approval())
            &&& token.approval().deployment@[1]==L::hash_model(loaded.bytes())
        },
        None=>final(ledger).log()==old(ledger).log(),
    },
{
    let Approved{accepted,policy,nonce,encoded,digest,first}=token;
    if !confined_boundary::same_digest(&loaded.model.digest(),&digest) {return None;}
    proof {startup::approved_model::<L,C>(loaded.bytes(),encoded@,policy,&nonce,accepted.approval());}
    let pair=pool.fresh_ref(slot)?;
    let resident=pair.borrow_channels().0;
    let peer=resident.checkpoint_session();
    let seen=accepted.checkpoint_session();
    if !confined_boundary::same_digest(&peer.key,&seen.key) || !confined_boundary::same_digest(&peer.binding,&seen.binding) {return None;}
    let flights=resident.handshake_packets();
    if !policy::same_bytes(&first,&flights[0]) {return None;}
    let ghost approval=accepted.approval();
    let established=accepted.finish(&flights[1])?;
    let (mr,ms)=established.limits();
    let origin=Ghost(Admission{policy,encoded:encoded@,nonce,approval,resident:peer,
        transcript:resident.transcript(),client_session:established.transport().session(),
        client_transcript:established.transport().transcript(),checked_first:first@,checked_second:flights[1]@,
        request_limit:mr as usize,response_limit:ms as usize});
    let producer=match Producer::from_authenticated(&loaded.model,cache,buffers,cancelled){Ok(p)=>p,Err(())=>return None};
    let handler=Model{producer,loaded,admission:origin,marker:Ghost(None)};
    assert(origin@.resident.key==approval.key && origin@.resident.binding==approval.binding);
    assert(origin@.client_session==peer);
    assert(origin@.client_transcript==resident.transcript());
    assert(origin@.transcript==seq![origin@.checked_first,origin@.checked_second]);
    assert(origin@.request_limit==approval.max_request && origin@.response_limit==approval.max_response);
    assert(client::approval_matches::<C>(policy,encoded@,&nonce,approval));
    assert(origin@.approved::<C>());
    assert(loaded.digest()==origin@.policy.deployment@[1]);
    assert(loaded.digest()@==origin@.encoded.subrange(68,100));
    assert(handler.weights()==bf16_weights(loaded.bytes()));
    assert(handler.bound() && handler.producer.ready());
    assert(handler.ready());
    assert(approval==token.approval());
    assert(token.approval().deployment@[1]==L::hash_model(loaded.bytes()));
    assert(client::approval_matches::<C>(token.policy(),token.offer(),&token.challenge(),token.approval()));
    assert(mr==token.request_limit());
    ledger.connect(registrar,pool,slot,context,handler,id,mr as usize,ms as usize)
}

pub open spec fn collision<L:Loader>(actual:Seq<u8>,selected:Seq<u8>)->bool {
    super::checkpoint_receipt_collision::distinct_collision::<L>(actual,selected)
}
pub proof fn qualified<'b,'m,'p,G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,
    L:Loader,C:client::Primitives,F:FnMut()->bool>(
    ledger:&Ledger<'b,G,P,D,X,Model<'m,'p,L,C,F>>,i:int,selected:Seq<u8>) where G::Reply:SecondReply,
    requires ledger.valid(),0<=i<ledger.log().len(),
    ensures match ledger.log()[i] {
        Event::Complete(g,body,record,source,out,end,limit)=>{
            let actual=source.loaded().bytes();
            let q=seq![1u8]+g.request_id()+body;
            &&& source.bound() && source.origin().approved::<C>()
            &&& crate::permitted_response(bf16_weights(actual),source.shape(),q,out,end,record,limit)
            &&& L::hash_model(selected)==source.origin().policy.deployment@[1] ==> {
                ||| actual==selected && crate::permitted_response(bf16_weights(selected),source.shape(),q,out,end,record,limit)
                ||| collision::<L>(actual,selected)
            }
        },_=>true,
    },
{
    assert(ledger.log()[i].permitted());
    if let Event::Complete(g,body,record,source,out,end,limit)=ledger.log()[i] {
        assert(source.allowed(body,out,end));
        let q=seq![1u8]+g.request_id()+body;
        assert(q.subrange(9,q.len() as int) =~= body);
    }
}

// One independently selected public checkpoint for an arbitrary shared history.
pub open spec fn selected_event<'m,'p,L:Loader,C:client::Primitives,F:FnMut()->bool>(
    e:Event<Model<'m,'p,L,C,F>>,selected:Seq<u8>)->bool {
    match e {
        Event::Complete(_,_,_,source,_,_,_)=>L::hash_model(selected)==source.origin().policy.deployment@[1],
        _=>true,
    }
}
pub open spec fn permitted_event<'m,'p,L:Loader,C:client::Primitives,F:FnMut()->bool>(
    e:Event<Model<'m,'p,L,C,F>>,selected:Seq<u8>)->bool {
    match e {
        Event::Complete(g,body,record,source,out,end,limit)=>
            crate::permitted_response(bf16_weights(selected),source.shape(),seq![1u8]+g.request_id()+body,out,end,record,limit),
        _=>true,
    }
}
pub open spec fn event_collision<'m,'p,L:Loader,C:client::Primitives,F:FnMut()->bool>(
    e:Event<Model<'m,'p,L,C,F>>,selected:Seq<u8>)->bool {
    match e {
        Event::Complete(_,_,_,source,_,_,_)=>collision::<L>(source.loaded().after().skip(source.loaded().before().len() as int),selected),
        _=>false,
    }
}
pub proof fn history<'b,'m,'p,G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,
    L:Loader,C:client::Primitives,F:FnMut()->bool>(
    ledger:&Ledger<'b,G,P,D,X,Model<'m,'p,L,C,F>>,selected:Seq<u8>) where G::Reply:SecondReply,
    requires ledger.valid(),
        forall|i:int| 0<=i<ledger.log().len() ==> #[trigger] selected_event(ledger.log()[i],selected),
    ensures forall|i:int| 0<=i<ledger.log().len() ==> #[trigger] permitted_event(ledger.log()[i],selected)
            || event_collision(ledger.log()[i],selected),
{
    assert forall|i:int| 0<=i<ledger.log().len() implies #[trigger] permitted_event(ledger.log()[i],selected)
            || event_collision(ledger.log()[i],selected) by {
        assert(selected_event(ledger.log()[i],selected));
        qualified(ledger,i,selected);
    }
}
}
