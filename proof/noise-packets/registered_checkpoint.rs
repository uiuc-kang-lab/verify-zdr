// Model selection is a public type-level digest chosen for this registry.
// An associated constant fixes that value in ordinary Rust as well as Verus.
use super::*;
use event_scheduler::private_ports::Grant;
use event_scheduler::private_ports::ideal_port_events::shared_port_history::{
    self as shared, Client, Registry, Issued, Row,
};
use event_scheduler::private_ports::ideal_port_events::{Delivered,Phase as AccountPhase};

verus! {
pub trait Selection {
    const DIGEST:[u8;32];
}
pub struct Pinned<'m,'p,L:Loader,C:client::Primitives,F:FnMut()->bool,K:Selection> {
    model:Model<'m,'p,L,C,F>, selection:Ghost<Option<K>>,
}
impl<'m,'p,L:Loader,C:client::Primitives,F:FnMut()->bool,K:Selection> Pinned<'m,'p,L,C,F,K> {
    pub closed spec fn source(&self)->Model<'m,'p,L,C,F>{self.model}
    pub open spec fn pinned(&self)->bool {
        self.source().bound() && self.source().loaded().digest()==K::DIGEST
    }
}
impl<'m,'p,L:Loader,C:client::Primitives,F:FnMut()->bool,K:Selection> Handler for Pinned<'m,'p,L,C,F,K> {
    closed spec fn ready(&self)->bool{self.pinned() && self.model.ready()}
    closed spec fn calls(&self)->Seq<(Seq<u8>,Seq<u8>,Completion)>{self.model.calls()}
    closed spec fn allowed(&self,q:Seq<u8>,o:Seq<u8>,c:Completion)->bool{
        self.pinned() && self.model.allowed(q,o,c)
    }
    fn invoke(&mut self,q:&[u8],o:&mut[u8])->(c:Completion){self.model.invoke(q,o)}
}

pub fn accepts<L:Loader,K:Selection>(loaded:&Loaded<L>)->(ok:bool)
    ensures ok==(loaded.digest()==K::DIGEST),
{
    let actual=loaded.model.digest();let selected=K::DIGEST;
    let yes=confined_boundary::same_digest(&actual,&selected);
    assert(actual==loaded.digest());
    if yes {assert(actual =~= selected);}
    yes
}

pub fn admit<'b,'m,'p,G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,
    L:Loader,C:client::Primitives,F:FnMut()->bool,K:Selection>(
    registry:&mut Registry<'b,G,P,D,X,Pinned<'m,'p,L,C,F,K>>,registrar:&Registrar<'b>,pool:&mut Pool<X>,
    slot:usize,context:usize,id:[u8;8],loaded:&'m Loaded<L>,cache:&'m mut[u32],buffers:text::Buffers<'m>,cancelled:F,
    token:Approved<'p,C>)
    ->(result:Option<Issued<'b>>) where G::Reply:SecondReply,
    requires old(registry).valid(),old(pool).valid(),loaded.valid(),token.valid(),
        confined_inference::native_float::native_model(),forall|f:F| f.requires(()),
    ensures final(registry).valid(),final(pool).valid(),match result {
        Some(conn)=>{
            let g=conn.client.binding();let log=final(registry).log();
            &&& g.address()==(slot,context) && g.request_id()==id@ && conn.service.binding()==g
            &&& g.seat()==old(registry).rows().len() && conn.wire==g.seat()
            &&& shared::foreign(old(registry).rows(),final(registry).rows(),old(registry).log(),log,g.seat())
            &&& shared::for_grant(log,g)==seq![log.last()]
            &&& slot<old(pool).rows().len()
            &&& old(pool).rows()[slot as int] matches confined_boundary::source_transport_handoff::pool::Resident::Application(pair)
                && log.last()==Event::Connect(g,pair.client().session(),pair.client().transcript())
            &&& log.last() matches Event::Connect(gg,session,packets) && gg==g
                && session.key==token.approval().key && session.binding==token.approval().binding
                && packets.len()==2 && packets[0]==token.flight()
            &&& client::approval_matches::<C>(token.policy(),token.offer(),&token.challenge(),token.approval())
            &&& token.approval().deployment@[1]==K::DIGEST && L::hash_model(loaded.bytes())==K::DIGEST
        },
        None=>final(registry).rows()==old(registry).rows() && final(registry).log()==old(registry).log()
             && final(pool).rows()==old(pool).rows(),
    },
{
    if !accepts::<L,K>(loaded){return None;}
    let (model,mr,ms)=prepare(pool,slot,loaded,cache,buffers,cancelled,token)?;
    let ghost origin=model.origin();
    assert(origin.approved::<C>());
    let pins=Pinned{model,selection:Ghost(None)};
    assert(pins.ready());
    let out=registry.connect(registrar,pool,slot,context,pins,id,mr,ms);
    if let Some(conn)=&out {
        let ghost e=registry.log().last();
        assert(e==Event::Connect(conn.client.binding(),origin.resident,origin.transcript));
    }
    out
}

proof fn in_global<A:Handler>(log:Seq<Event<A>>,g:Grant,i:int)
    requires 0<=i<shared::for_grant(log,g).len(),
    ensures exists|j:int| 0<=j<log.len() && #[trigger] log[j]==shared::for_grant(log,g)[i],
    decreases log.len(),
{
    let pred=|e:Event<A>| e.grant()==g;
    if log.len()==0{
        assert(log =~= Seq::<Event<A>>::empty());
    }else{
        let p=log.drop_last();let last=log.last();
        assert(p.push(last) =~= log);
        p.lemma_filter_push(last,pred);
        if i<p.filter(pred).len(){
            in_global(p,g,i);
            let j=choose|j:int| 0<=j<p.len() && #[trigger] p[j]==shared::for_grant(p,g)[i];
            assert(log[j]==shared::for_grant(log,g)[i]);
        }else{
            assert(log[log.len() as int-1]==shared::for_grant(log,g)[i]);
        }
    }
}

pub open spec fn identity_or_collision<L:Loader>(actual:Seq<u8>,selected:Seq<u8>)->bool{
    actual==selected || collision::<L>(actual,selected)
}
proof fn classify<L:Loader>(actual:Seq<u8>,selected:Seq<u8>)
    requires L::hash_model(actual)==L::hash_model(selected),
    ensures identity_or_collision::<L>(actual,selected),
{}

pub open spec fn explains<'m,'p,L:Loader,C:client::Primitives,F:FnMut()->bool,K:Selection>(
    row:Row,e:Event<Pinned<'m,'p,L,C,F,K>>,selected:Seq<u8>)->bool{
    match e{
        Event::Complete(g,body,record,h,out,end,limit)=>{
            let m=h.source();let loader_bytes=m.loaded().after().skip(m.loaded().before().len() as int);
            let request=seq![1u8]+g.request_id()+body;
            &&& row.binding()==g && row.submitted()==Some(body) && row.completed()==Some(record)
            &&& m.origin().approved::<C>() && m.origin().policy.deployment@[1]==K::DIGEST
            &&& m.loaded().bytes()==loader_bytes && m.loaded().digest()==K::DIGEST
            &&& crate::permitted_response(bf16_weights(loader_bytes),m.shape(),request,out,end,record,limit)
            &&& identity_or_collision::<L>(loader_bytes,selected)
            &&& (loader_bytes==selected ==> crate::permitted_response(bf16_weights(selected),m.shape(),request,out,end,record,limit))
        },
        _=>false,
    }
}

// Quantifies over every issued account, including retired accounts, and uses
// the row's retained original request and qualified record from its own trace.
pub proof fn owner<'b,'m,'p,G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,
    L:Loader,C:client::Primitives,F:FnMut()->bool,K:Selection>(
    r:&Registry<'b,G,P,D,X,Pinned<'m,'p,L,C,F,K>>,k:usize,selected:Seq<u8>) where G::Reply:SecondReply,
    requires r.valid(),k<r.rows().len(),L::hash_model(selected)==K::DIGEST,
    ensures ({
        let row=r.rows()[k as int];let trace=shared::for_grant(r.log(),row.binding());
        if row.phase()==AccountPhase::Completed {
            trace.len()==3 && explains(row,trace[2],selected)
        }else{
            row.completed().is_none() && (row.phase()==AccountPhase::Connected ==> trace.len()==1)
                && (row.phase()!=AccountPhase::Connected ==> trace.len()==2)
        }
    }),
{
    r.owner_history(k);
    let row=r.rows()[k as int];let trace=shared::for_grant(r.log(),row.binding());
    if row.phase()==AccountPhase::Completed{
        in_global(r.log(),row.binding(),2);
        let j=choose|j:int| 0<=j<r.log().len() && #[trigger] r.log()[j]==trace[2];
        assert(r.log()[j].permitted());
        if let Event::Complete(g,body,record,h,out,end,limit)=trace[2]{
            assert(h.allowed(body,out,end));
            let m=h.source();
            classify::<L>(m.loaded().bytes(),selected);
            let q=seq![1u8]+g.request_id()+body;
            assert(q.subrange(9,q.len() as int) =~= body);
            assert(crate::permitted_response(bf16_weights(m.loaded().bytes()),m.shape(),q,out,end,record,limit));
        }
    }
}

// Call the actual private delivery and connect its returned bytes to the
// recipient's projected model explanation immediately, before any peer step.
pub fn deliver<'b,'m,'p,G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,
    L:Loader,C:client::Primitives,F:FnMut()->bool,K:Selection>(
    port:&Client<'b>,r:&mut Registry<'b,G,P,D,X,Pinned<'m,'p,L,C,F,K>>
)->(out:Option<Delivered>) where G::Reply:SecondReply,
    requires old(r).valid(),
    ensures final(r).valid(),shared::foreign(old(r).rows(),final(r).rows(),old(r).log(),final(r).log(),port.binding().seat()),
        (out matches Some(d) ==> old(r).ledger().base().view().at(port.binding().seat()).released()
            && old(r).ledger().base().view().at(port.binding().seat()).pending()==Some(d.returned())),
        match out {
            Some(Delivered::Qualified(p))=>{
                let k=port.binding().seat() as int;let row=final(r).rows()[k];
                let trace=shared::for_grant(final(r).log(),port.binding());
                &&& row.binding()==port.binding() && row.completed()==Some(p.record@)
                &&& row.submitted()==old(r).rows()[k].submitted() && row.phase()==AccountPhase::Completed
                &&& forall|selected:Seq<u8>| L::hash_model(selected)==K::DIGEST ==>
                        #[trigger] explains(row,trace[2],selected)
            },
            Some(Delivered::Unmatched(_))=>final(r).log()==old(r).log() && final(r).rows()[port.binding().seat() as int].phase()==AccountPhase::ValidatedOnly,
            None=>final(r).rows()==old(r).rows() && final(r).log()==old(r).log(),
        },
{
    let out=port.deliver(r);
    if let Some(Delivered::Qualified(_))=&out{
        proof {
            let k=port.binding().seat();let row=r.rows()[k as int];
            assert(k<r.rows().len() && row.binding()==port.binding());
            let trace=shared::for_grant(r.log(),port.binding());
            assert forall|selected:Seq<u8>| L::hash_model(selected)==K::DIGEST
                    implies #[trigger] explains(row,trace[2],selected) by {owner(r,k,selected);}
        }
    }
    out
}
}
