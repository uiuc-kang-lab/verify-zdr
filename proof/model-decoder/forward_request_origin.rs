// The two prerequisites in the selected-checkpoint reduction concern two
// different byte strings: the client request and the server's attested model.
use crate::{adaptive_receipt_origin as reverse, application_receipt::Visit,
    approved_checkpoint_receipt as approved, service};
use confined_boundary::{artifact_loader::Primitives as Loader,client,composition::Transport,
    effects::{self,Hash,PublicKind,ServerTransport},finite_oracle::{self as law,Law},
    handshake::Endpoint,preimage,receipt_public_law as public,server};
use reverse::{Fields,Shape};
use vstd::prelude::*;

verus! {
pub enum Event<F> { Send(F), Open(F) }

// The forward CryptoVerif query has just the two events and no receipt field.
// The matrix retains exact tuple equality at every earlier send.
pub open spec fn pattern<F>(events:Seq<Event<F>>)->Seq<Shape> {
    Seq::new(events.len(),|i:int| match events[i] {
        Event::Send(_)=>Shape::Send,
        Event::Open(f)=>Shape::Issue(Seq::new(i as nat,|j:int| events[j]==Event::Send(f)),true),
    })
}
pub open spec fn encode<F>(log:Seq<Event<F>>,bytes:spec_fn(F)->Fields)->Seq<Event<Fields>> {
    Seq::new(log.len(),|i:int| match log[i] {
        Event::Send(f)=>Event::Send(bytes(f)),Event::Open(f)=>Event::Open(bytes(f)),
    })
}
pub proof fn serialize_query<F>(log:Seq<Event<F>>,bytes:spec_fn(F)->Fields)
    ensures reverse::violated(pattern(encode(log,bytes))) ==> reverse::violated(pattern(log)),
{
    let raw=pattern(log);let mapped=pattern(encode(log,bytes));
    if !reverse::violated(raw) {
        let pick=choose|pick:spec_fn(int)->int| reverse::injection(raw,pick);
        assert forall|i:int| 0<=i<mapped.len() && (#[trigger] mapped[i]) is Issue implies
            mapped[i]->Issue_1 && 0<=pick(i)<mapped[i]->Issue_0.len() && mapped[i]->Issue_0[pick(i)] by {
            assert(raw[i] is Issue);
            assert(raw[i]->Issue_0[pick(i)]);
            assert(log[pick(i)]==Event::Send(log[i]->Open_0));
        }
        assert forall|i:int,j:int| 0<=i<j<mapped.len() && (#[trigger] mapped[i]) is Issue && (#[trigger] mapped[j]) is Issue
            implies pick(i)!=pick(j) by {assert(raw[i] is Issue && raw[j] is Issue);}
        assert(reverse::injection(mapped,pick));
    }
}

pub open spec fn associated<'a,P:client::Primitives,T:Transport>(
    log:Seq<Event<Fields>>, sent:int, opened:int, v:Visit<'a,P,T>)->bool {
    let outgoing=v.audit.request.unwrap().events[0];
    let server=v.send.event->Encrypted_before;
    &&& 0<=sent<opened<log.len() && log[sent] is Send && log[opened] is Open
    &&& outgoing is Encrypted && v.send.event is Encrypted
    &&& ({
        let f=log[sent]->Send_0; let g=log[opened]->Open_0;
        &&& f.channel(outgoing->Encrypted_before,Endpoint::Client)
        &&& f.ciphertext==outgoing.bytes() && f.plaintext==outgoing->Encrypted_plaintext
        &&& g.channel(server,Endpoint::Server)
        &&& g.ciphertext==v.send.input && server.incoming(v.send.input)==Some(g.plaintext)
        &&& forall|j:int| 0<=j<opened && (#[trigger] log[j]) is Send &&
            log[j]->Send_0.selector()==g.selector() ==> j==sent
    })
}

pub proof fn forward_origin<'a,P:client::Primitives,T:Transport>(
    log:Seq<Event<Fields>>, sent:int, opened:int, v:Visit<'a,P,T>)
    requires associated(log,sent,opened,v), !reverse::violated(pattern(log)),
    ensures v.send.event->Encrypted_before.incoming(v.send.input)==Some(approved::client_request(v)),
        v.audit.request.unwrap().events[0].bytes()==v.send.input,
{
    let rows=pattern(log);
    let pick=choose|p:spec_fn(int)->int| reverse::injection(rows,p);
    let g=log[opened]->Open_0;
    assert(rows[opened] is Issue);
    assert(0<=pick(opened)<opened && rows[opened]->Issue_0[pick(opened)]);
    assert(log[pick(opened)]==Event::Send(g));
    assert(log[pick(opened)]->Send_0.selector()==g.selector());
    assert(pick(opened)==sent);
}


// Call the original source client request with the caller's actual id/body.
// The observation may be taken even if the later receipt write is short.
pub fn original_request<'a,I:effects::Io,P:client::Primitives,T:Transport,D:Hash>(
    io:&mut I,session:client::Established<effects::ClientTransport<P>>,id:&[u8;8],body:&[u8],
    record:&mut[u8],encrypted:&mut[u8],incoming:&mut[u8],plaintext:&mut[u8],
    Ghost(v):Ghost<Visit<'a,P,T>>,Ghost(log):Ghost<Seq<Event<Fields>>>,Ghost(sent):Ghost<int>,Ghost(opened):Ghost<int>)
    ->(out:effects::Report<Result<(u8,usize),effects::Error>,effects::ClientTransport<P>>)
    requires session.valid(),
    ensures out.events@.len()>0 && out.events@==v.audit.request.unwrap().events &&
        associated(log,sent,opened,v) && !reverse::violated(pattern(log)) ==> ({
            let server=v.send.event->Encrypted_before;
            server.incoming(v.send.input)==Some(seq![1u8]+id@+body@)
              && v.send.input==out.events@[0].bytes()
        }),
{
    let out=effects::request::<I,effects::ClientTransport<P>,D>(io,session,id,body,record,encrypted,incoming,plaintext);
    proof {
        if out.events@.len()>0 && out.events@==v.audit.request.unwrap().events &&
            associated(log,sent,opened,v) && !reverse::violated(pattern(log)) {
            forward_origin(log,sent,opened,v);
            let p=out.events@[0]->Encrypted_plaintext;
            assert(p =~= seq![1u8]+id@+body@);
        }
    }
    out
}

pub struct Issued<S:server::Primitives> {
    pub started:server::Started<S::Handshake>,pub challenge:[u8;32],pub deployment:[[u8;32];4],
    pub request:u32,pub response:u32,
}
impl<S:server::Primitives> Issued<S> {
    pub open spec fn describes(self,encoded:Seq<u8>,transport:ServerTransport<S>)->bool {
        server::bound::<S>(self.started,&self.challenge,&self.deployment,self.request,self.response)
            && self.started.encoded(encoded) && self.started.session()==transport.session()
    }
}

// Extract the evidence from the successful original serving contract. Client
// offer bytes are not supplied to this projection.
pub proof fn issued_by_server<'a,P:client::Primitives,S:server::Primitives>(
    s:approved::Session<'a,P,ServerTransport<S>>, before:Seq<u8>,after:Seq<u8>,incoming:Seq<u8>,
    deployment:[[u8;32];4],req:u32,resp:u32)
    requires s.send_index==2, s.server_events[2]==s.visit.send.event,
        service::model_delivery::<S>(s.server_events,before,after,incoming,s.visit.send.prior,
            s.visit.send.calls,s.visit.send.weights,s.visit.send.shape,&deployment,req,resp),
    ensures exists|issued:Issued<S>| issued.deployment==deployment &&
        #[trigger] issued.describes(s.server_events[0].bytes(),s.visit.send.event->Encrypted_before),
{
    let log=s.server_events;
    let (ch,started)=choose|ch:[u8;32],started:server::Started<S::Handshake>|
        #[trigger] server::bound::<S>(started,&ch,&deployment,req,resp) && started.encoded(log[0].bytes())
        && started.session()==log[2]->Encrypted_before.session();
    let d=Issued::<S>{started,challenge:ch,deployment,request:req,response:resp};
    assert(d.describes(log[0].bytes(),log[2]->Encrypted_before));
}

pub open spec fn binding_collision<P:client::Primitives>(left:Seq<u8>,right:Seq<u8>)->bool {
    left!=right && P::digest(left)==P::digest(right)
}
pub open spec fn outer<P:client::Primitives>(nonce:[u8;32],key:[u8;32],deployment:[[u8;32];4])->Seq<u8> {
    preimage::binding_input(&nonce,&key,&P::digest(preimage::deployment_input(&deployment)))
}
pub open spec fn hash_defect<'a,P:client::Primitives,S:server::Primitives>(
    v:Visit<'a,P,ServerTransport<S>>,d:Issued<S>)->bool {
    let a=v.audit.approved.unwrap().approval();
    binding_collision::<P>(preimage::deployment_input(&d.deployment),preimage::deployment_input(&a.deployment))
        || binding_collision::<P>(outer::<P>(d.challenge,d.started.session().key,d.deployment),
            outer::<P>(v.nonce,a.key,a.deployment))
}

// The two source roles use separate primitive traits. Only their evaluations
// on the server's actual deployment and binding inputs must implement the same hash.
pub open spec fn common_hash<P:client::Primitives,S:server::Primitives>(d:Issued<S>)->bool {
    let raw=preimage::deployment_input(&d.deployment);
    let binding=outer::<P>(d.challenge,d.started.session().key,d.deployment);
    S::digest(raw)==P::digest(raw) && S::digest(binding)==P::digest(binding)
}

pub proof fn preimage_slots<P:client::Primitives>(a:[[u8;32];4],b:[[u8;32];4],
    n:[u8;32],m:[u8;32],k:[u8;32],l:[u8;32])
    ensures preimage::deployment_input(&a)==preimage::deployment_input(&b) ==> a@[1]==b@[1],
            outer::<P>(n,k,a)==outer::<P>(m,l,b) ==>
                P::digest(preimage::deployment_input(&a))==P::digest(preimage::deployment_input(&b)),
{
    let da=preimage::deployment_input(&a); let db=preimage::deployment_input(&b);
    assert(da.subrange(63,95) =~= a@[1]@); assert(db.subrange(63,95) =~= b@[1]@);
    if da==db {assert(a@[1] =~= b@[1]);}
    let x=outer::<P>(n,k,a); let y=outer::<P>(m,l,b);
    assert(x.subrange(129,161) =~= P::digest(da)@);
    assert(y.subrange(129,161) =~= P::digest(db)@);
    if x==y {assert(P::digest(da) =~= P::digest(db));}
}

pub proof fn model_from_binding<'a,P:client::Primitives,S:server::Primitives,D:Hash>(
    s:approved::Session<'a,P,ServerTransport<S>>, d:Issued<S>)
    requires s.visit.ready::<D>(), s.visit.origin(), common_hash::<P,S>(d),
        d.describes(s.server_events[0].bytes(),s.visit.send.event->Encrypted_before),
    ensures approved::same_model_field(s.server_events[0].bytes(),s.visit.offer) || hash_defect::<P,S>(s.visit,d),
{
    let v=s.visit;let a=v.audit.approved.unwrap().approval();
    let k=choose|k:int| 176<=k<=v.offer.len() &&
        client::approval_matches::<P>(v.policy,#[trigger] v.offer.take(k),&v.nonce,a);
    let encoded=v.offer.take(k);
    let issued=s.server_events[0].bytes();
    server::offered_model_digest::<S>(d.started,&d.challenge,&d.deployment,d.request,d.response,issued);
    server::offered_binding::<S>(d.started,&d.challenge,&d.deployment,d.request,d.response,issued);
    v.audit.approved.unwrap().endpoint_binding();
    assert(d.started.session()==v.audit.approved.unwrap().transport().session());
    assert(encoded.subrange(68,100) =~= v.offer.subrange(68,100));
    preimage_slots::<P>(d.deployment,a.deployment,d.challenge,v.nonce,d.started.session().key,a.key);
    if !hash_defect::<P,S>(v,d) {
        assert(outer::<P>(d.challenge,d.started.session().key,d.deployment)==outer::<P>(v.nonce,a.key,a.deployment));
        assert(preimage::deployment_input(&d.deployment)==preimage::deployment_input(&a.deployment));
    }
}

// Exactly the observations from #198 apart from the two implications being
// discharged. They concern one actual loaded suffix and one source model send.
pub open spec fn captured<'a,L:Loader,P:client::Primitives,S:server::Primitives,D:Hash>(
    s:approved::Session<'a,P,ServerTransport<S>>, chosen:Seq<u8>)->bool {
    let v=s.visit;let issued=s.server_events[0].bytes();
    &&& v.ready::<D>() && v.audit.request.unwrap().events[0] is Encrypted
    &&& s.loader_after==s.loader_before+v.model
    &&& s.send_index<s.server_events.len() && s.server_events[s.send_index as int]==v.send.event
    &&& s.server_events[0] is Public && s.server_events[0]->Public_kind==PublicKind::Offer
    &&& 176<=issued.len() && issued.len()<=v.offer.len()
    &&& issued.subrange(68,100)==L::hash_model(s.loaded())@
    &&& L::hash_model(chosen)==v.policy.deployment@[1]
}

pub proof fn wrong_client<'a,L:Loader,P:client::Primitives,S:server::Primitives,D:Hash>(
    s:approved::Session<'a,P,ServerTransport<S>>, d:Issued<S>,chosen:Seq<u8>,
    log:Seq<Event<Fields>>,sent:int,opened:int)
    requires captured::<L,P,S,D>(s,chosen), common_hash::<P,S>(d),
        d.describes(s.server_events[0].bytes(),s.visit.send.event->Encrypted_before),
    ensures !approved::checkpoint_response::<P,ServerTransport<S>>(s.visit,chosen) ==>
        !s.visit.origin() || !associated(log,sent,opened,s.visit) || reverse::violated(pattern(log))
        || hash_defect::<P,S>(s.visit,d) || s.checkpoint_collision::<L>(chosen),
{
    if s.visit.origin() && associated(log,sent,opened,s.visit) && !reverse::violated(pattern(log))
      && !hash_defect::<P,S>(s.visit,d) {
        forward_origin(log,sent,opened,s.visit);
        model_from_binding::<P,S,D>(s,d);
        assert(s.ready::<L,D>(chosen));
        approved::wrong_checkpoint::<L,P,ServerTransport<S>,D>(s,chosen);
    }
}

pub struct Row<'a,P:client::Primitives,S:server::Primitives> {
    pub session:approved::Session<'a,P,ServerTransport<S>>,pub issued:Issued<S>,pub sent:int,pub opened:int,
}
pub struct Trace<'a,P:client::Primitives,S:server::Primitives> {
    pub rows:Seq<Row<'a,P,S>>,pub events:Seq<Event<Fields>>,
}
impl<'a,P:client::Primitives,S:server::Primitives> Trace<'a,P,S> {
    pub open spec fn observed<L:Loader,D:Hash>(self,i:int,chosen:Seq<u8>)->bool {
        let r=self.rows[i];let s=r.session;
        0<=i<self.rows.len() && captured::<L,P,S,D>(s,chosen) && common_hash::<P,S>(r.issued)
            && r.issued.describes(s.server_events[0].bytes(),s.visit.send.event->Encrypted_before)
    }
    pub open spec fn wrong<L:Loader,D:Hash>(self,chosen:Seq<u8>)->bool {
        exists|i:int| self.observed::<L,D>(i,chosen) &&
            !approved::checkpoint_response::<P,ServerTransport<S>>((#[trigger] self.rows[i]).session.visit,chosen)
    }
    pub open spec fn other<L:Loader,D:Hash>(self,chosen:Seq<u8>)->bool {
        exists|i:int| self.observed::<L,D>(i,chosen) && ({
            let r=#[trigger] self.rows[i];let s=r.session;
            !s.visit.origin() || !associated(self.events,r.sent,r.opened,s.visit) ||
                hash_defect::<P,S>(s.visit,r.issued) || s.checkpoint_collision::<L>(chosen)
        })
    }
}
pub proof fn trace_mass<'a,L:Loader,P:client::Primitives,S:server::Primitives,D:Hash>(
    xs:Law<Trace<'a,P,S>>,chosen:Seq<u8>)
    ensures law::expectation(xs,|r:Trace<'a,P,S>| if r.wrong::<L,D>(chosen) {1nat} else {0nat})
        <=law::expectation(xs,|r:Trace<'a,P,S>| if r.other::<L,D>(chosen) {1nat} else {0nat})
        +law::expectation(xs,|r:Trace<'a,P,S>| if reverse::violated(pattern(r.events)) {1nat} else {0nat}),
    decreases xs.len(),
{
    if xs.len()>0 {
        trace_mass::<L,P,S,D>(xs.drop_last(),chosen);
        let r=xs.last().0;
        if r.wrong::<L,D>(chosen) {
            let i=choose|i:int| r.observed::<L,D>(i,chosen) &&
                !approved::checkpoint_response::<P,ServerTransport<S>>((#[trigger] r.rows[i]).session.visit,chosen);
            let row=r.rows[i];
            wrong_client::<L,P,S,D>(row.session,row.issued,chosen,r.events,row.sent,row.opened);
        }
    }
}

pub open spec fn projected<X>(xs:Law<X>,view:spec_fn(X)->Seq<Shape>)->Law<Seq<Shape>>
    decreases xs.len(),
{
    if xs.len()==0 {Seq::empty()} else {projected(xs.drop_last(),view).push((view(xs.last().0),xs.last().1))}
}
pub proof fn projected_weight<X>(xs:Law<X>,view:spec_fn(X)->Seq<Shape>)
    ensures law::weight(projected(xs,view))==law::weight(xs),
        law::expectation(projected(xs,view),public::indicator(|p:Seq<Shape>| reverse::violated(p)))==
            law::expectation(xs,|x:X| if reverse::violated(view(x)) {1nat} else {0nat}),
    decreases xs.len(),
{
    if xs.len()>0 {
        projected_weight(xs.drop_last(),view);
        assert(projected(xs,view).drop_last() =~= projected(xs.drop_last(),view));
    }
}
pub proof fn serialized_weight<F>(game:Law<Seq<Event<F>>>,bytes:spec_fn(F)->Fields)
    ensures law::expectation(game,|e:Seq<Event<F>>| if reverse::violated(pattern(encode(e,bytes))) {1nat} else {0nat})
        <=law::expectation(game,|e:Seq<Event<F>>| if reverse::violated(pattern(e)) {1nat} else {0nat}),
    decreases game.len(),
{
    if game.len()>0 {serialized_weight(game.drop_last(),bytes); serialize_query(game.last().0,bytes);}
}

// The comparison charges an independently defined equality-pattern marginal.
// No equality or coupling of the source and game populations is presumed.
pub proof fn finite_checkpoints<'a,L:Loader,P:client::Primitives,S:server::Primitives,D:Hash,F>(
    source:Law<Trace<'a,P,S>>,game:Law<Seq<Event<F>>>,bytes:spec_fn(F)->Fields,chosen:Seq<u8>,cv_bad:nat)
    requires law::expectation(game,|e:Seq<Event<F>>| if reverse::violated(pattern(e)) {1nat} else {0nat})<=cv_bad,
    ensures ({
        let local=projected(source,|r:Trace<'a,P,S>| pattern(r.events));
        let remote=projected(game,|e:Seq<Event<F>>| pattern(encode(e,bytes)));
        let bad=law::expectation(source,|r:Trace<'a,P,S>| if r.wrong::<L,D>(chosen) {1nat} else {0nat});
        let other=law::expectation(source,|r:Trace<'a,P,S>| if r.other::<L,D>(chosen) {1nat} else {0nat});
        bad*law::weight(game)<=other*law::weight(game)+cv_bad*law::weight(source)+public::excess_sum(local,remote,local)
    }),
{
    let v=|r:Trace<'a,P,S>| pattern(r.events);
    let w=|e:Seq<Event<F>>| pattern(encode(e,bytes));
    let a=projected(source,v);let b=projected(game,w);
    trace_mass::<L,P,S,D>(source,chosen);
    projected_weight(source,v);projected_weight(game,w);serialized_weight(game,bytes);
    public::test_gap(a,b,|p:Seq<Shape>| reverse::violated(p));
    let x=law::expectation(source,|r:Trace<'a,P,S>| if r.wrong::<L,D>(chosen) {1nat} else {0nat});
    let y=law::expectation(source,|r:Trace<'a,P,S>| if r.other::<L,D>(chosen) {1nat} else {0nat});
    let u=law::expectation(a,public::indicator(|p:Seq<Shape>| reverse::violated(p)));
    let t=law::expectation(b,public::indicator(|p:Seq<Shape>| reverse::violated(p)));
    assert((|r:Trace<'a,P,S>| if reverse::violated(v(r)) {1nat} else {0nat}) =~=
        |r:Trace<'a,P,S>| if reverse::violated(pattern(r.events)) {1nat} else {0nat});
    assert((|e:Seq<Event<F>>| if reverse::violated(w(e)) {1nat} else {0nat}) =~=
        |e:Seq<Event<F>>| if reverse::violated(pattern(encode(e,bytes))) {1nat} else {0nat});
    reverse::combine_masses(x,y,u,t,cv_bad,law::weight(game),law::weight(source),public::excess_sum(a,b,a));
}
}
