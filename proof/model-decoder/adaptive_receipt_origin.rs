// Input event arguments are in the order of the issued_receipt and
// sent_msg_responder queries in proof/noise-packets/prepare_packets.py.
use crate::application_receipt::{matching_receipt, Visit};
use confined_boundary::{client,composition::Transport,effects::{self,Hash},finite_oracle::{self as law,Law},
    handshake::Endpoint,receipt_experiment,receipt_public_law as public,transcript};
use vstd::prelude::*;

verus! {
pub struct Fields {
    pub static_key:[u8;32],pub prologue:Seq<u8>,pub initiator:[u8;32],
    pub first_payload:Seq<u8>,pub first_encrypted:Seq<u8>,pub responder:[u8;32],
    pub second_payload:Seq<u8>,pub second_encrypted:Seq<u8>,
    pub responder_receive:[u8;32],pub responder_send:[u8;32],pub counter:[u8;8],
    pub ciphertext:Seq<u8>,pub plaintext:Seq<u8>,
}
impl Fields {
    pub open spec fn messages(self)->Seq<Seq<u8>> {
        seq![self.initiator@+self.first_encrypted,self.responder@+self.second_encrypted]
    }
    // All fields used to select the responder send are available on the wire.
    pub open spec fn selector(self)->([u8;32],Seq<u8>,Seq<Seq<u8>>,[u8;8],Seq<u8>) {
        (self.static_key,self.prologue,self.messages(),self.counter,self.ciphertext)
    }
    pub open spec fn channel<T:Transport>(self,t:T,role:Endpoint)->bool {
        t.endpoint()==role && t.session().key==self.static_key && t.session().binding@==self.prologue
            && t.transcript()==self.messages() && self.first_payload.len()==0 && self.second_payload.len()==0
            && self.counter@==seq![0u8,0,0,0,0,0,0,0]
    }
}
pub proof fn channel_prologue<T:Transport>(f:Fields,t:T,role:Endpoint)
    requires f.channel(t,role),
    ensures t.session().binding@==f.prologue,
{}

pub enum Event { Send(Fields), Issue(Fields,Seq<u8>) }
pub type Log=Seq<Event>;
pub enum Shape { Send, Issue(Seq<bool>,bool) }

pub open spec fn shape<D:Hash>(events:Log)->Seq<Shape> {
    Seq::new(events.len(),|i:int| match events[i] {
        Event::Send(_)=>Shape::Send,
        Event::Issue(f,observed)=>Shape::Issue(
            Seq::new(i as nat,|j:int| events[j]==Event::Send(f)),
            observed==effects::frame(D::digest(f.ciphertext)@)),
    })
}
pub proof fn different_plaintexts<D:Hash>(f:Fields,g:Fields,wire:Seq<u8>)
    requires f.selector()==g.selector(),f.plaintext!=g.plaintext,
    ensures !shape::<D>(seq![Event::Send(g),Event::Issue(f,wire)])[1]->Issue_0[0],
{}

pub open spec fn sole_selected(events:Log,r:int,t:int,issued:Fields)->bool {
    forall|j:int| 0<=j<r && (#[trigger] events[j]) is Send &&
        events[j]->Send_0.selector()==issued.selector() ==> j==t
}

pub proof fn ambiguous_send(f:Fields,g:Fields,wire:Seq<u8>)
    requires f.selector()==g.selector(),
    ensures !sole_selected(seq![Event::Send(g),Event::Send(f),Event::Issue(f,wire)],2,1,f),
{
    let log=seq![Event::Send(g),Event::Send(f),Event::Issue(f,wire)];
    assert(log[0]==Event::Send(g));
}
pub open spec fn injection(rows:Seq<Shape>,pick:spec_fn(int)->int)->bool {
    &&& forall|i:int| 0<=i<rows.len() && (#[trigger] rows[i]) is Issue ==>
        rows[i]->Issue_1 && 0<=pick(i)<rows[i]->Issue_0.len() && rows[i]->Issue_0[pick(i)]
    &&& forall|i:int,j:int| 0<=i<j<rows.len() && (#[trigger] rows[i]) is Issue && (#[trigger] rows[j]) is Issue
        ==> pick(i)!=pick(j)
}
pub open spec fn violated(rows:Seq<Shape>)->bool {
    !(exists|pick:spec_fn(int)->int| injection(rows,pick))
}

pub struct Observation<'a,P:client::Primitives,S:Transport> {
    pub visit:Visit<'a,P,S>,pub issue:int,pub send:int,pub poll:int,
}
pub struct Run<'a,P:client::Primitives,S:Transport> {
    pub events:Log,pub observations:Seq<Observation<'a,P,S>>,
    pub source:receipt_experiment::Source<effects::ClientTransport<P>>,
    pub schedule:transcript::Schedule,pub budget:nat,
}
impl<'a,P:client::Primitives,S:Transport> Run<'a,P,S> {
    pub open spec fn eligible<D:Hash>(self,i:int)->bool {
        let row=self.observations[i];let v=row.visit;
        let h=transcript::run(receipt_experiment::real_stream(self.source),self.schedule,Seq::empty(),self.budget);
        0<=row.poll<h.len() && v.source==self.source && v.lane==h[row.poll].poll.lane
            && v.history==h.take(row.poll+1) && v.ready::<D>()
    }
    pub open spec fn aligned(self,i:int)->bool {
        let row=self.observations[i];let v=row.visit;let t=row.send;let r=row.issue;
        &&& 0<=t<r<self.events.len() && self.events[t] is Send && self.events[r] is Issue
        &&& ({
            let issued=self.events[r]->Issue_0;let sent=self.events[t]->Send_0;
            let server=v.send.event;let report=v.audit.request.unwrap();
            &&& issued.channel(v.audit.approved.unwrap().transport(),Endpoint::Client)
            &&& issued.ciphertext==report.received && issued.plaintext==v.opened()
            &&& self.events[r]->Issue_1==effects::frame(report.events[1].bytes())
            &&& server is Encrypted && sent.channel(server->Encrypted_before,Endpoint::Server)
            &&& sent.ciphertext==server.bytes() && sent.plaintext==server->Encrypted_plaintext
            &&& sent.selector()==issued.selector()
            &&& sole_selected(self.events,r,t,issued)
        })
    }
    pub open spec fn wrong<D:Hash>(self)->bool {
        exists|i:int| 0<=i<self.observations.len() && self.eligible::<D>(i)
            && !(#[trigger] self.observations[i]).visit.consistent::<D>()
    }
    pub open spec fn defect<D:Hash>(self)->bool {
        exists|i:int| 0<=i<self.observations.len() && self.eligible::<D>(i) && !#[trigger] self.aligned(i)
    }
}

// Distinct raw keys and ciphertexts may induce the same event pattern.
pub proof fn fresh_singleton<D:Hash>(f:Fields,g:Fields)
    ensures ({
        let left=seq![Event::Send(f),Event::Issue(f,effects::frame(D::digest(f.ciphertext)@))];
        let right=seq![Event::Send(g),Event::Issue(g,effects::frame(D::digest(g.ciphertext)@))];
        shape::<D>(left)==shape::<D>(right) && !violated(shape::<D>(left))
    }),
{
    let left=seq![Event::Send(f),Event::Issue(f,effects::frame(D::digest(f.ciphertext)@))];
    let right=seq![Event::Send(g),Event::Issue(g,effects::frame(D::digest(g.ciphertext)@))];
    let a=shape::<D>(left);let b=shape::<D>(right);
    assert(a[1]->Issue_0 =~= seq![true]);
    assert(b[1]->Issue_0 =~= seq![true]);
    assert(a =~= b);
    assert(injection(a,|_:int| 0int));
}

// Two separately issued receipts cannot consume the one earlier send twice.
pub proof fn replay_violates<D:Hash>(f:Fields)
    ensures ({
        let issue=Event::Issue(f,effects::frame(D::digest(f.ciphertext)@));
        violated(shape::<D>(seq![Event::Send(f),issue,issue]))
    }),
{
    let issue=Event::Issue(f,effects::frame(D::digest(f.ciphertext)@));
    let rows=shape::<D>(seq![Event::Send(f),issue,issue]);
    assert(rows[1]->Issue_0 =~= seq![true]);
    assert(rows[2]->Issue_0 =~= seq![true,false]);
    if !violated(rows) {
        let pick=choose|pick:spec_fn(int)->int| injection(rows,pick);
        assert(pick(1)==0);
        assert(0<=pick(2)<2 && rows[2]->Issue_0[pick(2)]);
        assert(pick(2)==0);
        assert(pick(1)!=pick(2));
    }
}

// One CryptoVerif event matching covers every visited lane, including revisits.
pub proof fn run_bound<'a,P:client::Primitives,S:Transport,D:Hash>(run:Run<'a,P,S>)
    ensures run.wrong::<D>() ==> run.defect::<D>() || violated(shape::<D>(run.events)),
{
    if run.wrong::<D>() && !run.defect::<D>() && !violated(shape::<D>(run.events)) {
        let i=choose|i:int| 0<=i<run.observations.len() && run.eligible::<D>(i)
            && !(#[trigger] run.observations[i]).visit.consistent::<D>();
        let row=run.observations[i];let v=row.visit;let r=row.issue;let t=row.send;
        assert(run.aligned(i));
        let rows=shape::<D>(run.events);
        let pick=choose|pick:spec_fn(int)->int| injection(rows,pick);
        let f=run.events[r]->Issue_0;
        assert(rows[r] is Issue);
        assert(0<=pick(r)<rows[r]->Issue_0.len() && rows[r]->Issue_0[pick(r)]);
        assert(run.events[pick(r)]==Event::Send(f));
        assert(run.events[pick(r)]->Send_0.selector()==f.selector());
        assert(pick(r)==t);
        assert(run.events[t]==Event::Send(f));
        let c=v.audit.approved.unwrap().transport();
        let s=v.send.event->Encrypted_before;
        assert(f.channel(c,Endpoint::Client) && f.channel(s,Endpoint::Server));
        assert(c.session().binding@==s.session().binding@);
        assert(c.session().binding =~= s.session().binding);
        assert(c.session()==s.session());
        assert(confined_boundary::handshake::matching(c,s));
        assert(v.send.event->Encrypted_ciphertext==v.audit.request.unwrap().received);
        assert(v.send.event->Encrypted_plaintext==v.opened());
        assert(v.origin());
        matching_receipt::<P,D,S>(v);
    }
}

pub open spec fn projected<X,D:Hash>(xs:Law<X>,logs:spec_fn(X)->Log)->Law<Seq<Shape>>
    decreases xs.len(),
{
    if xs.len()==0 {Seq::empty()} else {
        projected::<X,D>(xs.drop_last(),logs).push((shape::<D>(logs(xs.last().0)),xs.last().1))
    }
}
pub proof fn projected_bad<X,D:Hash>(xs:Law<X>,logs:spec_fn(X)->Log)
    ensures law::weight(projected::<X,D>(xs,logs))==law::weight(xs),
        law::expectation(projected::<X,D>(xs,logs),public::indicator(|p:Seq<Shape>| violated(p)))
            ==law::expectation(xs,|x:X| if violated(shape::<D>(logs(x))) {1nat} else {0nat}),
    decreases xs.len(),
{
    if xs.len()>0 {
        projected_bad::<X,D>(xs.drop_last(),logs);
        let tail=projected::<X,D>(xs,logs);
        assert(tail.drop_last() =~= projected::<X,D>(xs.drop_last(),logs));
    }
}
pub proof fn source_mass<'a,P:client::Primitives,S:Transport,D:Hash>(xs:Law<Run<'a,P,S>>)
    ensures law::expectation(xs,|r:Run<'a,P,S>| if r.wrong::<D>() {1nat} else {0nat}) <=
        law::expectation(xs,|r:Run<'a,P,S>| if r.defect::<D>() {1nat} else {0nat}) +
        law::expectation(xs,|r:Run<'a,P,S>| if violated(shape::<D>(r.events)) {1nat} else {0nat}),
    decreases xs.len(),
{
    if xs.len()>0 {source_mass::<P,S,D>(xs.drop_last());run_bound::<P,S,D>(xs.last().0);}
}

// An abstract CryptoVerif field tuple can include group elements, keys and
// counters. Encoding is only a function; injectivity is never required.
pub enum Query<F> { Send(F), Issue(F,Seq<u8>) }
pub open spec fn encoded<F>(events:Seq<Query<F>>,encode:spec_fn(F)->Fields)->Log {
    Seq::new(events.len(),|i:int| match events[i] {
        Query::Send(f)=>Event::Send(encode(f)), Query::Issue(f,wire)=>Event::Issue(encode(f),wire),
    })
}
pub open spec fn query_shape<F,D:Hash>(events:Seq<Query<F>>,encode:spec_fn(F)->Fields)->Seq<Shape> {
    Seq::new(events.len(),|i:int| match events[i] {
        Query::Send(_)=>Shape::Send,
        Query::Issue(f,wire)=>Shape::Issue(Seq::new(i as nat,|j:int| events[j]==Query::Send(f)),
            wire==effects::frame(D::digest(encode(f).ciphertext)@)),
    })
}
pub proof fn image_correspondence<F,D:Hash>(events:Seq<Query<F>>,encode:spec_fn(F)->Fields)
    ensures violated(shape::<D>(encoded(events,encode))) ==> violated(query_shape::<F,D>(events,encode)),
{
    let rows=query_shape::<F,D>(events,encode);let mapped=shape::<D>(encoded(events,encode));
    if !violated(rows) {
        let pick=choose|pick:spec_fn(int)->int| injection(rows,pick);
        assert forall|i:int| 0<=i<mapped.len() && (#[trigger] mapped[i]) is Issue implies
            mapped[i]->Issue_1 && 0<=pick(i)<mapped[i]->Issue_0.len() && mapped[i]->Issue_0[pick(i)] by {
            assert(rows[i] is Issue && rows[i]->Issue_0[pick(i)]);
            assert(events[pick(i)]==Query::Send(events[i]->Issue_0));
        }
        assert forall|i:int,j:int| 0<=i<j<mapped.len() && (#[trigger] mapped[i]) is Issue &&
            (#[trigger] mapped[j]) is Issue implies pick(i)!=pick(j) by {
            assert(rows[i] is Issue && rows[j] is Issue);
        }
        assert(injection(mapped,pick));
    }
}
pub proof fn encoded_mass<F,D:Hash>(game:Law<Seq<Query<F>>>,encode:spec_fn(F)->Fields)
    ensures law::expectation(game,|e:Seq<Query<F>>| if violated(shape::<D>(encoded(e,encode))) {1nat} else {0nat})
        <=law::expectation(game,|e:Seq<Query<F>>| if violated(query_shape::<F,D>(e,encode)) {1nat} else {0nat}),
    decreases game.len(),
{
    if game.len()>0 {encoded_mass::<F,D>(game.drop_last(),encode);
        image_correspondence::<F,D>(game.last().0,encode);}
}

pub proof fn combine_masses(bad:nat,gaps:nat,local:nat,remote:nat,cv_bad:nat,
    game_weight:nat,source_weight:nat,variation:nat)
    requires bad<=gaps+local,remote<=cv_bad,
        local*game_weight<=remote*source_weight+variation,
    ensures bad*game_weight <= gaps*game_weight + cv_bad*source_weight + variation,
{
    vstd::arithmetic::mul::lemma_mul_inequality(bad as int,(gaps+local) as int,game_weight as int);
    vstd::arithmetic::mul::lemma_mul_inequality(remote as int,cv_bad as int,source_weight as int);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(game_weight as int,gaps as int,local as int);
}

// Independent finite source and CryptoVerif populations, allowing unequal total
// weights. The comparison observes only event equality, order, and valid framing.
pub proof fn adaptive_origin<'a,P:client::Primitives,S:Transport,D:Hash,F>(
    source:Law<Run<'a,P,S>>,game:Law<Seq<Query<F>>>,encode:spec_fn(F)->Fields,cv_bad:nat)
    requires law::expectation(game,|events:Seq<Query<F>>| if violated(query_shape::<F,D>(events,encode)) {1nat} else {0nat})<=cv_bad,
    ensures ({
        let local=projected::<Run<'a,P,S>,D>(source,|r:Run<'a,P,S>| r.events);
        let theirs=projected::<Seq<Query<F>>,D>(game,|events:Seq<Query<F>>| encoded(events,encode));
        let bad=law::expectation(source,|r:Run<'a,P,S>| if r.wrong::<D>() {1nat} else {0nat});
        let gaps=law::expectation(source,|r:Run<'a,P,S>| if r.defect::<D>() {1nat} else {0nat});
        bad*law::weight(game) <= gaps*law::weight(game) + cv_bad*law::weight(source)
            + public::excess_sum(local,theirs,local)
    }),
{
    let ours=|r:Run<'a,P,S>| r.events;
    let theirs=|events:Seq<Query<F>>| encoded(events,encode);
    let source_view=projected::<Run<'a,P,S>,D>(source,ours);
    let game_view=projected::<Seq<Query<F>>,D>(game,theirs);
    source_mass::<P,S,D>(source);
    projected_bad::<Run<'a,P,S>,D>(source,ours);
    projected_bad::<Seq<Query<F>>,D>(game,theirs);
    encoded_mass::<F,D>(game,encode);
    public::test_gap(source_view,game_view,|p:Seq<Shape>| violated(p));
    let bad=law::expectation(source,|r:Run<'a,P,S>| if r.wrong::<D>() {1nat} else {0nat});
    let gaps=law::expectation(source,|r:Run<'a,P,S>| if r.defect::<D>() {1nat} else {0nat});
    let local=law::expectation(source_view,public::indicator(|p:Seq<Shape>| violated(p)));
    let remote=law::expectation(game_view,public::indicator(|p:Seq<Shape>| violated(p)));
    let src=|r:Run<'a,P,S>| if violated(shape::<D>(r.events)) {1nat} else {0nat};
    let cv=|events:Seq<Query<F>>| if violated(shape::<D>(encoded(events,encode))) {1nat} else {0nat};
    assert(src =~= |r:Run<'a,P,S>| if violated(shape::<D>(ours(r))) {1nat} else {0nat});
    assert(cv =~= |events:Seq<Query<F>>| if violated(shape::<D>(theirs(events))) {1nat} else {0nat});
    assert(local==law::expectation(source,src));
    assert(remote==law::expectation(game,cv));
    combine_masses(bad,gaps,local,remote,cv_bad,law::weight(game),law::weight(source),
        public::excess_sum(source_view,game_view,source_view));
}
}
