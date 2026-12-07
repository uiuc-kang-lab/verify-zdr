//! Public framing of checked application writes. A packet source supplies
//! cryptographic wire values and the observed write cut for each I/O report.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::{composition::Transport, effects::{self, Emission, Hash, PublicKind}};

verus! {
/// A receipt takes the ciphertext obtained by the client as its input. The
/// packet vocabulary has no transport state, application body or status field.
pub enum Packet {
    Challenge(Seq<u8>), Offer(Seq<u8>), Handshake(Seq<u8>),
    Ciphertext(Seq<u8>), ReceiptFor(Seq<u8>),
}

pub open spec fn render<D:Hash>(packet:Packet)->Seq<u8> {
    match packet {
        Packet::Challenge(b)|Packet::Offer(b)|Packet::Handshake(b)|Packet::Ciphertext(b)=>b,
        Packet::ReceiptFor(ciphertext)=>D::digest(ciphertext)@,
    }
}

pub open spec fn project<T:Transport>(event:Emission<T>, received:Seq<u8>)->Packet {
    match event {
        Emission::Encrypted { before:_, ciphertext, plaintext:_ }=>Packet::Ciphertext(ciphertext),
        Emission::Public { kind, bytes }=>match kind {
            PublicKind::Challenge=>Packet::Challenge(bytes), PublicKind::Offer=>Packet::Offer(bytes),
            PublicKind::Handshake=>Packet::Handshake(bytes), PublicKind::Receipt=>Packet::ReceiptFor(received),
        },
    }
}

pub open spec fn packets<T:Transport>(events:Seq<Emission<T>>, received:Seq<u8>)->Seq<Packet>
    decreases events.len(),
{
    if events.len()==0 { Seq::empty() }
    else { packets(events.drop_last(),received).push(project(events.last(),received)) }
}

pub open spec fn wire<D:Hash>(items:Seq<Packet>)->Seq<u8>
    decreases items.len(),
{
    if items.len()==0 { Seq::empty() }
    else { wire::<D>(items.drop_last())+effects::frame(render::<D>(items.last())) }
}

pub open spec fn receipt_origin<T:Transport,D:Hash>(events:Seq<Emission<T>>, received:Seq<u8>)->bool {
    forall|i:int| 0<=i<events.len() && events[i] is Public && events[i]->Public_kind==PublicKind::Receipt
        ==> #[trigger] events[i].bytes()==D::digest(received)@
}

pub proof fn public_frames<T:Transport,D:Hash>(events:Seq<Emission<T>>, received:Seq<u8>)
    requires receipt_origin::<T,D>(events,received),
    ensures wire::<D>(packets(events,received))==effects::framed(events),
    decreases events.len(),
{
    if events.len()>0 {
        let prior=events.drop_last();
        assert forall|i:int| 0<=i<prior.len() && prior[i] is Public && prior[i]->Public_kind==PublicKind::Receipt
            implies #[trigger] prior[i].bytes()==D::digest(received)@ by { assert(prior[i]==events[i]); }
        public_frames::<T,D>(prior,received);
        assert(events.last()==events[events.len()-1]);
        let tail=project(events.last(),received);
        let items=packets(prior,received).push(tail);
        assert(items.drop_last() =~= packets(prior,received));
        assert(render::<D>(tail)==events.last().bytes());
    }
}

pub struct SourceReport<T:Transport> {
    pub before:Seq<u8>, pub after:Seq<u8>, pub events:Seq<Emission<T>>, pub received:Seq<u8>,
}
pub struct PublicReport { pub items:Seq<Packet>, pub accepted:nat }
impl<T:Transport> SourceReport<T> {
    pub open spec fn valid<D:Hash>(self)->bool {
        effects::trace_of(self.before,self.after,self.events) && receipt_origin::<T,D>(self.events,self.received)
    }
    pub open spec fn public(self)->PublicReport {
        PublicReport { items:packets(self.events,self.received), accepted:(self.after.len()-self.before.len()) as nat }
    }
    pub open spec fn writes(self)->Seq<u8> { self.after.skip(self.before.len() as int) }
}
impl PublicReport {
    pub open spec fn writes<D:Hash>(self)->Seq<u8> { wire::<D>(self.items).take(self.accepted as int) }
}
pub proof fn report_bytes<T:Transport,D:Hash>(report:SourceReport<T>)
    requires report.valid::<D>(),
    ensures report.public().accepted<=wire::<D>(report.public().items).len(),
        report.public().writes::<D>()==report.writes(),
{
    public_frames::<T,D>(report.events,report.received);
    let full=effects::framed(report.events);
    let n=choose|n:int| 0<=n<=full.len() && report.after==report.before+full.take(n);
    assert(report.writes() =~= full.take(n));
}

/// A lane identifies an invocation and direction. Each poll requests at most
/// `limit` more bytes. The scheduler sees all prior polls, including empty ones.
pub type Lane=(nat,bool);
pub struct Poll { pub lane:Lane, pub limit:nat }
pub struct Output { pub poll:Poll, pub bytes:Seq<u8> }
pub type History=Seq<Output>;
pub type Schedule=spec_fn(History)->Option<Poll>;
pub type Source<T> = spec_fn(History,Lane)->SourceReport<T>;
pub type Packets = spec_fn(History,Lane)->PublicReport;
pub type Streams = spec_fn(History,Lane)->Seq<u8>;

pub open spec fn consumed(view:History,lane:Lane)->nat decreases view.len() {
    if view.len()==0 { 0 } else { consumed(view.drop_last(),lane)+
        if view.last().poll.lane==lane { view.last().bytes.len() } else { 0 } }
}
pub open spec fn next(view:History,poll:Poll,available:Seq<u8>)->Output {
    let cursor=consumed(view,poll.lane);
    let start=if cursor<available.len() { cursor } else { available.len() };
    let end=if start+poll.limit<available.len() { start+poll.limit } else { available.len() };
    Output { poll, bytes:available.subrange(start as int,end as int) }
}
pub open spec fn run(streams:Streams, scheduler:Schedule, view:History, fuel:nat)->History decreases fuel {
    if fuel==0 { view } else { match scheduler(view) {
        None=>view,
        Some(poll)=>run(streams,scheduler,view.push(next(view,poll,streams(view,poll.lane))),(fuel-1) as nat),
    } }
}
pub open spec fn real<T:Transport>(source:Source<T>)->Streams {
    |v:History,k:Lane| source(v,k).writes()
}
pub open spec fn public<T:Transport>(source:Source<T>)->Packets {
    |v:History,k:Lane| source(v,k).public()
}
pub open spec fn simulate<D:Hash>(oracle:Packets)->Streams {
    |v:History,k:Lane| oracle(v,k).writes::<D>()
}

/// Reachable reports suffice. The packet table may be chosen online from the
/// public history. No equality of final views is a premise of this theorem.
pub open spec fn admissible<T:Transport,D:Hash>(source:Source<T>, scheduler:Schedule, view:History, fuel:nat)->bool
    decreases fuel,
{
    if fuel==0 { true } else { match scheduler(view) {
        None=>true,
        Some(poll)=>source(view,poll.lane).valid::<D>() &&
            admissible::<T,D>(source,scheduler,view.push(next(view,poll,real(source)(view,poll.lane))),(fuel-1) as nat),
    } }
}
pub proof fn adaptive_public_replay<T:Transport,D:Hash>(source:Source<T>, scheduler:Schedule, view:History, fuel:nat)
    requires admissible::<T,D>(source,scheduler,view,fuel),
    ensures run(real(source),scheduler,view,fuel)==run(simulate::<D>(public(source)),scheduler,view,fuel),
    decreases fuel,
{
    if fuel>0 { if let Some(poll)=scheduler(view) {
        report_bytes::<T,D>(source(view,poll.lane));
        let step=next(view,poll,real(source)(view,poll.lane));
        adaptive_public_replay::<T,D>(source,scheduler,view.push(step),(fuel-1) as nat);
    } }
}

/// Concatenation in issue order is an independent description of what one
/// lane delivered, even if other lanes consumed bytes between its polls.
pub open spec fn delivered(history:History,lane:Lane)->Seq<u8> decreases history.len() {
    if history.len()==0 { Seq::empty() } else {
        let prior=delivered(history.drop_last(),lane); let last=history.last();
        if last.poll.lane==lane { prior+last.bytes } else { prior }
    }
}
pub proof fn delivered_count(history:History,lane:Lane)
    ensures delivered(history,lane).len()==consumed(history,lane),
    decreases history.len(),
{
    if history.len()>0 { delivered_count(history.drop_last(),lane); }
}

/// For every fixed report the scheduler delivers a prefix exactly once in
/// lane order. Polls beyond exhaustion emit no bytes. Finite fuel permits
/// any stopping prefix and charges even polls that delivered zero bytes.
pub proof fn lane_accounting(lines:spec_fn(Lane)->Seq<u8>, scheduler:Schedule, history:History, lane:Lane, fuel:nat)
    requires effects::prefix(delivered(history,lane),lines(lane)),
    ensures ({ let result=run(|_v:History,k:Lane| lines(k),scheduler,history,fuel);
        effects::prefix(delivered(result,lane),lines(lane)) &&
        delivered(result,lane)==lines(lane).take(consumed(result,lane) as int) &&
        history.len()<=result.len()<=history.len()+fuel }),
    decreases fuel,
{
    delivered_count(history,lane);
    if fuel>0 { if let Some(poll)=scheduler(history) {
        let chunk=next(history,poll,lines(poll.lane));
        let extended=history.push(chunk);
        assert(extended.drop_last() =~= history);
        if poll.lane==lane {
            let cursor=consumed(history,lane);
            let end=if cursor+poll.limit<lines(lane).len() {cursor+poll.limit} else {lines(lane).len()};
            assert(delivered(extended,lane) =~= lines(lane).take(end as int));
        }
        lane_accounting(lines,scheduler,extended,lane,(fuel-1) as nat);
    } }
}

/// Direct rendering calls the public digest once per receipt in a report.
pub open spec fn receipt_hashes(items:Seq<Packet>)->nat decreases items.len() {
    if items.len()==0 { 0 } else { receipt_hashes(items.drop_last())+if items.last() is ReceiptFor {1nat} else {0nat} }
}
pub proof fn report_hash_bound<T:Transport>(events:Seq<Emission<T>>,received:Seq<u8>)
    requires forall|i:int| 0<=i<events.len() && #[trigger] events[i] is Public
        && events[i]->Public_kind==PublicKind::Receipt ==> i==1,
    ensures receipt_hashes(packets(events,received))<=if events.len()<2 {0nat} else {1nat},
    decreases events.len(),
{
    if events.len()>0 {
        let prior=events.drop_last();
        assert forall|i:int| 0<=i<prior.len() && #[trigger] prior[i] is Public
            && prior[i]->Public_kind==PublicKind::Receipt implies i==1 by { assert(prior[i]==events[i]); }
        report_hash_bound(prior,received);
        assert(events.last()==events[events.len()-1]);
        assert(packets(events,received).drop_last() =~= packets(prior,received));
    }
}

pub open spec fn hash_queries<D:Hash>(oracle:Packets,scheduler:Schedule,history:History,fuel:nat)->nat decreases fuel {
    if fuel==0 { 0 } else { match scheduler(history) {
        None=>0,
        Some(poll)=>receipt_hashes(oracle(history,poll.lane).items)+hash_queries::<D>(oracle,scheduler,
            history.push(next(history,poll,simulate::<D>(oracle)(history,poll.lane))),(fuel-1) as nat),
    } }
}
pub proof fn hash_query_budget<D:Hash>(oracle:Packets,scheduler:Schedule,history:History,fuel:nat)
    requires forall|v:History,lane:Lane| receipt_hashes(#[trigger] oracle(v,lane).items)<=1,
    ensures hash_queries::<D>(oracle,scheduler,history,fuel)<=fuel,
    decreases fuel,
{
    if fuel>0 { if let Some(poll)=scheduler(history) {
        hash_query_budget::<D>(oracle,scheduler,history.push(next(history,poll,simulate::<D>(oracle)(history,poll.lane))),(fuel-1) as nat);
    } }
}

/// Finite random tapes may have different nonnegative integer weights. The
/// scheduler and final observer can use their own coins and authorized inputs.
pub struct Trial<T:Transport,A> { pub source:Source<T>, pub aux:A, pub weight:nat }
pub struct PacketTrial<A> { pub oracle:Packets, pub aux:A, pub weight:nat }
pub struct Score { pub wins:nat, pub total:nat }
impl Score {
    pub open spec fn record(self,weight:nat,bit:bool)->Score {
        Score { wins:self.wins+if bit { weight } else { 0 },total:self.total+weight }
    }
}
pub open spec fn project_trials<T:Transport,A>(trials:Seq<Trial<T,A>>)->Seq<PacketTrial<A>> decreases trials.len() {
    if trials.len()==0 { Seq::empty() } else {
        let t=trials.last();
        project_trials(trials.drop_last()).push(PacketTrial { oracle:public(t.source),aux:t.aux,weight:t.weight })
    }
}
pub open spec fn source_score<T:Transport,A>(trials:Seq<Trial<T,A>>, scheduler:spec_fn(A)->Schedule,
    observe:spec_fn(A,History)->bool,fuel:nat)->Score decreases trials.len() {
    if trials.len()==0 { Score { wins:0,total:0 } } else {
        let t=trials.last();
        source_score(trials.drop_last(),scheduler,observe,fuel).record(t.weight,
            observe(t.aux,run(real(t.source),scheduler(t.aux),Seq::empty(),fuel)))
    }
}
pub open spec fn packet_score<D:Hash,A>(trials:Seq<PacketTrial<A>>, scheduler:spec_fn(A)->Schedule,
    observe:spec_fn(A,History)->bool,fuel:nat)->Score decreases trials.len() {
    if trials.len()==0 { Score { wins:0,total:0 } } else {
        let t=trials.last();
        packet_score::<D,A>(trials.drop_last(),scheduler,observe,fuel).record(t.weight,
            observe(t.aux,run(simulate::<D>(t.oracle),scheduler(t.aux),Seq::empty(),fuel)))
    }
}
/// The distinguisher on framed byte histories has exactly the same weighted
/// acceptance probability when run as this distinguisher on public packets.
pub proof fn packet_observer_reduction<T:Transport,D:Hash,A>(trials:Seq<Trial<T,A>>,
    scheduler:spec_fn(A)->Schedule,observe:spec_fn(A,History)->bool,fuel:nat)
    requires forall|i:int| 0<=i<trials.len() ==> #[trigger] admissible::<T,D>(trials[i].source,scheduler(trials[i].aux),Seq::empty(),fuel),
    ensures source_score(trials,scheduler,observe,fuel)==packet_score::<D,A>(project_trials(trials),scheduler,observe,fuel),
    decreases trials.len(),
{
    if trials.len()>0 {
        let prior=trials.drop_last(); let t=trials.last();
        assert forall|i:int| 0<=i<prior.len() implies #[trigger] admissible::<T,D>(prior[i].source,scheduler(prior[i].aux),Seq::empty(),fuel) by {
            assert(prior[i]==trials[i]);
        }
        packet_observer_reduction::<T,D,A>(prior,scheduler,observe,fuel);
        assert(t==trials[trials.len()-1]);
        adaptive_public_replay::<T,D>(t.source,scheduler(t.aux),Seq::empty(),fuel);
        assert(project_trials(trials).drop_last() =~= project_trials(prior));
    }
}

/// These drivers are compiled only in the verification crate. They call the
/// production entry points and retain ghost witnesses of the I/O they performed.
pub struct ClientRun<T:Transport> { pub connect:SourceReport<T>, pub request:Option<SourceReport<T>>, pub approved:Option<crate::client::Established<T>> }
pub open spec fn approved_request<P:crate::client::Primitives,T:Transport>(expected:crate::policy::Policy,
    nonce:&[u8;32], transport:T)->bool {
    transport.endpoint()==crate::handshake::Endpoint::Client
    && transport.session().binding==P::digest(crate::preimage::binding_input(nonce,&transport.session().key,
        &P::digest(crate::preimage::deployment_input(expected.deployment))))
    && exists|encoded:Seq<u8>,claims:crate::client::Claims| crate::offer::valid(encoded)
        && transport.session().key@==encoded.subrange(4,36)
        && #[trigger] P::authenticated(encoded.subrange(176,encoded.len() as int),claims)
        && crate::client::approved_claims(expected,expected.deployment,claims,&transport.session().binding)
}

/// Once the client attempts its receipt, the received network stream contains
/// exactly the approved offer, the responder's handshake message, and the
/// ciphertext whose authentication and digest authorized the receipt.
pub open spec fn receipt_wire<P:crate::client::Primitives>(
    start:Seq<u8>,end:Seq<u8>,offer:Seq<u8>,expected:crate::policy::Policy,nonce:&[u8;32],
    established:crate::client::Established<effects::ClientTransport<P>>,ciphertext:Seq<u8>,
)->bool {
    let t=established.transport();
    &&& t.transcript().len()==2
    &&& exists|k:int| 176<=k<=offer.len()
        && crate::client::approval_matches::<P>(expected,#[trigger] offer.take(k),nonce,established.approval())
        && end==((start+effects::frame(offer.take(k)))+effects::frame(t.transcript()[1]))+effects::frame(ciphertext)
}

pub fn checked_client_attempt<I:effects::Io,P:crate::client::Primitives,D:Hash>(io:&mut I,primitives:&mut P,
    expected:crate::policy::Policy,nonce:&[u8;32],offer:&mut[u8],id:&[u8;8],body:&[u8],
    record:&mut[u8],encrypted:&mut[u8],incoming:&mut[u8],plaintext:&mut[u8])
    ->(audit:Ghost<ClientRun<effects::ClientTransport<P>>>)
    ensures audit@.connect.valid::<D>(), receipt_hashes(audit@.connect.public().items)<=1, audit@.connect.before==old(io).observed(),
        audit@.connect.events.len()>=1, audit@.connect.events[0].bytes()==nonce@,
        match audit@.request {
            None=>audit@.approved is None && audit@.connect.after==final(io).observed(),
            Some(r)=>audit@.approved is Some && r.valid::<D>() && receipt_hashes(r.public().items)<=1 && r.before==audit@.connect.after && r.after==final(io).observed()
                && audit@.approved.unwrap().valid() && r.events.len()<=2
                && (exists|n:int| 176<=n<=final(offer)@.len() && crate::client::approval_matches::<P>(
                    expected,#[trigger] final(offer)@.take(n),nonce,audit@.approved.unwrap().approval()))
                && (r.events.len()>0 ==> r.events[0] is Encrypted && r.events[0]->Encrypted_before==audit@.approved.unwrap().transport())
                && (r.events.len()==2 ==> r.events[1] is Public && r.events[1]->Public_kind==PublicKind::Receipt
                    && r.events[1].bytes()==D::digest(r.received)@
                    && receipt_wire::<P>(old(io).received(),final(io).received(),final(offer)@,expected,nonce,
                        audit@.approved.unwrap(),r.received)
                    && r.public().accepted>=effects::frame(r.events[0].bytes()).len())
                && (r.events.len()>0 ==> r.events[0] is Encrypted
                    && approved_request::<P,effects::ClientTransport<P>>(expected,nonce,r.events[0]->Encrypted_before))
                && (r.events.len()==2 ==> exists|n:int| 26<=n<=final(incoming)@.len()
                    && r.received==#[trigger] final(incoming)@.take(n)
                    && crate::records::response_valid(final(plaintext)@.take(n-16),id@,audit@.approved.unwrap().approval().max_response as usize)
                    && exists|before:effects::ClientTransport<P>| before.session()==audit@.approved.unwrap().transport().session()
                        && before.transcript()==audit@.approved.unwrap().transport().transcript()
                        && #[trigger] before.incoming(r.received)==Some(final(plaintext)@.take(n-16))),
        },
{
    let ghost base=io.observed();
    let connected=effects::connect(io,primitives,expected,nonce,offer);
    let ghost first=SourceReport {before:base,after:io.observed(),events:connected.events@,received:Seq::empty()};
    proof {
        assert forall|i:int| 0<=i<first.events.len() && first.events[i] is Public && first.events[i]->Public_kind==PublicKind::Receipt
            implies #[trigger] first.events[i].bytes()==D::digest(first.received)@ by { assert(i==0 || i==1); }
        assert forall|i:int| 0<=i<first.events.len() && #[trigger] first.events[i] is Public
            && first.events[i]->Public_kind==PublicKind::Receipt implies i==1 by { assert(i==0 || i==1); }
        report_hash_bound(first.events,first.received);
    }
    let session=match connected.result { Ok(c)=>c, Err(_)=>return Ghost(ClientRun {connect:first,request:None,approved:None}) };
    let ghost accepted=session;
    let ghost before_request=io.received();
    let sent=effects::request::<I,_,D>(io,session,id,body,record,encrypted,incoming,plaintext);
    let ghost events=sent.events@;
    let ghost received=if events.len()==2 {
        let (n,before)=choose|n:int,before:effects::ClientTransport<P>| 26<=n<=incoming@.len()
            && io.received()==before_request+effects::frame(incoming@.take(n))
            && before.session()==accepted.transport().session() && before.transcript()==accepted.transport().transcript()
            && before.incoming(incoming@.take(n))==Some(plaintext@.take(n-16))
            && crate::records::response_valid(plaintext@.take(n-16),id@,accepted.approval().max_response as usize)
            && events[1].bytes()==D::digest(incoming@.take(n))@;
        incoming@.take(n)
    } else { Seq::empty() };
    proof {
        assert forall|i:int| 0<=i<events.len() && events[i] is Public && events[i]->Public_kind==PublicKind::Receipt
            implies #[trigger] events[i].bytes()==D::digest(received)@ by { assert(i==1); }
        assert forall|i:int| 0<=i<events.len() && #[trigger] events[i] is Public
            && events[i]->Public_kind==PublicKind::Receipt implies i==1 by { assert(i==0 || i==1); }
        report_hash_bound(events,received);
        if events.len()>0 {
            let encoded=choose|encoded:Seq<u8>| crate::client::approval_matches::<P>(expected,encoded,nonce,accepted.approval());
            crate::agreement::approved_application_endpoint::<P,effects::ClientTransport<P>>(expected,encoded,nonce,accepted);
            accepted.endpoint_binding();
            assert(approved_request::<P,effects::ClientTransport<P>>(expected,nonce,events[0]->Encrypted_before));
        }
    }
    Ghost(ClientRun {connect:first,approved:Some(accepted), request:Some(SourceReport {before:first.after,after:io.observed(),events,received})})
}

pub fn checked_service<I:effects::Io,P:crate::server::Primitives,H:crate::composition::Handler,D:Hash>(
    io:&mut I,primitives:&mut P,handler:&mut H,deployment:&[[u8;32];4],maximum_request:u32,maximum_response:u32,
    offer:&mut[u8],incoming:&mut[u8],request:&mut[u8],response:&mut[u8],encrypted:&mut[u8])
    ->(audit:Ghost<SourceReport<effects::ServerTransport<P>>>)
    requires old(handler).ready(),
    ensures audit@.valid::<D>(),receipt_hashes(audit@.public().items)<=1,audit@.before==old(io).observed(),audit@.after==final(io).observed(),
        old(handler).calls().len()<=final(handler).calls().len()<=old(handler).calls().len()+1,
        audit@.events.len()>0 ==> effects::server_offer_origin::<P>(audit@.events[0].bytes(),deployment,maximum_request,maximum_response),
        audit@.events.len()>2 ==> audit@.events[2] is Encrypted &&
            effects::server_handshake_origin::<P>(audit@.events[0].bytes(),audit@.events[1].bytes(),
                audit@.events[2]->Encrypted_before,deployment,maximum_request,maximum_response),
        audit@.events.len()>2 ==> exists|n:int,accepted:Seq<u8>,produced:Seq<u8>,completion:crate::Completion|
            25<=n<=final(incoming)@.len()
            && audit@.events[2]->Encrypted_before.incoming(final(incoming)@.take(n))==Some(accepted)
            && crate::records::request_valid(accepted,maximum_request as usize)
            && final(handler).calls()==old(handler).calls().push((accepted.subrange(9,accepted.len() as int),produced,completion))
            && old(handler).allowed(accepted.subrange(9,accepted.len() as int),produced,completion)
            && crate::composition::response_for(accepted,produced,completion,audit@.events[2]->Encrypted_plaintext,
                maximum_response as usize),
{
    let ghost base=io.observed();
    let report=effects::serve(io,primitives,handler,deployment,maximum_request,maximum_response,offer,incoming,request,response,encrypted);
    let ghost events=report.events@;
    proof {
        assert forall|i:int| 0<=i<events.len() && events[i] is Public && events[i]->Public_kind==PublicKind::Receipt
            implies #[trigger] events[i].bytes()==D::digest(Seq::empty())@ by { assert(i==0 || i==1 || i==2); }
        assert forall|i:int| 0<=i<events.len() && #[trigger] events[i] is Public
            && events[i]->Public_kind==PublicKind::Receipt implies i==1 by { assert(i==0 || i==1 || i==2); }
        report_hash_bound(events,Seq::empty());
    }
    Ghost(SourceReport {before:base,after:io.observed(),events,received:Seq::empty()})
}
}
