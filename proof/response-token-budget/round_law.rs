//! Returned public bytes and a separately addressed private delivery at one response round.
use crate::{full_record, singleton::Support, weighted};
use committed_application as committed;
#[cfg(verus_keep_ghost)]
use committed_application::response_observation_bound as observation;
use confined_boundary::client::Primitives;
use handoff_calibration::response_deadline_record::DecisionRecord;
use issued_outputs::RawPort;
use owned_application as real;
use real::selected_producer::Selected;
use run_custody::ApplicationRoute;
use vstd::prelude::*;

verus! {

// The existing stopped-observer View, spelled structurally so ordinary Rust
// can carry its erased witness without importing the proof-only module.
pub type Row = (Option<(usize,usize,Seq<u8>)>,(Option<usize>,Option<(nat,Seq<u8>)>));

pub open spec fn returned(row:Row,socket:usize,bytes:Seq<u8>,poll:Option<usize>,delivered:bool)->bool {
    &&& row.0==Some((socket,4usize,bytes))
    &&& row.1.0==poll
    &&& row.1.1.is_some()==delivered
}

pub fn real_round<'p,'a,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,
    P:real::PrivatePort<Selected<'a,X,F>>>(
    app:&mut real::Sessions<'p,C,G,R,Selected<'a,X,F>,P>,
    journal:&mut real::response_cut_observer::Journal<Selected<'a,X,F>>,socket:usize,enabled:bool,
    poll:Option<usize>,deadlines:&mut real::Deadlines,support:&Support,cap:u32,word:u16,
)->(out:(Option<real::Outcome>,Vec<u8>,bool,Ghost<Row>))
    requires old(app).valid(),old(journal).valid::<C>(),old(app).pending(socket).is_some(),support.valid(),
        old(app).seats()[socket as int].account()->Active_0.order().ep().response==cap,
    ensures final(app).valid(),final(journal).valid::<C>(),final(deadlines).first()==old(deadlines).first(),({
        let c=final(journal).rows().last();
        &&& final(journal).rows()==old(journal).rows().push(c) && c.valid::<C>()
        &&& out.3@==observation::left(c) && returned(out.3@,socket,out.1@,poll,out.2)
        &&& out.1@==(if out.0==Some(real::Outcome::Published) {
            full_record::header(old(app).pending(socket).unwrap().bytes().skip(10).len() as u32)
        } else {Seq::empty()})
        &&& c.reply matches Some(r) ==> (poll==Some(r.order().socket()) && r.valid::<C>()
            && out.3@.1.1==Some((r.order().home(),r.response().produced().bytes())))
    }),
{
    let (result,bytes,delivered)=full_record::real_sample(
        app,journal,socket,enabled,poll,deadlines,support,cap,word);
    let ghost rows=journal.rows();
    let ghost c=rows.last();
    assert(c==rows[rows.len() as int-1]);
    (result,bytes,delivered,Ghost(observation::left(c)))
}

/// The caller supplies a publicly selected rank. A policy never receives the row's private projection.
pub fn committed_round<'p,C:Primitives,G:RawPort,R:ApplicationRoute,K:committed::Checkpoint,P:committed::PrivatePort<K>>(
    app:&mut committed::Sessions<'p,C,G,R,K,P>,journal:&mut committed::response_cut_observer::Journal<K>,
    socket:usize,enabled:bool,poll:Option<usize>,support:&Support,cap:u32,rank:usize,
)->(out:(Option<committed::Outcome>,Vec<u8>,bool,Ghost<Row>))
    requires old(app).valid(),old(journal).valid::<C>(),old(app).pending(socket).is_some(),support.valid(),
        old(app).seats()[socket as int].account()->Active_0.order().ep().response==cap,rank<support.eligible(cap),
    ensures final(app).valid(),final(journal).valid::<C>(),({
        let c=final(journal).rows().last();
        &&& final(journal).rows()==old(journal).rows().push(c) && c.valid::<C>()
        &&& out.3@==observation::right(c) && returned(out.3@,socket,out.1@,poll,out.2)
        &&& out.1@==(if out.0==Some(committed::Outcome::Published) {
            full_record::header(support.lengths()[rank as int])
        } else {Seq::empty()})
        &&& c.reply matches Some(r) ==> (poll==Some(r.order().socket()) && r.valid::<C>()
            && out.3@.1.1==Some((r.order().home(),r.response().produced().bytes())))
    }),
{
    let (result,bytes,delivered)=full_record::committed_sample(
        app,journal,socket,enabled,poll,support,cap,rank);
    let ghost rows=journal.rows();
    let ghost c=rows.last();
    assert(c==rows[rows.len() as int-1]);
    (result,bytes,delivered,Ghost(observation::right(c)))
}

/// Project a single already executed weighted decision. The certificate contains
/// the committed call's prior journal, its addressed choice and its resulting cut.
pub proof fn decision_row<C:Primitives,K:committed::Checkpoint>(record:DecisionRecord<K>)->(row:Row)
    requires record.valid::<C>(),record.cut().count==Some(4usize),
    ensures ({
        let c=record.cut();
        &&& row==observation::right(c)
        &&& returned(row,record.decision().socket(),c.bytes,c.poll,c.reply.is_some())
        &&& (c.bytes.len()==4)==(record.result()==Some(committed::Outcome::Published))
        &&& c.reply matches Some(r) ==> (c.poll==Some(r.order().socket()) && r.valid::<C>()
            && row.1.1==Some((r.order().home(),r.response().produced().bytes())))
    }),
{
    observation::right(record.cut())
}


/// One actual table-driven submission retains the same DecisionRecord, including
/// its prior journal and private reply. Neither is an input to the table.
pub fn weighted_round<'p,C:Primitives,G:RawPort,R:ApplicationRoute,K:committed::Checkpoint,P:committed::PrivatePort<K>>(
    app:&mut committed::Sessions<'p,C,G,R,K,P>,journal:&mut committed::response_cut_observer::Journal<K>,
    socket:usize,enabled:bool,poll:Option<usize>,policy:&weighted::Policy,word:u16,
)->(out:(Option<committed::Outcome>,Vec<u8>,bool,Ghost<Row>,Ghost<DecisionRecord<K>>))
    requires old(app).valid(),old(journal).valid::<C>(),old(app).pending(socket).is_some(),
        old(app).seats()[socket as int].account()->Active_0.order().ep().response==policy.cap(),
    ensures final(app).valid(),final(journal).valid::<C>(),({
        let record=out.4@;let c=record.cut();
        let size=policy.support().lengths()[policy.chosen(word) as int];
        &&& record.valid::<C>() && record.before()==old(journal).rows() && record.result()==out.0
        &&& record.decision().socket()==socket && record.decision().body()==Some(size)
        &&& final(journal).rows()==old(journal).rows().push(c) && c.count==Some(4usize)
        &&& out.3@==observation::right(c) && returned(out.3@,socket,out.1@,poll,out.2)
        &&& c.bytes==out.1@ && c.poll==poll && c.reply.is_some()==out.2
        &&& out.0.is_some()==enabled && out.1@==(if record.result()==Some(committed::Outcome::Published) {
            full_record::header(size)
        } else {Seq::empty()})
        &&& c.reply matches Some(r) ==> (poll==Some(r.order().socket()) && r.valid::<C>()
            && out.3@.1.1==Some((r.order().home(),r.response().produced().bytes())))
    }),
{
    let (result,bytes,delivered,Ghost(record))=weighted::committed_sample(
        app,journal,socket,enabled,poll,policy,word);
    let tracked_row = Ghost(decision_row::<C,K>(record));
    (result,bytes,delivered,tracked_row,Ghost(record))
}

}
