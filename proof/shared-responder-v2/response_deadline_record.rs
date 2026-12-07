//! The addressed game operation and the very next returned header sample in the same journal.
use committed_application as committed;
use confined_boundary::client;
use issued_outputs::RawPort;
use owned_application as real;
use real::causal_sizing::Decision;
use run_custody::ApplicationRoute;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::response_header_calibration::{accounted, positive};
use committed::response_cut_observer::{Cut as Right, Journal as CommittedJournal};
use real::response_cut_observer::{Cut as Left, Journal as RealJournal};

verus! {

pub ghost struct DecisionRecord<K:committed::Checkpoint> {
    prefix:Seq<Right<K>>, input:Decision, sampled:Right<K>,
    prior:committed::Work<K>, result:Option<committed::Outcome>,
}

impl<K:committed::Checkpoint> DecisionRecord<K> {
    pub closed spec fn before(self)->Seq<Right<K>> {self.prefix}
    pub closed spec fn decision(self)->Decision {self.input}
    pub closed spec fn cut(self)->Right<K> {self.sampled}
    pub closed spec fn order(self)->committed::Order {self.prior.order()}
    pub closed spec fn result(self)->Option<committed::Outcome> {self.result}
    pub open spec fn cap(self)->u32 {self.order().ep().response}
    pub open spec fn valid<C:client::Primitives>(self)->bool {
        let c=self.cut();
        let d=self.decision();
        &&& c.count matches Some(n) && 0<n<=4
        &&& self.order().valid() && self.order().socket()==d.socket()
        &&& accounted::<C,K>(c,d,d.socket(),self.cap(),c.count.unwrap())
        &&& c.initial_header()==(self.result()==Some(committed::Outcome::Published))
        &&& c.bytes.len()==(if c.initial_header(){c.count.unwrap()}else{0usize})
        &&& c.work.unwrap().order().request()==self.order().request()
        &&& c.work.unwrap().order().ep()==self.order().ep()
    }
}

/// The optional private poll has its own address; only the returned Vec belongs to the public response operation.
pub fn committed_round<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,K:committed::Checkpoint,P:committed::PrivatePort<K>>(
    app:&mut committed::Sessions<'p,C,G,R,K,P>, journal:&mut CommittedJournal<K>,
    enabled:bool, decision:&Decision, count:usize, private_socket:Option<usize>,
)->(out:(Option<committed::Outcome>,Vec<u8>,bool,Ghost<DecisionRecord<K>>))
    requires old(app).valid(),old(journal).valid::<C>(),old(app).pending(decision.socket()).is_some(),0<count<=4,
    ensures final(app).valid(),final(journal).valid::<C>(),({
        let r=out.3@; let c=r.cut(); let w=old(app).seats()[decision.socket() as int].account()->Active_0;
        &&& r.valid::<C>() && r.before()==old(journal).rows() && r.decision()==*decision
        &&& r.order()==w.order() && r.result()==out.0
        &&& final(journal).rows()==r.before().push(c) && c.poll==private_socket && c.count==Some(count)
        &&& c.bytes==out.1@ && c.reply.is_some()==out.2 && c.work.unwrap().grant()==w.grant()
        &&& out.0.is_none()==(!enabled || decision.body().is_none())
        &&& out.0.is_none() ==> c.work.unwrap().prepared()==w.prepared()
    }),
{
    let s=decision.address();
    let ghost prefix=journal.rows();
    let ghost w=old(app).seats()[s as int].account()->Active_0;
    let result=app.submit_prepared_causal(enabled,decision);
    let ghost resolved=app.seats()[s as int].account()->Active_0;
    proof {assert(app.seats()[s as int].valid::<C>(app.log()));assert(resolved.valid::<C>());}
    let (bytes,delivered,Ghost(cut))=committed::response_cut_observer::sample_into(app,journal,s,Some(count),private_socket);
    proof {
        assert(cut.work==Some(resolved));
        if result==Some(committed::Outcome::Published) {
            assert(cut.initial_header());cut.header_bytes::<C>();
        } else {
            assert(cut.writer.is_none() && cut.bytes.len()==0);
        }
    }
    let ghost rec=DecisionRecord{prefix,input:*decision,sampled:cut,prior:w,result};
    (result,bytes,delivered,Ghost(rec))
}

/// The source may publish its true record regardless of the comparison's public choice.
pub fn real_round<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,H:real::Checkpoint,P:real::PrivatePort<H>>(
    app:&mut real::Sessions<'p,C,G,R,H,P>, journal:&mut RealJournal<H>,
    enabled:bool, decision:&Decision, deadlines:&mut real::Deadlines, count:usize, private_socket:Option<usize>,
)->(out:(Option<real::Outcome>,Vec<u8>,bool,Ghost<Left<H>>))
    requires old(app).valid(),old(journal).valid::<C>(),old(app).pending(decision.socket()).is_some(),0<count<=4,
    ensures final(app).valid(),final(journal).valid::<C>(),({
        let c=out.3@; let w=old(app).seats()[decision.socket() as int].account()->Active_0;
        &&& final(journal).rows()==old(journal).rows().push(c) && c.valid::<C>()
        &&& c.socket==decision.socket() && c.poll==private_socket && c.count==Some(count)
        &&& c.bytes==out.1@ && c.reply.is_some()==out.2 && c.work.unwrap().grant()==w.grant()
        &&& c.work.unwrap().order().ep()==w.order().ep()
        &&& c.work.unwrap().order().request()==w.order().request()
        &&& c.work.unwrap().order().cut()==w.order().cut()
        &&& (final(deadlines).first()!=old(deadlines).first())==(old(deadlines).first().is_none()
            && decision.body().is_none() && old(app).log().len()<final(app).log().len())
        &&& c.initial_header()==(out.0==Some(real::Outcome::Published))
        &&& c.bytes.len()==(if c.initial_header(){count}else{0usize})
        &&& c.initial_header() ==> positive::<C,H>(c,decision.socket(),w.order().ep().response)
    }),
{
    let s=decision.address();
    let result=app.observed_prepared(enabled,decision,deadlines);
    let ghost resolved=app.seats()[s as int].account()->Active_0;
    proof {assert(app.seats()[s as int].valid::<C>(app.log()));assert(resolved.valid::<C>());}
    let (bytes,delivered,Ghost(c))=real::response_cut_observer::sample_into(app,journal,s,Some(count),private_socket);
    proof {
        assert(c.work==Some(resolved));
        if result==Some(real::Outcome::Published) {
            assert(c.initial_header());c.header_bytes::<C>();
        } else {
            assert(c.writer.is_none() && c.bytes.len()==0);
        }
    }
    (result,bytes,delivered,Ghost(c))
}
}
