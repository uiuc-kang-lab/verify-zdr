use vstd::prelude::*;
use crate::{binding_experiment as experiment, composition::Transport, effects::Hash,
    finite_oracle as dist, incremental_signing_monitor::End, issuer_overlap as overlap,
    nitro_client::{Authority, Initiator}, receipt_owner_advantage as owner,
    receipt_public_law as cmp, receipt_registry_law as raw, signing_capture::Capture,
    signing_pattern::Operation, signing_pattern_advantage as pattern, transcript::{History, Schedule}};

verus! {
pub type Trace = Seq<raw::Observation<Seq<u8>>>;
pub enum Decision { Alarm, Clear, Unknown }

/// A missing sample, mismatched prefix or unfinished clear run earns no credit.
pub open spec fn decision(capture: Option<Capture>, full: Trace) -> Decision {
    match capture {
        None => Decision::Unknown,
        Some(c) => {
            let p = c.prefix();
            if !c.valid() || p.len()>full.len() || p!=full.take(p.len() as int) { Decision::Unknown }
            else if c.witnessed() { Decision::Alarm }
            else if c.reason() is SourceEnd && p==full { Decision::Clear }
            else { Decision::Unknown }
        }
    }
}

pub proof fn sticky(full: Trace, n: int)
    requires 0<=n<=full.len(),
    ensures raw::monitored(full.take(n)).missing ==> raw::monitored(full).missing,
    decreases full.len(),
{
    if n == full.len() { assert(full.take(n) =~= full); }
    else {
        let old = full.drop_last();
        assert(old.take(n) =~= full.take(n));
        sticky(old,n);
        match full.last() {
            raw::Observation::Enroll(_) => {},
            raw::Observation::Sign(_,_) => {},
            raw::Observation::Verify(_,_,_,_) => {},
        }
    }
}

pub proof fn sound(c: Option<Capture>, full: Trace)
    ensures decision(c,full) is Alarm ==> raw::monitored(full).missing,
        decision(c,full) is Clear ==> !raw::monitored(full).missing,
{
    if let Some(row) = c {
        if row.prefix().len()<=full.len() { sticky(full,row.prefix().len() as int); }
    }
}

pub struct Mass { pub alarm: nat, pub unresolved: nat, pub late: nat, pub clear: nat }
pub open spec fn count(rows: dist::Law<Trace>, captures: Seq<Option<Capture>>) -> Mass
    decreases rows.len(),
{
    if rows.len()==0 { Mass{alarm:0,unresolved:0,late:0,clear:0} }
    else {
        let (trace,weight) = rows.last();
        let old = count(rows.drop_last(),captures.drop_last());
        match decision(captures.last(),trace) {
            Decision::Alarm => Mass {alarm:old.alarm+weight,..old},
            Decision::Clear => Mass {clear:old.clear+weight,..old},
            Decision::Unknown => Mass {
                unresolved:old.unresolved+weight,
                late:old.late + if raw::monitored(trace).missing { weight } else { 0nat },
                ..old
            },
        }
    }
}

pub proof fn partition(rows: dist::Law<Trace>, captures: Seq<Option<Capture>>)
    requires rows.len()==captures.len(),
    ensures ({let q=count(rows,captures);
        &&& q.alarm+q.clear+q.unresolved==dist::weight(rows)
        &&& q.late<=q.unresolved
        &&& q.alarm+q.late == dist::expectation(rows,cmp::indicator(raw::loses::<Seq<u8>>()))
    }), decreases rows.len(),
{
    if rows.len()>0 {
        partition(rows.drop_last(),captures.drop_last());
        let (trace,w)=rows.last();
        sound(captures.last(),trace);
        match decision(captures.last(),trace) {
            Decision::Alarm => {},
            Decision::Clear => {},
            Decision::Unknown => {},
        }
    }
}

pub proof fn source_bound<T:Transport,A:Authority,N:Initiator,D:Hash,B>(
    ts:Seq<experiment::Trial<T,B>>, audits:Seq<owner::Audit<Seq<u8>,A>>,
    captures:Seq<Option<Capture>>, sched:spec_fn(B)->Schedule, observe:spec_fn(B,History)->bool, n:nat)
    requires ts.len()==audits.len(), raw::trace_law(ts,audits).len()==captures.len(),
        forall|i:int| 0<=i<ts.len() ==>
            #[trigger] owner::admissible::<T,A,N,D,Seq<u8>,B>(ts[i],audits[i],sched(ts[i].tape.aux),n),
    ensures ({let m=experiment::score::<T,A,N,D,B>(ts,sched,observe,n);
        let c=owner::tally::<T,A,N,Seq<u8>,B>(ts,audits,sched,n);
        let q=count(raw::trace_law(ts,audits),captures);
        let loss=c.other()+q.alarm+q.unresolved;
        &&& q.alarm+q.late==c.registry_runs && q.late<=q.unresolved
        &&& q.alarm+q.clear+q.unresolved==m.total
        &&& m.exceptional<=loss && m.real<=m.ideal+loss && m.ideal<=m.real+loss
    }),
{
    owner::adaptive_owner_bound::<T,A,N,D,Seq<u8>,B>(ts,audits,sched,observe,n);
    raw::law_projection::<T,A,N,D,Seq<u8>,B>(ts,audits,sched,observe,n);
    partition(raw::trace_law(ts,audits),captures);
}

pub proof fn game_bound<T:Transport,A:Authority,N:Initiator,D:Hash,K,B>(
    ts:Seq<experiment::Trial<T,B>>, audits:Seq<owner::Audit<K,A>>,
    game:dist::Law<Trace>, captures:Seq<Option<Capture>>, known:dist::Law<Seq<Operation>>,
    sched:spec_fn(B)->Schedule, observe:spec_fn(B,History)->bool, n:nat)
    requires ts.len()==audits.len(), game.len()==captures.len(),
        forall|i:int| 0<=i<ts.len() ==>
            #[trigger] owner::admissible::<T,A,N,D,K,B>(ts[i],audits[i],sched(ts[i].tape.aux),n),
        overlap::covered(pattern::projected(raw::trace_law(ts,audits)),known),
    ensures ({let m=experiment::score::<T,A,N,D,B>(ts,sched,observe,n);
        let c=owner::tally::<T,A,N,K,B>(ts,audits,sched,n);
        let q=count(game,captures);let v=dist::weight(game);
        let a=pattern::projected(raw::trace_law(ts,audits));let b=pattern::projected(game);
        let base=c.other()*v+(q.alarm+q.unresolved)*m.total;
        let delta=cmp::excess_sum(a,b,a);
        let credit=dist::weight(overlap::certificate(known,b,m.total,known));
        &&& q.alarm+q.clear+q.unresolved==v && q.late<=q.unresolved
        &&& m.exceptional*v<=base+delta
        &&& m.real*v<=m.ideal*v+base+delta && m.ideal*v<=m.real*v+base+delta
        &&& credit<=m.total*v && m.exceptional*v+credit<=base+m.total*v
        &&& m.real*v+credit<=m.ideal*v+base+m.total*v
        &&& m.ideal*v+credit<=m.real*v+base+m.total*v
    }),
{
    pattern::application::<T,A,N,D,K,Seq<u8>,B>(ts,audits,game,sched,observe,n);
    pattern::partial_application::<T,A,N,D,K,Seq<u8>,B>(ts,audits,game,known,sched,observe,n);
    partition(game,captures);
    let q=count(game,captures);
    let m=experiment::score::<T,A,N,D,B>(ts,sched,observe,n);
    vstd::arithmetic::mul::lemma_mul_inequality((q.alarm+q.late) as int,
        (q.alarm+q.unresolved) as int,m.total as int);
}
}
