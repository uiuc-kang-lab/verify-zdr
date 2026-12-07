//! Public grant, local authenticated request and registration in one addressed epoch.
use vstd::prelude::*;
#[path = "mailbox_admission.rs"]
mod mailbox;

verus! {
pub enum Step {
    RequestSent,
    Decision(bool),
    // The encoder finished; the last cutoff check and kernel send each have
    // their own outcome. A successful return can be observed later.
    Encoder(Seq<u8>, bool, bool),
    Receive,
    // Signed sample times relative to this epoch's fixed public cutoff.
    Candidate(int, Seq<u8>),
    Cutoff(int, bool),
    WorkerExit,
}

pub struct Owner {
    pub sent: bool,
    pub decision: Option<bool>,
    pub attempted: bool,
    pub published: bool,
    pub registered: Option<(int, Seq<u8>)>,
    pub bit: Option<bool>,
    pub trace: Seq<mailbox::Event<()>>,
}

pub open spec fn valid_candidate(relative_ns: int, record: Seq<u8>) -> bool {
    relative_ns < 0 && record.len() == 16
        && record[0] == 86 && record[1] == 51 && record[2] == 65 && record[3] == 49 // V3A1
}

pub open spec fn eligible(s: Owner) -> bool {
    s.sent && s.decision == Some(true) && s.bit.is_none() && !s.attempted
}

pub open spec fn advance(s: Owner, e: Step) -> Owner {
    match e {
        Step::RequestSent => Owner { sent: true, ..s },
        Step::Decision(b) if s.decision.is_none() => Owner { decision: Some(b), ..s },
        Step::Encoder(body, on_time, ok) if eligible(s) => Owner {
            attempted: true,
            published: on_time && ok && body.len() == 1052,
            trace: if on_time && ok && body.len() == 1052 {
                s.trace.push(mailbox::Event::Published(body))
            } else { s.trace },
            ..s
        },
        Step::Receive => Owner { trace: s.trace.push(mailbox::Event::Receive), ..s },
        Step::Candidate(time, record) if s.published && s.bit.is_none() && s.registered.is_none()
                && valid_candidate(time, record) =>
            Owner { registered: Some((time, record)), ..s },
        Step::Cutoff(time, ticket) if time >= 0 && s.bit.is_none() =>
            Owner { bit: Some(ticket && s.registered.is_some()), ..s },
        Step::WorkerExit => Owner { trace: s.trace.push(mailbox::Event::Retire), ..s },
        _ => s,
    }
}

pub open spec fn run(t: Seq<Step>) -> Owner decreases t.len() {
    if t.len() == 0 {
        Owner { sent: false, decision: None, attempted: false, published: false, registered: None,
                bit: None, trace: Seq::empty() }
    } else { advance(run(t.drop_last()), t.last()) }
}

// Compare removing just the local request guard. Preserve the actual
// observation of RequestSent in both machines, including when it is late.
pub open spec fn premature(s: Owner, e: Step) -> bool {
    e is Encoder && !s.sent && s.decision == Some(true) && !s.attempted && s.bit.is_none()
}

pub open spec fn grant_only_step(s: Owner, e: Step) -> Owner {
    if premature(s, e) {
        let attempted = advance(Owner { sent: true, ..s }, e);
        Owner { sent: false, ..attempted }
    } else { advance(s, e) }
}

pub open spec fn grant_only_run(t: Seq<Step>) -> Owner decreases t.len() {
    if t.len() == 0 { run(t) }
    else { grant_only_step(grant_only_run(t.drop_last()), t.last()) }
}

pub open spec fn no_premature_attempt(t: Seq<Step>) -> bool decreases t.len() {
    t.len() == 0 || (no_premature_attempt(t.drop_last())
        && !premature(run(t.drop_last()), t.last()))
}

pub open spec fn agree_at_all_stops(t: Seq<Step>) -> bool decreases t.len() {
    run(t) == grant_only_run(t) && (t.len() == 0 || agree_at_all_stops(t.drop_last()))
}

pub proof fn removing_request_guard(t: Seq<Step>)
    ensures agree_at_all_stops(t) == no_premature_attempt(t),
    decreases t.len()
{
    if t.len() > 0 {
        let p = t.drop_last();
        removing_request_guard(p);
        if agree_at_all_stops(p) && premature(run(p), t.last()) {
            assert(!run(t).attempted && grant_only_run(t).attempted);
        }
    }
}

pub proof fn grant_first_witness(body: Seq<u8>)
    requires body.len() == 1052,
    ensures ({
        let t = seq![Step::Decision(true), Step::Encoder(body, true, true), Step::Receive];
        &&& mailbox::entries(run(t).trace) == 0
        &&& mailbox::entries(grant_only_run(t).trace) == 1
    })
{
    reveal_with_fuel(run, 4);
    reveal_with_fuel(grant_only_run, 4);
    reveal_with_fuel(mailbox::entries, 3);
    reveal_with_fuel(mailbox::history, 3);
}

pub open spec fn first_decision(t: Seq<Step>) -> Option<bool> decreases t.len() {
    if t.len() == 0 { None } else {
        let prefix = first_decision(t.drop_last());
        if prefix.is_some() { prefix } else {
            match t.last() { Step::Decision(b) => Some(b), _ => None }
        }
    }
}

pub proof fn stopped_owner(t: Seq<Step>)
    ensures ({
        let s = run(t);
        let m = mailbox::history(s.trace);
        &&& s.decision == first_decision(t)
        &&& s.sent == t.contains(Step::RequestSent)
        &&& s.bit == Some(true) ==> s.registered.is_some()
        &&& s.registered.is_some() ==> s.published &&
            valid_candidate(s.registered.unwrap().0, s.registered.unwrap().1)
        &&& s.published ==> s.attempted
        &&& s.attempted ==> s.sent && s.decision == Some(true)
        &&& m.offered.is_some() ==> s.attempted
        &&& mailbox::entries(s.trace) <= 1
        &&& mailbox::entries(s.trace) > 0 ==> s.sent && s.decision == Some(true)
        &&& mailbox::entries(s.trace) > 0 ==>
            mailbox::eval_inputs(s.trace) == seq![mailbox::first_offer(s.trace).unwrap()]
    }),
    decreases t.len()
{
    if t.len() > 0 {
        let p = t.drop_last();
        let e = t.last();
        let prev = run(p);
        let next = run(t);
        stopped_owner(p);
        assert(p.push(e) == t);
        assert(t.contains(Step::RequestSent) == (p.contains(Step::RequestSent) || e == Step::RequestSent)) by {
            if t.contains(Step::RequestSent) {
                let i = choose|i:int| 0 <= i < t.len() && t[i] == Step::RequestSent;
                if i < p.len() { assert(p[i] == t[i]); }
            }
            if p.contains(Step::RequestSent) {
                let i = choose|i:int| 0 <= i < p.len() && p[i] == Step::RequestSent;
                assert(t[i] == p[i]);
            }
        }
        if next.trace != prev.trace {
            assert(next.trace.drop_last() == prev.trace);
        }
    }
    mailbox::one_evaluation(run(t).trace);
    mailbox::exact_mailbox_input(run(t).trace);
}

// The owner accepts only the success encoding of its pinned trusted encoder.
// None means pending; Some(None) means a terminal preparation failure.
pub enum PreparedEvent {
    AuthenticatedQuery, EncoderReturn(Seq<u8>), EncoderFailure, WireRequest,
    Grant(bool), Publish(bool, bool), Receive, WorkerExit,
}
pub struct PreparedSession {
    pub queried: bool,
    pub decision: Option<Option<Seq<u8>>>,
    pub work: Seq<Step>,
}

pub open spec fn success_envelope(body: Seq<u8>) -> bool {
    body.len() == 1052 && body[0] == 86 && body[1] == 51 && body[2] == 81 && body[3] == 49
}

pub open spec fn prepared_step(s: PreparedSession, e: PreparedEvent) -> PreparedSession {
    match e {
        PreparedEvent::AuthenticatedQuery => PreparedSession { queried: true, ..s },
        PreparedEvent::EncoderReturn(body) if s.queried && s.decision.is_none() =>
            PreparedSession { decision: Some(if success_envelope(body) { Some(body) } else { None }), ..s },
        PreparedEvent::EncoderFailure if s.queried && s.decision.is_none() =>
            PreparedSession { decision: Some(None), ..s },
        PreparedEvent::WireRequest if s.decision is Some && s.decision.unwrap() is Some =>
            PreparedSession { work: s.work.push(Step::RequestSent), ..s },
        PreparedEvent::Grant(b) => PreparedSession { work: s.work.push(Step::Decision(b)), ..s },
        PreparedEvent::Publish(on_time, ok) if s.decision is Some && s.decision.unwrap() is Some =>
            PreparedSession { work: s.work.push(Step::Encoder(s.decision.unwrap().unwrap(), on_time, ok)), ..s },
        PreparedEvent::Receive => PreparedSession { work: s.work.push(Step::Receive), ..s },
        PreparedEvent::WorkerExit => PreparedSession { work: s.work.push(Step::WorkerExit), ..s },
        _ => s,
    }
}

pub open spec fn prepared_run(t: Seq<PreparedEvent>) -> PreparedSession decreases t.len() {
    if t.len() == 0 {
        PreparedSession { queried: false, decision: None, work: Seq::empty() }
    } else { prepared_step(prepared_run(t.drop_last()), t.last()) }
}

pub open spec fn prepared_inputs(t: Seq<PreparedEvent>) -> Seq<Seq<u8>> {
    mailbox::eval_inputs(run(prepared_run(t).work).trace)
}

pub proof fn prepared_request_at_stop(t: Seq<PreparedEvent>)
    ensures ({
        let s = prepared_run(t);
        let o = run(s.work);
        let m = mailbox::history(o.trace);
        &&& prepared_inputs(t).len() <= 1
        &&& prepared_inputs(t).len() > 0 ==> o.sent && o.decision == Some(true) &&
            prepared_inputs(t) == seq![s.decision.unwrap().unwrap()]
        &&& s.decision.is_some() ==> s.queried
        &&& s.decision.is_some() && s.decision.unwrap().is_some() ==> success_envelope(s.decision.unwrap().unwrap())
        &&& o.sent ==> s.decision.is_some() && s.decision.unwrap().is_some()
        &&& m.offered.is_some() ==> o.sent && o.decision == Some(true) &&
            s.decision == Some(m.offered) && success_envelope(m.offered.unwrap())
        &&& mailbox::entries(o.trace) > 0 ==>
            mailbox::eval_inputs(o.trace) == seq![s.decision.unwrap().unwrap()]
    }),
    decreases t.len()
{
    let s = prepared_run(t);
    stopped_owner(s.work);
    mailbox::exact_mailbox_input(run(s.work).trace);
    if t.len() > 0 {
        let p = t.drop_last();
        let old = prepared_run(p);
        prepared_request_at_stop(p);
        if s.work != old.work {
            assert(s.work.drop_last() == old.work);
            if run(s.work).trace != run(old.work).trace {
                assert(run(s.work).trace.drop_last() == run(old.work).trace);
            }
        }
    }
}

// The private record may arrive before or after the transport closes. Retiring
// its producer keeps a previously registered candidate available to its owner.
pub open spec fn deliver<T>(cut: int, registered: Option<(int,T)>, local_ticket: bool,
                            dispatch_joined: bool) -> Option<T> {
    match registered {
        Some((time, record)) if time < cut && local_ticket && dispatch_joined => Some(record),
        _ => None,
    }
}

pub proof fn addressed_result<T>(t: Seq<Step>, cut: int, registered: Option<(int,T)>,
    ticket: bool, joined: bool, genuine: spec_fn(Seq<u8>,T)->bool)
    requires registered.is_some() ==> ({
        let inputs = mailbox::eval_inputs(run(t).trace);
        inputs.len() == 1 && genuine(inputs[0], registered.unwrap().1)
    }),
    ensures ({
        let result = deliver(cut, registered, ticket, joined);
        &&& result.is_some() == (registered.is_some() && registered.unwrap().0 < cut && ticket && joined)
        &&& result.is_some() ==> first_decision(t) == Some(true) && t.contains(Step::RequestSent)
        &&& result.is_some() ==> genuine(mailbox::first_offer(run(t).trace).unwrap(), result.unwrap())
    })
{
    stopped_owner(t);
    mailbox::exact_mailbox_input(run(t).trace);
}

// The owner samples the first ticket once. This uses its actual latched bit
// and candidate; callers cannot supply a different ticket or registration.
pub open spec fn joined_record(s: Owner, success: bool) -> Option<Seq<u8>> {
    if success && s.bit == Some(true) && s.registered.is_some() {
        Some(s.registered.unwrap().1)
    } else { None }
}

pub proof fn deadline_edges(s: Owner, relative_ns: int, record: Seq<u8>, ticket: bool)
    ensures
        relative_ns >= 0 ==> advance(s, Step::Candidate(relative_ns, record)).registered == s.registered,
        relative_ns < 0 ==> advance(s, Step::Cutoff(relative_ns, ticket)).bit == s.bit,
{}

// Supply any pre-checkpoint history and any later interleaving, including
// duplicate tickets, new candidates, and worker retirement. Only the state
// at the first query can determine what a successful client join releases.
pub proof fn frozen_release(prefix: Seq<Step>, query_ns: int, ticket: bool, later: Seq<Step>, success: bool)
    requires run(prefix).bit.is_none(), query_ns >= 0,
    ensures ({
        let before = run(prefix);
        let after = run(prefix.push(Step::Cutoff(query_ns, ticket)) + later);
        &&& after.bit == Some(ticket && before.registered.is_some())
        &&& after.registered == before.registered
        &&& joined_record(after, success) ==
            (if success && ticket && before.registered.is_some() {
                Some(before.registered.unwrap().1)
            } else { None })
        &&& joined_record(after, success).is_some() ==>
            before.published && before.sent && first_decision(prefix) == Some(true)
            && valid_candidate(before.registered.unwrap().0, joined_record(after, success).unwrap())
    }),
    decreases later.len()
{
    let checkpoint = prefix.push(Step::Cutoff(query_ns, ticket));
    if later.len() == 0 {
        assert(checkpoint + later =~= checkpoint);
        assert(checkpoint.drop_last() =~= prefix);
    } else {
        frozen_release(prefix, query_ns, ticket, later.drop_last(), success);
        let all = checkpoint + later;
        assert(all.drop_last() =~= checkpoint + later.drop_last());
        assert(all.last() == later.last());
    }
    stopped_owner(prefix);
}

// The child wait and the owner's consuming read are separate steps. An
// observer may stop in between. The projection uses the permitted latch
// and the corresponding dispatcher's joined result, when available.
pub enum EpochStep { Work(Step), Join(bool), Take }
pub enum ReleaseObservation { Latch(bool), Join(bool) }

pub struct Epoch {
    pub work: Seq<Step>,
    pub join: Option<bool>,
    pub taken: bool,
    pub selected: Option<Seq<u8>>,
    pub observations: Seq<ReleaseObservation>,
}

pub open spec fn epoch(t: Seq<EpochStep>) -> Epoch decreases t.len() {
    if t.len() == 0 {
        Epoch { work: Seq::empty(), join: None, taken: false, selected: None, observations: Seq::empty() }
    } else {
        let s = epoch(t.drop_last());
        match t.last() {
            EpochStep::Join(ok) if s.join.is_none() => Epoch { join: Some(ok),
                observations: s.observations.push(ReleaseObservation::Join(ok)), ..s },
            EpochStep::Take if s.join.is_some() && !s.taken => Epoch {
                taken: true, selected: joined_record(run(s.work), s.join == Some(true)), ..s },
            EpochStep::Work(e) if s.join.is_none() => {
                let work = s.work.push(e);
                let bit = run(work).bit;
                Epoch { work, observations: if run(s.work).bit.is_none() && bit.is_some() {
                    s.observations.push(ReleaseObservation::Latch(bit.unwrap()))
                } else { s.observations }, ..s }
            },
            _ => s,
        }
    }
}

// (positive readiness seen, eligible after join). This replay stores no
// private candidate, registration time, ticket, request or grant state.
pub open spec fn replay_selection(o: Seq<ReleaseObservation>) -> (bool, bool)
    decreases o.len()
{
    if o.len() == 0 { (false, false) } else {
        let (ready, eligible) = replay_selection(o.drop_last());
        match o.last() {
            ReleaseObservation::Latch(bit) => (bit, eligible),
            ReleaseObservation::Join(ok) => (ready, ready && ok),
        }
    }
}

pub proof fn selection_at_stop(t: Seq<EpochStep>)
    ensures ({
        let s = epoch(t);
        let (ready, eligible) = replay_selection(s.observations);
        &&& ready == (run(s.work).bit == Some(true))
        &&& eligible == (ready && s.join == Some(true))
        &&& s.taken ==> s.join.is_some()
        &&& s.selected.is_some() == (eligible && s.taken)
        &&& s.selected.is_some() ==> s.selected == Some(run(s.work).registered.unwrap().1)
    }),
    decreases t.len()
{
    if t.len() > 0 {
        let p = t.drop_last();
        selection_at_stop(p);
        let old = epoch(p);
        let new = epoch(t);
        stopped_owner(old.work);
        if old.join.is_none() {
            if let EpochStep::Work(e) = t.last() {
                assert(new.work.drop_last() =~= old.work);
                assert(new.work.last() == e);
            }
        }
        if old.observations != new.observations {
            assert(new.observations.drop_last() =~= old.observations);
        }
    }
}

// Even identical readiness and join observations leave a genuine pending
// handoff interval. No execution law for this interval is assumed here.
pub proof fn pending_take(t: Seq<EpochStep>)
    requires replay_selection(epoch(t).observations).1, !epoch(t).taken,
    ensures
        epoch(t.push(EpochStep::Take)).observations == epoch(t).observations,
        epoch(t).selected.is_none(),
        epoch(t.push(EpochStep::Take)).selected.is_some(),
{
    let next = t.push(EpochStep::Take);
    assert(next.drop_last() =~= t);
    selection_at_stop(t);
    selection_at_stop(next);
}

proof fn work_step(t: Seq<EpochStep>, e: Step)
    requires epoch(t).join.is_none(),
    ensures ({
        let n = epoch(t.push(EpochStep::Work(e)));
        &&& run(n.work) == advance(run(epoch(t).work), e)
        &&& n.join.is_none()
        &&& !n.taken
    }),
{
    assert(t.push(EpochStep::Work(e)).drop_last() =~= t);
    assert(epoch(t).work.push(e).drop_last() =~= epoch(t).work);
    selection_at_stop(t);
}

// Construct both sides of the pending interval for every bounded request
// envelope and every well-formed candidate. The worker can receive the
// request and return that record before the positive cutoff.
pub proof fn reachable_pending(body: Seq<u8>, record: Seq<u8>) -> (t: Seq<EpochStep>)
    requires body.len() == 1052, valid_candidate(-1, record),
    ensures
        replay_selection(epoch(t).observations).1,
        epoch(t).selected.is_none(),
        epoch(t.push(EpochStep::Take)).observations == epoch(t).observations,
        epoch(t.push(EpochStep::Take)).selected == Some(record),
{
    let a = Seq::empty();
    let b = a.push(EpochStep::Work(Step::RequestSent));
    let c = b.push(EpochStep::Work(Step::Decision(true)));
    let d = c.push(EpochStep::Work(Step::Encoder(body, true, true)));
    let e = d.push(EpochStep::Work(Step::Receive));
    let f = e.push(EpochStep::Work(Step::Candidate(-1, record)));
    let g = f.push(EpochStep::Work(Step::Cutoff(0, true)));
    let t = g.push(EpochStep::Join(true));
    work_step(a, Step::RequestSent);
    work_step(b, Step::Decision(true));
    work_step(c, Step::Encoder(body, true, true));
    work_step(d, Step::Receive);
    work_step(e, Step::Candidate(-1, record));
    work_step(f, Step::Cutoff(0, true));
    assert(run(epoch(g).work).bit == Some(true));
    assert(t.drop_last() =~= g);
    selection_at_stop(t);
    pending_take(t);
    selection_at_stop(t.push(EpochStep::Take));
    assert(t.push(EpochStep::Take).drop_last() =~= t);
    t
}

// Under matched latch and join observations, the two runs disagree on
// selection precisely when eligible and only one owner has consumed its
// slot. This remains true at adaptive stops with different private steps.
pub proof fn selection_disagreement(a: Seq<EpochStep>, b: Seq<EpochStep>)
    requires epoch(a).observations == epoch(b).observations,
    ensures (epoch(a).selected.is_some() != epoch(b).selected.is_some()) ==
        (replay_selection(epoch(a).observations).1 && epoch(a).taken != epoch(b).taken),
{
    selection_at_stop(a);
    selection_at_stop(b);
}

// Once the event loop has observed worker exit, ignore encoder completions.
// The client can still query its receipt ticket, and a response to an
// earlier publication can still be queued in the owner's socket.
pub open spec fn after_observed_exit(s: Owner, later: Seq<Step>) -> Owner decreases later.len() {
    if later.len() == 0 { s } else {
        let prev = after_observed_exit(s, later.drop_last());
        if later.last() is Encoder { prev } else { advance(prev, later.last()) }
    }
}

pub proof fn exit_before_publication(prefix: Seq<Step>, later: Seq<Step>)
    requires !run(prefix).published,
    ensures ({
        let stopped = after_observed_exit(run(prefix), later);
        &&& !stopped.published
        &&& stopped.registered.is_none()
        &&& stopped.bit != Some(true)
        &&& joined_record(stopped, true).is_none()
    }),
    decreases later.len()
{
    if later.len() == 0 { stopped_owner(prefix); }
    else { exit_before_publication(prefix, later.drop_last()); }
}

pub proof fn exit_after_publication(prefix: Seq<Step>, later: Seq<Step>)
    requires run(prefix).published,
    ensures after_observed_exit(run(prefix), later) == run(prefix + later),
            run(prefix + later).published,
    decreases later.len()
{
    if later.len() == 0 {
        assert(prefix + later == prefix);
    } else {
        let prior = prefix + later.drop_last();
        exit_after_publication(prefix, later.drop_last());
        stopped_owner(prior);
        assert((prefix + later).drop_last() == prior);
        assert((prefix + later).last() == later.last());
    }
}

// A stop chosen before this epoch's sole grant write supplies no positive
// decision, even when the owner has already received the local request cue.
// Channel close may be observed late or never. Private steps and exit are free.
pub proof fn withheld_epoch(t: Seq<Step>, cut: int, ticket: bool, joined: bool)
    requires !t.contains(Step::Decision(true)),
    ensures
        !run(t).attempted,
        mailbox::entries(run(t).trace) == 0,
        mailbox::eval_inputs(run(t).trace) == Seq::<Seq<u8>>::empty(),
        !run(t).published,
        run(t).bit != Some(true),
        run(t).registered.is_none(),
        deliver(cut, run(t).registered, ticket, joined).is_none(),
{
    no_positive_decision(t);
    stopped_owner(t);
    mailbox::exact_mailbox_input(run(t).trace);
    assert(mailbox::eval_inputs(run(t).trace) =~= Seq::<Seq<u8>>::empty());
}

proof fn no_positive_decision(t: Seq<Step>)
    requires !t.contains(Step::Decision(true)),
    ensures first_decision(t) != Some(true),
    decreases t.len()
{
    if t.len() > 0 {
        let p = t.drop_last();
        assert(!p.contains(Step::Decision(true))) by {
            if p.contains(Step::Decision(true)) {
                let i = choose|i:int| 0 <= i < p.len() && p[i] == Step::Decision(true);
                assert(t[i] == p[i]);
            }
        }
        assert(t[t.len()-1] == t.last());
        no_positive_decision(p);
    }
}

}

verus! {
// Epoch observations contain only accepted transitions. A negative latch
// or failed join remains decisive even if reported to the reader late.
pub proof fn negative_observations(t:Seq<EpochStep>)
    ensures ({
        let s=epoch(t);
        &&& s.observations.contains(ReleaseObservation::Latch(false)) == (run(s.work).bit==Some(false))
        &&& s.observations.contains(ReleaseObservation::Join(false)) == (s.join==Some(false))
        &&& (s.observations.contains(ReleaseObservation::Latch(false)) ||
            s.observations.contains(ReleaseObservation::Join(false))) ==> s.selected.is_none()
    }),
    decreases t.len()
{
    selection_at_stop(t);
    if t.len()>0 {
        let pre=t.drop_last();negative_observations(pre);
        let prev=epoch(pre);let s=epoch(t);
        if prev.join.is_none() {
            if let EpochStep::Work(e)=t.last() {
                assert(s.work.drop_last() =~= prev.work);
                assert(s.work.last()==e);
            }
        }
        if prev.observations!=s.observations {
            assert(s.observations.drop_last() =~= prev.observations);
            assert forall|v:ReleaseObservation| #[trigger] s.observations.contains(v)==
                (prev.observations.contains(v) || s.observations.last()==v) by {
                if s.observations.contains(v) {
                    let i=choose|i:int| 0<=i<s.observations.len() && s.observations[i]==v;
                    if i<prev.observations.len() {assert(prev.observations[i]==v);}
                }
                if prev.observations.contains(v) {
                    let i=choose|i:int| 0<=i<prev.observations.len() && prev.observations[i]==v;
                    assert(s.observations[i]==v);
                }
            }
        }
    }
}
}

verus! {
// Recover the sample of the query that installed the latch. Later queries
// may have arbitrary samples and cannot replace this one.
pub open spec fn latch_sample(work:Seq<Step>)->Option<int> decreases work.len() {
    if work.len()==0 {None} else {
        let pre=work.drop_last();
        if run(pre).bit.is_none() && run(work).bit.is_some() {
            match work.last() {Step::Cutoff(t,_)=>Some(t),_=>None}
        } else {latch_sample(pre)}
    }
}

pub proof fn latch_time(work:Seq<Step>)
    ensures latch_sample(work).is_some()==run(work).bit.is_some(),
        latch_sample(work) matches Some(t) ==> t>=0,
    decreases work.len()
{
    if work.len()>0 {latch_time(work.drop_last());}
}

pub proof fn selected_after_cutoff(steps:Seq<EpochStep>)
    ensures epoch(steps).selected.is_some() ==> ({
        let time=latch_sample(epoch(steps).work);
        time.is_some() && time.unwrap()>=0
    }),
{
    selection_at_stop(steps);
    latch_time(epoch(steps).work);
}
}
