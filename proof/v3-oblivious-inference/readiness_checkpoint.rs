//! Protected latch for one address and one public checkpoint per epoch.
use confined_inference::v3_wire as wire;
pub use crate::receipt_delivery::{both_complete,on_time,owner_poll};
use vstd::prelude::*;

verus! {
pub struct Checkpoint {
    record: Option<[u8; wire::RESPONSE_BYTES]>,
    sampled: bool,
    deadline: u64,
    weights: Ghost<Seq<f32>>,
    request: Ghost<Seq<u8>>,
}

impl Checkpoint {
    pub closed spec fn pending(&self) -> Option<[u8; wire::RESPONSE_BYTES]> { self.record }
    pub closed spec fn consumed(&self) -> bool { self.sampled }

    pub closed spec fn cut(&self) -> u64 { self.deadline }
    pub closed spec fn profile(&self) -> (Seq<f32>, Seq<u8>) { (self.weights@, self.request@) }

    pub fn new(deadline: u64, weights: Ghost<Seq<f32>>, request: Ghost<Seq<u8>>) -> (out: Self)
        ensures !out.consumed(), out.pending().is_none(), out.cut() == deadline,
            out.profile() == (weights@, request@)
    {
        Self { record: None, sampled: false, deadline, weights, request }
    }

    // Only the protected producer calls stage, after constructing a genuine
    // padded response. The private cancellation result is a proof input.
    pub fn stage(&mut self, committed_at: u64, record: [u8; wire::RESPONSE_BYTES],
        Ghost(cancelled): Ghost<bool>)
        requires wire::genuine(old(self).profile().0, old(self).profile().1, record@, cancelled)
        ensures final(self).cut() == old(self).cut(), final(self).profile() == old(self).profile(),
            final(self).consumed() == old(self).consumed(),
            final(self).pending() == if committed_at < old(self).cut() && !old(self).consumed() && old(self).pending().is_none() {
                Some(record)
            } else { old(self).pending() }
    {
        if committed_at < self.deadline && !self.sampled && self.record.is_none() { self.record = Some(record); }
    }

    // The caller supplies a public monotonic reading. None means no emission.
    pub fn observe(&mut self, now: u64) -> (signal: Option<bool>)
        ensures final(self).cut() == old(self).cut(), final(self).profile() == old(self).profile(),
            final(self).pending() == old(self).pending(),
            final(self).consumed() == (old(self).consumed() || now >= old(self).cut()),
            signal == if now >= old(self).cut() && !old(self).consumed() {
                Some(old(self).pending().is_some())
            } else { None }
    {
        if now >= self.deadline && !self.sampled {
            self.sampled = true;
            Some(self.record.is_some())
        } else { None }
    }
}

// These two calls model a completed authenticated publication followed by a
// reached checkpoint. In particular the theorem quantifies over cancellation
// and over every genuine zero-token error record.
pub fn completed_before_cut(latch: &mut Checkpoint, committed_at: u64, now: u64,
    record: [u8; wire::RESPONSE_BYTES], Ghost(stopped): Ghost<bool>) -> (signal: Option<bool>)
    requires !old(latch).consumed(), old(latch).pending().is_none(),
        committed_at <= now, now >= old(latch).cut(),
        wire::genuine(old(latch).profile().0, old(latch).profile().1, record@, stopped),
    ensures signal == Some(committed_at < old(latch).cut()), final(latch).consumed(),
        final(latch).pending().is_some() == (committed_at < old(latch).cut())
{
    latch.stage(committed_at, record, Ghost(stopped));
    latch.observe(now)
}

// Both lock acquisition orders in the native single-producer adapter. The
// time of each critical section is measured on the same monotonic clock.
pub fn serialized_cut(latch: &mut Checkpoint, worker_first: bool, commit_ns: u64,
    sample_ns: u64, record: Option<[u8; wire::RESPONSE_BYTES]>, Ghost(stopped): Ghost<bool>)
    -> (signal: Option<bool>)
    requires !old(latch).consumed(), old(latch).pending().is_none(),
        old(latch).cut() <= sample_ns,
        if worker_first { commit_ns <= sample_ns } else { sample_ns <= commit_ns },
        record.is_some() ==> wire::genuine(old(latch).profile().0,
            old(latch).profile().1, record.unwrap()@, stopped),
    ensures signal == Some(record.is_some() && commit_ns < old(latch).cut()),
        final(latch).consumed(), final(latch).pending() ==
            (if commit_ns < old(latch).cut() { record } else { None })
{
    if worker_first {
        if let Some(bytes) = record { latch.stage(commit_ns, bytes, Ghost(stopped)); }
        latch.observe(sample_ns)
    } else {
        let signal = latch.observe(sample_ns);
        if let Some(bytes) = record { latch.stage(commit_ns, bytes, Ghost(stopped)); }
        signal
    }
}

// In the shared-record client, every successful receive and clock sample
// stores the response together with its eligibility bit. A failed receive
// or sample leaves the cell empty. The cutoff takes the cell once.
#[cfg(shared_record)]
pub fn publication_cut(latch: &mut Checkpoint, worker_first: bool, commit_ns: u64,
    sample_ns: u64, completed: Option<[u8; wire::RESPONSE_BYTES]>, qualified: bool,
    Ghost(stopped): Ghost<bool>) -> (out:(Option<bool>,Option<[u8; wire::RESPONSE_BYTES]>))
    requires !old(latch).consumed(), old(latch).pending().is_none(),
        old(latch).cut()<=sample_ns,
        if worker_first {commit_ns<=sample_ns} else {sample_ns<=commit_ns},
        completed.is_some() && qualified ==> wire::genuine(old(latch).profile().0,
            old(latch).profile().1, completed.unwrap()@, stopped),
    ensures final(latch).consumed(), out.1==final(latch).pending(),
        out.0==Some(out.1.is_some()),
        out.1==if qualified && commit_ns<old(latch).cut() {completed} else {None},
{
    let cell = match completed {
        Some(record)=>Some((record,qualified & (commit_ns<latch.deadline))),
        None=>None,
    };
    let snapshot=if worker_first {cell} else {None};
    let selected=match snapshot {Some((record,true))=>Some(record), _=>None};
    let eligible=if qualified {completed} else {None};
    let signal=serialized_cut(latch,worker_first,commit_ns,sample_ns,eligible,Ghost(stopped));
    (signal,selected)
}

// A dedicated epoch port carries the matching receipt ticket. None means
// the local receipt never completed. Only the conjunction leaves the port.
pub fn receipt_opportunity(latch: &mut Checkpoint, local_commit: Option<u64>, now: u64)
    -> (out: (Option<bool>, Option<[u8; wire::RESPONSE_BYTES]>))
    ensures final(latch).consumed()==(old(latch).consumed() || now>=old(latch).cut()),
        final(latch).cut()==old(latch).cut(),final(latch).pending() == old(latch).pending(),
        out == if old(latch).consumed() || now<old(latch).cut() { (None,None) } else {
            let eligible = local_commit.is_some() && local_commit.unwrap() < old(latch).cut()
                && old(latch).pending().is_some();
            (Some(eligible), if eligible {old(latch).pending()} else {None})
        },
{
    let local = match local_commit { Some(t) => t < latch.deadline, None => false };
    match latch.observe(now) {
        Some(ready) if ready && local => (Some(true),latch.record),
        Some(_) => (Some(false),None),
        None => (None,None),
    }
}

// The ideal release scheduler sees only the disclosed bit and public grant.
// Gating a private record at this checkpoint is identical for every payload.
pub proof fn release_gate(record: Option<[u8; wire::RESPONSE_BYTES]>, disclosed: bool, grant: bool)
    requires disclosed == record.is_some()
    ensures (grant && disclosed) == (grant && record.is_some()),
        (if grant && disclosed {record} else {None}) == (if grant {record} else {None})
{
}
}

use confined_inference::{decoder_model as dm, generation_verified as gen, kernels, qwen3::VOCAB};

verus! {
proof fn hidden_width(weights: Seq<f32>, token: u32, cache: Seq<u32>, pos: int, layers: nat)
    requires token < VOCAB, weights.len() >= 155582464,
    ensures dm::layers(weights, token as int, cache, pos, layers).hidden.len() == 1024,
    decreases layers,
{
    if layers == 0 {
        dm::layers_start(weights, token as int, cache, pos);
    } else {
        hidden_width(weights, token, cache, pos, (layers-1) as nat);
        dm::layers_next(weights, token as int, cache, pos, (layers-1) as nat);
        reveal(dm::layer);
    }
}

proof fn choice_in_range(weights: Seq<f32>, prompt: Seq<u32>)
    requires weights.len() >= 155582464, prompt.len() > 0, prompt.last() < VOCAB,
    ensures gen::choice(gen::replay(weights, prompt).logits) < VOCAB,
{
    let previous = gen::replay(weights, prompt.drop_last());
    hidden_width(weights, prompt.last(), previous.cache, prompt.len()-1, 28);
    reveal(gen::replay);
    reveal(dm::logits);
    let scores = gen::replay(weights, prompt).logits;
    assert(scores.len() == VOCAB);
    if exists|best:usize| kernels::is_first_max(scores, best) {
        assert(kernels::is_first_max(scores, gen::choice(scores)));
    }
}

// Acceptance condition of the measured native worker, including its canonical
// padded error path before attempting decode_reply.
pub open spec fn qualifying(body: Seq<u8>) -> bool {
    wire::decodable_reply(body) || (body.len()==wire::RESPONSE_BYTES &&
        wire::word_at(body,0)==wire::ANSWER && wire::zero_reply(body))
}

#[cfg(shared_record)]
pub mod padded_response {
    use super::*;
    use confined_boundary::records::RESPONSE_HEADER;

    pub open spec fn body(storage: Seq<u8>, used: usize) -> Seq<u8> {
        storage.subrange(RESPONSE_HEADER as int, used as int)
    }

    fn word(record: &[u8; wire::RESPONSE_BYTES], i: usize) -> (v: u32)
        requires i <= wire::RESPONSE_BYTES - 4,
        ensures v == wire::word_at(record@, i as int),
    {
        ((record[i] as u32) << 24) | ((record[i+1] as u32) << 16)
            | ((record[i+2] as u32) << 8) | record[i+3] as u32
    }

    // copy_fixed_body and response_qualification::qualifies on a represented
    // Response. The entire allocation is initialized; only [header,used) is
    // authenticated body. In particular no hypothesis sets stale slack to zero.
    pub fn copy_and_qualify(storage: &[u8], used: usize, status: u8)
        -> (r: ([u8; wire::RESPONSE_BYTES], bool))
        requires RESPONSE_HEADER <= used <= storage.len(),
        ensures
            r.0@ == if used == RESPONSE_HEADER + wire::RESPONSE_BYTES { body(storage@, used) }
                      else { Seq::new(wire::RESPONSE_BYTES as nat, |_:int| 0u8) },
            r.1 == (status == 0 && qualifying(body(storage@, used))),
    {
        let exact = used - RESPONSE_HEADER == wire::RESPONSE_BYTES;
        let mask = 0u8.wrapping_sub(exact as u8);
        let mut record = [0u8; wire::RESPONSE_BYTES];
        let mut i = 0usize;
        while i < wire::RESPONSE_BYTES
            invariant
                i <= wire::RESPONSE_BYTES, RESPONSE_HEADER <= used <= storage.len(),
                exact == (used == RESPONSE_HEADER + wire::RESPONSE_BYTES),
                mask == if exact { 255u8 } else { 0u8 },
                forall|j:int| 0 <= j < i ==> #[trigger] record@[j] ==
                    if exact { storage@[RESPONSE_HEADER + j] } else { 0u8 },
            decreases wire::RESPONSE_BYTES - i,
        {
            let src = if storage.len() - RESPONSE_HEADER >= wire::RESPONSE_BYTES {
                storage[RESPONSE_HEADER + i]
            } else { 0u8 };
            record[i] = src & mask;
            assert((src & mask) == if exact { src } else { 0u8 }) by(bit_vector)
                requires mask == if exact { 255u8 } else { 0u8 };
            i += 1;
        }
        proof {
            if exact { assert(record@ =~= body(storage@, used)); }
            else { assert(record@ =~= Seq::new(wire::RESPONSE_BYTES as nat, |_:int| 0u8)); }
        }
        let tag = word(&record, 0);
        let count = word(&record, 4);
        let first = word(&record, 8);
        let second = word(&record, 12);
        let padded_error = (count | first | second) == 0;
        assert(padded_error == (count == 0 && first == 0 && second == 0)) by(bit_vector)
            requires padded_error == ((count | first | second) == 0);
        let eos = (first == 151643) | (first == 151645);
        let one = (count == 1) & eos & (second == 0);
        let two = (count == 2) & !eos;
        let valid_ids = (first < VOCAB as u32) & (second < VOCAB as u32);
        let valid = (tag == wire::ANSWER) & (padded_error | (valid_ids & (one | two)));
        (record, valid & exact & (status == 0))
    }

    pub fn qualification_cut(latch: &mut Checkpoint, worker_first: bool, commit_ns: u64,
        sample_ns: u64, storage: &[u8], used: usize, status: u8, completed: bool,
        Ghost(stopped): Ghost<bool>) -> (out: (Option<bool>, Option<[u8; wire::RESPONSE_BYTES]>))
        requires
            RESPONSE_HEADER <= used <= storage.len(),
            !old(latch).consumed(), old(latch).pending().is_none(), old(latch).cut() <= sample_ns,
            if worker_first { commit_ns <= sample_ns } else { sample_ns <= commit_ns },
            completed && status == 0 && qualifying(body(storage@,used)) ==>
                wire::genuine(old(latch).profile().0, old(latch).profile().1, body(storage@,used), stopped),
        ensures
            final(latch).consumed(), out.1 == final(latch).pending(), out.0 == Some(out.1.is_some()),
            out.1.is_some() == (completed && status == 0 && qualifying(body(storage@,used))
                                  && commit_ns < old(latch).cut()),
            out.1 matches Some(record) ==> record@ == body(storage@,used),
    {
        if completed {
            let (record, qualified) = copy_and_qualify(storage, used, status);
            publication_cut(latch, worker_first, commit_ns, sample_ns, Some(record), qualified, Ghost(stopped))
        } else {
            publication_cut(latch, worker_first, commit_ns, sample_ns, None, false, Ghost(stopped))
        }
    }
}

pub proof fn genuine_qualifies(weights: Seq<f32>, request: Seq<u8>, body: Seq<u8>, stopped: bool)
    requires weights.len() >= 155582464, wire::genuine(weights, request, body, stopped),
    ensures qualifying(body),
{
    if !wire::zero_reply(body) {
        let n = wire::word_at(request, 4);
        let prompt = Seq::new(n as nat, |j:int| wire::word_at(request, 8+4*j));
        assert(wire::valid_request(request));
        assert(prompt.last() == wire::word_at(request, 8+4*(n as int-1)));
        choice_in_range(weights, prompt);
        let a = gen::choice(gen::replay(weights, prompt).logits) as u32;
        assert(prompt.push(a).last() == a);
        choice_in_range(weights, prompt.push(a));
    }
}
}

verus! {
// Snapshot migration for one epoch. A worker can run between the old and
// new sample, and its order relative to either mutex acquisition can differ.
// All admissible late snapshots still select the same record at the cutoff.
pub fn move_snapshot(first: &mut Checkpoint, delayed: &mut Checkpoint,
    first_sample: u64, timer_target: u64, delayed_sample: u64, commit: u64,
    before_first: bool, before_delayed: bool, record: Option<[u8; wire::RESPONSE_BYTES]>,
    Ghost(stopped): Ghost<bool>) -> (bits: (Option<bool>, Option<bool>))
    requires !old(first).consumed(), !old(delayed).consumed(),
        old(first).pending().is_none(), old(delayed).pending().is_none(),
        old(first).profile()==old(delayed).profile(), old(first).cut()==old(delayed).cut(),
        old(first).cut()<=first_sample, old(first).cut()<=timer_target<=delayed_sample,
        if before_first {commit<=first_sample} else {first_sample<=commit},
        if before_delayed {commit<=delayed_sample} else {delayed_sample<=commit},
        record.is_some() ==> wire::genuine(old(first).profile().0,old(first).profile().1,
                                           record.unwrap()@,stopped),
    ensures bits.0==bits.1, bits.1==Some(commit<old(first).cut() && record.is_some()),
        final(first).pending()==final(delayed).pending(),
        final(delayed).pending()==(if commit<old(first).cut() {record} else {None}),
{
    let a=serialized_cut(first,before_first,commit,first_sample,record,Ghost(stopped));
    let b=serialized_cut(delayed,before_delayed,commit,delayed_sample,record,Ghost(stopped));
    (a,b)
}
}

verus! {
// Compose the actual cutoff decision with the addressed datagram backend.
// The ideal queue consumes the functionality's bit, without the private record.
pub fn queued_cut(latch: &mut Checkpoint, worker_first: bool, commit_ns:u64,
    sample_ns:u64, record:Option<[u8; wire::RESPONSE_BYTES]>, Ghost(stopped):Ghost<bool>,
    Ghost(q):Ghost<crate::checkpoint_queue::Queue>,
    Ghost(driver):Ghost<spec_fn(nat,crate::checkpoint_queue::Queue)->(nat,crate::checkpoint_queue::Step)>,
    Ghost(steps):Ghost<nat>) -> (signal: Option<bool>)
    requires !old(latch).consumed(), old(latch).pending().is_none(), old(latch).cut()<=sample_ns,
        if worker_first { commit_ns<=sample_ns } else { sample_ns<=commit_ns },
        record.is_some() ==> wire::genuine(old(latch).profile().0,old(latch).profile().1,
                                          record.unwrap()@,stopped),
        !q.sent, crate::checkpoint_queue::own(q.received+q.pending).len()==0,
    ensures signal.is_some(), ({
        let disclosed=record.is_some() && commit_ns<old(latch).cut();
        let observed=crate::checkpoint_queue::run(q,signal.unwrap(),driver,steps);
        let ideal=crate::checkpoint_queue::run(q,disclosed,driver,steps);
        &&& observed==ideal
        &&& crate::checkpoint_queue::sound(observed,disclosed)
        &&& signal.unwrap()==final(latch).pending().is_some()
    }),
{
    let bit=serialized_cut(latch,worker_first,commit_ns,sample_ns,record,Ghost(stopped));
    proof {
        let disclosed=record.is_some() && commit_ns<old(latch).cut();
        assert(crate::checkpoint_queue::own(q.received+q.pending) =~= Seq::<crate::checkpoint_queue::Item>::empty());
        crate::checkpoint_queue::stopped_prefix(q,disclosed,driver,steps);
    }
    bit
}
}

verus! {
// The worker can offer a record only after the native protocol has returned.
// Here 'finished' is the completion time of its last required local transfer,
// not the time another process later reads the receipt.
pub fn transport_cut(latch:&mut Checkpoint, worker_first:bool, commit:u64, sample:u64,
    finished:Option<u64>, record:Option<[u8;wire::RESPONSE_BYTES]>, Ghost(stopped):Ghost<bool>)
    -> (signal:Option<bool>)
    requires !old(latch).consumed(), old(latch).pending().is_none(), old(latch).cut()<=sample,
        if worker_first { commit<=sample } else { sample<=commit },
        record.is_some() ==> (finished.is_some() && finished.unwrap()<=commit &&
            wire::genuine(old(latch).profile().0,old(latch).profile().1,record.unwrap()@,stopped)),
    ensures signal==Some(true) ==> (finished.is_some() && finished.unwrap()<old(latch).cut()),
        signal==Some(record.is_some() && commit<old(latch).cut()),
{
    serialized_cut(latch,worker_first,commit,sample,record,Ghost(stopped))
}

// For N equally weighted seeds, repeated rows allow rational weights.
// No coupling can hide more positive bits than there are on-time transports.
// The test observes a positive bit paired with an unfinished local transfer.
pub proof fn transport_deficit(n:nat, bit:spec_fn(nat)->bool, done:spec_fn(nat)->bool)
    ensures ({
        let yes=crate::release_jitter::line(0,n,bit);
        let on_time=crate::release_jitter::line(0,n,done);
        let violations=crate::release_jitter::line(0,n,|s:nat| bit(s) && !done(s));
        yes<=on_time+violations
    }),
    decreases n,
{
    if n>0 { transport_deficit((n-1) as nat,bit,done); }
}

// Tight for the marginal counts alone: use one rank for both thresholds.
pub proof fn attain_deficit(n:nat,yes:nat,done:nat)
    requires yes<=n, done<=n,
    ensures crate::release_jitter::line(0,n,|s:nat| s<yes)==yes,
        crate::release_jitter::line(0,n,|s:nat| s<done)==done,
        crate::release_jitter::line(0,n,|s:nat| s<yes && !(s<done))==
            (if yes>done { (yes-done) as nat } else {0nat}),
{
    use crate::release_jitter::{Span,hits,inside};
    let window=Span{start:0,width:yes};
    let completed=Span{start:0,width:done};
    hits(0,n,window);
    hits(0,n,completed);
    assert((|s:nat| inside(window,s)) =~= (|s:nat| s<yes));
    assert((|s:nat| inside(completed,s)) =~= (|s:nat| s<done));
    let gap=Span{start:done,width:if yes>done {(yes-done) as nat} else {0nat}};
    hits(0,n,gap);
    assert((|s:nat| inside(gap,s)) =~= (|s:nat| s<yes && !(s<done)));
}
}

use crate::{addressed,experiment,joint};

verus! {
// All callbacks concern one epoch. A timestamp is the reading in the
// second prerequisite's critical section. None also covers a stopped prefix.
pub open spec fn joined(prepared:Option<u64>,receipt:Option<u64>,commit:u64) -> bool {
    prepared matches Some(p) && receipt matches Some(r) && p<=commit && r<=commit
}


// Real eligibility arises from the local completed request; shadow eligibility
// from the genuine reference record and the receipt on the public-cover flow.
// Both pulses can be sampled later than the cutoff. The selected answer is
// always the genuine record even if the cover prompt is completely different.
pub fn paired_ports(actual:&mut Checkpoint,shadow:&mut Checkpoint,
    actual_finished:bool,prepared:Option<u64>,receipt:Option<u64>,
    actual_commit:u64,shadow_commit:u64,actual_sample:u64,shadow_sample:u64,
    record:[u8;wire::RESPONSE_BYTES],Ghost(stopped):Ghost<bool>,
    Ghost(state):Ghost<experiment::State<()>>,Ghost(owner):Ghost<addressed::Address>,
    Ghost(dest):Ghost<addressed::Address>,grant:bool) -> (bits:(bool,bool))
    requires
        !old(actual).consumed(),old(actual).pending().is_none(),
        !old(shadow).consumed(),old(shadow).pending().is_none(),
        old(actual).cut()==old(shadow).cut(),old(actual).cut()<=actual_sample,
        old(shadow).cut()<=shadow_sample,old(actual).profile()==old(shadow).profile(),
        wire::genuine(old(actual).profile().0,old(actual).profile().1,record@,stopped),
        state.0.awaiting_receipt.contains_key(addressed::key(owner)),
        state.0.awaiting_receipt[addressed::key(owner)].record==record@,
    ensures ({
        let a=actual_finished && actual_commit<old(actual).cut();
        let b=joined(prepared,receipt,shadow_commit) && shadow_commit<old(actual).cut();
        let l=owner_poll(state,owner,dest,grant,bits.0);
        let r=owner_poll(state,owner,dest,grant,bits.1);
        &&& bits==(a,b)
        &&& (bits.0==bits.1 && l==r) == (a==b)
        &&& l.2 == (if a && grant && dest==owner {seq![addressed::reply(owner,record@)]} else {seq![]})
        &&& r.2 == (if b && grant && dest==owner {seq![addressed::reply(owner,record@)]} else {seq![]})
        &&& owner_poll(r.0,owner,dest,grant,bits.1).2.len()==0
    }),
{
    let offered=if actual_finished {Some(record)} else {None};
    let eligible=match (prepared,receipt) {
        (Some(p),Some(r)) => p<=shadow_commit && r<=shadow_commit,
        _ => false,
    };
    let reference=if eligible {Some(record)} else {None};
    let a=serialized_cut(actual,actual_commit<=actual_sample,actual_commit,actual_sample,offered,Ghost(stopped));
    let b=serialized_cut(shadow,shadow_commit<=shadow_sample,shadow_commit,shadow_sample,reference,Ghost(stopped));
    (a.unwrap(),b.unwrap())
}
}

verus! {
// Bound the PUBLIC bit and the addressed private poll together. Earlier
// coupled history and random tape may already determine the caller, grant,
// cutoff, missing records and whether the next activation was reached.
pub struct PortCut {
    pub reached: bool,
    pub cutoff: nat,
    pub local: Option<nat>,
    pub reference: Option<nat>,
    pub state: experiment::State<()>,
    pub owner: addressed::Address,
    pub destination: addressed::Address,
    pub grant: bool,
}


pub open spec fn port_view(c:PortCut,t:Option<nat>) -> Option<(bool,Seq<joint::PrivateReply>)> {
    if c.reached {
        let bit=on_time(t,c.cutoff);
        Some((bit,owner_poll(c.state,c.owner,c.destination,c.grant,bit).2))
    } else {None}
}

// A candidate envelope permits asymmetric timestamp error on each common
// completion. Outside the envelope or when exactly one commit is missing,
// charge only a changed bit. Inside the envelope the two endpoints of the
// vulnerable interval differ because a commit exactly at the cutoff misses.
pub open spec fn near_cut(c:PortCut,early:nat,late:nat)->bool {
    c.reached && match (c.local,c.reference) {
        (Some(t),Some(u)) if u<=t+late && t<=u+early =>
            (t<c.cutoff && c.cutoff<=t+late) || (c.cutoff<=t && t<c.cutoff+early),
        _ => on_time(c.local,c.cutoff)!=on_time(c.reference,c.cutoff),
    }
}

pub proof fn port_margin(n:nat,row:spec_fn(nat)->PortCut,early:nat,late:nat,
    test:spec_fn(nat,Option<(bool,Seq<joint::PrivateReply>)>)->bool)
    ensures ({
        let a=|s:nat| test(s,port_view(row(s),row(s).local));
        let b=|s:nat| test(s,port_view(row(s),row(s).reference));
        let charge=crate::release_jitter::line(0,n,|s:nat| near_cut(row(s),early,late));
        &&& crate::release_jitter::line(0,n,a)<=crate::release_jitter::line(0,n,b)+charge
        &&& crate::release_jitter::line(0,n,b)<=crate::release_jitter::line(0,n,a)+charge
    }),
{
    let a=|s:nat| test(s,port_view(row(s),row(s).local));
    let b=|s:nat| test(s,port_view(row(s),row(s).reference));
    assert forall|s:nat| (#[trigger] a(s))!=b(s) implies near_cut(row(s),early,late) by {
        let c=row(s);
        if on_time(c.local,c.cutoff)==on_time(c.reference,c.cutoff) {
            assert(port_view(c,c.local)==port_view(c,c.reference));
        }
    }
    crate::release_jitter::line_residual(0,n,a,b,|s:nat|near_cut(row(s),early,late));
}
}

verus! {
// Invert a native commit bracket against a completed reference callback on
// the same elapsed-time scale. Bounds are inclusive; eligibility is strict.
// Keeping the two executions fixed avoids assuming that changing a deployed
// deadline would preserve either scheduler's execution.
pub proof fn bracket_views(c:PortCut,lo:nat,hi:nat,reference:nat)
    requires c.reached,lo<=hi,
    ensures ({
        let cut=c.cutoff;
        let ref_view=port_view(c,Some(reference));
        let differs=|t:nat| port_view(c,Some(t))!=ref_view;
        &&& (exists|t:nat| lo<=t<=hi && #[trigger] differs(t)) ==
            ((reference<cut && cut<=hi) || (lo<cut && cut<=reference))
        &&& (forall|t:nat| lo<=t<=hi ==> #[trigger] differs(t)) ==
            ((reference<cut && cut<=lo) || (hi<cut && cut<=reference))
    }),
{
    let cut=c.cutoff;
    let differs=|t:nat| port_view(c,Some(t))!=port_view(c,Some(reference));
    assert forall|t:nat| #[trigger] differs(t) == ((t<cut)!=(reference<cut)) by {};
    if reference<cut {
        if cut<=hi { assert(differs(hi)); } else { assert(!differs(hi)); }
        if lo<cut { assert(!differs(lo)); }
    } else {
        if lo<cut { assert(differs(lo)); } else { assert(!differs(lo)); }
        if cut<=hi { assert(!differs(hi)); }
    }
}
}

verus! {
// The cover receipt and the private computation can finish in either order.
// Charge separately reached checkpoints too: an absent event differs from
// both a zero and a one. All quantities may depend on the coupled prefix.

pub open spec fn receipt_cut_difference(c:PortCut, cover_reached:bool,
    receipt:Option<nat>,record:Option<nat>) -> bool {
    let genuine=on_time(c.local,c.cutoff);
    let ticket=on_time(receipt,c.cutoff);
    let prepared=on_time(record,c.cutoff);
    c.reached != cover_reached || (c.reached && cover_reached &&
        ((genuine && !ticket) || (genuine && ticket && !prepared)
            || (!genuine && ticket && prepared)))
}

pub proof fn receipt_cut_views(c:PortCut,cover_reached:bool,receipt:Option<nat>,record:Option<nat>)
    ensures ({
        let shadow=PortCut {reached:cover_reached,..c};
        (port_view(c,c.local)!=port_view(shadow,both_complete(receipt,record)))
            == receipt_cut_difference(c,cover_reached,receipt,record)
    }),
{
    assert(on_time(both_complete(receipt,record),c.cutoff)
        == (on_time(receipt,c.cutoff) && on_time(record,c.cutoff)));
}

// Each row is one coupled pair of stopped runs. Counting the event above
// bounds every test of this projection even when the test knows the row.
pub proof fn receipt_cut_bound(n:nat,row:spec_fn(nat)->PortCut,
    reached:spec_fn(nat)->bool,receipt:spec_fn(nat)->Option<nat>,record:spec_fn(nat)->Option<nat>,
    test:spec_fn(nat,Option<(bool,Seq<joint::PrivateReply>)>)->bool)
    ensures ({
        let a=|i:nat| test(i,port_view(row(i),row(i).local));
        let b=|i:nat| test(i,port_view(PortCut {reached:reached(i),..row(i)},both_complete(receipt(i),record(i))));
        let charge=crate::release_jitter::line(0,n,
            |i:nat| receipt_cut_difference(row(i),reached(i),receipt(i),record(i)));
        &&& crate::release_jitter::line(0,n,a)<=crate::release_jitter::line(0,n,b)+charge
        &&& crate::release_jitter::line(0,n,b)<=crate::release_jitter::line(0,n,a)+charge
    }),
{
    let a=|i:nat| test(i,port_view(row(i),row(i).local));
    let b=|i:nat| test(i,port_view(PortCut {reached:reached(i),..row(i)},both_complete(receipt(i),record(i))));
    let charge=|i:nat| receipt_cut_difference(row(i),reached(i),receipt(i),record(i));
    assert forall|i:nat| (#[trigger] a(i))!=b(i) implies charge(i) by {
        receipt_cut_views(row(i),reached(i),receipt(i),record(i));
    }
    crate::release_jitter::line_residual(0,n,a,b,charge);
}
}

verus! {
// Invert two independent closed commit brackets. This is a sensitivity
// calculation on the recorded executions with the virtual cutoff varied.
pub proof fn paired_brackets(c:PortCut,lo:nat,hi:nat,x:nat,y:nat)
    requires c.reached,lo<=hi,x<=y,
    ensures ({
        let cut=c.cutoff;
        let differs=|t:nat,u:nat| port_view(c,Some(t))!=port_view(c,Some(u));
        &&& (exists|t:nat,u:nat| lo<=t<=hi && x<=u<=y && #[trigger] differs(t,u))
            == ((lo<cut && cut<=y) || (x<cut && cut<=hi))
        &&& (forall|t:nat,u:nat| lo<=t<=hi && x<=u<=y ==> #[trigger] differs(t,u))
            == ((hi<cut && cut<=x) || (y<cut && cut<=lo))
    }),
{
    let differs=|t:nat,u:nat| port_view(c,Some(t))!=port_view(c,Some(u));
    assert forall|t:nat,u:nat| #[trigger] differs(t,u)==((t<c.cutoff)!=(u<c.cutoff)) by {};
    if lo<c.cutoff && c.cutoff<=y {assert(differs(lo,y));}
    if x<c.cutoff && c.cutoff<=hi {assert(differs(hi,x));}
    if lo<c.cutoff && x<c.cutoff {assert(!differs(lo,x));}
    if c.cutoff<=hi && c.cutoff<=y {assert(!differs(hi,y));}
}
}

verus! {
// Number of cutoffs in [start,start+n) strictly greater than a commit.
// The clipping also handles an empty window and commits outside it.
pub open spec fn eligible_cuts(start:nat,n:nat,t:nat)->nat {
    if t<start {n} else if t+1<start+n {(start+n-t-1) as nat} else {0}
}

pub proof fn count_cut_disagreements(start:nat,n:nat,early:nat,late:nat)
    requires early<=late,
    ensures crate::release_jitter::line(start,n,|k:nat| early<k && k<=late)
        == eligible_cuts(start,n,early)-eligible_cuts(start,n,late),
    decreases n,
{
    if n>0 {count_cut_disagreements(start,(n-1) as nat,early,late);}
}

// Commit timestamps may vary with public cutoff k. The envelope endpoints
// must hold for every such k. Both arms reach this poll on a common state.
pub proof fn cutoff_envelope(c:PortCut,start:nat,n:nat,early:nat,late:nat,
    actual:spec_fn(nat)->nat,cover:spec_fn(nat)->nat,
    test:spec_fn(nat,Option<(bool,Seq<joint::PrivateReply>)>)->bool)
    requires c.reached,early<=late,
        forall|k:nat| start<=k<start+n ==> early<=#[trigger] actual(k)<=late,
        forall|k:nat| start<=k<start+n ==> early<=#[trigger] cover(k)<=late,
    ensures ({
        let a=|k:nat| test(k,port_view(PortCut{cutoff:k,..c},Some(actual(k))));
        let b=|k:nat| test(k,port_view(PortCut{cutoff:k,..c},Some(cover(k))));
        let charge=eligible_cuts(start,n,early)-eligible_cuts(start,n,late);
        &&& crate::release_jitter::line(start,n,a)<=crate::release_jitter::line(start,n,b)+charge
        &&& crate::release_jitter::line(start,n,b)<=crate::release_jitter::line(start,n,a)+charge
    }),
    decreases n,
{
    if n>0 {
        cutoff_envelope(c,start,(n-1) as nat,early,late,actual,cover,test);
        let k=(start+n-1) as nat;
        let row=PortCut{cutoff:k,..c};
        if !(early<k && k<=late) {
            assert(on_time(Some(actual(k)),k)==on_time(Some(cover(k)),k));
            assert(port_view(row,Some(actual(k)))==port_view(row,Some(cover(k))));
        }
    }
}

// A small skew alone places no bound on exposure at a PUBLIC cutoff.
// Even under a uniform choice every reached cutoff can split the commits.
pub proof fn cutoff_dependent_skew(c:PortCut,k:nat)
    requires c.reached,k>0,
    ensures ({
        let row=PortCut{cutoff:k,..c};
        &&& port_view(row,Some((k-1) as nat)).unwrap().0
        &&& !port_view(row,Some(k)).unwrap().0
    }),
{}
}

verus! {
// The public positive-bit test attains the envelope bound when the two
// commit times stay at opposite endpoints, including for clipped windows.
pub proof fn cutoff_extremes(c:PortCut,start:nat,n:nat,early:nat,late:nat)
    requires c.reached,early<=late,
    ensures ({
        let positive=|k:nat,t:nat| port_view(PortCut{cutoff:k,..c},Some(t)).unwrap().0;
        crate::release_jitter::line(start,n,|k:nat| positive(k,early))
            == crate::release_jitter::line(start,n,|k:nat| positive(k,late))
                +eligible_cuts(start,n,early)-eligible_cuts(start,n,late)
    }),
    decreases n,
{
    if n>0 {cutoff_extremes(c,start,(n-1) as nat,early,late);}
}
}

verus! {
// Given a common public forwarding prefix, only the remaining public time
// budget matters. Early cuts need a lower timing bound only on completions;
// late cuts need an upper bound and matching eventual availability. Paired
// non-completion costs zero even at a cutoff inside the timing envelope.
pub open spec fn after_request_charge(c:PortCut,anchor:nat,fast:nat,slow:nat)->bool {
    c.reached && (c.local.is_some() || c.reference.is_some()) && (
        if c.cutoff<=anchor+fast {
            on_time(c.local,c.cutoff) || on_time(c.reference,c.cutoff)
        } else if anchor+slow<c.cutoff {
            !on_time(c.local,c.cutoff) || !on_time(c.reference,c.cutoff)
        } else {true}
    )
}

// A coupling may depend on earlier host actions. Each row carries its own
// public cutoff and request return. No independence of these clocks or
// commitment times is required. Both executions reach the same poll or stop.
pub proof fn after_request_bound(n:nat,row:spec_fn(nat)->PortCut,anchor:spec_fn(nat)->nat,
    fast:nat,slow:nat,test:spec_fn(nat,Option<(bool,Seq<joint::PrivateReply>)>)->bool)
    requires fast<=slow,
    ensures ({
        let a=|i:nat| test(i,port_view(row(i),row(i).local));
        let b=|i:nat| test(i,port_view(row(i),row(i).reference));
        let charge=crate::release_jitter::line(0,n,
            |i:nat| after_request_charge(row(i),anchor(i),fast,slow));
        &&& crate::release_jitter::line(0,n,a)<=crate::release_jitter::line(0,n,b)+charge
        &&& crate::release_jitter::line(0,n,b)<=crate::release_jitter::line(0,n,a)+charge
    }),
{
    let a=|i:nat| test(i,port_view(row(i),row(i).local));
    let b=|i:nat| test(i,port_view(row(i),row(i).reference));
    let charge=|i:nat| after_request_charge(row(i),anchor(i),fast,slow);
    assert forall|i:nat| (#[trigger] a(i))!=b(i) implies charge(i) by {
        let c=row(i);
        if on_time(c.local,c.cutoff)==on_time(c.reference,c.cutoff) {
            assert(port_view(c,c.local)==port_view(c,c.reference));
        }
    }
    crate::release_jitter::line_residual(0,n,a,b,charge);
}
}

verus! {
// This relaxation needs individual timing tails for each arm conditional
// on the common prefix. It never assumes the two durations are independent.
// At a late cutoff, an absent commit counts as an upper-tail event.
pub open spec fn request_tail(c:PortCut,t:Option<nat>,anchor:nat,fast:nat,slow:nat)->bool {
    c.reached && if c.cutoff<=anchor+fast {
        on_time(t,anchor+fast)
    } else if anchor+slow<c.cutoff {
        !on_time(t,anchor+slow+1)
    } else {false}
}

pub proof fn request_marginals(n:nat,row:spec_fn(nat)->PortCut,anchor:spec_fn(nat)->nat,
    fast:nat,slow:nat)
    requires fast<=slow,
    ensures ({
        let band=|i:nat| row(i).reached && anchor(i)+fast<row(i).cutoff<=anchor(i)+slow;
        let a=|i:nat| request_tail(row(i),row(i).local,anchor(i),fast,slow);
        let b=|i:nat| request_tail(row(i),row(i).reference,anchor(i),fast,slow);
        crate::release_jitter::line(0,n,|i:nat| after_request_charge(row(i),anchor(i),fast,slow))
            <=crate::release_jitter::line(0,n,band)+crate::release_jitter::line(0,n,a)
                +crate::release_jitter::line(0,n,b)
    }),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        request_marginals(i,row,anchor,fast,slow);
        let c=row(i);
        if after_request_charge(c,anchor(i),fast,slow) {
            assert(anchor(i)+fast<c.cutoff<=anchor(i)+slow
                || request_tail(c,c.local,anchor(i),fast,slow)
                || request_tail(c,c.reference,anchor(i),fast,slow));
        }
    }
}
}

verus! {
// The host knows the return of a finished send. A call spanning the cut
// can have transferred any prefix up to its demand. Strict eligibility
// excludes a send whose entry bracket begins exactly at the deadline.
pub struct ResponseSend {pub begin:nat,pub end:nat,pub demand:nat,pub returned:nat}

pub open spec fn send_cap(s:ResponseSend,k:nat)->nat {
    if k<=s.begin {0} else if s.end<k {s.returned} else {s.demand}
}

pub proof fn response_prefix_cap(rows:Seq<ResponseSend>,k:nat,accepted:spec_fn(ResponseSend)->nat,
    received:nat,width:nat,positive:bool)
    requires forall|i:int| 0<=i<rows.len() ==> ({
        let s=#[trigger] rows[i];
        &&& s.begin<=s.end && s.returned<=s.demand
        &&& accepted(s)<=s.demand
        &&& k<=s.begin ==> accepted(s)==0
        &&& s.end<k ==> accepted(s)==s.returned
    }),
        received<=crate::adaptive_law::sum(rows,accepted), positive ==> width<=received,
    ensures crate::adaptive_law::sum(rows,|s:ResponseSend| send_cap(s,k))<width ==> !positive,
{
    send_upper(rows,k,accepted);
}

proof fn send_upper(rows:Seq<ResponseSend>,k:nat,accepted:spec_fn(ResponseSend)->nat)
    requires forall|i:int| 0<=i<rows.len() ==> accepted(#[trigger] rows[i])<=send_cap(rows[i],k),
    ensures crate::adaptive_law::sum(rows,accepted)<=crate::adaptive_law::sum(rows,|s:ResponseSend| send_cap(s,k)),
    decreases rows.len(),
{
    if rows.len()>0 {
        let p=rows.drop_last();
        assert forall|i:int| 0<=i<p.len() implies accepted(#[trigger] p[i])<=send_cap(p[i],k)
            by {assert(p[i]==rows[i]);}
        send_upper(p,k,accepted);
        assert(rows.last()==rows[rows.len()-1]);
    }
}
}
