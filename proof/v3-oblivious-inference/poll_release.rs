//! Couple cancellation, first response time and private status at adaptive cuts.
use vstd::prelude::*;

verus! {

// Times are ordered host-observation cuts. The clock mapping, dispatch and
// transport supply these values. A gate duration alone does not supply them.
pub struct Row {
    pub responds: bool,
    pub poll: int,
    pub ready: int,
    pub target: int,
    pub delay: nat,
    pub delivered: Option<int>,
    pub poll_error: bool,
}

pub open spec fn arrival(r: Row) -> int {
    (if r.ready > r.target { r.ready } else { r.target }) + r.delay
}

// The function includes the four masked event bits at the addressed poll.
// Local syscall errors enter separately. The common function is a coupling
// premise about the transport along the history leading to this query.
pub type Events = spec_fn(int) -> bool;
pub open spec fn passes(r: Row, events: Events) -> bool {
    !r.poll_error && !events(r.poll)
}

pub open spec fn stable(events: Events, a: int, b: int) -> bool {
    forall |t:int| (a <= t <= b || b <= t <= a) ==> #[trigger] events(t) == events(a)
}

pub struct View {
    pub response_time: Option<int>,
    pub private_status: Option<bool>,
}

pub open spec fn delivered(r: Row, cut: int) -> bool {
    match r.delivered { None => false, Some(t) => t <= cut }
}

pub open spec fn visible(r: Row, cut: int) -> bool {
    r.responds && arrival(r) <= cut
}

pub open spec fn observe(r: Row, events: Events, cut: int) -> View {
    View {
        response_time: if visible(r,cut) { Some(arrival(r)) } else { None },
        private_status: if delivered(r,cut) { Some(passes(r,events)) } else { None },
    }
}

// Charge an observable discrepancy only at a reached cut. Both early stops
// and queries made before either private status is visible are covered.
pub open spec fn charge(a: Row, b: Row, events: Events, cut: int) -> bool {
    ||| visible(a,cut) != visible(b,cut)
    ||| (visible(a,cut) && visible(b,cut) && arrival(a) != arrival(b))
    ||| delivered(a,cut) != delivered(b,cut)
    ||| (delivered(a,cut) && delivered(b,cut) &&
        (passes(a,events) != passes(b,events)))
}

pub proof fn one_cut(a: Row, b: Row, events: Events, cut: int)
    ensures charge(a,b,events,cut) == (observe(a,events,cut) != observe(b,events,cut)),
{}

// The older interval-stability check conservatively charged even a short
// pulse between two polls. Only returned decisions can affect this view.
pub proof fn poll_charge(a:Row,b:Row,events:Events)
    ensures passes(a,events)!=passes(b,events) ==>
        a.poll_error!=b.poll_error || !stable(events,a.poll,b.poll),
{
    if stable(events,a.poll,b.poll) {assert(events(a.poll)==events(b.poll));}
}

// For a persistent close with no syscall errors the interval criterion is
// exact, including a close effective at either endpoint.
pub proof fn persistent(a: Row, b: Row, close: int)
    requires !a.poll_error, !b.poll_error,
    ensures ({
        let events = |t:int| close <= t;
        (passes(a,events) != passes(b,events)) ==
            ((a.poll < close <= b.poll) || (b.poll < close <= a.poll))
    }),
{}

pub proof fn on_time(a: Row, b: Row)
    requires a.ready <= a.target, b.ready <= b.target,
             a.target + a.delay == b.target + b.delay,
    ensures arrival(a) == arrival(b),
{}

// Host cuts are supplied by the clock mapping and scheduler. Readiness
// is for the poll itself, before encoding and sealing the reply.
pub open spec fn poll_sample(target: int, ready: int, dispatch: nat) -> int {
    (if ready > target { ready } else { target }) + dispatch
}

pub proof fn gated_samples(a: Row, b: Row, target_a: int, target_b: int,
                           ready_a: int, ready_b: int, wake_a: nat, wake_b: nat,
                           first: int, last: int, close: int)
    requires a.poll == poll_sample(target_a,ready_a,wake_a),
             b.poll == poll_sample(target_b,ready_b,wake_b),
             ready_a <= target_a, ready_b <= target_b,
             first <= target_a + wake_a <= last, first <= target_b + wake_b <= last,
             !a.poll_error, !b.poll_error,
    ensures ({
        let events = |t:int| close <= t;
        &&& (passes(a,events) != passes(b,events) ==> first < close <= last)
        &&& (target_a + wake_a == target_b + wake_b ==> passes(a,events) == passes(b,events))
    }),
{
    persistent(a,b,close);
}

// Completed ordinary runs on the timed-poll image. The relay send starts
// before arming; the poll returns before the first positive response read.
// All coordinates here are host-clock nanoseconds, even the arm and poll.
pub open spec fn possible_poll(start: int, end: int, arm: int, poll: int,
                               required: int, rate: int) -> bool {
    start <= arm <= poll <= end && required <= rate * (poll - arm)
}

// required = scale * max(0, guest_delay - additive_allowance).
pub proof fn clock_envelope(start: int, end: int, arm: int, poll: int,
                           elapsed: int, delay: int, allowance: int, scale: int, rate: int)
    requires start <= arm <= poll <= end, 0 <= delay <= elapsed,
             allowance >= 0, scale > 0, rate > 0,
             scale * elapsed <= rate * (poll-arm) + scale * allowance,
    ensures possible_poll(start,end,arm,poll,
                          if delay > allowance { scale*(delay-allowance) } else { 0 },rate),
            scale*(elapsed-delay) <= rate*(end-start) + scale*(allowance-delay),
{
    assert(scale*delay <= scale*elapsed) by(nonlinear_arith)
        requires delay <= elapsed, scale > 0;
    assert(0 <= rate*(poll-arm) <= rate*(end-start)) by(nonlinear_arith)
        requires rate > 0, 0 <= poll-arm <= end-start;
    assert(scale*(delay-allowance) == scale*delay-scale*allowance) by(nonlinear_arith);
    assert(scale*(elapsed-delay) == scale*elapsed-scale*delay) by(nonlinear_arith);
    assert(scale*(allowance-delay) == scale*allowance-scale*delay) by(nonlinear_arith);
}

// minimum is the least integer span paying that requirement at the given rate.
pub proof fn poll_bracket(start: int, end: int, arm: int, poll: int,
                          required: int, rate: int, minimum: int)
    requires rate > 0, minimum >= 0, rate * (minimum - 1) < required <= rate * minimum,
             possible_poll(start,end,arm,poll,required,rate),
    ensures start + minimum <= poll <= end,
            (arm-start) + (end-poll) <= end-start-minimum,
{
    if poll-arm < minimum {
        assert(rate * (poll-arm) <= rate * (minimum-1)) by(nonlinear_arith)
            requires rate > 0, poll-arm <= minimum-1;
    }
}

// Every integer point in the resulting bracket is feasible under exactly
// these inequalities, by choosing arm = start. This claims sharpness for
// the observation model; a particular implementation can have extra delay.
pub proof fn poll_bracket_witness(start: int, end: int, poll: int, minimum: int,
                                  required: int, rate: int)
    requires minimum >= 0, rate > 0, required <= rate * minimum,
             start + minimum <= poll <= end,
    ensures possible_poll(start,end,start,poll,required,rate),
{
    assert(rate * minimum <= rate * (poll-start)) by(nonlinear_arith)
        requires rate > 0, minimum <= poll-start;
}

pub proof fn bracketed_cancellation(a: Row, b: Row, a_start: int, a_end: int,
                                    b_start: int, b_end: int, a_min: int, b_min: int,
                                    close: int)
    requires a_start+a_min <= a.poll <= a_end, b_start+b_min <= b.poll <= b_end,
             !a.poll_error, !b.poll_error,
    ensures ({
        let events = |t:int| close <= t;
        passes(a,events) != passes(b,events) ==> (
            (a_start+a_min < close <= b_end) || (b_start+b_min < close <= a_end))
    }),
{
    persistent(a,b,close);
}

pub type Policy = spec_fn(Seq<View>) -> Option<int>;
pub type World = spec_fn(Seq<View>,int) -> Row;
pub type Transport = spec_fn(Seq<View>,int) -> Events;

pub open spec fn trace(p: Policy, w: World, e: Transport, h: Seq<View>, n: nat) -> Seq<View>
    decreases n,
{
    if n == 0 { h } else {
        match p(h) {
            None => h,
            Some(c) => trace(p,w,e,h.push(observe(w(h,c),e(h,c),c)),(n-1) as nat),
        }
    }
}

pub open spec fn charged(p: Policy, a: World, b: World, e: Transport, h: Seq<View>, n: nat) -> bool
    decreases n,
{
    n > 0 && match p(h) {
        None => false,
        Some(c) => charge(a(h,c),b(h,c),e(h,c),c) ||
            charged(p,a,b,e,h.push(observe(a(h,c),e(h,c),c)),(n-1) as nat),
    }
}

pub proof fn stopped(p: Policy, a: World, b: World, e: Transport, h: Seq<View>, n: nat)
    requires !charged(p,a,b,e,h,n),
    ensures trace(p,a,e,h,n) == trace(p,b,e,h,n),
    decreases n,
{
    if n > 0 {
        if let Some(c) = p(h) {
            one_cut(a(h,c),b(h,c),e(h,c),c);
            stopped(p,a,b,e,h.push(observe(a(h,c),e(h,c),c)),(n-1) as nat);
        }
    }
}

// Every continuation retains all earlier observations, including the
// first one at which the two sides disagree.
proof fn retained(p:Policy,w:World,e:Transport,h:Seq<View>,n:nat,i:int)
    requires 0<=i<h.len(),
    ensures i<trace(p,w,e,h,n).len(),trace(p,w,e,h,n)[i]==h[i],
    decreases n,
{
    if n>0 {
        if let Some(c)=p(h) {
            let next=h.push(observe(w(h,c),e(h,c),c));
            assert(next[i]==h[i]);
            retained(p,w,e,next,(n-1) as nat,i);
        }
    }
}

pub proof fn exact_stopped(p:Policy,a:World,b:World,e:Transport,h:Seq<View>,n:nat)
    ensures charged(p,a,b,e,h,n)==(trace(p,a,e,h,n)!=trace(p,b,e,h,n)),
    decreases n,
{
    if n>0 {
        if let Some(c)=p(h) {
            let x=observe(a(h,c),e(h,c),c);
            let y=observe(b(h,c),e(h,c),c);
            one_cut(a(h,c),b(h,c),e(h,c),c);
            if x==y { exact_stopped(p,a,b,e,h.push(x),(n-1) as nat); }
            else {
                retained(p,a,e,h.push(x),(n-1) as nat,h.len() as int);
                retained(p,b,e,h.push(y),(n-1) as nat,h.len() as int);
                assert(h.push(x)[h.len() as int]!=h.push(y)[h.len() as int]);
            }
        }
    }
}

// Unnormalized finite coupling. Each ticket fixes both execution tapes and
// the adaptive policy's coins. The same final Boolean test sees each trace.
pub struct Ticket {
    pub mass: nat,
    pub policy: Policy,
    pub a: World,
    pub b: World,
    pub events: Transport,
}

pub type Test = spec_fn(Seq<View>) -> bool;

pub open spec fn weight(ts: Seq<Ticket>, n: nat, test: Test, side: bool) -> nat
    decreases ts.len(),
{
    if ts.len() == 0 { 0 } else {
        let t = ts[0];
        let w = if side { t.a } else { t.b };
        weight(ts.drop_first(),n,test,side) +
            if test(trace(t.policy,w,t.events,Seq::empty(),n)) { t.mass } else { 0nat }
    }
}

pub open spec fn cost(ts: Seq<Ticket>, n: nat) -> nat
    decreases ts.len(),
{
    if ts.len() == 0 { 0 } else {
        let t = ts[0];
        cost(ts.drop_first(),n) +
            if charged(t.policy,t.a,t.b,t.events,Seq::empty(),n) { t.mass } else { 0nat }
    }
}

pub proof fn advantage(ts: Seq<Ticket>, n: nat, test: Test)
    ensures weight(ts,n,test,true) <= weight(ts,n,test,false) + cost(ts,n),
            weight(ts,n,test,false) <= weight(ts,n,test,true) + cost(ts,n),
    decreases ts.len(),
{
    if ts.len() > 0 {
        let t = ts[0];
        if !charged(t.policy,t.a,t.b,t.events,Seq::empty(),n) {
            stopped(t.policy,t.a,t.b,t.events,Seq::empty(),n);
        }
        advantage(ts.drop_first(),n,test);
    }
}

}

verus! {
// Kernel eligibility on the final successful wait attempt, in one clock
// domain. An interrupted attempt can change the next entry time; every
// attempt refers to the same absolute target.
pub open spec fn eligible(target:int,entry:int)->int {
    if target>entry {target} else {entry}
}

// cuts lists common opportunities for a successful wait to be observed.
// A truncated tape also covers a stopped observer that sees no return.
pub open spec fn first_return(cuts:Seq<int>,threshold:int)->Option<int>
    decreases cuts.len(),
{
    if cuts.len()==0 {None}
    else if cuts[0]>=threshold {Some(cuts[0])}
    else {first_return(cuts.skip(1),threshold)}
}

pub proof fn absolute_window(cuts:Seq<int>,target:int,early:int,late:int)
    requires early<=late, (forall|i:int,k:int| 0<=i<k<cuts.len() ==> cuts[i]<=cuts[k]),
    ensures
        (first_return(cuts,eligible(target,early))!=first_return(cuts,eligible(target,late))) ==
        (exists|i:int| 0<=i<cuts.len() && eligible(target,early)<=#[trigger] cuts[i]<eligible(target,late)),
    decreases cuts.len(),
{
    if cuts.len()>0 {
        let tail=cuts.skip(1);
        assert forall|i:int,k:int| 0<=i<k<tail.len() implies tail[i]<=tail[k] by {
            assert(tail[i]==cuts[i+1] && tail[k]==cuts[k+1]);
        }
        absolute_window(tail,target,early,late);
        if eligible(target,early)<=cuts[0]<eligible(target,late) {
            assert(first_return(cuts,eligible(target,late))!=Some(cuts[0])) by {
                lower_bound(cuts,eligible(target,late));
            }
        } else if cuts[0]>=eligible(target,late) {
            assert forall|i:int| 0<=i<cuts.len() implies cuts[i]>=eligible(target,late) by {}
        } else {
            assert forall|i:int| 0<=i<tail.len() implies #[trigger] tail[i]==cuts[i+1] by {}
            assert forall|i:int| 0<i<cuts.len() implies #[trigger] cuts[i]==tail[i-1] by {}
        }
    }
}

proof fn lower_bound(cuts:Seq<int>,threshold:int)
    ensures match first_return(cuts,threshold) {Some(t)=>t>=threshold,None=>true},
    decreases cuts.len(),
{
    if cuts.len()>0 && cuts[0]<threshold {lower_bound(cuts.skip(1),threshold);}
}
}

verus! {
// Compare eligibility on a common interruption history. Each pair records
// time spent out of the relative sleep before (re)entry and sleep elapsed
// before EINTR. Remaining relative durations follow the kernel report.
// This model assumes an exact remaining duration in the same clock domain.
pub open spec fn retry_state(start:int,left:nat,gaps:nat,retries:Seq<(nat,nat)>)
    ->(int,nat,nat) decreases retries.len(),
{
    if retries.len()==0 {(start,left,gaps)} else {
        let (gap,slept)=retries[0];
        let used=if slept<left {slept} else {left};
        retry_state(start+gap+used,(left-used) as nat,gaps+gap,retries.skip(1))
    }
}

proof fn retry_accounting(start:int,left:nat,gaps:nat,retries:Seq<(nat,nat)>)
    ensures ({
        let (now,remaining,delay)=retry_state(start,left,gaps,retries);
        now+remaining==start+left+delay-gaps
    }),
    decreases retries.len(),
{
    if retries.len()>0 {
        let (gap,slept)=retries[0];
        let used=if slept<left {slept} else {left};
        retry_accounting(start+gap+used,(left-used) as nat,gaps+gap,retries.skip(1));
    }
}

pub proof fn saved_wait(start:int,budget:nat,retries:Seq<(nat,nat)>,last_gap:nat)
    ensures ({
        let (now,left,gaps)=retry_state(start,budget,0,retries);
        let entry=now+last_gap;
        let relative=entry+left;
        let absolute=eligible(start+budget,entry);
        let total_gap=gaps+last_gap;
        &&& relative==start+budget+total_gap
        &&& relative-absolute==if total_gap<left {total_gap} else {left}
    }),
{
    retry_accounting(start,budget,0,retries);
}
}

verus! {
// Connect the first dispatch to the existing public response and private
// cancellation-status experiment. Post-wait work may take different
// amounts of time; only the resulting arrival of a visible reply matters.
pub proof fn absolute_observation(a:Row,b:Row,events:Events,cuts:Seq<int>,
    target:int,early:int,late:int,cut:int)
    requires early<=late,
        forall|i:int,k:int| 0<=i<k<cuts.len() ==> cuts[i]<=cuts[k],
        first_return(cuts,eligible(target,early))==Some(a.poll),
        first_return(cuts,eligible(target,late))==Some(b.poll),
        forall|i:int| 0<=i<cuts.len() ==>
            !(eligible(target,early)<=#[trigger] cuts[i]<eligible(target,late)),
        a.poll_error==b.poll_error,
        visible(a,cut)==visible(b,cut), visible(a,cut) ==> arrival(a)==arrival(b),
        delivered(a,cut)==delivered(b,cut),
    ensures a.poll==b.poll, observe(a,events,cut)==observe(b,events,cut),
{
    absolute_window(cuts,target,early,late);
}
}

verus! {
// Sender and recipient timestamps use the trusted client's host monotonic
// clock. The final second-flight send starts before authentication can
// complete. Receiving any request byte requires a successful release.
pub proof fn client_release_budget(start:int,arm:int,delay:nat,prepared:int,
    released:int,first_read:int)
    requires start<=arm<=prepared<=released<=first_read, arm+delay<=released,
    ensures ({
        let allowed=eligible(arm+delay,prepared);
        let slack=first_read-start-delay;
        &&& 0<=slack
        &&& (arm-start)+(allowed-(arm+delay))+(released-allowed)+(first_read-released)==slack
        &&& 0<=arm-start<=slack
        &&& 0<=allowed-(arm+delay)<=slack
        &&& 0<=released-allowed<=slack
        &&& 0<=first_read-released<=slack
        &&& start+delay<=released<=first_read
    }),
{}

// Every nonnegative partition of the observed slack satisfies the timing
// inequalities. If lateness is zero, preparation may finish any time from
// arming up to the target. Positive lateness fixes preparation completion.
pub proof fn client_budget_witness(start:int,delay:nat,first_read:int,anchor:nat,
    lateness:nat,wake:nat,wire:nat,early_work:nat)
    requires first_read-start-delay==anchor+lateness+wake+wire, early_work<=delay,
    ensures ({
        let arm=start+anchor;
        let prepared=if lateness==0 {arm+early_work} else {arm+delay+lateness};
        let allowed=eligible(arm+delay,prepared);
        let released=allowed+wake;
        &&& start<=arm<=prepared<=released<=first_read
        &&& arm+delay<=released
        &&& (arm-start,allowed-(arm+delay),released-allowed,first_read-released)
            ==(anchor as int,lateness as int,wake as int,wire as int)
    }),
{}
}

verus! {
// Test a proposed elapsed-time allowance on this single interval. No
// assumption of a constant instantaneous frequency is needed. Using the
// whole host bracket maximizes the time available for an admissible poll.
pub proof fn guest_rate_floor(start:int,end:int,required:int,scale:int,excess:int,floor:int)
    requires start<end, scale>0, excess>=0, floor>=0, required>=0,
        required<=(scale+floor)*(end-start),
        floor==0 || (scale+floor-1)*(end-start)<required,
    ensures (exists|arm:int,poll:int| #[trigger] possible_poll(start,end,arm,poll,required,scale+excess))
        ==(excess>=floor),
{
    let span=end-start;
    if excess>=floor {
        assert((scale+floor)*span<=(scale+excess)*span) by(nonlinear_arith)
            requires excess>=floor, span>0;
        assert(possible_poll(start,end,start,end,required,scale+excess));
    } else {
        assert((scale+excess)*span<=(scale+floor-1)*span) by(nonlinear_arith)
            requires excess<floor, span>0;
        assert forall|arm:int,poll:int| !#[trigger] possible_poll(start,end,arm,poll,required,scale+excess) by {
            if start<=arm<=poll<=end {
                assert((scale+excess)*(poll-arm)<=(scale+excess)*span) by(nonlinear_arith)
                    requires poll-arm<=span, scale+excess>0;
            }
        }
    }
}
}

verus! {
// Both paths use the same arm time and cancellation target. 'after_poll'
// includes poll lateness and all work up to the first attempted response
// write (or the finish gate on refusal), in guest-clock units.
pub proof fn separated_response(poll:int, guard:nat, early:nat, late:nat, cuts:Seq<int>)
    requires early<=late, forall|i:int,k:int| 0<=i<k<cuts.len() ==> cuts[i]<=cuts[k],
    ensures ({
        let target=poll+guard;
        let a=eligible(target,poll+early);
        let b=eligible(target,poll+late);
        let masked=if early>=guard {0int} else if late>=guard {guard as int-early} else {late as int-early};
        &&& b-a==(late as int-early)-masked
        &&& late<=guard ==> a==target && b==target
        &&& (first_return(cuts,a)!=first_return(cuts,b)) ==
            (exists|i:int| 0<=i<cuts.len() && a<=#[trigger] cuts[i]<b)
    }),
{
    absolute_window(cuts,poll+guard,poll+early,poll+late);
}
}

verus! {
// Observe only a successful request/send-to-response/read host bracket.
// E is the upper limit on elapsed guest time allowed by the assumed
// clock envelope. Among consistent integer times, recover the exact set
// of readiness offsets measured from the nominal cancellation deadline.
pub open spec fn response_elapsed(poll:nat,guard:nat,work:nat,elapsed:nat)->bool {
    eligible((poll+guard) as int,(poll+work) as int)<=elapsed
}

pub open spec fn compatible_work(poll:nat,guard:nat,work:nat,limit:nat)->bool {
    exists|elapsed:nat| elapsed<=limit && #[trigger] response_elapsed(poll,guard,work,elapsed)
}

pub proof fn work_from_bracket(poll:nat,guard:nat,work:nat,limit:nat)
    ensures compatible_work(poll,guard,work,limit)==(poll+guard<=limit && poll+work<=limit),
        compatible_work(poll,guard,work,limit) ==> (
            eligible((poll+guard) as int,(poll+work) as int)-(poll+guard) <= limit-(poll+guard)),
{
    if poll+guard<=limit && poll+work<=limit {
        assert(response_elapsed(poll,guard,work,limit));
        assert(compatible_work(poll,guard,work,limit));
    }
}
}

verus! {
// At a common history the public transport maps a gate return to the
// first response read time. None also represents a stopped or failed
// transport. A socket read can be delayed beyond its release.
// Separate mappings allow the coupling to differ away from reached times.
pub open spec fn first_read(r:Row)->Option<int> {
    if r.responds {Some(arrival(r))} else {None}
}

pub open spec fn separates(cuts:Seq<int>,a:int,b:int)->bool {
    exists|i:int| 0<=i<cuts.len() && ((a<=#[trigger] cuts[i]<b) || (b<=cuts[i]<a))
}

proof fn either_window(cuts:Seq<int>,target:int,a:int,b:int)
    requires forall|i:int,k:int| 0<=i<k<cuts.len() ==> cuts[i]<=cuts[k],
    ensures (first_return(cuts,eligible(target,a))!=first_return(cuts,eligible(target,b)))
        ==separates(cuts,eligible(target,a),eligible(target,b)),
{
    if a<=b {absolute_window(cuts,target,a,b);}
    else {absolute_window(cuts,target,b,a);}
}

pub proof fn split_observation(a:Row,b:Row,events:Events,cut:int,poll_target:int,
    guard:nat,work_a:nat,work_b:nat,poll_cuts:Seq<int>,write_cuts:Seq<int>,
    entry_a:int,entry_b:int,wire_a:spec_fn(Option<int>)->Option<int>,wire_b:spec_fn(Option<int>)->Option<int>)
    requires
        forall|i:int,k:int| 0<=i<k<poll_cuts.len() ==> poll_cuts[i]<=poll_cuts[k],
        forall|i:int,k:int| 0<=i<k<write_cuts.len() ==> write_cuts[i]<=write_cuts[k],
        first_return(poll_cuts,eligible(poll_target,entry_a))==Some(a.poll),
        first_return(poll_cuts,eligible(poll_target,entry_b))==Some(b.poll),
        first_read(a)==wire_a(first_return(write_cuts,eligible(poll_target+guard,poll_target+work_a))),
        first_read(b)==wire_b(first_return(write_cuts,eligible(poll_target+guard,poll_target+work_b))),
    ensures observe(a,events,cut)!=observe(b,events,cut) ==> ({
        let pa=eligible(poll_target,entry_a);let pb=eligible(poll_target,entry_b);
        let wa=eligible(poll_target+guard,poll_target+work_a);
        let wb=eligible(poll_target+guard,poll_target+work_b);
        let grant=first_return(write_cuts,wa);
        ||| delivered(a,cut)!=delivered(b,cut)
        ||| delivered(a,cut) && (a.poll_error!=b.poll_error || separates(poll_cuts,pa,pb))
        ||| (visible(a,cut) || visible(b,cut)) && (
            separates(write_cuts,wa,wb)
            || wire_a(grant)!=wire_b(grant))
    }),
{
    either_window(poll_cuts,poll_target,entry_a,entry_b);
    either_window(write_cuts,poll_target+guard,poll_target+work_a,poll_target+work_b);
}
}

verus! {
// Each original world may see its own transport events. Internal projection
// for the existing trace engine: preserve every observable field and put
// the final rejection bit in its Boolean failure field.
pub open spec fn decision_world(w:World,e:Transport)->World {
    |h:Seq<View>,c:int| {
        let r=w(h,c);
        Row{poll_error:!passes(r,e(h,c)),..r}
    }
}

pub open spec fn quiet()->Transport {
    |_:Seq<View>,_:int| |_:int| false
}

pub proof fn decision_trace(p:Policy,w:World,e:Transport,h:Seq<View>,n:nat)
    ensures trace(p,decision_world(w,e),quiet(),h,n)==trace(p,w,e,h,n),
    decreases n,
{
    if n>0 {
        if let Some(c)=p(h) {
            let next=observe(w(h,c),e(h,c),c);
            assert(observe(decision_world(w,e)(h,c),quiet()(h,c),c)==next);
            decision_trace(p,w,e,h.push(next),(n-1) as nat);
        }
    }
}

pub proof fn independent_stopped(p:Policy,a:World,b:World,ea:Transport,eb:Transport,h:Seq<View>,n:nat)
    ensures charged(p,decision_world(a,ea),decision_world(b,eb),quiet(),h,n)
        == (trace(p,a,ea,h,n)!=trace(p,b,eb,h,n)),
{
    decision_trace(p,a,ea,h,n);
    decision_trace(p,b,eb,h,n);
    exact_stopped(p,decision_world(a,ea),decision_world(b,eb),quiet(),h,n);
}
}
