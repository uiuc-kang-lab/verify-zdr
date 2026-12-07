//! One dedicated retirement pipe, including stops between enqueue and write return.
use vstd::prelude::*;
verus! {

pub enum Event { QueueRequest, ObserveReturn, QueueConfirmation, Read, ChannelFailure, Other }
pub enum Reader { Waiting, Prepared, Authorized, Failed }
pub open spec fn read_byte(r: Reader, b: u8) -> Reader {
    match r {
        Reader::Authorized | Reader::Failed => r,
        Reader::Prepared if b == 2 => Reader::Authorized,
        _ if b == 3 => Reader::Prepared,
        _ => Reader::Waiting,
    }
}

pub open spec fn parse(h: Seq<u8>) -> Reader decreases h.len() {
    if h.len() == 0 { Reader::Waiting } else { read_byte(parse(h.drop_last()), h.last()) }
}

pub open spec fn has_command(h: Seq<u8>) -> bool {
    exists|i: int| 0 <= i && i + 1 < h.len() && #[trigger] h[i] == 3 && h[i + 1] == 2
}

// All finite byte streams, including duplicate, malformed and partial input.
// Terminal authorization retains the first completed request-confirmation pair.
pub proof fn strict_bytes(h: Seq<u8>)
    ensures (parse(h) == Reader::Authorized) == has_command(h),
        (parse(h) == Reader::Prepared) == (!has_command(h) && h.len() > 0 && h.last() == 3),
        parse(h) != Reader::Failed,
    decreases h.len()
{
    if h.len() > 0 {
        let p = h.drop_last();
        strict_bytes(p);
        let ends = p.len() > 0 && p.last() == 3 && h.last() == 2;
        if has_command(h) {
            let i = choose|i: int| 0 <= i && i + 1 < h.len() && #[trigger] h[i] == 3 && h[i + 1] == 2;
            if i + 1 < p.len() { assert(p[i] == h[i] && p[i + 1] == h[i + 1]); }
            else { assert(p.last() == h[i]); }
        }
        if has_command(p) {
            let i = choose|i: int| 0 <= i && i + 1 < p.len() && #[trigger] p[i] == 3 && p[i + 1] == 2;
            assert(h[i] == p[i] && h[i + 1] == p[i + 1]);
        }
        if ends { assert(h[h.len()-2] == 3 && h[h.len()-1] == 2); }
        assert(has_command(h) == (has_command(p) || ends));
    }
}

pub struct State {
    pub written: nat,
    pub consumed: nat,
    pub observed: bool,
    pub reader: Reader,
}

// The enrolled writer sends 03 followed by 02. The only writer enqueues
// the second byte after publishing its first successful return. A failed
// or indefinitely pending write need never enqueue its byte.
pub open spec fn step(s: State, e: Event) -> State {
    match e {
        Event::QueueRequest if s.written == 0 => State { written: 1, ..s },
        Event::ObserveReturn if s.written == 1 => State { observed: true, ..s },
        Event::QueueConfirmation if s.written == 1 && s.observed => State { written: 2, ..s },
        Event::Read if s.consumed < s.written => match s.reader {
            Reader::Waiting => State { consumed: s.consumed + 1, reader: read_byte(s.reader, 3), ..s },
            Reader::Prepared => State { consumed: s.consumed + 1, reader: read_byte(s.reader, 2), ..s },
            _ => s,
        },
        Event::ChannelFailure if s.reader != Reader::Authorized => State { reader: Reader::Failed, ..s },
        _ => s,
    }
}

pub open spec fn run(h: Seq<Event>) -> State decreases h.len() {
    if h.len()==0 { State { written: 0, consumed: 0, observed: false, reader: Reader::Waiting } }
    else { step(run(h.drop_last()), h.last()) }
}

pub proof fn stopped(h: Seq<Event>)
    ensures ({
        let s = run(h);
        &&& s.consumed <= s.written <= 2
        &&& s.written == 2 ==> s.observed
        &&& s.reader == Reader::Waiting ==> s.consumed == 0
        &&& s.reader == Reader::Prepared ==> s.consumed == 1
        &&& s.reader == Reader::Authorized ==> s.consumed == 2 && s.observed
    }),
    decreases h.len()
{
    if h.len()>0 { stopped(h.drop_last()); }
}

// The normal kill can first become authorized only in a step whose prior
// prefix already gave the simulator its command. Forced cleanup after
// loss of the channel is deliberately a different terminal state.
pub proof fn prior_public_return(h: Seq<Event>, e: Event)
    requires run(h).reader != Reader::Authorized, run(h.push(e)).reader == Reader::Authorized,
    ensures run(h).observed, e == Event::Read,
{
    assert(h.push(e).drop_last() =~= h);
    stopped(h);
}
}

verus! {
// Interleave the pipe protocol with supervisor scheduling and a kernel
// return. Either terminal reader state permits one targeted signal.
pub enum SignalStep { Pipe(Event), Dispatch, Return(int), Recover }
pub struct SignalState { pub pipe: State, pub issued: nat, pub outcome: Option<int>, pub recoveries: nat }

// Linux raw syscall results. ESRCH follows the already-missing path.
pub open spec fn recoverable_return(outcome: Option<int>) -> bool {
    match outcome { Some(rc) => rc < 0 && rc != -3, None => false }
}

pub open spec fn signal_run(h: Seq<SignalStep>) -> SignalState decreases h.len() {
    if h.len() == 0 {
        SignalState { pipe: run(Seq::empty()), issued: 0, outcome: None, recoveries: 0 }
    } else {
        let s = signal_run(h.drop_last());
        match h.last() {
            SignalStep::Pipe(e) => SignalState { pipe: step(s.pipe, e), ..s },
            SignalStep::Dispatch if (s.pipe.reader == Reader::Authorized || s.pipe.reader == Reader::Failed) && s.issued == 0 =>
                SignalState { issued: 1, ..s },
            SignalStep::Return(r) if s.issued == 1 && s.outcome.is_none() =>
                SignalState { outcome: Some(r), ..s },
            SignalStep::Recover if recoverable_return(s.outcome) && s.recoveries == 0 =>
                SignalState { recoveries: 1, ..s },
            _ => s,
        }
    }
}

pub open spec fn pipe_history(h: Seq<SignalStep>) -> Seq<Event> decreases h.len() {
    if h.len() == 0 { Seq::empty() } else {
        let p = pipe_history(h.drop_last());
        match h.last() { SignalStep::Pipe(e) => p.push(e), _ => p }
    }
}

pub proof fn signal_at_stop(h: Seq<SignalStep>)
    ensures ({
        let s = signal_run(h);
        &&& s.pipe == run(pipe_history(h))
        &&& s.issued <= 1
        &&& s.issued > 0 ==> (s.pipe.reader == Reader::Authorized && s.pipe.observed) || s.pipe.reader == Reader::Failed
        &&& s.outcome.is_some() ==> s.issued == 1
        &&& s.recoveries <= s.issued
        &&& s.recoveries > 0 ==> recoverable_return(s.outcome)
    }),
    decreases h.len()
{
    if h.len() > 0 {
        let prefix = h.drop_last();
        signal_at_stop(prefix);
        stopped(pipe_history(prefix));
        if let SignalStep::Pipe(e) = h.last() {
            let p = pipe_history(prefix);
            assert(p.push(e).drop_last() =~= p);
        }
    }
}

// This counts entry into Popen.kill. Its internal poll can skip the
// numeric-PID syscall if the child is already reaped.
pub proof fn recovery_dispatch(h: Seq<SignalStep>)
    ensures ({
        let s = signal_run(h);
        let t = signal_run(h.push(SignalStep::Recover));
        &&& (t.recoveries > s.recoveries) == (s.recoveries == 0 && recoverable_return(s.outcome))
        &&& t.issued == s.issued
    })
{
    assert(h.push(SignalStep::Recover).drop_last() =~= h);
}

// Only a recovery opportunity reached after an observed qualifying error
// contributes to the stopped count. A later error cannot change a prior stop.
pub open spec fn exposed_recovery(h: Seq<SignalStep>) -> bool decreases h.len() {
    if h.len() == 0 { false } else {
        let p = h.drop_last();
        exposed_recovery(p) || (h.last() == SignalStep::Recover && recoverable_return(signal_run(p).outcome))
    }
}

pub proof fn recovery_at_stop(h: Seq<SignalStep>)
    ensures signal_run(h).recoveries == (if exposed_recovery(h) { 1nat } else { 0nat }),
    decreases h.len()
{
    if h.len() > 0 { recovery_at_stop(h.drop_last()); }
}

pub proof fn recovery_difference(a: Seq<SignalStep>, b: Seq<SignalStep>)
    ensures (signal_run(a).recoveries != signal_run(b).recoveries) ==
            (exposed_recovery(a) != exposed_recovery(b)),
{
    recovery_at_stop(a);
    recovery_at_stop(b);
}

// Losing the channel before authorization is terminal, even if a suffix
// contains additional read, confirmation or dispatch events.
pub proof fn failed_suffix(h: Seq<SignalStep>, suffix: Seq<SignalStep>)
    requires signal_run(h).pipe.reader == Reader::Failed,
    ensures signal_run(h + suffix).pipe.reader == Reader::Failed,
    decreases suffix.len()
{
    if suffix.len() == 0 { assert(h + suffix =~= h); }
    else {
        failed_suffix(h, suffix.drop_last());
        assert((h + suffix).drop_last() =~= h + suffix.drop_last());
    }
}

pub proof fn terminal_reader_at_dispatch(h: Seq<SignalStep>)
    ensures ({
        let s = signal_run(h);
        let next = signal_run(h.push(SignalStep::Dispatch));
        &&& (next.issued > s.issued) == (s.issued == 0 &&
            (s.pipe.reader == Reader::Failed || s.pipe.reader == Reader::Authorized))
        &&& s.pipe.reader == Reader::Failed ==> next.pipe.reader == Reader::Failed
    })
{
    assert(h.push(SignalStep::Dispatch).drop_last() =~= h);
}

// Keep every pipe step and dispatch opportunity. One execution can still
// have no kernel return at the stop while the other has a return value.
pub open spec fn command_schedule(h: Seq<SignalStep>) -> Seq<SignalStep> decreases h.len() {
    if h.len() == 0 { Seq::empty() } else {
        let p = command_schedule(h.drop_last());
        match h.last() { SignalStep::Return(_) => p, e => p.push(e) }
    }
}

pub proof fn issue_from_schedule(h: Seq<SignalStep>)
    ensures signal_run(h).pipe == signal_run(command_schedule(h)).pipe,
            signal_run(h).issued == signal_run(command_schedule(h)).issued,
    decreases h.len()
{
    if h.len() > 0 {
        issue_from_schedule(h.drop_last());
        let p = command_schedule(h.drop_last());
        let e = h.last();
        assert(p.push(e).drop_last() =~= p);
    }
}

pub proof fn same_signal_issue(a: Seq<SignalStep>, b: Seq<SignalStep>)
    requires command_schedule(a) == command_schedule(b),
    ensures signal_run(a).issued == signal_run(b).issued,
{
    issue_from_schedule(a);
    issue_from_schedule(b);
}
}
