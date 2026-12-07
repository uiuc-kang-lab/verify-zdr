//! Advisory serial admission at a trusted V2 observable boundary.
use vstd::prelude::*;

verus! {

pub enum Mode { Open, Retired, Stopped }

pub enum Outcome<R> { Success(R), Failed, Interrupted, TimedOut }

pub struct Token<A, T> {
    pub epoch: nat,
    pub address: A,
    pub ordinal: nat,
    pub original: T,
}

pub struct Completed<A, T, R> {
    pub token: Token<A, T>,
    pub outcome: Outcome<R>,
}

pub struct State<A, T, R> {
    pub epoch: nat,
    pub address: A,
    pub mode: Mode,
    pub completed: Seq<Completed<A, T, R>>,
    pub pending: Option<Token<A, T>>,
}

pub enum Input<A, T, R> {
    Admit(A, T),
    Commit(Token<A, T>, Outcome<R>),
    Stop,
}

pub struct Proposal<A, T, R> {
    pub input: Input<A, T, R>,
    pub licensed: bool,
}

pub open spec fn initial<A, T, R>(epoch: nat, enrolled: A) -> State<A, T, R> {
    State { epoch, address: enrolled, mode: Mode::Open, completed: Seq::empty(), pending: None }
}

pub open spec fn original<A, T, R>(s: State<A, T, R>, request: T) -> Token<A, T> {
    Token { epoch: s.epoch, address: s.address, ordinal: s.completed.len(), original: request }
}

pub open spec fn step<A, T, R>(s: State<A, T, R>, input: Input<A, T, R>, licensed: bool) -> State<A, T, R> {
    if s.mode != Mode::Open { s }
    else {
        match input {
            Input::Admit(address, request) if licensed && s.pending.is_none() && address == s.address =>
                State { pending: Some(original(s, request)), ..s },
            Input::Commit(token, outcome) if licensed && s.pending == Some(token) => State {
                pending: None,
                completed: s.completed.push(Completed { token, outcome }),
                mode: if outcome is Success { Mode::Open } else { Mode::Retired },
                ..s
            },
            Input::Stop => State { mode: Mode::Stopped, ..s },
            _ => s,
        }
    }
}

// These projections are the trusted ledger at the cut. They do not produce a
// native observation or confer authority to export any additional field.
pub open spec fn reached<A, T, R>(s: State<A, T, R>) -> (Seq<Completed<A, T, R>>, Option<Token<A, T>>) {
    (s.completed, s.pending)
}

pub open spec fn pending_observation<A, T, R>(s: State<A, T, R>, token: Token<A, T>,
    licensed: bool,
) -> Option<Token<A, T>> {
    if licensed && s.pending == Some(token) { Some(token) } else { None }
}

pub open spec fn prefix<A, T, R>(s: State<A, T, R>, inputs: Seq<Proposal<A, T, R>>) -> State<A, T, R>
    decreases inputs.len(),
{
    if inputs.len() == 0 { s } else {
        let before = prefix(s, inputs.drop_last());
        let event = inputs.last();
        step(before, event.input, event.licensed)
    }
}

pub open spec fn coherent<A, T, R>(s: State<A, T, R>) -> bool {
    &&& forall|i: int| 0 <= i < s.completed.len() ==> ({
        let row = #[trigger] s.completed[i];
        &&& row.token.epoch == s.epoch && row.token.address == s.address && row.token.ordinal == i
        &&& (row.outcome is Success) == (s.mode != Mode::Retired || i + 1 < s.completed.len())
    })
    &&& (s.pending matches Some(token) ==> token == original(s, token.original))
    &&& (s.mode == Mode::Retired ==> s.pending.is_none() && s.completed.len() > 0)
}

pub proof fn single_admission<A, T, R>(s: State<A, T, R>, address: A, request: T, licensed: bool)
    ensures ({
        let next = step(s, Input::Admit(address, request), licensed);
        &&& (s.mode == Mode::Open && s.pending.is_none() && address == s.address && licensed ==>
            next.pending == Some(original(s, request)) && next.completed == s.completed)
        &&& (s.pending.is_some() || address != s.address || !licensed ==> next == s)
    }),
{}

pub open spec fn issued<A, T, R>(s: State<A, T, R>, address: A, request: T, licensed: bool) -> bool {
    s.pending.is_none() && step(s, Input::Admit(address, request), licensed).pending.is_some()
}

pub proof fn admission_agrees<A, T, R, U>(
    left: State<A, T, R>, right: State<A, T, U>, address: A, request: T,
    left_licensed: bool, right_licensed: bool,
)
    requires left.address == right.address, left.mode == right.mode,
        left.pending.is_some() == right.pending.is_some(), left_licensed == right_licensed,
    ensures issued(left, address, request, left_licensed) == issued(right, address, request, right_licensed),
{}

pub proof fn snapshots_preserve_token<A, T, R>(s: State<A, T, R>, token: Token<A, T>,
    left_licensed: bool, right_licensed: bool,
)
    ensures pending_observation(s, token, left_licensed).is_some() <==> (left_licensed && s.pending == Some(token)),
        pending_observation(s, token, right_licensed).is_some() <==> (right_licensed && s.pending == Some(token)),
        pending_observation(s, token, left_licensed).is_some() && pending_observation(s, token, right_licensed).is_some()
            ==> pending_observation(s, token, left_licensed) == pending_observation(s, token, right_licensed),
{}

pub proof fn commit_matches_original<A, T, R>(s: State<A, T, R>, token: Token<A, T>, outcome: Outcome<R>, licensed: bool)
    ensures ({
        let after = step(s, Input::Commit(token, outcome), licensed);
        &&& (s.mode == Mode::Open && s.pending == Some(token) && licensed ==> {
            &&& after.completed == s.completed.push(Completed { token, outcome })
            &&& after.pending.is_none()
            &&& after.mode == if outcome is Success { Mode::Open } else { Mode::Retired }
        })
        &&& (s.pending != Some(token) || !licensed || s.mode != Mode::Open ==> after == s)
    }),
{}

pub proof fn terminal_prefix<A, T, R>(s: State<A, T, R>, inputs: Seq<Proposal<A, T, R>>)
    requires s.mode != Mode::Open,
    ensures prefix(s, inputs) == s,
    decreases inputs.len(),
{
    if inputs.len() > 0 { terminal_prefix(s, inputs.drop_last()); }
}

pub proof fn stop_keeps_reached_prefix<A, T, R>(s: State<A, T, R>, late: Seq<Proposal<A, T, R>>)
    ensures ({
        let stopped = step(s, Input::Stop, false);
        &&& (s.mode == Mode::Open ==> stopped.mode == Mode::Stopped)
        &&& reached(stopped) == reached(s)
        &&& prefix(stopped, late) == stopped
    }),
{
    terminal_prefix(step(s, Input::Stop, false), late);
}

pub proof fn failure_retires<A, T, R>(s: State<A, T, R>, token: Token<A, T>, failure: Outcome<R>,
    late: Seq<Proposal<A, T, R>>,
)
    requires s.mode == Mode::Open, s.pending == Some(token), !(failure is Success),
    ensures ({
        let retired = step(s, Input::Commit(token, failure), true);
        &&& retired.mode == Mode::Retired && retired.pending.is_none()
        &&& retired.completed == s.completed.push(Completed { token, outcome: failure })
        &&& prefix(retired, late) == retired
    }),
{
    terminal_prefix(step(s, Input::Commit(token, failure), true), late);
}

pub proof fn preserves<A, T, R>(s: State<A, T, R>, proposal: Proposal<A, T, R>)
    requires coherent(s),
    ensures ({
        let after = step(s, proposal.input, proposal.licensed);
        &&& coherent(after)
        &&& after.epoch == s.epoch && after.address == s.address
    }),
{
    let after = step(s, proposal.input, proposal.licensed);
    if s.mode == Mode::Open {
        if let Input::Commit(token, outcome) = proposal.input {
            if proposal.licensed && s.pending == Some(token) {
                assert forall|i: int| 0 <= i < after.completed.len() implies ({
                    let row = #[trigger] after.completed[i];
                    &&& row.token.epoch == after.epoch && row.token.address == after.address && row.token.ordinal == i
                    &&& (row.outcome is Success) == (after.mode != Mode::Retired || i + 1 < after.completed.len())
                }) by {
                    if i == s.completed.len() {
                        assert(after.completed[i] == (Completed { token, outcome }));
                    } else {
                        assert(after.completed[i] == s.completed[i]);
                    }
                }
            }
        }
    }
}

pub proof fn enrolled_prefix<A, T, R>(epoch: nat, enrolled: A, inputs: Seq<Proposal<A, T, R>>)
    ensures ({
        let s = prefix(initial(epoch, enrolled), inputs);
        &&& s.epoch == epoch && s.address == enrolled && coherent(s)
    }),
    decreases inputs.len(),
{
    if inputs.len() > 0 {
        enrolled_prefix(epoch, enrolled, inputs.drop_last());
        preserves(prefix(initial(epoch, enrolled), inputs.drop_last()), inputs.last());
    }
}

} // verus!
