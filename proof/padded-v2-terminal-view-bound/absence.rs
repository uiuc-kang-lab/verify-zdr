//! Preserve the original ballot on every absence reached by the stopped law.
use crate::{adaptive_law as law, application, envelope as host, silent_stop as silent,
    tape_law as tapes, views};
use vstd::prelude::*;

verus! {

pub open spec fn agrees_on_reached_absences<S,T>(
    world: law::Tickets<S,T>, state: S, history: Seq<T>, stop: law::Test<T>,
    original: law::Missing<S,T>, journal_ballot: law::Test<T>, depth: nat,
) -> bool
    decreases depth,
{
    if depth == 0 || stop(history) {
        true
    } else {
        let tickets = world(state,history);
        forall|i:int| 0 <= i < tickets.len() ==> ({
            let ticket = #[trigger] tickets[i];
            match ticket.1 {
                Some(row) => agrees_on_reached_absences(world,ticket.0,history.push(row),stop,
                    original,journal_ballot,(depth-1) as nat),
                None => original(ticket.0,history) == journal_ballot(history),
            }
        })
    }
}

proof fn equal_sums<T>(rows: Seq<T>, left: spec_fn(T)->nat, right: spec_fn(T)->nat)
    requires forall|i:int| 0 <= i < rows.len() ==> #[trigger] left(rows[i]) == right(rows[i]),
    ensures law::sum(rows,left) == law::sum(rows,right),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prior = rows.drop_last();
        assert forall|i:int| 0 <= i < prior.len() implies #[trigger] left(prior[i]) == right(prior[i]) by {
            assert(prior[i] == rows[i]);
        }
        equal_sums(prior,left,right);
        assert(rows.last() == rows[rows.len()-1]);
    }
}

pub proof fn original_votes<S,T>(
    world: law::Tickets<S,T>, state: S, history: Seq<T>, stop: law::Test<T>,
    original: law::Missing<S,T>, journal_ballot: law::Test<T>, width: nat, depth: nat,
)
    requires agrees_on_reached_absences(world,state,history,stop,original,journal_ballot,depth),
    ensures law::votes(world,state,stop,journal_ballot,original,history,width,depth)
        == law::votes(world,state,stop,journal_ballot,|_: S,h: Seq<T>| journal_ballot(h),history,width,depth),
    decreases depth,
{
    reveal(law::votes);
    if depth > 0 && !stop(history) {
        let tickets = world(state,history);
        let remaining = (depth-1) as nat;
        let absent = |_: S,h: Seq<T>| journal_ballot(h);
        let left = law::ballot(world,stop,journal_ballot,original,history,width,remaining);
        let right = law::ballot(world,stop,journal_ballot,absent,history,width,remaining);
        assert forall|i:int| 0 <= i < tickets.len() implies #[trigger] left(tickets[i]) == right(tickets[i]) by {
            let ticket = tickets[i];
            if let Some(row) = ticket.1 {
                original_votes(world,ticket.0,history.push(row),stop,original,journal_ballot,width,remaining);
            } else {
                assert(original(ticket.0,history) == journal_ballot(history));
            }
        }
        equal_sums(tickets,left,right);
    }
}

pub open spec fn compatible<S,C,A,H,E>(
    table: silent::Table<S,A,H,E>, state: S, policy: host::Policy<C,A,H>, tape: C,
    initial: host::History<A,H,E>, test: host::Test<C,A,H,E>,
    original: law::Missing<S,host::Round<A,H,E>>, depth: nat,
) -> bool {
    agrees_on_reached_absences(silent::world(table,policy,tape),state,initial,host::stop(policy,tape),
        original,|h| test(tape,h),depth)
}

pub proof fn original_arm<S,C,A,H,E>(
    table: silent::Table<S,A,H,E>, state: S, policy: host::Policy<C,A,H>, tape: C,
    initial: host::History<A,H,E>, test: host::Test<C,A,H,E>,
    original: law::Missing<S,host::Round<A,H,E>>, width: nat, depth: nat,
)
    requires compatible(table,state,policy,tape,initial,test,original,depth),
    ensures ({
        let arm = application::arm(table,state,policy,tape,initial);
        let ballot = |h| test(tape,h);
        &&& law::votes(arm.world,state,arm.stop,ballot,original,initial,width,depth)
            == application::count(table,state,policy,tape,initial,test,width,depth)
    }),
{
    let arm = application::arm(table,state,policy,tape,initial);
    let ballot = |h| test(tape,h);
    let conventional = views::read_conventional(arm.conventional,ballot);
    let absent = views::read_absent(arm.absent,ballot);
    assert(conventional =~= ballot);
    assert(absent =~= (|_: S,h: host::History<A,H,E>| ballot(h)));
    original_votes(arm.world,state,initial,arm.stop,original,ballot,width,depth);
}

pub proof fn original_arm_tally<S,C,A,H,E>(
    table: silent::Table<S,A,H,E>, state: S, policy: host::Policy<C,A,H>, tape: C,
    initial: host::History<A,H,E>, test: host::Test<C,A,H,E>,
    original: law::Missing<S,host::Round<A,H,E>>, width: nat, depth: nat,
)
    requires compatible(table,state,policy,tape,initial,test,original,depth),
        application::widths(table,width),
    ensures ({
        let arm = application::arm(table,state,policy,tape,initial);
        let ballot = |h| test(tape,h);
        let original_run = |words: tapes::Tape| tapes::run(arm.world,state,initial,arm.stop,ballot,original,words);
        tapes::tally(width,depth,original_run) == application::count(table,state,policy,tape,initial,test,width,depth)
    }),
{
    let arm = application::arm(table,state,policy,tape,initial);
    assert forall|s: S,h: host::History<A,H,E>| #[trigger] (arm.world)(s,h).len() == width by {
        let a = host::host_action(policy,tape,h).unwrap_or(arbitrary::<A>());
        assert(table(s,h,a).len() == width);
    }
    tapes::independent(arm.world,state,initial,arm.stop,|h| test(tape,h),original,width,depth);
    original_arm(table,state,policy,tape,initial,test,original,width,depth);
}

} // verus!
