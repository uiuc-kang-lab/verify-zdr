//! All full-journal tests on the original weighted host setups and optional tables.
use crate::{envelope as host, silent_stop as silent, views};
use vstd::prelude::*;

verus! {

pub open spec fn arm<S,C,A,H,E>(table: silent::Table<S,A,H,E>, state: S,
    policy: host::Policy<C,A,H>, tape: C, initial: host::History<A,H,E>)
    -> views::Stopped<S,host::Round<A,H,E>,host::History<A,H,E>>
{
    views::Stopped {
        world: silent::world(table, policy, tape), state, trace: initial,
        stop: host::stop(policy, tape),
        conventional: |history| history, absent: |_, history| history,
    }
}

pub open spec fn count<S,C,A,H,E>(table: silent::Table<S,A,H,E>, state: S,
    policy: host::Policy<C,A,H>, tape: C, initial: host::History<A,H,E>,
    test: host::Test<C,A,H,E>, width: nat, depth: nat) -> nat
{
    views::votes(arm(table,state,policy,tape,initial), |h| test(tape,h), width,depth)
}

pub open spec fn charge<L,R,C,A,H,E>(left: silent::Table<L,A,H,E>, right: silent::Table<R,A,H,E>,
    row: host::Setup<L,R,C>, policy: host::Policy<C,A,H>, initial: host::History<A,H,E>,
    width: nat, depth: nat) -> nat
{
    views::disagreements(arm(left,row.left,policy,row.tape,initial),
        arm(right,row.right,policy,row.tape,initial),width,depth)
}

pub open spec fn within<L,R,C,A,H,E>(rows: Seq<host::Setup<L,R,C>>, left: silent::Table<L,A,H,E>,
    right: silent::Table<R,A,H,E>, policy: host::Policy<C,A,H>, initial: host::History<A,H,E>,
    width: nat, depth: nat, test: host::Test<C,A,H,E>, bound: nat) -> bool
{
    let weight = |r: host::Setup<L,R,C>| r.weight;
    let a = host::weighted(rows, weight, |r: host::Setup<L,R,C>|
        count(left,r.left,policy,r.tape,initial,test,width,depth));
    let b = host::weighted(rows, weight, |r: host::Setup<L,R,C>|
        count(right,r.right,policy,r.tape,initial,test,width,depth));
    a <= b+bound && b <= a+bound
}

pub open spec fn cost<L,R,C,A,H,E>(rows: Seq<host::Setup<L,R,C>>, left: silent::Table<L,A,H,E>,
    right: silent::Table<R,A,H,E>, policy: host::Policy<C,A,H>, initial: host::History<A,H,E>,
    width: nat, depth: nat) -> nat
{
    host::weighted(rows, |r: host::Setup<L,R,C>| r.weight, |r: host::Setup<L,R,C>|
        charge(left,right,r,policy,initial,width,depth))
}

pub open spec fn widths<S,A,H,E>(table: silent::Table<S,A,H,E>, width: nat) -> bool {
    forall|s:S,h:host::History<A,H,E>,a:A| #[trigger] table(s,h,a).len() == width
}

pub proof fn world_width<S,C,A,H,E>(table: silent::Table<S,A,H,E>, state:S,
    policy: host::Policy<C,A,H>, tape:C, initial:host::History<A,H,E>, width:nat)
    requires widths(table,width),
    ensures views::width_ok(arm(table,state,policy,tape,initial),width),
{
    assert forall|s:S,h:host::History<A,H,E>|
        #[trigger] silent::world(table,policy,tape)(s,h).len() == width by {
        let action = host::host_action(policy,tape,h).unwrap_or(arbitrary::<A>());
        assert(table(s,h,action).len() == width);
    }
}

proof fn one_test<L,R,C,A,H,E>(rows: Seq<host::Setup<L,R,C>>, left: silent::Table<L,A,H,E>,
    right: silent::Table<R,A,H,E>, policy: host::Policy<C,A,H>, initial: host::History<A,H,E>,
    width: nat, depth: nat, test: host::Test<C,A,H,E>)
    requires width > 0, widths(left,width), widths(right,width),
    ensures within(rows,left,right,policy,initial,width,depth,test,
        cost(rows,left,right,policy,initial,width,depth)),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prior = rows.drop_last();
        one_test(prior,left,right,policy,initial,width,depth,test);
        let r = rows.last();
        let l = arm(left,r.left,policy,r.tape,initial);
        let b = arm(right,r.right,policy,r.tape,initial);
        let c = charge(left,right,r,policy,initial,width,depth);
        world_width(left,r.left,policy,r.tape,initial,width);
        world_width(right,r.right,policy,r.tape,initial,width);
        views::all_tests(l,b,width,depth,c);
        let t = |h| test(r.tape,h);
        let x = views::votes(l,t,width,depth);
        let y = views::votes(b,t,width,depth);
        assert(x <= y+c && y <= x+c);
        assert(r.weight*x <= r.weight*y+r.weight*c && r.weight*y <= r.weight*x+r.weight*c)
            by(nonlinear_arith) requires x <= y+c, y <= x+c;
    }
}

pub proof fn all_journal_tests<L,R,C,A,H,E>(rows: Seq<host::Setup<L,R,C>>, left: silent::Table<L,A,H,E>,
    right: silent::Table<R,A,H,E>, policy: host::Policy<C,A,H>, initial: host::History<A,H,E>,
    width: nat, depth: nat, bound: nat)
    requires width > 0, widths(left,width), widths(right,width),
        cost(rows,left,right,policy,initial,width,depth) <= bound,
    ensures forall|test: host::Test<C,A,H,E>|
        #[trigger] within(rows,left,right,policy,initial,width,depth,test,bound),
{
    assert forall|test: host::Test<C,A,H,E>| #[trigger]
        within(rows,left,right,policy,initial,width,depth,test,bound) by {
        one_test(rows,left,right,policy,initial,width,depth,test);
    }
}

} // verus!
