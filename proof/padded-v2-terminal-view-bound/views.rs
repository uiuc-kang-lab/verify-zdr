//! A fixed terminal-view extractor factors every test of the original stopped run.
use crate::{adaptive_law as law, tape_law as tapes};
use vstd::prelude::*;

verus! {

pub type ViewTest<V> = spec_fn(V)->bool;
pub type Conventional<T,V> = spec_fn(Seq<T>)->V;
pub type Absent<S,T,V> = spec_fn(S,Seq<T>)->V;

#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(V)]
pub struct Stopped<S,T,V> {
    pub world: law::Tickets<S,T>,
    pub state: S,
    pub trace: Seq<T>,
    pub stop: law::Test<T>,
    pub conventional: Conventional<T,V>,
    pub absent: Absent<S,T,V>,
}

pub open spec fn terminal<S,T,V>(arm: Stopped<S,T,V>, words: tapes::Tape) -> V
    decreases words.len(),
{
    if words.len() == 0 || (arm.stop)(arm.trace) {
        (arm.conventional)(arm.trace)
    } else {
        let ticket = (arm.world)(arm.state,arm.trace)[words[0] as int];
        match ticket.1 {
            Some(row) => terminal(Stopped { state: ticket.0, trace: arm.trace.push(row), ..arm }, words.skip(1)),
            None => (arm.absent)(ticket.0, arm.trace),
        }
    }
}

pub open spec fn read_conventional<T,V>(projection: Conventional<T,V>, test: ViewTest<V>) -> law::Test<T> {
    |history: Seq<T>| test(projection(history))
}

pub open spec fn read_absent<S,T,V>(projection: Absent<S,T,V>, test: ViewTest<V>) -> law::Missing<S,T> {
    |successor: S, history: Seq<T>| test(projection(successor,history))
}

pub proof fn run_reads_terminal_view<S,T,V>(arm: Stopped<S,T,V>, words: tapes::Tape, test: ViewTest<V>)
    ensures tapes::run(arm.world,arm.state,arm.trace,arm.stop,
            read_conventional(arm.conventional,test),read_absent(arm.absent,test),words)
        == test(terminal(arm,words)),
    decreases words.len(),
{
    reveal(tapes::run);
    reveal(terminal);
    if words.len() > 0 && !(arm.stop)(arm.trace) {
        let ticket = (arm.world)(arm.state,arm.trace)[words[0] as int];
        if let Some(row) = ticket.1 {
            let next = Stopped { state: ticket.0, trace: arm.trace.push(row), ..arm };
            run_reads_terminal_view(next,words.skip(1),test);
        }
    }
}

pub open spec fn width_ok<S,T,V>(arm: Stopped<S,T,V>, width: nat) -> bool {
    forall|s: S, h: Seq<T>| #[trigger] (arm.world)(s,h).len() == width
}

pub open spec fn votes<S,T,V>(arm: Stopped<S,T,V>, test: ViewTest<V>, width: nat, depth: nat) -> nat {
    law::votes(arm.world,arm.state,arm.stop,read_conventional(arm.conventional,test),
        read_absent(arm.absent,test),arm.trace,width,depth)
}

pub open spec fn view_ballot<S,T,V>(arm: Stopped<S,T,V>, test: ViewTest<V>) -> tapes::Ballot {
    |words: tapes::Tape| test(terminal(arm,words))
}

pub proof fn original_tally<S,T,V>(arm: Stopped<S,T,V>, test: ViewTest<V>, width: nat, depth: nat)
    requires width_ok(arm,width),
    ensures votes(arm,test,width,depth) == tapes::tally(width,depth,view_ballot(arm,test)),
{
    let stop_test = read_conventional(arm.conventional,test);
    let absent_test = read_absent(arm.absent,test);
    let run = |w: tapes::Tape| tapes::run(arm.world,arm.state,arm.trace,arm.stop,stop_test,absent_test,w);
    let view = view_ballot(arm,test);
    tapes::independent(arm.world,arm.state,arm.trace,arm.stop,stop_test,absent_test,width,depth);
    assert(run =~= view) by {
        assert forall|w: tapes::Tape| #[trigger] run(w) == view(w) by {
            run_reads_terminal_view(arm,w,test);
        }
    }
}

proof fn sum_triangle<A>(xs: Seq<A>, f: spec_fn(A)->nat, g: spec_fn(A)->nat, missed: spec_fn(A)->nat)
    requires forall|a: A| #[trigger] f(a) <= g(a)+missed(a),
    ensures law::sum(xs,f) <= law::sum(xs,g)+law::sum(xs,missed),
    decreases xs.len(),
{
    if xs.len() > 0 {
        sum_triangle(xs.drop_last(),f,g,missed);
        assert(f(xs.last()) <= g(xs.last())+missed(xs.last()));
    }
}

proof fn tally_triangle(width: nat, depth: nat, f: tapes::Ballot, g: tapes::Ballot, missed: tapes::Ballot)
    requires forall|t: tapes::Tape| #[trigger] f(t) ==> g(t) || missed(t),
    ensures tapes::tally(width,depth,f) <= tapes::tally(width,depth,g)+tapes::tally(width,depth,missed),
    decreases depth,
{
    reveal(tapes::tally);
    reveal(tapes::branches);
    if depth == 0 {
        assert(f(seq![]) ==> g(seq![]) || missed(seq![]));
    } else {
        let d = (depth-1) as nat;
        let a = tapes::branches(width,d,f);
        let b = tapes::branches(width,d,g);
        let c = tapes::branches(width,d,missed);
        assert forall|i: nat| #[trigger] a(i) <= b(i)+c(i) by {
            let left = |t: tapes::Tape| f(seq![i]+t);
            let right = |t: tapes::Tape| g(seq![i]+t);
            let mark = |t: tapes::Tape| missed(seq![i]+t);
            assert forall|t: tapes::Tape| #[trigger] left(t) implies right(t) || mark(t) by {
                assert(f(seq![i]+t) ==> g(seq![i]+t) || missed(seq![i]+t));
            }
            tally_triangle(width,d,left,right,mark);
        }
        sum_triangle(tapes::slots(width),a,b,c);
    }
}

pub open spec fn view_disagreement<S,T,R,U,V>(left: Stopped<S,T,V>, right: Stopped<R,U,V>) -> tapes::Ballot {
    |words: tapes::Tape| terminal(left,words) != terminal(right,words)
}

pub open spec fn disagreements<S,T,R,U,V>(
    left: Stopped<S,T,V>, right: Stopped<R,U,V>, width: nat, depth: nat,
) -> nat {
    tapes::tally(width,depth,view_disagreement(left,right))
}

pub proof fn one_test<S,T,R,U,V>(
    left: Stopped<S,T,V>, right: Stopped<R,U,V>, width: nat, depth: nat, test: ViewTest<V>,
)
    requires width_ok(left,width), width_ok(right,width),
    ensures
        votes(left,test,width,depth) <= votes(right,test,width,depth)+disagreements(left,right,width,depth),
        votes(right,test,width,depth) <= votes(left,test,width,depth)+disagreements(left,right,width,depth),
{
    let a = view_ballot(left,test);
    let b = view_ballot(right,test);
    let difference = view_disagreement(left,right);
    assert forall|t: tapes::Tape| #[trigger] a(t) implies b(t) || difference(t) by {}
    assert forall|t: tapes::Tape| #[trigger] b(t) implies a(t) || difference(t) by {}
    tally_triangle(width,depth,a,b,difference);
    tally_triangle(width,depth,b,a,difference);
    original_tally(left,test,width,depth);
    original_tally(right,test,width,depth);
}

pub proof fn all_tests<S,T,R,U,V>(
    left: Stopped<S,T,V>, right: Stopped<R,U,V>, width: nat, depth: nat, bad: nat,
)
    requires width > 0, width_ok(left,width), width_ok(right,width),
        disagreements(left,right,width,depth) <= bad,
    ensures forall|test: ViewTest<V>| ({
        let a = #[trigger] votes(left,test,width,depth);
        let b = votes(right,test,width,depth);
        &&& a <= b+bad
        &&& b <= a+bad
    }),
{
    assert forall|test: ViewTest<V>| ({
        let a = #[trigger] votes(left,test,width,depth);
        let b = votes(right,test,width,depth);
        &&& a <= b+bad
        &&& b <= a+bad
    }) by {
        one_test(left,right,width,depth,test);
    }
}

} // verus!
