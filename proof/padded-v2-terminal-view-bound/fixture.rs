//! An original optional-ticket run whose private delivery makes the bound sharp.
use crate::{adaptive_law as law, application, envelope as host, silent_stop as silent, tape_law as tapes, views};
use vstd::prelude::*;

verus! {

pub type History = host::History<(),(),bool>;
pub type Arm = views::Stopped<(),host::Round<(),(),bool>,History>;

pub open spec fn stop_after_return() -> host::Policy<(),(),()> {
    |_: (), public: host::HostView<(),()>| if public.len() == 0 { Some(()) } else { None }
}

pub open spec fn delivery_table(delivery: bool) -> silent::Table<(),(),(),bool> {
    |_: (), _: History, _: ()| seq![((),Some(host::Reply { host: (), environment: delivery }))]
}

pub open spec fn example(delivery: bool) -> Arm {
    application::arm(delivery_table(delivery),(),stop_after_return(),(),seq![])
}

pub open spec fn reads_delivery() -> views::ViewTest<History> {
    |h: History| h.len() == 1 && h[0].reply.environment
}

proof fn just_two_words(f: tapes::Ballot)
    ensures tapes::tally(1,2,f) == if f(seq![0nat,0nat]) { 1nat } else { 0nat },
{
    reveal_with_fuel(tapes::tally,3);
    reveal(tapes::branches);
    reveal_with_fuel(law::sum,2);
    assert(tapes::slots(1) =~= seq![0nat]);
    let first = |t: tapes::Tape| f(seq![0nat]+t);
    let second = |t: tapes::Tape| first(seq![0nat]+t);
    assert(tapes::tally(1,2,f) == tapes::branches(1,1,f)(0));
    assert(tapes::branches(1,1,f)(0) == tapes::tally(1,1,first));
    assert(tapes::tally(1,1,first) == tapes::branches(1,0,first)(0));
    assert(tapes::branches(1,0,first)(0) == tapes::tally(1,0,second));
    assert(seq![0nat]+(seq![0nat]+Seq::<nat>::empty()) =~= seq![0nat,0nat]);
}

proof fn after_one(delivery: bool)
    ensures ({
        let arm = example(delivery);
        let h = views::terminal(arm,seq![0nat,0nat]);
        &&& h == seq![host::Round { action: (), reply: host::Reply { host: (), environment: delivery } }]
        &&& (arm.stop)(h)
    }),
{
    let arm = example(delivery);
    let words = seq![0nat,0nat];
    let history = seq![host::Round { action: (), reply: host::Reply { host: (), environment: delivery } }];
    assert(words.skip(1) =~= seq![0nat]);
    assert(host::host_view(history) =~= seq![((),())]);
    assert((arm.stop)(history));
    reveal_with_fuel(views::terminal,2);
}

pub proof fn private_delivery_is_sharp()
    ensures ({
        let left = example(true);
        let right = example(false);
        let words = seq![0nat,0nat];
        let h = views::terminal(left,words);
        let k = views::terminal(right,words);
        &&& h.len() == 1 && k.len() == 1
        &&& (left.stop)(h) && (right.stop)(k)
        &&& host::host_view(h) == host::host_view(k)
        &&& h != k
        &&& views::disagreements(left,right,1,2) == 1
        &&& views::votes(left,reads_delivery(),1,2) == 1
        &&& views::votes(right,reads_delivery(),1,2) == 0
    }),
{
    let left = example(true);
    let right = example(false);
    let f = reads_delivery();
    let words = seq![0nat,0nat];
    after_one(true);
    after_one(false);
    let h = views::terminal(left,words);
    let k = views::terminal(right,words);
    assert(host::host_view(h) =~= seq![((),())]);
    assert(host::host_view(k) =~= seq![((),())]);
    assert(f(h) && !f(k));
    just_two_words(views::view_disagreement(left,right));
    just_two_words(views::view_ballot(left,f));
    just_two_words(views::view_ballot(right,f));
    application::world_width(delivery_table(true),(),stop_after_return(),(),seq![],1);
    application::world_width(delivery_table(false),(),stop_after_return(),(),seq![],1);
    views::original_tally(left,f,1,2);
    views::original_tally(right,f,1,2);
}

} // verus!
