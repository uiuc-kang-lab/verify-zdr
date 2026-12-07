//! Exact terminal-view masses from the original independently tallied stopped runs.
use crate::{adaptive_law as law, distance, tape_law as tapes, views};
use vstd::prelude::*;

verus! {

pub open spec fn in_domain(width: nat, depth: nat, words: tapes::Tape) -> bool {
    &&& words.len() == depth
    &&& forall|i:int| 0 <= i < words.len() ==> #[trigger] words[i] < width
}

proof fn prepend(width: nat, depth: nat, head: nat, tail: tapes::Tape)
    requires head < width, in_domain(width,depth,tail),
    ensures in_domain(width,depth+1,seq![head]+tail),
{
    let full = seq![head] + tail;
    assert forall|i:int| 0 <= i < full.len() implies #[trigger] full[i] < width by {
        if i == 0 { assert(full[i] == head); }
        else { assert(full[i] == tail[i-1]); }
    }
}

proof fn sum_add<X>(xs: Seq<X>, left: spec_fn(X)->nat, right: spec_fn(X)->nat, added: spec_fn(X)->nat)
    requires forall|i:int| 0 <= i < xs.len() ==> #[trigger] added(xs[i]) == left(xs[i])+right(xs[i]),
    ensures law::sum(xs,added) == law::sum(xs,left)+law::sum(xs,right),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let rest = xs.drop_last();
        assert forall|i:int| 0 <= i < rest.len() implies #[trigger] added(rest[i]) == left(rest[i])+right(rest[i]) by {
            assert(rest[i] == xs[i]);
        }
        sum_add(rest,left,right,added);
        assert(xs.last() == xs[xs.len()-1]);
    }
}

proof fn tally_add_partition(
    width: nat, depth: nat, left: tapes::Ballot, right: tapes::Ballot, combined: tapes::Ballot,
)
    requires forall|w:tapes::Tape| in_domain(width,depth,w) ==> ({
        &&& #[trigger] combined(w) == (left(w) || right(w))
        &&& !(left(w) && right(w))
    }),
    ensures tapes::tally(width,depth,combined) == tapes::tally(width,depth,left)+tapes::tally(width,depth,right),
    decreases depth,
{
    if depth == 0 {
        assert(in_domain(width,depth,seq![]));
        assert(combined(seq![]) == (left(seq![]) || right(seq![])));
    } else {
        let k = (depth-1) as nat;
        let l = tapes::branches(width,k,left);
        let r = tapes::branches(width,k,right);
        let c = tapes::branches(width,k,combined);
        let slots = tapes::slots(width);
        assert forall|i:int| 0 <= i < slots.len() implies
                #[trigger] c(slots[i]) == l(slots[i])+r(slots[i]) by {
            let head = slots[i];
            let lp = |w:tapes::Tape| left(seq![head]+w);
            let rp = |w:tapes::Tape| right(seq![head]+w);
            let cp = |w:tapes::Tape| combined(seq![head]+w);
            assert forall|w:tapes::Tape| in_domain(width,k,w) implies ({
                &&& #[trigger] cp(w) == (lp(w) || rp(w))
                &&& !(lp(w) && rp(w))
            }) by { prepend(width,k,head,w); }
            tally_add_partition(width,k,lp,rp,cp);
        }
        sum_add(slots,l,r,c);
    }
}

proof fn tally_agrees(width: nat, depth: nat, left: tapes::Ballot, right: tapes::Ballot)
    requires forall|w:tapes::Tape| in_domain(width,depth,w) ==> #[trigger] right(w) == left(w),
    ensures tapes::tally(width,depth,left) == tapes::tally(width,depth,right),
{
    let empty = |_:tapes::Tape| false;
    assert forall|w:tapes::Tape| in_domain(width,depth,w) implies ({
        &&& #[trigger] right(w) == (left(w) || empty(w))
        &&& !(left(w) && empty(w))
    }) by {}
    tally_add_partition(width,depth,left,empty,right);
    tapes::constant(width,depth,false);
}

pub open spec fn terminal_ballot<S,T,V>(arm: views::Stopped<S,T,V>, view: V) -> tapes::Ballot {
    |words| views::terminal(arm,words) == view
}

pub open spec fn mass<S,T,V>(arm: views::Stopped<S,T,V>, width: nat, depth: nat, view: V) -> nat {
    tapes::tally(width,depth,terminal_ballot(arm,view))
}

pub open spec fn covers<S,T,V>(arm: views::Stopped<S,T,V>, width: nat, depth: nat, keys: Seq<V>) -> bool {
    forall|words:tapes::Tape| in_domain(width,depth,words) ==> keys.contains(#[trigger] views::terminal(arm,words))
}

proof fn partition<S,T,V>(
    arm: views::Stopped<S,T,V>, width: nat, depth: nat, keys: Seq<V>, test: distance::Test<V>,
)
    requires keys.no_duplicates(),
    ensures ({
        let yes = |v:V| if test(v) { mass(arm,width,depth,v) } else { 0nat };
        let selected = |words:tapes::Tape| {
            let v = views::terminal(arm,words);
            test(v) && keys.contains(v)
        };
        law::sum(keys,yes) == tapes::tally(width,depth,selected)
    }),
    decreases keys.len(),
{
    let selected = |words:tapes::Tape| {
        let v = views::terminal(arm,words);
        test(v) && keys.contains(v)
    };
    if keys.len() == 0 {
        assert(selected =~= (|_:tapes::Tape| false));
        tapes::constant(width,depth,false);
    } else {
        let prefix = keys.drop_last();
        let last = keys.last();
        assert(!prefix.contains(last));
        partition(arm,width,depth,prefix,test);
        let earlier = |words:tapes::Tape| {
            let v = views::terminal(arm,words);
            test(v) && prefix.contains(v)
        };
        let tail = |words:tapes::Tape| test(last) && terminal_ballot(arm,last)(words);
        assert forall|words:tapes::Tape| in_domain(width,depth,words) implies ({
            &&& #[trigger] selected(words) == (earlier(words) || tail(words))
            &&& !(earlier(words) && tail(words))
        }) by {
            assert(keys =~= prefix.push(last));
        }
        tally_add_partition(width,depth,earlier,tail,selected);
        if test(last) {
            assert(tail =~= terminal_ballot(arm,last));
        } else {
            assert(tail =~= (|_:tapes::Tape| false));
            tapes::constant(width,depth,false);
        }
    }
}

pub proof fn original_mass_scores<S,T,V>(
    arm: views::Stopped<S,T,V>, width: nat, depth: nat, keys: Seq<V>, test: distance::Test<V>,
)
    requires views::width_ok(arm,width), keys.no_duplicates(), covers(arm,width,depth,keys),
    ensures law::sum(keys,|v:V| if test(v) { mass(arm,width,depth,v) } else { 0nat })
        == views::votes(arm,test,width,depth),
{
    partition(arm,width,depth,keys,test);
    let witness = views::view_ballot(arm,test);
    let selected = |words:tapes::Tape| {
        let v = views::terminal(arm,words);
        test(v) && keys.contains(v)
    };
    assert forall|words:tapes::Tape| in_domain(width,depth,words) implies #[trigger] selected(words) == witness(words) by {}
    tally_agrees(width,depth,witness,selected);
    views::original_tally(arm,test,width,depth);
}

pub open spec fn bins<V>(keys: Seq<V>, left: spec_fn(V)->nat, right: spec_fn(V)->nat) -> Seq<distance::Bin<V>> {
    keys.map(|_,v:V| distance::Bin { view: v, left: left(v), right: right(v) })
}

pub proof fn bin_scores<V>(keys: Seq<V>, left: spec_fn(V)->nat, right: spec_fn(V)->nat, test: distance::Test<V>)
    ensures
        distance::left_yes(bins(keys,left,right),test) == law::sum(keys,|v:V| if test(v) { left(v) } else { 0nat }),
        distance::right_yes(bins(keys,left,right),test) == law::sum(keys,|v:V| if test(v) { right(v) } else { 0nat }),
        distance::left_total(bins(keys,left,right)) == law::sum(keys,left),
        distance::right_total(bins(keys,left,right)) == law::sum(keys,right),
    decreases keys.len(),
{
    let rows = bins(keys,left,right);
    if keys.len() > 0 {
        let prior = keys.drop_last();
        assert(rows.drop_last() =~= bins(prior,left,right));
        assert(rows.last() == (distance::Bin { view: keys.last(), left: left(keys.last()), right: right(keys.last()) }));
        bin_scores(prior,left,right,test);
    }
}

pub proof fn bins_distinct<V>(keys: Seq<V>, left: spec_fn(V)->nat, right: spec_fn(V)->nat)
    requires keys.no_duplicates(),
    ensures distance::distinct(bins(keys,left,right)),
{
    let rows = bins(keys,left,right);
    assert forall|i:int,j:int| 0 <= i < j < rows.len() implies (#[trigger] rows[i]).view != (#[trigger] rows[j]).view by {
        assert(rows[i].view == keys[i] && rows[j].view == keys[j]);
    }
}

pub open spec fn original_bins<S,T,R,U,V>(
    left: views::Stopped<S,T,V>, left_width: nat, left_depth: nat,
    right: views::Stopped<R,U,V>, right_width: nat, right_depth: nat, keys: Seq<V>,
) -> Seq<distance::Bin<V>> {
    bins(keys,|v| mass(left,left_width,left_depth,v),|v| mass(right,right_width,right_depth,v))
}

pub open spec fn original_score<S,T,R,U,V>(
    left: views::Stopped<S,T,V>, left_width: nat, left_depth: nat,
    right: views::Stopped<R,U,V>, right_width: nat, right_depth: nat, test: distance::Test<V>,
) -> int {
    (views::votes(left,test,left_width,left_depth) as int)*(law::volume(right_width,right_depth) as int)
        - (views::votes(right,test,right_width,right_depth) as int)*(law::volume(left_width,left_depth) as int)
}

pub proof fn exact_original_score<S,T,R,U,V>(
    left: views::Stopped<S,T,V>, left_width: nat, left_depth: nat,
    right: views::Stopped<R,U,V>, right_width: nat, right_depth: nat,
    keys: Seq<V>, test: distance::Test<V>,
)
    requires keys.no_duplicates(),
        views::width_ok(left,left_width), views::width_ok(right,right_width),
        covers(left,left_width,left_depth,keys), covers(right,right_width,right_depth,keys),
    ensures ({
        let b = original_bins(left,left_width,left_depth,right,right_width,right_depth,keys);
        &&& distance::left_yes(b,test) == views::votes(left,test,left_width,left_depth)
        &&& distance::right_yes(b,test) == views::votes(right,test,right_width,right_depth)
        &&& distance::left_total(b) == law::volume(left_width,left_depth)
        &&& distance::right_total(b) == law::volume(right_width,right_depth)
        &&& distance::score(b,test) == original_score(left,left_width,left_depth,right,right_width,right_depth,test)
    }),
{
    let every = |_:V| true;
    let lm = |v| mass(left,left_width,left_depth,v);
    let rm = |v| mass(right,right_width,right_depth,v);
    bin_scores(keys,lm,rm,test);
    original_mass_scores(left,left_width,left_depth,keys,test);
    original_mass_scores(right,right_width,right_depth,keys,test);
    original_mass_scores(left,left_width,left_depth,keys,every);
    original_mass_scores(right,right_width,right_depth,keys,every);
    assert((|v:V| if every(v) { mass(left,left_width,left_depth,v) } else { 0nat }) =~= lm);
    assert((|v:V| if every(v) { mass(right,right_width,right_depth,v) } else { 0nat }) =~= rm);
    views::original_tally(left,every,left_width,left_depth);
    views::original_tally(right,every,right_width,right_depth);
    assert(views::view_ballot(left,every) =~= (|_:tapes::Tape| true));
    assert(views::view_ballot(right,every) =~= (|_:tapes::Tape| true));
    tapes::constant(left_width,left_depth,true);
    tapes::constant(right_width,right_depth,true);
    let b = original_bins(left,left_width,left_depth,right,right_width,right_depth,keys);
    assert(b =~= bins(keys,lm,rm));
    assert((|v:V| if test(v) { lm(v) } else { 0nat })
        =~= (|v:V| if test(v) { mass(left,left_width,left_depth,v) } else { 0nat }));
    assert((|v:V| if test(v) { rm(v) } else { 0nat })
        =~= (|v:V| if test(v) { mass(right,right_width,right_depth,v) } else { 0nat }));
    assert(distance::left_yes(b,test) == views::votes(left,test,left_width,left_depth));
    assert(distance::right_yes(b,test) == views::votes(right,test,right_width,right_depth));
    assert(views::votes(left,every,left_width,left_depth) == law::volume(left_width,left_depth));
    assert(views::votes(right,every,right_width,right_depth) == law::volume(right_width,right_depth));
    assert(distance::left_total(b) == law::volume(left_width,left_depth));
    assert(distance::right_total(b) == law::volume(right_width,right_depth));
}


proof fn positive_volume(width: nat, depth: nat)
    requires width > 0,
    ensures law::volume(width,depth) > 0,
    decreases depth,
{
    if depth > 0 {
        let rest = (depth-1) as nat;
        positive_volume(width,rest);
        assert(width * law::volume(width,rest) > 0) by(nonlinear_arith)
            requires width > 0, law::volume(width,rest) > 0;
    }
}

pub proof fn exact_stopped_gap<S,T,R,U,V>(
    left: views::Stopped<S,T,V>, left_width: nat, left_depth: nat,
    right: views::Stopped<R,U,V>, right_width: nat, right_depth: nat, keys: Seq<V>,
)
    requires left_width > 0, right_width > 0, keys.no_duplicates(),
        views::width_ok(left,left_width), views::width_ok(right,right_width),
        covers(left,left_width,left_depth,keys), covers(right,right_width,right_depth,keys),
    ensures ({
        let b = original_bins(left,left_width,left_depth,right,right_width,right_depth,keys);
        let s = |test:distance::Test<V>| original_score(left,left_width,left_depth,right,right_width,right_depth,test);
        &&& distance::denominator(b) == law::volume(left_width,left_depth)*law::volume(right_width,right_depth)
        &&& 0 < distance::denominator(b) && distance::numerator(b) <= distance::denominator(b)
        &&& s(distance::best(b)) == distance::numerator(b)
        &&& -s(distance::invert(distance::best(b))) == distance::numerator(b)
        &&& forall|test:distance::Test<V>| #[trigger] s(test) <= distance::numerator(b)
             && -s(test) <= distance::numerator(b)
    }),
{
    let b = original_bins(left,left_width,left_depth,right,right_width,right_depth,keys);
    positive_volume(left_width,left_depth);
    positive_volume(right_width,right_depth);
    bins_distinct(keys,|v|mass(left,left_width,left_depth,v),|v|mass(right,right_width,right_depth,v));
    exact_original_score(left,left_width,left_depth,right,right_width,right_depth,keys,distance::best(b));
    distance::exact_total_variation(b);
    exact_original_score(left,left_width,left_depth,right,right_width,right_depth,keys,
        distance::invert(distance::best(b)));
    let s = |test:distance::Test<V>| original_score(left,left_width,left_depth,right,right_width,right_depth,test);
    assert forall|test:distance::Test<V>| #[trigger] s(test) <= distance::numerator(b)
        && -s(test) <= distance::numerator(b) by {
        exact_original_score(left,left_width,left_depth,right,right_width,right_depth,keys,test);
    }
}

// The original host tape can be kept in the common terminal key if the
// terminal test already takes it. The internal independent words stay hidden.
pub open spec fn with_host_tape<S,T,V,C>(arm: views::Stopped<S,T,V>, tape: C)
    -> views::Stopped<S,T,(C,V)>
{
    views::Stopped {
        world: arm.world, state: arm.state, trace: arm.trace, stop: arm.stop,
        conventional: |h| (tape,(arm.conventional)(h)),
        absent: |s,h| (tape,(arm.absent)(s,h)),
    }
}

pub proof fn host_tape_retained<S,T,V,C>(arm: views::Stopped<S,T,V>, tape: C, words: tapes::Tape)
    ensures views::terminal(with_host_tape(arm,tape),words) == (tape,views::terminal(arm,words)),
    decreases words.len(),
{
    reveal(views::terminal);
    if words.len() > 0 && !(arm.stop)(arm.trace) {
        let ticket = (arm.world)(arm.state,arm.trace)[words[0] as int];
        if let Some(row) = ticket.1 {
            let next = views::Stopped { state: ticket.0, trace: arm.trace.push(row), ..arm };
            host_tape_retained(next,tape,words.skip(1));
            let continued = views::Stopped { state: ticket.0, trace: arm.trace.push(row), ..with_host_tape(arm,tape) };
            let tagged = with_host_tape(next,tape);
            assert(continued.conventional =~= tagged.conventional);
            assert(continued.absent =~= tagged.absent);
            assert(continued == tagged);
        }
    }
}


#[verifier::reject_recursive_types(X)]
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(V)]
pub struct Mixture<X,S,T,V> {
    pub rows: Seq<(X,nat)>,
    pub source: spec_fn(X)->views::Stopped<S,T,V>,
    pub width: nat,
    pub depth: nat,
}

pub open spec fn mixture_covers<X,S,T,V>(m: Mixture<X,S,T,V>, keys: Seq<V>) -> bool {
    forall|i:int| 0 <= i < m.rows.len() && (#[trigger] m.rows[i]).1 > 0 ==> {
        let arm = (m.source)(m.rows[i].0);
        views::width_ok(arm,m.width) && covers(arm,m.width,m.depth,keys)
    }
}

pub open spec fn mixture_mass<X,S,T,V>(m: Mixture<X,S,T,V>, view: V) -> nat {
    law::sum(m.rows,|row:(X,nat)| row.1 * mass((m.source)(row.0),m.width,m.depth,view))
}

pub open spec fn mixture_votes<X,S,T,V>(m: Mixture<X,S,T,V>, test: distance::Test<V>) -> nat {
    law::sum(m.rows,|row:(X,nat)| row.1 * views::votes((m.source)(row.0),test,m.width,m.depth))
}

pub open spec fn mixture_total<X,S,T,V>(m: Mixture<X,S,T,V>) -> nat {
    law::sum(m.rows,|row:(X,nat)| row.1) * law::volume(m.width,m.depth)
}

proof fn sum_affine<X>(
    xs: Seq<X>, base: spec_fn(X)->nat, added: spec_fn(X)->nat, all: spec_fn(X)->nat, weight: nat,
)
    requires forall|i:int| 0 <= i < xs.len() ==> #[trigger] all(xs[i]) == base(xs[i])+weight*added(xs[i]),
    ensures law::sum(xs,all) == law::sum(xs,base) + weight*law::sum(xs,added),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let prefix = xs.drop_last();
        assert forall|i:int| 0 <= i < prefix.len() implies
            #[trigger] all(prefix[i]) == base(prefix[i])+weight*added(prefix[i]) by {
            assert(prefix[i] == xs[i]);
        }
        sum_affine(prefix,base,added,all,weight);
        let a = law::sum(prefix,added);
        let b = added(xs.last());
        assert(weight*(a+b) == weight*a+weight*b) by(nonlinear_arith);
        assert(xs.last() == xs[xs.len()-1]);
        assert(all(xs.last()) == base(xs.last())+weight*b);
    } else {
        assert(weight * 0nat == 0nat) by(nonlinear_arith);
    }
}

proof fn sum_zero<X>(xs: Seq<X>)
    ensures law::sum(xs,|_:X| 0nat) == 0,
    decreases xs.len(),
{
    if xs.len() > 0 { sum_zero(xs.drop_last()); }
}

proof fn previous_rows<X,S,T,V>(m: Mixture<X,S,T,V>, keys: Seq<V>)
    requires m.rows.len() > 0, mixture_covers(m,keys),
    ensures mixture_covers(Mixture { rows: m.rows.drop_last(), ..m },keys),
{
    let prior = Mixture { rows: m.rows.drop_last(), ..m };
    assert forall|i:int| 0 <= i < prior.rows.len() && (#[trigger] prior.rows[i]).1 > 0 implies {
        let arm = (prior.source)(prior.rows[i].0);
        views::width_ok(arm,prior.width) && covers(arm,prior.width,prior.depth,keys)
    } by { assert(prior.rows[i] == m.rows[i]); }
}

proof fn votes_all<S,T,V>(arm: views::Stopped<S,T,V>, width: nat, depth: nat)
    requires views::width_ok(arm,width),
    ensures views::votes(arm,distance::all::<V>(),width,depth) == law::volume(width,depth),
{
    let test = distance::all::<V>();
    views::original_tally(arm,test,width,depth);
    assert(views::view_ballot(arm,test) =~= (|_:tapes::Tape| true));
    tapes::constant(width,depth,true);
}

pub proof fn mixture_scores<X,S,T,V>(m: Mixture<X,S,T,V>, keys: Seq<V>, test: distance::Test<V>)
    requires keys.no_duplicates(), mixture_covers(m,keys),
    ensures law::sum(keys,|v:V| if test(v) { mixture_mass(m,v) } else { 0nat }) == mixture_votes(m,test),
        mixture_votes(m,distance::all::<V>()) == mixture_total(m),
    decreases m.rows.len(),
{
    let all = |v:V| if test(v) { mixture_mass(m,v) } else { 0nat };
    if m.rows.len() == 0 {
        let zero = |_:V| 0nat;
        assert(all =~= zero);
        sum_zero(keys);
        assert(0nat * law::volume(m.width,m.depth) == 0nat) by(nonlinear_arith);
    } else {
        let prior = Mixture { rows: m.rows.drop_last(), ..m };
        previous_rows(m,keys);
        mixture_scores(prior,keys,test);
        let row = m.rows.last();
        let arm = (m.source)(row.0);
        let base = |v:V| if test(v) { mixture_mass(prior,v) } else { 0nat };
        let added = |v:V| if test(v) { mass(arm,m.width,m.depth,v) } else { 0nat };
        assert forall|i:int| 0 <= i < keys.len() implies
                #[trigger] all(keys[i]) == base(keys[i])+row.1*added(keys[i]) by {
            let v = keys[i];
            assert(mixture_mass(m,v) == mixture_mass(prior,v)+row.1*mass(arm,m.width,m.depth,v));
        }
        sum_affine(keys,base,added,all,row.1);
        if row.1 > 0 {
            assert(row == m.rows[m.rows.len()-1]);
            original_mass_scores(arm,m.width,m.depth,keys,test);
            votes_all(arm,m.width,m.depth);
        }
        let w = law::sum(prior.rows,|x:(X,nat)| x.1);
        let v = law::volume(m.width,m.depth);
        let yes = law::sum(keys,added);
        let vote = views::votes(arm,test,m.width,m.depth);
        let full_vote = views::votes(arm,distance::all::<V>(),m.width,m.depth);
        assert(row.1 * yes == row.1 * vote) by(nonlinear_arith) requires row.1 == 0 || yes == vote;
        assert(row.1 * full_vote == row.1 * v) by(nonlinear_arith) requires row.1 == 0 || full_vote == v;
        assert((w+row.1)*v == w*v+row.1*v) by(nonlinear_arith);
        assert(mixture_votes(m,test) == mixture_votes(prior,test)+row.1*vote);
        assert(mixture_votes(m,distance::all::<V>()) == mixture_votes(prior,distance::all::<V>())+row.1*full_vote);
        assert(mixture_total(m) == mixture_total(prior)+row.1*v);
    }
}

pub open spec fn mixture_bins<X,S,T,Y,R,U,V>(left: Mixture<X,S,T,V>, right: Mixture<Y,R,U,V>, keys: Seq<V>)
    -> Seq<distance::Bin<V>>
{
    bins(keys,|v| mixture_mass(left,v),|v| mixture_mass(right,v))
}

pub open spec fn mixture_score<X,S,T,Y,R,U,V>(
    left: Mixture<X,S,T,V>, right: Mixture<Y,R,U,V>, test: distance::Test<V>,
) -> int {
    (mixture_votes(left,test) as int)*(mixture_total(right) as int)
        - (mixture_votes(right,test) as int)*(mixture_total(left) as int)
}

pub proof fn weighted_original_score<X,S,T,Y,R,U,V>(
    left: Mixture<X,S,T,V>, right: Mixture<Y,R,U,V>, keys: Seq<V>, test: distance::Test<V>,
)
    requires keys.no_duplicates(), mixture_covers(left,keys), mixture_covers(right,keys),
    ensures ({
        let b = mixture_bins(left,right,keys);
        &&& distance::left_yes(b,test) == mixture_votes(left,test)
        &&& distance::right_yes(b,test) == mixture_votes(right,test)
        &&& distance::left_total(b) == mixture_total(left)
        &&& distance::right_total(b) == mixture_total(right)
        &&& distance::score(b,test) == mixture_score(left,right,test)
    }),
{
    let lm = |v:V| mixture_mass(left,v);
    let rm = |v:V| mixture_mass(right,v);
    let every = distance::all::<V>();
    let b = mixture_bins(left,right,keys);
    bin_scores(keys,lm,rm,test);
    mixture_scores(left,keys,test);
    mixture_scores(right,keys,test);
    mixture_scores(left,keys,every);
    mixture_scores(right,keys,every);
    assert(b =~= bins(keys,lm,rm));
    assert((|v:V| if test(v) { lm(v) } else { 0nat })
        =~= (|v:V| if test(v) { mixture_mass(left,v) } else { 0nat }));
    assert((|v:V| if test(v) { rm(v) } else { 0nat })
        =~= (|v:V| if test(v) { mixture_mass(right,v) } else { 0nat }));
    assert((|v:V| if every(v) { mixture_mass(left,v) } else { 0nat }) =~= lm);
    assert((|v:V| if every(v) { mixture_mass(right,v) } else { 0nat }) =~= rm);
}

pub proof fn exact_weighted_gap<X,S,T,Y,R,U,V>(
    left: Mixture<X,S,T,V>, right: Mixture<Y,R,U,V>, keys: Seq<V>,
)
    requires keys.no_duplicates(), mixture_covers(left,keys), mixture_covers(right,keys),
        mixture_total(left) > 0, mixture_total(right) > 0,
    ensures ({
        let b = mixture_bins(left,right,keys);
        let s = |test:distance::Test<V>| mixture_score(left,right,test);
        &&& distance::denominator(b) == mixture_total(left)*mixture_total(right)
        &&& 0 < distance::denominator(b) && distance::numerator(b) <= distance::denominator(b)
        &&& s(distance::best(b)) == distance::numerator(b)
        &&& -s(distance::invert(distance::best(b))) == distance::numerator(b)
        &&& forall|test:distance::Test<V>| #[trigger] s(test) <= distance::numerator(b)
             && -s(test) <= distance::numerator(b)
    }),
{
    let b = mixture_bins(left,right,keys);
    bins_distinct(keys,|v|mixture_mass(left,v),|v|mixture_mass(right,v));
    weighted_original_score(left,right,keys,distance::best(b));
    distance::exact_total_variation(b);
    weighted_original_score(left,right,keys,distance::invert(distance::best(b)));
    let s = |test:distance::Test<V>| mixture_score(left,right,test);
    assert forall|test:distance::Test<V>| #[trigger] s(test) <= distance::numerator(b)
        && -s(test) <= distance::numerator(b) by {
        weighted_original_score(left,right,keys,test);
    }
}

} // verus!
