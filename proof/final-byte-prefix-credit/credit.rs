pub mod final_byte_credit {
use super::*;
use application_prefix::{any, cell, credited, fits, next, parts, sum, valid, whole,
                         Edge, TestCut, Tree, Word};
use last_byte::{Arm, Event, Strategy, matched, observed, same_decision, suffix, view};
use stopped_public_observer::{cut, Cut, Rule};

verus! {
// Only the conditional support below h is constrained. Other prefixes and
// zero-weight records may describe unrelated executions on the two arms.
pub open spec fn deterministic<E>(law:Law<Word<E>>, h:Word<E>, word:Word<E>) -> bool {
    forall|i:int| 0 <= i < law.len() && (#[trigger] law[i]).1 > 0
        && h.is_prefix_of(law[i].0) ==> law[i].0 == word
}

pub open spec fn chain<E>(word:Word<E>, tickets:nat) -> Tree<E> {
    Tree {
        children: |h:Word<E>| seq![next(h,word)],
        reserve: |h:Word<E>,e:Edge<E>| if e == next(h,word) {tickets} else {0},
    }
}

// Calculate both conditional denominators from the original populations.
proof fn marginals<E>(law:Law<Word<E>>, h:Word<E>, word:Word<E>)
    requires h.is_prefix_of(word), deterministic(law,h,word),
    ensures
        cell(law,h,next(h,word),any()) == whole(law,h),
        match next(h,word) {
            Some(t) => whole(law,h.push(t)) == whole(law,h)
                       && deterministic(law,h.push(t),word),
            None => true,
        },
    decreases law.len(),
{
    let edge = next(h,word);
    if let Some(t) = edge {
        assert forall|y:Word<E>| h.push(t).is_prefix_of(y) implies h.is_prefix_of(y) by {
            assert forall|j:int| 0 <= j < h.len() implies #[trigger] h[j] == y[j] by {
                assert(h[j] == h.push(t)[j]);
            }
        }
        assert(h.push(t).is_prefix_of(word));
        assert(deterministic(law,h.push(t),word));
    }
    if law.len() > 0 {
        let p = law.drop_last();
        assert(deterministic(p,h,word)) by {
            assert forall|i:int| 0 <= i < p.len() && (#[trigger] p[i]).1 > 0
                && h.is_prefix_of(p[i].0) implies p[i].0 == word by { assert(p[i] == law[i]); }
        }
        marginals(p,h,word);
        let (y,w) = law.last();
        assert(law.last() == law[law.len()-1]);
        if w > 0 && h.is_prefix_of(y) { assert(y == word); }
    }
}

// At an active end of input, the None edge consumes one level and reveals no
// item. A prior stop bypasses all edges. The predicate may inspect either flag.
pub proof fn full<K,E>(l:Law<Word<E>>, r:Law<Word<E>>, word:Word<E>,
                       seed:K, rule:Rule<K,E>, h:Word<E>, m:nat, depth:nat, test:TestCut<E>)
    requires h.is_prefix_of(word), deterministic(l,h,word), deterministic(r,h,word),
        m <= whole(l,h), m <= whole(r,h), depth + h.len() > word.len(),
    ensures
        valid(chain(word,m),l,r,seed,rule,h,m,depth),
        credited(chain(word,m),seed,rule,h,m,depth,test)
            == if test(cut(seed,rule,word)) {m} else {0},
    decreases depth,
{
    let tree = chain(word,m);
    let c = cut(seed,rule,h);
    let edge = next(h,word);
    if m > 0 && c.done() {
        assert(word.take(h.len() as int) =~= h);
        stopped_public_observer::prefix(seed,rule,word,h.len() as int);
    } else if m > 0 {
        marginals(l,h,word);
        marginals(r,h,word);
        let k = (depth-1) as nat;
        if let Some(t) = edge {
            assert(h.push(t).is_prefix_of(word));
            full(l,r,word,seed,rule,h.push(t),m,k,test);
        } else {
            assert(word =~= h);
        }
        let ks = (tree.children)(h);
        let pay = parts(tree,seed,rule,h,k,test);
        let alloc = |e:Edge<E>| (tree.reserve)(h,e);
        assert(ks =~= seq![edge]);
        assert(ks.drop_last() =~= Seq::empty());
        assert(ks.last() == edge && ks[0] == edge);
        reveal_with_fuel(application_prefix::sum,2);
        assert(sum(ks,pay) == pay(edge) && sum(ks,alloc) == m);
        assert(ks.no_duplicates());
        assert(fits(m,m,whole(l,h),cell(l,h,edge,any())));
        assert(fits(m,m,whole(r,h),cell(r,h,edge,any())));
    }
}

pub open spec fn generated<K>(arm:&Arm, seed:K, policy:Strategy<K>, rule:Rule<K,Event>) -> Word<Event> {
    let pre = observed(arm.common@);
    if cut(seed,rule,pre).done() {pre} else {pre + suffix(arm,policy(seed,arm.common@))}
}

pub open spec fn atom<E>(word:Word<E>,w:nat) -> Law<Word<E>> {seq![(word,w)]}

// Each side generates its own word. The comparison checked on the two binary
// columns supplies matched; neither population is defined from the opposite arm.
pub proof fn fixture<K>(native:&Arm, snow:&Arm, seed:K, policy:Strategy<K>, rule:Rule<K,Event>,
                        h:Word<Event>, w:nat, m:nat, test:TestCut<Event>)
    requires matched(native,snow), h.is_prefix_of(generated(native,seed,policy,rule)), m<=w,
    ensures ({
        let a = generated(native,seed,policy,rule);
        let b = generated(snow,seed,policy,rule);
        let tree = chain(a,m);
        let depth = (a.len()+1-h.len()) as nat;
        &&& valid(tree,atom(a,w),atom(b,w),seed,rule,h,m,depth)
        &&& credited(tree,seed,rule,h,m,depth,test) == if test(view(native,seed,policy,rule)){m}else{0}
        &&& credited(tree,seed,rule,h,m,depth,test) == if test(view(snow,seed,policy,rule)){m}else{0}
        &&& prefix_budget::single(tree,seed,rule,h,m,depth) == 0
    }),
{
    let a = generated(native,seed,policy,rule);
    let b = generated(snow,seed,policy,rule);
    if !cut(seed,rule,observed(native.common@)).done() {
        same_decision(native,snow,policy(seed,native.common@));
    }
    assert(a == b);
    let law = atom(a,w);
    assert(law[0] == (a,w) && law.last() == (a,w));
    assert(law.drop_last() =~= Seq::empty());
    reveal_with_fuel(finite_oracle::expectation,2);
    assert(deterministic(law,h,a) && whole(law,h) == w);
    let depth = (a.len()+1-h.len()) as nat;
    full(law,atom(b,w),a,seed,rule,h,m,depth,test);
    full(law,atom(b,w),a,seed,rule,h,m,depth,|_:Cut<Event>|true);
}

// At the empty history these are exactly the certificate and residual used by
// prefix_application::application. Both arm laws still come from their own arm.
pub proof fn root_certificate<K>(native:&Arm, snow:&Arm, seed:K, policy:Strategy<K>,
                                 rule:Rule<K,Event>, w:nat)
    requires matched(native,snow),
    ensures ({
        let a = generated(native,seed,policy,rule);
        let b = generated(snow,seed,policy,rule);
        let t = chain(a,w);
        &&& prefix_application::cert(t,atom(a,w),atom(b,w),seed,rule,a.len()+1)
        &&& prefix_application::lost(t,seed,rule,w,a.len()+1) == 0
    }),
{
    let a = generated(native,seed,policy,rule);
    let b = generated(snow,seed,policy,rule);
    let l = atom(a,w);
    let r = atom(b,w);
    assert(l.last() == (a,w) && r.last() == (b,w));
    assert(l.drop_last() =~= Seq::empty() && r.drop_last() =~= Seq::empty());
    reveal_with_fuel(finite_oracle::weight,2);
    fixture(native,snow,seed,policy,rule,Seq::empty(),w,w,|_:Cut<Event>|true);
}

pub open spec fn seed_credit<K>(arm:&Arm, seed:K, policy:Strategy<K>, rule:Rule<K,Event>,
                                 test:spec_fn(K,Cut<Event>)->bool) -> nat {
    let a = generated(arm,seed,policy,rule);
    credited(chain(a,1),seed,rule,Seq::empty(),1,a.len()+1,|c:Cut<Event>|test(seed,c))
}

// Aggregate conditional credits by the original common finite public seed law.
pub proof fn weighted<K>(native:&Arm, snow:&Arm, seeds:Law<K>, policy:Strategy<K>, rule:Rule<K,Event>,
                         test:spec_fn(K,Cut<Event>)->bool)
    requires matched(native,snow),
    ensures ({
        let kept = expectation(seeds,|s:K|seed_credit(native,s,policy,rule,test));
        &&& kept == expectation(seeds,|s:K|if test(s,view(native,s,policy,rule)){1nat}else{0nat})
        &&& kept == expectation(seeds,|s:K|if test(s,view(snow,s,policy,rule)){1nat}else{0nat})
        &&& expectation(seeds,|s:K|seed_credit(native,s,policy,rule,|_:K,_:Cut<Event>|true)) == weight(seeds)
    }),
{
    let paid=|s:K| seed_credit(native,s,policy,rule,test);
    let left=|s:K| if test(s,view(native,s,policy,rule)){1nat}else{0nat};
    let right=|s:K| if test(s,view(snow,s,policy,rule)){1nat}else{0nat};
    assert forall|s:K| #[trigger]paid(s) == left(s) && paid(s) == right(s) by {
        fixture(native,snow,s,policy,rule,Seq::empty(),1,1,|c:Cut<Event>|test(s,c));
    }
    finite_oracle::agree(seeds,paid,left);
    finite_oracle::agree(seeds,paid,right);
    let always = |_:K,_:Cut<Event>|true;
    let all=|s:K| seed_credit(native,s,policy,rule,always);
    assert forall|s:K| #[trigger]all(s)==1 by {
        fixture(native,snow,s,policy,rule,Seq::empty(),1,1,|_:Cut<Event>|true);
        assert((|c:Cut<Event>|always(s,c)) =~= (|_:Cut<Event>|true));
    }
    finite_oracle::constant(seeds,all,1);
}

// A full reservation at a live two-child prefix forces the exact integer
// quotas. The converse permits attachment when those quotas can be represented.
pub proof fn two_child_quota(q0:nat,q1:nat,m:nat,parent:nat,c0:nat,c1:nat)
    requires parent>0, c0+c1==parent, fits(q0,m,parent,c0), fits(q1,m,parent,c1),
    ensures (q0+q1==m) <==> (q0*parent==m*c0 && q1*parent==m*c1),
{
    assert(q0*parent + q1*parent == (q0+q1)*parent) by(nonlinear_arith);
    assert(m*c0 + m*c1 == m*parent) by(nonlinear_arith) requires c0+c1==parent;
    if q0*parent==m*c0 && q1*parent==m*c1 {
        assert(q0+q1==m) by(nonlinear_arith) requires parent>0,(q0+q1)*parent==m*parent;
    }
}

// A mixed conditioning cell of mass 2 with two equally likely children cannot
// keep one indivisible ticket. This is independent of which arm supplied it.
pub proof fn splitting_unit(q0:nat,q1:nat)
    requires fits(q0,1,2,1),fits(q1,1,2,1),
    ensures q0+q1 == 0,
{}
}
}
