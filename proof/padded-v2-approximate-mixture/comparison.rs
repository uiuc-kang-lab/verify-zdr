//! Compare mixtures whose two original component laws may differ.
use crate::mixture::{self, Law};
use vstd::prelude::*;

verus! {

pub open spec fn min(a:nat,b:nat) -> nat {
    if a <= b { a } else { b }
}

pub open spec fn max(a:nat,b:nat) -> nat {
    if a <= b { b } else { a }
}

pub open spec fn cap(total:nat,p:nat,q:nat,k:nat,df:nat,ds:nat) -> nat {
    let only_one = (max(p,q)-min(p,q)) as nat;
    let common_fast = min(p,q);
    let common_slow = (total-max(p,q)) as nat;
    only_one*k + common_fast*df + common_slow*ds
}

pub open spec fn delta(total:nat,p:nat,q:nat,rf:nat,rs:nat,ifast:nat,islow:nat) -> int {
    mixture::component_mix(total,p,rf,rs) as int - mixture::component_mix(total,q,ifast,islow) as int
}

pub open spec fn gap_le(a:nat,b:nat,d:nat) -> bool {
    -(d as int) <= a as int-b as int <= d as int
}

proof fn scaled_gap(weight:nat, a:nat, b:nat, bound:nat)
    requires gap_le(a,b,bound),
    ensures -((weight*bound) as int) <= (weight as int)*(a as int-b as int) <= (weight*bound) as int,
{
    assert(-((weight*bound) as int) <= (weight as int)*(a as int-b as int) <= (weight*bound) as int)
        by(nonlinear_arith) requires gap_le(a,b,bound);
}

proof fn expand_right(total:nat,p:nat,q:nat,rf:nat,rs:nat,ifast:nat,islow:nat)
    requires q <= p <= total,
    ensures delta(total,p,q,rf,rs,ifast,islow)
        == (q as int)*(rf as int-ifast as int) + ((total-p) as int)*(rs as int-islow as int)
            + ((p-q) as int)*(rf as int-islow as int),
{
    let real_count = mixture::component_mix(total,p,rf,rs) as int;
    let ideal = mixture::component_mix(total,q,ifast,islow) as int;
    let t = total as int;
    let a = p as int;
    let b = q as int;
    let r = rf as int;
    let s = rs as int;
    let f = ifast as int;
    let g = islow as int;
    assert(b*(r-f) == b*r-b*f) by(nonlinear_arith);
    assert((t-a)*(s-g) == (t-a)*s-(t-a)*g) by(nonlinear_arith);
    assert((a-b)*(r-g) == (a-b)*r-(a-b)*g) by(nonlinear_arith);
    assert(b*r+(a-b)*r == a*r) by(nonlinear_arith);
    assert((t-a)*g+(a-b)*g == (t-b)*g) by(nonlinear_arith);
    assert(real_count == a*r+(t-a)*s && ideal == b*f+(t-b)*g);
}

pub proof fn approximate_at_counts(total:nat,p:nat,q:nat,k:nat,df:nat,ds:nat,rf:nat,rs:nat,ifast:nat,islow:nat)
    requires p <= total, q <= total, rf <= k, rs <= k, ifast <= k, islow <= k,
        gap_le(rf,ifast,df), gap_le(rs,islow,ds),
    ensures -(cap(total,p,q,k,df,ds) as int) <= delta(total,p,q,rf,rs,ifast,islow)
        <= cap(total,p,q,k,df,ds) as int,
{
    if p >= q {
        let common_slow = (total-p) as nat;
        let excess = (p-q) as nat;
        expand_right(total,p,q,rf,rs,ifast,islow);
        scaled_gap(q,rf,ifast,df);
        scaled_gap(common_slow,rs,islow,ds);
        scaled_gap(excess,rf,islow,k);
    } else {
        let common_slow = (total-q) as nat;
        let excess = (q-p) as nat;
        expand_right(total,q,p,ifast,islow,rf,rs);
        scaled_gap(p,ifast,rf,df);
        scaled_gap(common_slow,islow,rs,ds);
        scaled_gap(excess,ifast,rs,k);
        assert(delta(total,p,q,rf,rs,ifast,islow) == -delta(total,q,p,ifast,islow,rf,rs));
    }
}

proof fn cap_on_right(total:nat,q:nat,a:nat,b:nat,k:nat,df:nat,ds:nat)
    requires q <= a <= b <= total, ds <= k,
    ensures cap(total,a,q,k,df,ds) <= cap(total,b,q,k,df,ds),
{
    let a_fast = (a-q) as nat;
    let b_fast = (b-q) as nat;
    let a_slow = (total-a) as nat;
    let b_slow = (total-b) as nat;
    assert(a_fast*k+a_slow*ds <= b_fast*k+b_slow*ds) by(nonlinear_arith)
        requires a <= b, ds <= k,
            a_fast as int == a as int-q as int, b_fast as int == b as int-q as int,
            a_slow as int == total as int-a as int, b_slow as int == total as int-b as int;
}

proof fn cap_on_left(total:nat,q:nat,a:nat,b:nat,k:nat,df:nat,ds:nat)
    requires a <= b <= q <= total, df <= k,
    ensures cap(total,b,q,k,df,ds) <= cap(total,a,q,k,df,ds),
{
    let a_gap = (q-a) as nat;
    let b_gap = (q-b) as nat;
    assert(b_gap*k+b*df <= a_gap*k+a*df) by(nonlinear_arith)
        requires a <= b, df <= k,
            a_gap as int == q as int-a as int, b_gap as int == q as int-b as int;
}

pub open spec fn endpoint_cap(n:nat,low:nat,high:nat,k:nat,df:nat,ds:nat) -> nat {
    max(cap(2*n,2*low,low+high,k,df,ds),cap(2*n,2*high,low+high,k,df,ds))
}

pub proof fn endpoint_controls_every_mixture(n:nat,x:nat,low:nat,high:nat,k:nat,df:nat,ds:nat)
    requires low <= x <= high <= n, df <= k, ds <= k,
    ensures cap(2*n,2*x,low+high,k,df,ds) <= endpoint_cap(n,low,high,k,df,ds),
{
    if 2*x >= low+high {
        cap_on_right(2*n,low+high,2*x,2*high,k,df,ds);
    } else {
        cap_on_left(2*n,low+high,2*low,2*x,k,df,ds);
    }
}

pub proof fn approximate_component_laws<Obs>(n:nat,x:nat,low:nat,high:nat,k:nat,df:nat,ds:nat,
    real_fast:Law<Obs>, real_slow:Law<Obs>, ideal_fast:Law<Obs>, ideal_slow:Law<Obs>, test:spec_fn(Obs) -> bool,
)
    requires n > 0, k > 0, low <= x <= high <= n, df <= k, ds <= k,
        mixture::event_mass(real_fast,|_| true) == k, mixture::event_mass(real_slow,|_| true) == k,
        mixture::event_mass(ideal_fast,|_| true) == k, mixture::event_mass(ideal_slow,|_| true) == k,
        gap_le(mixture::event_mass(real_fast,test),mixture::event_mass(ideal_fast,test),df),
        gap_le(mixture::event_mass(real_slow,test),mixture::event_mass(ideal_slow,test),ds),
    ensures ({
        let signed = delta(2*n,2*x,low+high,mixture::event_mass(real_fast,test),mixture::event_mass(real_slow,test),
            mixture::event_mass(ideal_fast,test),mixture::event_mass(ideal_slow,test));
        let local = cap(2*n,2*x,low+high,k,df,ds) as int;
        let uniform = endpoint_cap(n,low,high,k,df,ds) as int;
        &&& -local <= signed <= local
        &&& -uniform <= signed <= uniform
    }),
{
    mixture::event_mass_le_total(real_fast,test);
    mixture::event_mass_le_total(real_slow,test);
    mixture::event_mass_le_total(ideal_fast,test);
    mixture::event_mass_le_total(ideal_slow,test);
    approximate_at_counts(2*n,2*x,low+high,k,df,ds,mixture::event_mass(real_fast,test),
        mixture::event_mass(real_slow,test),mixture::event_mass(ideal_fast,test),mixture::event_mass(ideal_slow,test));
    endpoint_controls_every_mixture(n,x,low,high,k,df,ds);
}

pub open spec fn boolean_law(k:nat,votes:nat) -> Law<bool> {
    seq![(true,votes),(false,(k-votes) as nat)]
}

proof fn boolean_law_exact(k:nat,v:nat)
    requires v <= k,
    ensures mixture::event_mass(boolean_law(k,v),|_| true) == k,
        mixture::event_mass(boolean_law(k,v),|b:bool| b) == v,
{
    let law = boolean_law(k,v);
    assert(law.last() == (false,(k-v) as nat));
    assert(law.drop_last().last() == (true,v));
    assert(law.drop_last().drop_last().len() == 0);
    reveal_with_fuel(mixture::event_mass,3);
}

pub open spec fn extreme_votes(p:nat,q:nat,k:nat,df:nat,ds:nat) -> (nat,nat,nat,nat) {
    if p >= q { (k,ds,(k-df) as nat,0) } else { (df,k,0,(k-ds) as nat) }
}

pub proof fn attainable_at_each_weight(total:nat,p:nat,q:nat,k:nat,df:nat,ds:nat)
    requires p <= total, q <= total, df <= k, ds <= k,
    ensures ({
        let (rf,rs,ifast,islow) = extreme_votes(p,q,k,df,ds);
        let test = |b:bool| b;
        &&& gap_le(rf,ifast,df) && gap_le(rs,islow,ds)
        &&& mixture::event_mass(boolean_law(k,rf),|_| true) == k
        &&& mixture::event_mass(boolean_law(k,rs),|_| true) == k
        &&& mixture::event_mass(boolean_law(k,ifast),|_| true) == k
        &&& mixture::event_mass(boolean_law(k,islow),|_| true) == k
        &&& delta(total,p,q,mixture::event_mass(boolean_law(k,rf),test),mixture::event_mass(boolean_law(k,rs),test),
            mixture::event_mass(boolean_law(k,ifast),test),mixture::event_mass(boolean_law(k,islow),test))
                == cap(total,p,q,k,df,ds) as int
    }),
{
    let (rf,rs,ifast,islow) = extreme_votes(p,q,k,df,ds);
    boolean_law_exact(k,rf);
    boolean_law_exact(k,rs);
    boolean_law_exact(k,ifast);
    boolean_law_exact(k,islow);
    if p >= q {
        expand_right(total,p,q,rf,rs,ifast,islow);
        assert(rf as int-ifast as int == df as int && rs as int-islow as int == ds as int);
        assert(rf as int-islow as int == k as int);
        let combined = (q as int) * (df as int) + ((total-p) as int) * (ds as int) + ((p-q) as int) * (k as int);
        assert(cap(total,p,q,k,df,ds) as int == combined);
        assert(delta(total,p,q,rf,rs,ifast,islow) == combined);
    } else {
        expand_right(total,q,p,ifast,islow,rf,rs);
        assert(delta(total,p,q,rf,rs,ifast,islow) == -delta(total,q,p,ifast,islow,rf,rs));
        assert(ifast as int-rf as int == -(df as int) && islow as int-rs as int == -(ds as int));
        assert(ifast as int-rs as int == -(k as int));
        let combined = (p as int) * (df as int) + ((total-q) as int) * (ds as int) + ((q-p) as int) * (k as int);
        assert(cap(total,p,q,k,df,ds) as int == combined);
        let reversed = delta(total,q,p,ifast,islow,rf,rs);
        let fast = (p as int) * (df as int);
        let slow = ((total-q) as int) * (ds as int);
        let excess = ((q-p) as int) * (k as int);
        assert(reversed == -fast-slow-excess) by(nonlinear_arith)
            requires reversed == (p as int) * (-df as int) + ((total-q) as int) * (-ds as int)
                    + ((q-p) as int) * (-k as int),
                fast == (p as int)*(df as int), slow == ((total-q) as int)*(ds as int),
                excess == ((q-p) as int)*(k as int);
    }
    assert(delta(total,p,q,rf,rs,ifast,islow) == cap(total,p,q,k,df,ds) as int);
}

}
