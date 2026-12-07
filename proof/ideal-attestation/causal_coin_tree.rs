// Finite reference law for fresh fair bits and a causal coupling on that law.
use super::*;

verus! {

pub type Tape = Seq<bool>;
pub type Mask = spec_fn(Tape) -> bool;

// Every ticket branches with equal weight on the two possible fresh bits.
pub open spec fn children(rows: Law<Tape>) -> Law<Tape>
    decreases rows.len(),
{
    if rows.len() == 0 { Seq::empty() } else {
        let (tape, w) = rows.last();
        children(rows.drop_last()).push((tape.push(false), w)).push((tape.push(true), w))
    }
}

pub open spec fn fair(n: nat) -> Law<Tape>
    decreases n,
{
    if n == 0 { seq![(Seq::empty(), 1nat)] } else { children(fair((n - 1) as nat)) }
}

pub open spec fn transform(mask: Mask, raw: Tape) -> Tape
    decreases raw.len(),
{
    if raw.len() == 0 { Seq::empty() } else {
        let prior = raw.drop_last();
        transform(mask, prior).push(raw.last() != mask(prior))
    }
}

pub open spec fn recover(mask: Mask, encoded: Tape) -> Tape
    decreases encoded.len(),
{
    if encoded.len() == 0 { Seq::empty() } else {
        let prior = recover(mask, encoded.drop_last());
        prior.push(encoded.last() != mask(prior))
    }
}

// Recovery uses only earlier recovered bits. In particular, no selector has
// to read an oracle answer or scheduled event produced by the bit being drawn.
pub proof fn transform_extension(mask: Mask, raw: Tape, b: bool)
    ensures transform(mask, raw.push(b)) == transform(mask, raw).push(b != mask(raw)),
{
    assert(raw.push(b).drop_last() =~= raw);
}

pub proof fn inverse(mask: Mask, tape: Tape)
    ensures recover(mask, transform(mask, tape)) == tape,
        transform(mask, recover(mask, tape)) == tape,
        transform(mask, tape).len() == tape.len() && recover(mask, tape).len() == tape.len(),
    decreases tape.len(),
{
    if tape.len() > 0 {
        let p = tape.drop_last();
        let b = tape.last();
        inverse(mask, p);
        assert(p.push(b) =~= tape);
        let encoded = transform(mask, p).push(b != mask(p));
        assert(encoded.drop_last() =~= transform(mask,p));
        transform_extension(mask, recover(mask,p), b != mask(recover(mask,p)));
    } else {assert(tape =~= Seq::<bool>::empty());}
}

pub proof fn prefix(mask: Mask, raw: Tape, k: int)
    requires 0 <= k <= raw.len(),
    ensures transform(mask, raw).take(k) == transform(mask, raw.take(k)),
    decreases raw.len(),
{
    if k == raw.len() {
        inverse(mask,raw);
        assert(raw.take(k) =~= raw);
        assert(transform(mask,raw).take(k) =~= transform(mask,raw));
    } else {
        let prior = raw.drop_last();
        prefix(mask,prior,k);
        inverse(mask,prior);
        assert(prior.take(k) =~= raw.take(k));
        assert(transform(mask,raw).take(k) =~= transform(mask,prior).take(k));
    }
}

proof fn branch_expectation(rows: Law<Tape>, f: spec_fn(Tape) -> nat)
    ensures expectation(children(rows), f) ==
        expectation(rows, |p:Tape| f(p.push(false)) + f(p.push(true))),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prior = children(rows.drop_last());
        let (p,w) = rows.last();
        let left = prior.push((p.push(false),w));
        let both = left.push((p.push(true),w));
        branch_expectation(rows.drop_last(),f);
        assert(left.drop_last() =~= prior);
        assert(both.drop_last() =~= left);
        assert(expectation(left,f) == expectation(prior,f) + w*f(p.push(false)));
        assert(expectation(both,f) == expectation(prior,f) + w*f(p.push(false)) + w*f(p.push(true)));
        assert(w*(f(p.push(false))+f(p.push(true))) == w*f(p.push(false))+w*f(p.push(true)))
            by(nonlinear_arith);
    }
}

pub proof fn fair_transform(n: nat, mask: Mask, f: spec_fn(Tape) -> nat)
    ensures expectation(fair(n), |t:Tape| f(transform(mask,t))) == expectation(fair(n),f),
    decreases n,
{
    let transformed = |t:Tape| f(transform(mask,t));
    if n > 0 {
        let d = fair((n-1) as nat);
        let sum = |p:Tape| f(p.push(false)) + f(p.push(true));
        let masked_sum = |p:Tape| transformed(p.push(false)) + transformed(p.push(true));
        let transformed_sum = |p:Tape| sum(transform(mask,p));
        branch_expectation(d,f);
        branch_expectation(d,transformed);
        assert forall|p:Tape| #[trigger] masked_sum(p) == transformed_sum(p) by {
            transform_extension(mask,p,false);
            transform_extension(mask,p,true);
            if mask(p) {} else {}
        }
        finite_oracle::agree(d,masked_sum,transformed_sum);
        fair_transform((n-1) as nat,mask,sum);
    } else {
        reveal_with_fuel(expectation,2);
    }
}

spec fn unit_rows(rows: Law<Tape>, n: nat) -> bool {
    forall|i:int| 0 <= i < rows.len() ==> (#[trigger] rows[i]).0.len() == n && rows[i].1 == 1
}

proof fn children_support(rows: Law<Tape>, n:nat)
    requires unit_rows(rows,n),
    ensures unit_rows(children(rows),n+1), weight(children(rows)) == 2*weight(rows),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let base = rows.drop_last();
        assert forall|i:int| 0 <= i < base.len() implies (#[trigger] base[i]).0.len() == n &&
            base[i].1 == 1 by {assert(base[i]==rows[i]);}
        children_support(base,n);
        let (p,w)=rows.last();
        assert(rows[rows.len()-1]==(p,w));
        let prev = children(base);
        let left = prev.push((p.push(false),w));
        let all = left.push((p.push(true),w));
        assert(left.drop_last() =~= prev);
        assert(all.drop_last() =~= left);
        assert forall|i:int| 0<=i<all.len() implies (#[trigger] all[i]).0.len()==n+1 &&
            all[i].1==1 by {
            if i < prev.len() {assert(all[i]==prev[i]);}
        }
        assert(weight(left)==weight(prev)+w);
        assert(weight(all)==weight(prev)+w+w);
    }
}

pub proof fn fair_support(n: nat)
    ensures weight(fair(n)) > 0, weight(fair(n)) == finite_oracle::power(2,n),
        forall|i:int| 0<=i<fair(n).len() ==> (#[trigger] fair(n)[i]).0.len()==n && fair(n)[i].1==1,
    decreases n,
{
    if n > 0 {
        fair_support((n-1) as nat);
        children_support(fair((n-1) as nat),(n-1) as nat);
    } else {reveal_with_fuel(weight,2);}
}

// Each concrete bit string of the proper length carries precisely one ticket.
pub proof fn fair_atom(n:nat,t:Tape)
    ensures expectation(fair(n),finite_oracle::atom(t)) == if n==t.len() {1nat} else {0nat},
    decreases n,
{
    let f=finite_oracle::atom(t);
    if n>0 {
        let old=fair((n-1) as nat);
        let sum=|p:Tape| f(p.push(false))+f(p.push(true));
        branch_expectation(old,f);
        if t.len()==0 {
            finite_oracle::constant(old,sum,0);
        } else {
            let parent=t.drop_last();
            assert(parent.push(t.last()) =~= t);
            let target=finite_oracle::atom(parent);
            assert forall|p:Tape| #[trigger] sum(p)==target(p) by {
                assert(p.push(false).drop_last() =~= p);
                assert(p.push(true).drop_last() =~= p);
                if t.last() {} else {}
            }
            finite_oracle::agree(old,sum,target);
            fair_atom((n-1) as nat,parent);
        }
    } else {
        if t.len()==0 {assert(t =~= Seq::<bool>::empty());}
        reveal_with_fuel(expectation,2);
    }
}

}
