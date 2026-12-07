// Weighted interactive semantics for an epoch-scoped measured responder.
// The protected state may contain a whole collection of provisioned epochs.
#[path = "../../tee/boundary/src/finite_oracle.rs"]
mod finite_oracle;
use finite_oracle::{expectation, power, weight, Law};
use vstd::prelude::*;

verus! {
pub type Outcome<S,V> = (S,V);
pub type Row<S,V> = (Outcome<S,V>,Outcome<S,V>);
pub type Kernel<S,A,V> = spec_fn(S,A) -> Law<Row<S,V>>;
pub type Scheduler<A,V> = spec_fn(Seq<V>) -> Option<A>;
pub type Test<V> = spec_fn(Seq<V>) -> bool;

pub open spec fn column<S,V>(row:Row<S,V>, real_arm:bool) -> Outcome<S,V> {
    if real_arm {row.0} else {row.1}
}

pub open spec fn normalized<S,A,V>(kernel:Kernel<S,A,V>, width:nat) -> bool {
    width>0 && forall|s:S,a:A| weight(#[trigger] kernel(s,a)) == width
}

// Each arm uses only its own prior observation, protected state and column.
// Stopping at any public prefix preserves the mass of all unused tickets.
pub open spec fn run<S,A,V>(kernel:Kernel<S,A,V>, schedule:Scheduler<A,V>, test:Test<V>,
    width:nat, n:nat, real_arm:bool) -> spec_fn(S,Seq<V>) -> nat
    decreases n,
{
    if n==0 { |_:S,h:Seq<V>| if test(h) {1nat} else {0} }
    else {
        let rest=run(kernel,schedule,test,width,(n-1) as nat,real_arm);
        |s:S,h:Seq<V>| match schedule(h) {
            None => if test(h) { power(width,n) } else {0},
            Some(a) => expectation(kernel(s,a), |row:Row<S,V>| {
                let x=column(row,real_arm);
                rest(x.0,h.push(x.1))
            }),
        }
    }
}

// A row mismatches if either the complete observation or the continuation
// state differs. The charge ends at that first mismatch on this branch.
pub open spec fn first_difference<S,A,V>(kernel:Kernel<S,A,V>, schedule:Scheduler<A,V>,
    width:nat, n:nat) -> spec_fn(S,Seq<V>) -> nat
    decreases n,
{
    if n==0 { |_:S,_:Seq<V>| 0nat }
    else {
        let k=(n-1) as nat;
        let rest=first_difference(kernel,schedule,width,k);
        |s:S,h:Seq<V>| match schedule(h) {
            None => 0,
            Some(a) => expectation(kernel(s,a), |row:Row<S,V>|
                if row.0==row.1 {rest(row.0.0,h.push(row.0.1))} else {power(width,k)}),
        }
    }
}

proof fn weighted_le<X>(d:Law<X>, f:spec_fn(X)->nat, g:spec_fn(X)->nat, delta:spec_fn(X)->nat)
    requires forall|x:X| #[trigger] f(x)<=g(x)+delta(x),
    ensures expectation(d,f)<=expectation(d,g)+expectation(d,delta),
    decreases d.len(),
{
    if d.len()>0 {
        weighted_le(d.drop_last(),f,g,delta);
        let (x,w)=d.last();
        assert(w*f(x)<=w*g(x)+w*delta(x)) by(nonlinear_arith) requires f(x)<=g(x)+delta(x);
    }
}

proof fn ceiling<X>(d:Law<X>, f:spec_fn(X)->nat, max:nat)
    requires forall|x:X| #[trigger] f(x)<=max,
    ensures expectation(d,f)<=weight(d)*max,
    decreases d.len(),
{
    if d.len()>0 {
        ceiling(d.drop_last(),f,max);
        let (x,w)=d.last();
        assert(w*f(x)<=w*max) by(nonlinear_arith) requires f(x)<=max;
        assert(weight(d)*max==weight(d.drop_last())*max+w*max) by(nonlinear_arith)
            requires weight(d)==weight(d.drop_last())+w;
    } else { assert(weight(d)*max==0) by(nonlinear_arith) requires weight(d)==0; }
}

pub proof fn range<S,A,V>(kernel:Kernel<S,A,V>, schedule:Scheduler<A,V>, test:Test<V>,
    width:nat,n:nat,real_arm:bool)
    requires normalized(kernel,width),
    ensures forall|s:S,h:Seq<V>| #[trigger] run(kernel,schedule,test,width,n,real_arm)(s,h)<=power(width,n),
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat;
        range(kernel,schedule,test,width,k,real_arm);
        let rest=run(kernel,schedule,test,width,k,real_arm);
        assert forall|s:S,h:Seq<V>| #[trigger] run(kernel,schedule,test,width,n,real_arm)(s,h)<=power(width,n) by {
            if let Some(a)=schedule(h) {
                let f=|row:Row<S,V>| { let x=column(row,real_arm); rest(x.0,h.push(x.1)) };
                assert forall|row:Row<S,V>| #[trigger] f(row)<=power(width,k) by {};
                ceiling(kernel(s,a),f,power(width,k));
            }
        }
    }
}

// Divide by width^n. This holds for both directions, for all finite budgets,
// including public scheduling choices which depend on every byte seen so far.
pub proof fn prefix_bound<S,A,V>(kernel:Kernel<S,A,V>,schedule:Scheduler<A,V>,test:Test<V>,
    width:nat,n:nat,real_arm:bool)
    requires normalized(kernel,width),
    ensures forall|s:S,h:Seq<V>| #[trigger] run(kernel,schedule,test,width,n,real_arm)(s,h)
        <= run(kernel,schedule,test,width,n,!real_arm)(s,h)+first_difference(kernel,schedule,width,n)(s,h),
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat;
        prefix_bound(kernel,schedule,test,width,k,real_arm);
        range(kernel,schedule,test,width,k,real_arm);
        let left=run(kernel,schedule,test,width,k,real_arm);
        let right=run(kernel,schedule,test,width,k,!real_arm);
        let child=first_difference(kernel,schedule,width,k);
        assert forall|s:S,h:Seq<V>| #[trigger] run(kernel,schedule,test,width,n,real_arm)(s,h)
            <=run(kernel,schedule,test,width,n,!real_arm)(s,h)+first_difference(kernel,schedule,width,n)(s,h) by {
            if let Some(a)=schedule(h) {
                let f=|r:Row<S,V>| {let x=column(r,real_arm); left(x.0,h.push(x.1))};
                let g=|r:Row<S,V>| {let x=column(r,!real_arm); right(x.0,h.push(x.1))};
                let cost=|r:Row<S,V>| if r.0==r.1 {child(r.0.0,h.push(r.0.1))} else {power(width,k)};
                assert forall|r:Row<S,V>| #[trigger] f(r)<=g(r)+cost(r) by {
                    let x=column(r,real_arm);
                    if r.0==r.1 { assert(x==column(r,!real_arm)); }
                    else { assert(left(x.0,h.push(x.1))<=power(width,k)); }
                }
                weighted_le(kernel(s,a),f,g,cost);
            }
        }
    }
}

pub open spec fn mismatch<S,V>(d:Law<Row<S,V>>) -> nat {
    expectation(d,|r:Row<S,V>| if r.0==r.1 {0nat} else {1nat})
}

proof fn row_budget<S,V>(d:Law<Row<S,V>>, child:spec_fn(Outcome<S,V>)->nat, previous:nat, suffix:nat)
    requires forall|x:Outcome<S,V>| #[trigger] child(x)<=previous,
    ensures expectation(d,|r:Row<S,V>| if r.0==r.1 {child(r.0)} else {suffix})
        <=weight(d)*previous+mismatch(d)*suffix,
    decreases d.len(),
{
    if d.len()>0 {
        let prior=d.drop_last(); let (r,w)=d.last();
        row_budget(prior,child,previous,suffix);
        assert(weight(d)*previous==weight(prior)*previous+w*previous) by(nonlinear_arith)
            requires weight(d)==weight(prior)+w;
        if r.0==r.1 {
            assert(w*child(r.0)<=w*previous) by(nonlinear_arith) requires child(r.0)<=previous;
            assert(mismatch(d)==mismatch(prior));
        } else {
            assert(mismatch(d)==mismatch(prior)+w);
            assert(mismatch(d)*suffix==mismatch(prior)*suffix+w*suffix) by(nonlinear_arith)
                requires mismatch(d)==mismatch(prior)+w;
        }
    }
}

pub open spec fn allowance(width:nat,cap:nat,n:nat) -> nat {
    if n==0 {0} else {n*cap*power(width,(n-1) as nat)}
}

pub proof fn capped<S,A,V>(kernel:Kernel<S,A,V>, schedule:Scheduler<A,V>, width:nat,cap:nat,n:nat)
    requires normalized(kernel,width),
        forall|s:S,a:A| mismatch(#[trigger] kernel(s,a))<=cap,
    ensures forall|s:S,h:Seq<V>| #[trigger] first_difference(kernel,schedule,width,n)(s,h)<=allowance(width,cap,n),
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat;
        capped(kernel,schedule,width,cap,k);
        let previous=allowance(width,cap,k);
        let suffix=power(width,k);
        if k>0 {
            let base=power(width,(k-1) as nat);
            assert(width*previous+cap*suffix==allowance(width,cap,n)) by(nonlinear_arith)
                requires suffix==width*base, previous==k*cap*base,
                         allowance(width,cap,n)==n*cap*suffix, n==k+1;
        } else {
            assert(width*previous+cap*suffix==allowance(width,cap,n)) by(nonlinear_arith)
                requires previous==0, suffix==1, n==1, allowance(width,cap,n)==n*cap*suffix;
        }
        let rest=first_difference(kernel,schedule,width,k);
        assert forall|s:S,h:Seq<V>| #[trigger] first_difference(kernel,schedule,width,n)(s,h)<=allowance(width,cap,n) by {
            if let Some(a)=schedule(h) {
                let d=kernel(s,a);
                let child=|x:Outcome<S,V>| rest(x.0,h.push(x.1));
                assert forall|x:Outcome<S,V>| #[trigger] child(x)<=previous by {};
                row_budget(d,child,previous,suffix);
                let cost=|r:Row<S,V>| if r.0==r.1 {child(r.0)} else {suffix};
                let rec=|r:Row<S,V>| if r.0==r.1 {rest(r.0.0,h.push(r.0.1))} else {power(width,k)};
                assert(rec =~= cost);
                assert(first_difference(kernel,schedule,width,n)(s,h)==expectation(d,rec));
                assert(weight(d)==width);
                assert(expectation(d,cost)<=weight(d)*previous+mismatch(d)*suffix);
                assert(mismatch(d)*suffix<=cap*suffix) by(nonlinear_arith) requires mismatch(d)<=cap;
            }
        }
    }
}

pub type Own<S,A,V> = spec_fn(S,A) -> Law<Outcome<S,V>>;

pub open spec fn own_run<S,A,V>(own:Own<S,A,V>, schedule:Scheduler<A,V>, test:Test<V>,
    width:nat,n:nat) -> spec_fn(S,Seq<V>)->nat
    decreases n,
{
    if n==0 { |_:S,h:Seq<V>| if test(h) {1nat} else {0} }
    else {
        let rest=own_run(own,schedule,test,width,(n-1) as nat);
        |s:S,h:Seq<V>| match schedule(h) {
            None => if test(h) {power(width,n)} else {0},
            Some(a) => expectation(own(s,a), |x:Outcome<S,V>| rest(x.0,h.push(x.1))),
        }
    }
}

// A device or independent implementation can supply its own transition law.
// A local joint marginal identifies it at every adaptive history.
pub open spec fn projects<S,A,V>(kernel:Kernel<S,A,V>, own:Own<S,A,V>,real_arm:bool) -> bool {
    forall|s:S,a:A,f:spec_fn(Outcome<S,V>)->nat|
        #[trigger] expectation(own(s,a),f)==expectation(kernel(s,a),|r:Row<S,V>| f(column(r,real_arm)))
}

pub proof fn identify<S,A,V>(kernel:Kernel<S,A,V>,own:Own<S,A,V>,schedule:Scheduler<A,V>,
    test:Test<V>,width:nat,n:nat,real_arm:bool)
    requires projects(kernel,own,real_arm),
    ensures own_run(own,schedule,test,width,n)==run(kernel,schedule,test,width,n,real_arm),
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat; identify(kernel,own,schedule,test,width,k,real_arm);
        let rest=own_run(own,schedule,test,width,k);
        assert forall|s:S,h:Seq<V>| #[trigger] own_run(own,schedule,test,width,n)(s,h)
            ==run(kernel,schedule,test,width,n,real_arm)(s,h) by {
            if let Some(a)=schedule(h) {
                let f=|x:Outcome<S,V>| rest(x.0,h.push(x.1));
                let g=|r:Row<S,V>| f(column(r,real_arm));
                let other=run(kernel,schedule,test,width,k,real_arm);
                let projected=|r:Row<S,V>| { let x=column(r,real_arm); other(x.0,h.push(x.1)) };
                assert(g =~= projected);
                assert(expectation(own(s,a),f)==expectation(kernel(s,a),g));
                assert(own_run(own,schedule,test,width,n)(s,h)==expectation(own(s,a),f));
                assert(run(kernel,schedule,test,width,n,real_arm)(s,h)==expectation(kernel(s,a),projected));
            }
        }
    }
    assert(own_run(own,schedule,test,width,n) =~= run(kernel,schedule,test,width,n,real_arm));
}

pub proof fn measured_prefix<S,A,V>(kernel:Kernel<S,A,V>, device:Own<S,A,V>, ideal:Own<S,A,V>,
    schedule:Scheduler<A,V>,test:Test<V>,width:nat,cap:nat,n:nat,state:S,history:Seq<V>)
    requires normalized(kernel,width), projects(kernel,device,true), projects(kernel,ideal,false),
        forall|s:S,a:A| mismatch(#[trigger] kernel(s,a))<=cap,
    ensures ({
        let l=own_run(device,schedule,test,width,n)(state,history);
        let r=own_run(ideal,schedule,test,width,n)(state,history);
        let bad=first_difference(kernel,schedule,width,n)(state,history);
        &&& l<=r+bad && r<=l+bad
        &&& bad<=allowance(width,cap,n)
        &&& cap==0 ==> l==r
    }),
{
    identify(kernel,device,schedule,test,width,n,true);
    identify(kernel,ideal,schedule,test,width,n,false);
    prefix_bound(kernel,schedule,test,width,n,true);
    prefix_bound(kernel,schedule,test,width,n,false);
    capped(kernel,schedule,width,cap,n);
    if cap==0 {
        assert(allowance(width,cap,n)==0) by(nonlinear_arith)
            requires n==0 ==> allowance(width,cap,n)==0, n>0 ==> allowance(width,cap,n)==n*cap*power(width,(n-1) as nat),cap==0;
    }
}

pub open spec fn diagonal<S,V>(d:Law<Outcome<S,V>>) -> Law<Row<S,V>>
    decreases d.len(),
{
    if d.len()==0 {Seq::empty()}
    else {let (x,w)=d.last(); diagonal(d.drop_last()).push(((x,x),w))}
}

pub proof fn diagonal_rows<S,V>(d:Law<Outcome<S,V>>,f:spec_fn(Outcome<S,V>)->nat,arm:bool)
    ensures weight(diagonal(d))==weight(d), mismatch(diagonal(d))==0,
        expectation(diagonal(d),|r:Row<S,V>| f(column(r,arm)))==expectation(d,f),
    decreases d.len(),
{
    if d.len()>0 {
        diagonal_rows(d.drop_last(),f,arm);
        assert(diagonal(d).drop_last() =~= diagonal(d.drop_last()));
        assert(diagonal(d).last()==((d.last().0,d.last().0),d.last().1));
    }
}

pub open spec fn common<S,A,V>(device:Own<S,A,V>) -> Kernel<S,A,V> {
    |s:S,a:A| diagonal(device(s,a))
}

pub proof fn common_device<S,A,V>(device:Own<S,A,V>,schedule:Scheduler<A,V>,width:nat,n:nat)
    requires width>0, forall|s:S,a:A| weight(#[trigger] device(s,a))==width,
    ensures forall|s:S,h:Seq<V>| #[trigger] first_difference(
        common(device),schedule,width,n)(s,h)==0,
{
    let kernel=common(device);
    assert forall|s:S,a:A| weight(#[trigger] kernel(s,a))==width && mismatch(kernel(s,a))==0 by {
        diagonal_rows(device(s,a),|_:Outcome<S,V>| 0nat,true);
    }
    capped(kernel,schedule,width,0,n);
    assert(allowance(width,0,n)==0) by(nonlinear_arith)
        requires n==0 ==> allowance(width,0,n)==0, n>0 ==> allowance(width,0,n)==n*0nat*power(width,(n-1) as nat);
}

// Both byte and completion tick are separately uniform in both columns.
// Their public equality distinguishes the two joint laws with probability one.
pub proof fn byte_and_tick_counterexample()
{
    let d:Law<Row<(),(u8,u64)>>=seq![
        ((((),(0u8,0u64)),((),(0u8,1u64))),1nat),
        ((((),(1u8,1u64)),((),(1u8,0u64))),1nat)];
    let byte=|x:Outcome<(),(u8,u64)>| if x.1.0==0 {1nat} else {0};
    let tick=|x:Outcome<(),(u8,u64)>| if x.1.1==0 {1nat} else {0};
    let equal=|x:Outcome<(),(u8,u64)>| if x.1.0 as int==x.1.1 as int {1nat} else {0};
    reveal_with_fuel(expectation,3);
    assert(d.len()==2 && d.drop_last().len()==1 && d.drop_last().drop_last().len()==0);
    assert(d.drop_last().last()==d[0] && d.last()==d[1]);
    assert(expectation(d,|r:Row<(),(u8,u64)>| byte(r.0))==1 && expectation(d,|r:Row<(),(u8,u64)>| byte(r.1))==1);
    assert(expectation(d,|r:Row<(),(u8,u64)>| tick(r.0))==1 && expectation(d,|r:Row<(),(u8,u64)>| tick(r.1))==1);
    assert(expectation(d,|r:Row<(),(u8,u64)>| equal(r.0))==2 && expectation(d,|r:Row<(),(u8,u64)>| equal(r.1))==0);
}
}
