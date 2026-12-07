//! A signed representative release comparison on original probability laws.
use crate::{bridge, completed as c, intervals::{self, Directed, Row as Ballot}, middle_application as host};
use vstd::prelude::*;

verus! {

pub open spec fn unit(p:real) -> bool { 0real<=p<=1real }

pub open spec fn range01() -> Directed { Directed { lower:0real, upper:1real } }

pub open spec fn overlap(a:Directed,b:Directed) -> Directed {
    Directed { lower:c::upper(a.lower,b.lower), upper:c::lower(a.upper,b.upper) }
}

pub open spec fn probability(a:Directed) -> Directed { overlap(a,range01()) }

pub open spec fn plus(a:Directed,b:Directed) -> Directed {
    Directed { lower:a.lower+b.lower, upper:a.upper+b.upper }
}

pub open spec fn minus(a:Directed,b:Directed) -> Directed {
    Directed { lower:a.lower-b.upper, upper:a.upper-b.lower }
}

pub open spec fn symmetric(cap:real) -> Directed {
    Directed { lower:-cap, upper:cap }
}

pub struct Input {
    pub target_real: Directed,
    pub reference_real: Directed,
    pub reference_gap: Directed,
    pub real_cap: Option<real>,
    pub direct_reference_simulator: Option<Directed>,
    // Target simulator acceptance minus reference simulator acceptance.
    pub simulator_change: Directed,
    pub cap: Option<real>,
}

pub struct Rates {
    pub target_real: real,
    pub reference_real: real,
    pub reference_simulator: real,
    pub target_simulator: real,
}

pub open spec fn valid(x:Input, p:Rates) -> bool {
    &&& unit(p.target_real) && unit(p.reference_real)
    &&& unit(p.reference_simulator) && unit(p.target_simulator)
    &&& c::contains(x.target_real,p.target_real)
    &&& c::contains(x.reference_real,p.reference_real)
    &&& c::contains(x.reference_gap,p.reference_real-p.reference_simulator)
    &&& c::contains(x.simulator_change,p.target_simulator-p.reference_simulator)
    &&& (x.real_cap matches Some(cap) ==> bridge::within(p.target_real,p.reference_real,cap))
    &&& (x.direct_reference_simulator matches Some(v) ==> c::contains(v,p.reference_simulator))
    &&& (x.cap matches Some(cap) ==> bridge::within(p.target_real,p.target_simulator,cap))
}

pub open spec fn reference_simulator(x:Input) -> Directed {
    let inferred=probability(minus(probability(x.reference_real),x.reference_gap));
    match x.direct_reference_simulator {
        Some(v) => overlap(inferred,v),
        None => inferred,
    }
}

pub open spec fn target_simulator(x:Input) -> Directed {
    probability(plus(reference_simulator(x),x.simulator_change))
}

pub open spec fn real_change(x:Input) -> Directed {
    let derived=minus(probability(x.target_real),probability(x.reference_real));
    match x.real_cap {
        Some(cap) => overlap(derived,symmetric(cap)),
        None => derived,
    }
}

pub open spec fn gap(x:Input) -> Directed {
    let algebraic=minus(plus(x.reference_gap,real_change(x)),x.simulator_change);
    let rates=minus(probability(x.target_real),target_simulator(x));
    let shared=overlap(algebraic,rates);
    match x.cap {
        Some(cap) => overlap(shared,symmetric(cap)),
        None => shared,
    }
}

pub proof fn signed_transfer(x:Input, p:Rates)
    requires valid(x,p),
    ensures ({
        let bounds=gap(x);
        &&& c::contains(reference_simulator(x),p.reference_simulator)
        &&& c::contains(target_simulator(x),p.target_simulator)
        &&& unit(reference_simulator(x).lower) && unit(reference_simulator(x).upper)
        &&& unit(target_simulator(x).lower) && unit(target_simulator(x).upper)
        &&& c::contains(real_change(x),p.target_real-p.reference_real)
        &&& -1real <= bounds.lower <= p.target_real-p.target_simulator <= bounds.upper <= 1real
    }),
{
    let d=p.target_real-p.target_simulator;
    let b=p.reference_real-p.reference_simulator;
    let delta=p.target_real-p.reference_real;
    let change=p.target_simulator-p.reference_simulator;
    assert(d==b+delta-change);
    assert(c::contains(probability(x.reference_real),p.reference_real));
    assert(c::contains(probability(x.target_real),p.target_real));
    assert(c::contains(reference_simulator(x),p.reference_simulator));
    assert(c::contains(target_simulator(x),p.target_simulator));
    if let Some(cap)=x.cap {
        assert(c::contains(symmetric(cap),d));
    }
}

pub open spec fn compared_ballots(target:Seq<Ballot>,reference:Seq<Ballot>,x:Input) -> Input {
    Input {
        target_real:host::arm(target),
        reference_real:host::arm(reference),
        ..x
    }
}

pub proof fn original_real_rosters(
    target:Seq<Ballot>, reference:Seq<Ballot>, target_votes:Seq<bool>, reference_votes:Seq<bool>,
    compared:Input, reference_sim:real,target_sim:real,
)
    requires intervals::mass(target).total>0, intervals::mass(reference).total>0,
        intervals::compatible(target,target_votes), intervals::compatible(reference,reference_votes),
        unit(reference_sim), unit(target_sim),
        c::contains(compared.reference_gap,intervals::rate(reference,reference_votes)-reference_sim),
        c::contains(compared.simulator_change,target_sim-reference_sim),
        compared.real_cap matches Some(cap) ==> bridge::within(
            intervals::rate(target,target_votes),intervals::rate(reference,reference_votes),cap),
        compared.direct_reference_simulator matches Some(v) ==> c::contains(v,reference_sim),
        compared.cap matches Some(cap) ==> bridge::within(intervals::rate(target,target_votes),target_sim,cap),
    ensures ({
        let x=compared_ballots(target,reference,compared);
        let d=intervals::rate(target,target_votes)-target_sim;
        &&& real_change(x)==match compared.real_cap {
            Some(cap) => overlap(intervals::middle(target,reference),symmetric(cap)),
            None => intervals::middle(target,reference),
        }
        &&& c::contains(gap(x),d)
    }),
{
    intervals::rate_bounds(target,target_votes);
    intervals::rate_bounds(reference,reference_votes);
    let x=compared_ballots(target,reference,compared);
    let p=Rates {
        target_real:intervals::rate(target,target_votes),
        reference_real:intervals::rate(reference,reference_votes),
        reference_simulator:reference_sim, target_simulator:target_sim,
    };
    assert(probability(x.target_real)==x.target_real && probability(x.reference_real)==x.reference_real);
    signed_transfer(x,p);
}

pub proof fn alternate_reference_simulator(
    alternate:Seq<Ballot>, votes:Seq<bool>, installed:real, response:real,
)
    requires intervals::mass(alternate).total>0, intervals::compatible(alternate,votes),
        unit(installed), bridge::within(intervals::rate(alternate,votes),installed,response),
    ensures c::contains(c::expand(host::arm(alternate),response),installed),
{
    intervals::rate_bounds(alternate,votes);
}

// A common comparison may establish equal simulator ballots only on a
// certified part of its original coupling. Other cells retain both signs.
pub struct CommonRow {
    pub weight:nat,
    pub reference:bool,
    pub target:bool,
    pub equal_certified:bool,
}

pub open spec fn original_common(rows:Seq<CommonRow>, f:spec_fn(CommonRow)->nat) -> nat
    decreases rows.len()
{
    if rows.len()==0 { 0 } else {
        original_common(rows.drop_last(),f)+rows.last().weight*f(rows.last())
    }
}

pub open spec fn unit_weight(_:CommonRow) -> nat { 1 }
pub open spec fn reference_yes(r:CommonRow) -> nat { if r.reference {1} else {0} }
pub open spec fn target_yes(r:CommonRow) -> nat { if r.target {1} else {0} }
pub open spec fn residual(r:CommonRow) -> nat { if r.equal_certified {0} else {1} }

pub proof fn common_counts(rows:Seq<CommonRow>)
    requires forall|i:int| 0<=i<rows.len() && (#[trigger] rows[i]).weight>0 && rows[i].equal_certified
        ==> rows[i].reference==rows[i].target,
    ensures ({
        let total=original_common(rows,|r:CommonRow| unit_weight(r));
        let a=original_common(rows,|r:CommonRow| reference_yes(r));
        let b=original_common(rows,|r:CommonRow| target_yes(r));
        let u=original_common(rows,|r:CommonRow| residual(r));
        &&& a<=total && b<=total && u<=total
        &&& a<=b+u && b<=a+u
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let prior=rows.drop_last();
        assert forall|i:int| 0<=i<prior.len() && (#[trigger] prior[i]).weight>0 && prior[i].equal_certified
            implies prior[i].reference==prior[i].target by { assert(prior[i]==rows[i]); }
        common_counts(prior);
        let r=rows.last();
        let w=r.weight;
        assert(r==rows[rows.len()-1]);
        let a=reference_yes(r); let b=target_yes(r); let u=residual(r);
        assert(w==0 || (a<=b+u && b<=a+u));
        assert(w*a<=w*b+w*u && w*b<=w*a+w*u && w*a<=w && w*b<=w && w*u<=w) by(nonlinear_arith)
            requires a<=1, b<=1, u<=1, w==0 || (a<=b+u && b<=a+u);
    }
}

proof fn signed_scale(a:nat,b:nat,u:nat,m:nat)
    requires m>0, a<=b+u, b<=a+u,
    ensures c::contains(symmetric(intervals::share(u,m)),intervals::share(b,m)-intervals::share(a,m)),
{
    let d=m as real;
    let x=intervals::share(a,m);
    let y=intervals::share(b,m);
    let c=intervals::share(u,m);
    assert(x*d==a as real && y*d==b as real && c*d==u as real) by(nonlinear_arith)
        requires d>0real, x==(a as real)/d, y==(b as real)/d, c==(u as real)/d;
    assert(-c<=y-x<=c) by(nonlinear_arith)
        requires d>0real, x*d==a as real, y*d==b as real, c*d==u as real, a<=b+u, b<=a+u;
}

pub proof fn common_support(rows:Seq<CommonRow>, reference_sim:real,target_sim:real)
    requires
        forall|i:int| 0<=i<rows.len() && (#[trigger] rows[i]).weight>0 && rows[i].equal_certified
            ==> rows[i].reference==rows[i].target,
        original_common(rows,|r:CommonRow| unit_weight(r))>0,
        reference_sim==intervals::share(original_common(rows,|r:CommonRow| reference_yes(r)),
            original_common(rows,|r:CommonRow| unit_weight(r))),
        target_sim==intervals::share(original_common(rows,|r:CommonRow| target_yes(r)),
            original_common(rows,|r:CommonRow| unit_weight(r))),
    ensures c::contains(symmetric(intervals::share(original_common(rows,|r:CommonRow| residual(r)),
        original_common(rows,|r:CommonRow| unit_weight(r)))),target_sim-reference_sim),
{
    common_counts(rows);
    signed_scale(
        original_common(rows,|r:CommonRow| reference_yes(r)),
        original_common(rows,|r:CommonRow| target_yes(r)),
        original_common(rows,|r:CommonRow| residual(r)),
        original_common(rows,|r:CommonRow| unit_weight(r)),
    );
}

pub struct Tape {
    pub weight:nat,
    pub rates:Rates,
    pub evidence:Option<Input>,
}

pub open spec fn evaluated(t:Tape) -> host::Tape {
    host::Tape {
        weight:t.weight,
        real:t.rates.target_real,
        simulator:t.rates.target_simulator,
        evidence:match t.evidence {
            Some(x) => host::Evidence::Direction(gap(x)),
            None => host::Evidence::Unsupported,
        },
    }
}

pub open spec fn qualified(t:Tape) -> bool {
    &&& unit(t.rates.target_real) && unit(t.rates.target_simulator)
    &&& unit(t.rates.reference_real) && unit(t.rates.reference_simulator)
    &&& t.evidence matches Some(x) ==> valid(x,t.rates)
}

pub open spec fn evaluated_hosts(original:Seq<Tape>) -> Seq<c::Tape> {
    host::original(original.map_values(|t:Tape| evaluated(t)))
}

pub proof fn evaluated_sound(t:Tape)
    requires qualified(t),
    ensures host::qualified(evaluated(t)),
{
    if let Some(x)=t.evidence { signed_transfer(x,t.rates); }
}

pub proof fn original_hosts(original:Seq<Tape>)
    requires host::total(evaluated_hosts(original))>0real,
        forall|i:int| 0<=i<original.len() && (#[trigger] original[i]).weight>0 ==> qualified(original[i]),
    ensures ({
        let ts=evaluated_hosts(original);
        let d=host::average(ts,|t:c::Tape| t.real)-host::average(ts,|t:c::Tape| t.simulator);
        &&& host::average(ts,|t:c::Tape| t.difference.lower)<=d
        &&& d<=host::average(ts,|t:c::Tape| t.difference.upper)
    }),
{
    let attached=original.map_values(|t:Tape| evaluated(t));
    assert forall|i:int| 0<=i<attached.len() && (#[trigger] attached[i]).weight>0
        implies host::qualified(attached[i]) by {
        assert(qualified(original[i]));
        evaluated_sound(original[i]);
    }
    host::original_mixture(attached);
}

pub open spec fn reference_host_rows(original:Seq<Tape>) -> Seq<c::Tape> {
    original.map_values(|t:Tape| c::Tape {
        weight:t.weight, real:t.rates.reference_real,
        simulator:t.rates.reference_simulator, difference:symmetric(1real),
    })
}

pub open spec fn average_rates(original:Seq<Tape>) -> Rates {
    let ts=evaluated_hosts(original);
    let rs=reference_host_rows(original);
    Rates {
        target_real:host::average(ts,|t:c::Tape| t.real),
        target_simulator:host::average(ts,|t:c::Tape| t.simulator),
        reference_real:host::average(rs,|t:c::Tape| t.real),
        reference_simulator:host::average(rs,|t:c::Tape| t.simulator),
    }
}

pub open spec fn per_host_gap(original:Seq<Tape>) -> Directed {
    let ts=evaluated_hosts(original);
    Directed { lower:host::average(ts,|t:c::Tape| t.difference.lower),
        upper:host::average(ts,|t:c::Tape| t.difference.upper) }
}

pub proof fn reference_mass(original:Seq<Tape>)
    ensures host::total(evaluated_hosts(original))==host::total(reference_host_rows(original)),
    decreases original.len(),
{
    if original.len()>0 {
        let prev=original.drop_last();
        let ts=evaluated_hosts(original);
        let rs=reference_host_rows(original);
        reference_mass(prev);
        assert(ts.drop_last() =~= evaluated_hosts(prev));
        assert(rs.drop_last() =~= reference_host_rows(prev));
        assert(ts.last().weight==rs.last().weight && ts.last().weight==original.last().weight);
    }
}

pub open spec fn combined(original:Seq<Tape>, whole:Option<Input>) -> Directed {
    match whole {
        None => per_host_gap(original),
        Some(x) => overlap(per_host_gap(original),gap(x)),
    }
}

pub proof fn host_and_whole(original:Seq<Tape>, whole:Option<Input>)
    requires host::total(evaluated_hosts(original))>0real,
        forall|i:int| 0<=i<original.len() && (#[trigger] original[i]).weight>0 ==> qualified(original[i]),
        whole matches Some(x) ==> valid(x,average_rates(original)),
    ensures ({
        let p=average_rates(original);
        c::contains(combined(original,whole),p.target_real-p.target_simulator)
    }),
{
    reference_mass(original);
    original_hosts(original);
    if let Some(x)=whole { signed_transfer(x,average_rates(original)); }
}

pub open spec fn auxiliary_row(t:Tape, shift:bool) -> host::Tape {
    let interval=match t.evidence {
        Some(x) => if shift { x.simulator_change } else { reference_simulator(x) },
        None => if shift { symmetric(1real) } else { range01() },
    };
    host::Tape {
        weight:t.weight,
        real:if shift { t.rates.target_simulator } else { t.rates.reference_simulator },
        simulator:if shift { t.rates.reference_simulator } else { 0real },
        evidence:host::Evidence::Direction(interval),
    }
}

pub open spec fn auxiliary(original:Seq<Tape>, shift:bool) -> Seq<c::Tape> {
    host::original(original.map_values(|t:Tape| auxiliary_row(t,shift)))
}

pub open spec fn auxiliary_interval(original:Seq<Tape>, shift:bool) -> Directed {
    let ts=auxiliary(original,shift);
    Directed {
        lower:host::average(ts,|t:c::Tape| t.difference.lower),
        upper:host::average(ts,|t:c::Tape| t.difference.upper),
    }
}

proof fn aligned_auxiliary(original:Seq<Tape>, shift:bool)
    ensures ({
        let ax=auxiliary(original,shift);
        let ts=evaluated_hosts(original);
        let rs=reference_host_rows(original);
        let a=c::sum(ax,|t:c::Tape| t.real);
        let b=c::sum(ax,|t:c::Tape| t.simulator);
        &&& host::total(ax)==host::total(ts)
        &&& a==if shift { c::sum(ts,|t:c::Tape| t.simulator) } else { c::sum(rs,|t:c::Tape| t.simulator) }
        &&& b==if shift { c::sum(rs,|t:c::Tape| t.simulator) } else { 0real }
    }),
    decreases original.len(),
{
    let ax=auxiliary(original,shift);
    let ts=evaluated_hosts(original);
    let rs=reference_host_rows(original);
    if original.len()>0 {
        let prev=original.drop_last();
        aligned_auxiliary(prev,shift);
        assert(ax.drop_last() =~= auxiliary(prev,shift));
        assert(ts.drop_last() =~= evaluated_hosts(prev));
        assert(rs.drop_last() =~= reference_host_rows(prev));
        let w=ax.last().weight;
        assert(w==ts.last().weight && w==rs.last().weight);
        if shift {
            assert(ax.last().real==ts.last().simulator && ax.last().simulator==rs.last().simulator);
        } else {
            assert(ax.last().real==rs.last().simulator && ax.last().simulator==0real);
            assert((w as real)*0real==0real) by(nonlinear_arith);
        }
    }
}

pub proof fn auxiliary_covers(original:Seq<Tape>, shift:bool)
    requires host::total(evaluated_hosts(original))>0real,
        forall|i:int| 0<=i<original.len() && (#[trigger] original[i]).weight>0 ==> qualified(original[i]),
    ensures ({
        let p=average_rates(original);
        c::contains(auxiliary_interval(original,shift),
            if shift { p.target_simulator-p.reference_simulator } else { p.reference_simulator })
    }),
{
    let raw=original.map_values(|t:Tape| auxiliary_row(t,shift));
    let rows=host::original(raw);
    aligned_auxiliary(original,shift);
    reference_mass(original);
    assert forall|i:int| 0<=i<raw.len() && (#[trigger] raw[i]).weight>0 implies host::qualified(raw[i]) by {
        let t=original[i];
        assert(qualified(t));
        if let Some(x)=t.evidence { signed_transfer(x,t.rates); }
    }
    host::original_mixture(raw);
    let p=average_rates(original);
    let actual=host::average(rows,|t:c::Tape| t.real)-host::average(rows,|t:c::Tape| t.simulator);
    if shift {
        assert(actual==p.target_simulator-p.reference_simulator);
    } else {
        let d=host::total(rows);
        assert(0real/d==0real) by(nonlinear_arith) requires d>0real;
        assert(actual==p.reference_simulator);
    }
}

pub open spec fn original_whole_input(original:Seq<Tape>, reviewed:Input) -> Input {
    Input {
        direct_reference_simulator:Some(auxiliary_interval(original,false)),
        simulator_change:auxiliary_interval(original,true),
        ..reviewed
    }
}

pub proof fn representative_whole(original:Seq<Tape>, reviewed:Input)
    requires host::total(evaluated_hosts(original))>0real,
        forall|i:int| 0<=i<original.len() && (#[trigger] original[i]).weight>0 ==> qualified(original[i]),
        valid(Input {direct_reference_simulator:None,simulator_change:symmetric(1real),..reviewed},
            average_rates(original)),
    ensures ({
        let result=combined(original,Some(original_whole_input(original,reviewed)));
        let p=average_rates(original);
        c::contains(result,p.target_real-p.target_simulator)
    }),
{
    auxiliary_covers(original,false);
    auxiliary_covers(original,true);
    host_and_whole(original,Some(original_whole_input(original,reviewed)));
}

proof fn sum_unit(ts:Seq<c::Tape>, score:spec_fn(c::Tape)->real)
    requires forall|i:int| 0<=i<ts.len() && (#[trigger] ts[i]).weight>0 ==> unit(score(ts[i])),
    ensures 0real<=c::sum(ts,score)<=host::total(ts),
    decreases ts.len(),
{
    if ts.len()>0 {
        let before=ts.drop_last();
        assert forall|i:int| 0<=i<before.len() && (#[trigger] before[i]).weight>0 implies
            unit(score(before[i])) by { assert(before[i]==ts[i]); }
        sum_unit(before,score);
        let t=ts.last();
        assert(t==ts[ts.len()-1]);
        let v=score(t);
        let w=t.weight as real;
        assert(0real<=w*v<=w) by(nonlinear_arith)
            requires 0real<=w, w==0real || unit(v);
    }
}

proof fn average_unit(ts:Seq<c::Tape>, score:spec_fn(c::Tape)->real)
    requires host::total(ts)>0real,
        forall|i:int| 0<=i<ts.len() && (#[trigger] ts[i]).weight>0 ==> unit(score(ts[i])),
    ensures unit(host::average(ts,score)),
{
    sum_unit(ts,score);
    let m=host::total(ts);
    let a=host::average(ts,score);
    let count=c::sum(ts,score);
    assert(a*m==count) by(nonlinear_arith) requires m>0real, a==count/m;
    assert(unit(a)) by(nonlinear_arith) requires m>0real, a*m==count, 0real<=count<=m;
}

pub struct Private {
    pub weight:nat,
    pub hosts:Seq<Tape>,
    pub whole:Option<Input>,
}

pub open spec fn private_evaluated(p:Private) -> host::Tape {
    let r=average_rates(p.hosts);
    host::Tape {
        weight:p.weight, real:r.target_real, simulator:r.target_simulator,
        evidence:host::Evidence::Direction(combined(p.hosts,p.whole)),
    }
}

pub open spec fn private_qualified(p:Private) -> bool {
    &&& host::total(evaluated_hosts(p.hosts))>0real
    &&& forall|i:int| 0<=i<p.hosts.len() && (#[trigger] p.hosts[i]).weight>0 ==> qualified(p.hosts[i])
    &&& (p.whole matches Some(x) ==> valid(x,average_rates(p.hosts)))
}

proof fn private_row(p:Private)
    requires private_qualified(p),
    ensures host::qualified(private_evaluated(p)),
{
    let ts=evaluated_hosts(p.hosts);
    assert forall|i:int| 0<=i<ts.len() && (#[trigger] ts[i]).weight>0 implies
        unit(ts[i].real) && unit(ts[i].simulator) by {
        assert(ts[i].weight==p.hosts[i].weight);
        assert(ts[i].real==p.hosts[i].rates.target_real && ts[i].simulator==p.hosts[i].rates.target_simulator);
        assert(qualified(p.hosts[i]));
    }
    average_unit(ts,|t:c::Tape| t.real);
    average_unit(ts,|t:c::Tape| t.simulator);
    host_and_whole(p.hosts,p.whole);
}

pub open spec fn private_rows(original:Seq<Private>) -> Seq<c::Tape> {
    host::original(original.map_values(|row:Private| private_evaluated(row)))
}

pub proof fn original_private(original:Seq<Private>)
    requires host::total(private_rows(original))>0real,
        forall|i:int| 0<=i<original.len() && (#[trigger] original[i]).weight>0 ==> private_qualified(original[i]),
    ensures ({
        let rows=private_rows(original);
        let delta=host::average(rows,|t:c::Tape| t.real)-host::average(rows,|t:c::Tape| t.simulator);
        &&& host::average(rows,|t:c::Tape| t.difference.lower)<=delta
        &&& delta<=host::average(rows,|t:c::Tape| t.difference.upper)
    }),
{
    let mapped=original.map_values(|row:Private| private_evaluated(row));
    assert forall|i:int| 0<=i<mapped.len() && (#[trigger] mapped[i]).weight>0
        implies host::qualified(mapped[i]) by {
        assert(mapped[i].weight==original[i].weight);
        private_row(original[i]);
    }
    host::original_mixture(mapped);
}

} // verus!
