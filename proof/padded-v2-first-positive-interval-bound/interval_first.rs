use super as exact;
use vstd::arithmetic::mul::lemma_mul_inequality;
use vstd::prelude::*;

verus! {

pub enum Window {
    Stopped,
    Certain(nat, nat),
    Maybe(nat),
}

pub struct Row {
    pub weight: nat,
    pub window: Window,
    pub actual: Option<nat>,
}

pub struct View {
    pub source: Seq<Row>,
    pub ideal: Seq<Row>,
}

pub enum Time { Actual, Early, Late }

pub open spec fn permits(window: Window, actual: Option<nat>) -> bool {
    match window {
        Window::Stopped => actual.is_none(),
        Window::Certain(lo, hi) =>
            actual.is_some() && lo <= actual.unwrap() <= hi,
        Window::Maybe(lo) => actual.is_none() || lo <= actual.unwrap(),
    }
}

pub open spec fn time(row: Row, mode: Time) -> Option<nat> {
    match (mode, row.window) {
        (Time::Actual, _) => row.actual,
        (_, Window::Stopped) => None,
        (Time::Early, Window::Certain(lo, _) | Window::Maybe(lo)) => Some(lo),
        (Time::Late, Window::Certain(_, hi)) => Some(hi),
        (Time::Late, Window::Maybe(_)) => None,
    }
}

pub open spec fn all_valid(rows: Seq<Row>) -> bool {
    forall|i:int| 0 <= i < rows.len() ==> permits((#[trigger] rows[i]).window, rows[i].actual)
}

pub open spec fn valid(views: Seq<View>) -> bool {
    forall|i:int| 0 <= i < views.len() ==> all_valid((#[trigger] views[i]).source)
        && all_valid(views[i].ideal)
}

// Reserve exact time 0 for explicit stop. Concrete deadline 0 becomes 1.
pub open spec fn shift(t: Option<nat>) -> Option<nat> {
    match t { Some(x) => Some(x+1), None => None }
}

pub open spec fn encode(d: Option<nat>) -> nat {
    match d { Some(x) => x+1, None => 0 }
}

pub open spec fn decode(d: nat) -> Option<nat> {
    if d == 0 { None } else { Some((d-1) as nat) }
}

pub open spec fn project(rows: Seq<Row>, mode: Time) -> Seq<exact::Row> {
    rows.map_values(|r:Row| exact::Row { weight: r.weight, elapsed: shift(time(r,mode)) })
}

pub open spec fn project_view(v: View, source: Time, ideal: Time) -> exact::View {
    exact::View { source: project(v.source,source), ideal: project(v.ideal,ideal) }
}

pub open spec fn projection(views: Seq<View>, source: Time, ideal: Time) -> Seq<exact::View> {
    views.map_values(|v:View| project_view(v,source,ideal))
}

pub open spec fn actual(views: Seq<View>) -> Seq<exact::View> {
    projection(views,Time::Actual,Time::Actual)
}

pub open spec fn extreme(views: Seq<View>, reverse: bool) -> Seq<exact::View> {
    if reverse { projection(views,Time::Late,Time::Early) }
    else { projection(views,Time::Early,Time::Late) }
}

pub type Rule = spec_fn(int) -> Option<nat>;

pub open spec fn scoring(views: Seq<exact::View>, rule: Rule, reverse: bool) -> int {
    exact::policy_score(views,|i:int| encode(rule(i)),reverse)
}

pub open spec fn accepted(t: Option<nat>, d: Option<nat>) -> bool {
    t.is_some() && d.is_some() && t.unwrap() <= d.unwrap()
}

pub proof fn exact_acceptance(t: Option<nat>, d: Option<nat>)
    ensures accepted(t,d) == (shift(t).is_some() && shift(t).unwrap() <= encode(d)),
{
}

proof fn row_orders(row: Row, d: nat)
    requires permits(row.window,row.actual),
    ensures
        shift(time(row,Time::Actual)).is_some() && shift(time(row,Time::Actual)).unwrap() <= d
            ==> shift(time(row,Time::Early)).is_some() && shift(time(row,Time::Early)).unwrap() <= d,
        shift(time(row,Time::Late)).is_some() && shift(time(row,Time::Late)).unwrap() <= d
            ==> shift(time(row,Time::Actual)).is_some() && shift(time(row,Time::Actual)).unwrap() <= d,
{
}

proof fn row_prefix(rows: Seq<Row>, mode: Time)
    requires rows.len() > 0,
    ensures project(rows,mode).drop_last() =~= project(rows.drop_last(),mode),
        project(rows,mode).last() == (exact::Row {
            weight: rows.last().weight, elapsed: shift(time(rows.last(),mode)),
        }),
{
    assert(rows.last() == rows[rows.len()-1]);
}

proof fn row_tallies(rows: Seq<Row>, d: nat)
    requires all_valid(rows),
    ensures
        exact::mass(project(rows,Time::Actual)) == exact::mass(project(rows,Time::Early)),
        exact::mass(project(rows,Time::Actual)) == exact::mass(project(rows,Time::Late)),
        exact::votes(project(rows,Time::Late),d) <= exact::votes(project(rows,Time::Actual),d)
            <= exact::votes(project(rows,Time::Early),d),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let p = rows.drop_last();
        assert forall|i:int| 0 <= i < p.len() implies permits((#[trigger] p[i]).window,p[i].actual)
            by { assert(p[i] == rows[i]); }
        row_tallies(p,d);
        row_prefix(rows,Time::Actual);
        row_prefix(rows,Time::Early);
        row_prefix(rows,Time::Late);
        assert(rows.last() == rows[rows.len()-1]);
        row_orders(rows.last(),d);
    }
}

proof fn view_prefix(views: Seq<View>, source: Time, ideal: Time)
    requires views.len() > 0,
    ensures projection(views,source,ideal).drop_last() =~=
        projection(views.drop_last(),source,ideal),
        projection(views,source,ideal).last() == project_view(views.last(),source,ideal),
{
    assert(views.last() == views[views.len()-1]);
}

proof fn arm_tallies(views: Seq<View>, rule: spec_fn(int) -> nat, reverse: bool, source: bool)
    requires valid(views),
    ensures
        exact::total(actual(views),source) == exact::total(extreme(views,reverse),source),
        source != reverse ==> exact::policy_votes(actual(views),rule,source)
            <= exact::policy_votes(extreme(views,reverse),rule,source),
        source == reverse ==> exact::policy_votes(extreme(views,reverse),rule,source)
            <= exact::policy_votes(actual(views),rule,source),
    decreases views.len(),
{
    if views.len() > 0 {
        let p = views.drop_last();
        assert forall|i:int| 0 <= i < p.len() implies all_valid((#[trigger] p[i]).source)
            && all_valid(p[i].ideal) by { assert(p[i] == views[i]); }
        arm_tallies(p,rule,reverse,source);
        let j = views.len()-1;
        assert(views.last() == views[j]);
        row_tallies(if source { views.last().source } else { views.last().ideal },rule(j));
        view_prefix(views,Time::Actual,Time::Actual);
        if reverse { view_prefix(views,Time::Late,Time::Early); }
        else { view_prefix(views,Time::Early,Time::Late); }
    }
}

proof fn oriented(views: Seq<View>, rule: spec_fn(int) -> nat, reverse: bool)
    requires valid(views),
    ensures
        exact::total(actual(views),true) == exact::total(extreme(views,reverse),true),
        exact::total(actual(views),false) == exact::total(extreme(views,reverse),false),
        exact::policy_score(actual(views),rule,reverse) <=
            exact::policy_score(extreme(views,reverse),rule,reverse),
{
    let a = actual(views);
    let e = extreme(views,reverse);
    arm_tallies(views,rule,reverse,true);
    arm_tallies(views,rule,reverse,false);
    if reverse {
        lemma_mul_inequality(exact::policy_votes(e,rule,true) as int,
                             exact::policy_votes(a,rule,true) as int, exact::total(a,false) as int);
        lemma_mul_inequality(exact::policy_votes(a,rule,false) as int,
                             exact::policy_votes(e,rule,false) as int, exact::total(a,true) as int);
    } else {
        lemma_mul_inequality(exact::policy_votes(a,rule,true) as int,
                             exact::policy_votes(e,rule,true) as int, exact::total(a,false) as int);
        lemma_mul_inequality(exact::policy_votes(e,rule,false) as int,
                             exact::policy_votes(a,rule,false) as int, exact::total(a,true) as int);
    }
}

pub proof fn fixed_policy(views: Seq<View>, rule: Rule, reverse: bool)
    requires valid(views),
    ensures
        scoring(extreme(views,!reverse),rule,reverse) <= scoring(actual(views),rule,reverse)
            <= scoring(extreme(views,reverse),rule,reverse),
        forall|source:bool| #[trigger] exact::total(extreme(views,reverse),source)
            == exact::total(actual(views),source),
{
    oriented(views,|i:int| encode(rule(i)),reverse);
    oriented(views,|i:int| encode(rule(i)),!reverse);
}

proof fn same_policy(views: Seq<exact::View>, a: spec_fn(int) -> nat,
                     b: spec_fn(int) -> nat, source: bool)
    requires forall|i:int| 0 <= i < views.len() ==> #[trigger] a(i) == b(i),
    ensures exact::policy_votes(views,a,source) == exact::policy_votes(views,b,source),
    decreases views.len(),
{
    if views.len() > 0 {
        same_policy(views.drop_last(),a,b,source);
        assert(a(views.len()-1) == b(views.len()-1));
    }
}

pub open spec fn votes(rows: Seq<Row>, mode: Time, d: Option<nat>) -> nat
    decreases rows.len(),
{
    if rows.len() == 0 { 0 } else {
        votes(rows.drop_last(),mode,d)
        + if accepted(time(rows.last(),mode),d) { rows.last().weight } else { 0 }
    }
}

pub proof fn exact_votes(rows: Seq<Row>, mode: Time, d: Option<nat>)
    ensures votes(rows,mode,d) == exact::votes(project(rows,mode),encode(d)),
    decreases rows.len(),
{
    if rows.len() > 0 {
        exact_votes(rows.drop_last(),mode,d);
        row_prefix(rows,mode);
        exact_acceptance(time(rows.last(),mode),d);
    }
}

pub open spec fn endpoint(window: Window, d: nat) -> bool {
    match window {
        Window::Stopped => false,
        Window::Certain(lo,hi) => d == lo || d == hi,
        Window::Maybe(lo) => d == lo,
    }
}

pub open spec fn candidate(v: View, d: Option<nat>) -> bool {
    d.is_none() || d.unwrap() == 0
    || (exists|i:int| 0 <= i < v.source.len() && endpoint((#[trigger] v.source[i]).window,d.unwrap()))
    || (exists|i:int| 0 <= i < v.ideal.len() && endpoint((#[trigger] v.ideal[i]).window,d.unwrap()))
}

proof fn best_candidate(v: exact::View, rows: Seq<exact::Row>, real_mass: nat, ideal_mass: nat,
                        reverse: bool, start: nat)
    ensures ({
        let d = exact::best(v,real_mass,ideal_mass,reverse,rows,start);
        d == start || exists|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).elapsed == Some(d)
    }),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prefix = rows.drop_last();
        best_candidate(v,prefix,real_mass,ideal_mass,reverse,start);
        let d = exact::best(v,real_mass,ideal_mass,reverse,rows,start);
        let old = exact::best(v,real_mass,ideal_mass,reverse,prefix,start);
        if d != start {
            if d == old {
                let i = choose|i:int| 0 <= i < prefix.len() && (#[trigger] prefix[i]).elapsed == Some(d);
                assert(rows[i] == prefix[i]);
            } else {
                assert(rows[rows.len()-1] == rows.last());
                assert(rows[rows.len()-1].elapsed == Some(d));
            }
        }
    }
}

proof fn projected_endpoint(rows: Seq<Row>, mode: Time, d: nat)
    requires mode != Time::Actual,
        exists|i:int| 0 <= i < project(rows,mode).len()
            && (#[trigger] project(rows,mode)[i]).elapsed == Some(d),
    ensures d > 0, exists|i:int| 0 <= i < rows.len() && endpoint((#[trigger] rows[i]).window,(d-1) as nat),
{
    let projected = project(rows,mode);
    let i = choose|i:int| 0 <= i < projected.len() && (#[trigger] projected[i]).elapsed == Some(d);
    assert(projected[i].elapsed == shift(time(rows[i],mode)));
    assert(endpoint(rows[i].window,(d-1) as nat));
}

pub open spec fn realize_rows(rows: Seq<Row>, mode: Time) -> Seq<Row> {
    rows.map_values(|r:Row| Row { weight: r.weight, actual: time(r,mode), window: r.window })
}

pub open spec fn realize(views: Seq<View>, reverse: bool) -> Seq<View> {
    views.map_values(|v:View| View {
        source: realize_rows(v.source,if reverse { Time::Late } else { Time::Early }),
        ideal: realize_rows(v.ideal,if reverse { Time::Early } else { Time::Late }),
    })
}

proof fn realized_rows(rows: Seq<Row>, mode: Time)
    requires all_valid(rows),
    ensures all_valid(realize_rows(rows,mode)),
        project(realize_rows(rows,mode),Time::Actual) =~= project(rows,mode),
{
    let changed = realize_rows(rows,mode);
    assert forall|i:int| 0 <= i < changed.len() implies
        permits((#[trigger] changed[i]).window, changed[i].actual) by {
        let orig = rows[i];
        assert(permits(orig.window,orig.actual));
        assert(changed[i] == (Row { weight: orig.weight, actual: time(orig,mode), window: orig.window }));
    }
    assert forall|i:int| 0 <= i < rows.len() implies
        #[trigger] project(changed,Time::Actual)[i] == project(rows,mode)[i] by {}
}

// A mathematical completion of the interval rows, irrespective of physical realizability.
pub proof fn endpoint_completion(views: Seq<View>, reverse: bool)
    requires valid(views),
    ensures valid(realize(views,reverse)), actual(realize(views,reverse)) =~= extreme(views,reverse),
{
    let changed = realize(views,reverse);
    let source_mode = if reverse { Time::Late } else { Time::Early };
    let ideal_mode = if reverse { Time::Early } else { Time::Late };
    assert forall|i:int| 0 <= i < changed.len() implies
        all_valid((#[trigger] changed[i]).source) && all_valid(changed[i].ideal) by {
        let v = views[i];
        assert(all_valid(v.source) && all_valid(v.ideal));
        realized_rows(v.source,source_mode);
        realized_rows(v.ideal,ideal_mode);
    }
    assert forall|i:int| 0 <= i < views.len() implies
        #[trigger] actual(changed)[i] == extreme(views,reverse)[i] by {
        realized_rows(views[i].source,source_mode);
        realized_rows(views[i].ideal,ideal_mode);
    }
}

// The shifted deadline family starts at one when the policy must choose a deadline.
pub closed spec fn best_nonstop(v: exact::View, r: nat, t: nat, reverse: bool) -> nat {
    let start = exact::best(v,r,t,reverse,v.source,1);
    exact::best(v,r,t,reverse,v.ideal,start)
}

proof fn nonstop_view(v: exact::View, r: nat, t: nat, reverse: bool, d: nat)
    requires d >= 1,
    ensures exact::view_score(v,d,r,t,reverse) <= exact::view_score(v,best_nonstop(v,r,t,reverse),r,t,reverse),
{
    let c = exact::cut(v.source,v.ideal,d);
    exact::same_votes_at_cut(v.source,v.ideal,d);
    let start = exact::best(v,r,t,reverse,v.source,1);
    if c == 0 {
        exact::floor(v.source,d);
        exact::floor(v.ideal,d);
        exact::unchanged(v.source,1,d);
        exact::unchanged(v.ideal,1,d);
        exact::best_dominates(v,r,t,reverse,v.source,1,1);
        exact::best_dominates(v,r,t,reverse,v.ideal,start,start);
    } else if c == 1 || (exists|i:int| 0 <= i < v.source.len() && (#[trigger] v.source[i]).elapsed == Some(c)) {
        exact::best_dominates(v,r,t,reverse,v.source,1,c);
        exact::best_dominates(v,r,t,reverse,v.ideal,start,start);
    } else {
        exact::best_dominates(v,r,t,reverse,v.ideal,start,c);
    }
}

proof fn nonstop_policy(v: Seq<exact::View>, rule: spec_fn(int) -> nat, opt: spec_fn(int) -> nat,
                        r: nat, t: nat, reverse: bool)
    requires forall|i:int| 0 <= i < v.len() ==> #[trigger] rule(i) >= 1,
        forall|i:int| 0 <= i < v.len() ==>
            opt(i) == best_nonstop(#[trigger] v[i],r,t,reverse),
    ensures exact::score_for_masses(v,rule,r,t,reverse) <= exact::score_for_masses(v,opt,r,t,reverse),
    decreases v.len(),
{
    if v.len() > 0 {
        let p = v.drop_last();
        assert forall|i:int| 0 <= i < p.len() implies
            opt(i) == best_nonstop(#[trigger] p[i],r,t,reverse) by { assert(p[i] == v[i]); }
        nonstop_policy(p,rule,opt,r,t,reverse);
        let i = v.len()-1;
        assert(v.last() == v[i]);
        nonstop_view(v[i],r,t,reverse,rule(i));
        exact::score_step(v,rule,r,t,reverse);
        exact::score_step(v,opt,r,t,reverse);
    }
}

pub open spec fn selected(v: Seq<exact::View>, reverse: bool, allow_stop: bool) -> spec_fn(int) -> nat {
    if allow_stop { exact::optimal_rule(v,reverse) } else {
        |i:int| best_nonstop(v[i],exact::total(v,true),exact::total(v,false),reverse)
    }
}

pub open spec fn decoded(opt: spec_fn(int) -> nat) -> Rule {
    |i:int| decode(opt(i))
}

pub open spec fn endpoint_rule(v: Seq<View>, lower: bool, reverse: bool, allow_stop: bool) -> Rule {
    let direction = if lower { !reverse } else { reverse };
    decoded(selected(extreme(v,direction),reverse,allow_stop))
}

proof fn restricted_optimal(v: Seq<exact::View>, rule: Rule, reverse: bool, allow_stop: bool)
    requires forall|i:int| 0 <= i < v.len() ==> allow_stop || (#[trigger] rule(i)).is_some(),
    ensures scoring(v,rule,reverse) <=
        scoring(v,decoded(selected(v,reverse,allow_stop)),reverse),
{
    let a = |i:int| encode(rule(i));
    let opt = selected(v,reverse,allow_stop);
    if allow_stop {
        exact::adaptive_deadline(v,a,reverse);
    } else {
        nonstop_policy(v,a,opt,exact::total(v,true),exact::total(v,false),reverse);
    }
    let b = |i:int| encode(decoded(opt)(i));
    assert forall|i:int| 0 <= i < v.len() implies #[trigger] b(i) == opt(i) by {}
    same_policy(v,b,opt,true);
    same_policy(v,b,opt,false);
    assert(exact::policy_score(v,b,reverse) == exact::policy_score(v,opt,reverse));
    assert(exact::policy_score(v,b,reverse) == scoring(v,decoded(opt),reverse));
}

pub proof fn robust_limits(v: Seq<View>, rule: Rule, reverse: bool, allow_stop: bool)
    requires valid(v),
        forall|i:int| 0 <= i < v.len() ==> allow_stop || (#[trigger] rule(i)).is_some(),
    ensures
        scoring(actual(v),rule,reverse)
            <= scoring(extreme(v,reverse),endpoint_rule(v,false,reverse,allow_stop),reverse),
        scoring(extreme(v,!reverse),rule,reverse)
            <= scoring(extreme(v,!reverse),endpoint_rule(v,true,reverse,allow_stop),reverse),
        scoring(extreme(v,!reverse),endpoint_rule(v,true,reverse,allow_stop),reverse)
            <= scoring(actual(v),endpoint_rule(v,true,reverse,allow_stop),reverse),
{
    fixed_policy(v,rule,reverse);
    restricted_optimal(extreme(v,reverse),rule,reverse,allow_stop);
    restricted_optimal(extreme(v,!reverse),rule,reverse,allow_stop);
    fixed_policy(v,endpoint_rule(v,true,reverse,allow_stop),reverse);
}

pub proof fn selected_candidate(v: Seq<View>, lower: bool, reverse: bool, allow_stop: bool, i: int)
    requires 0 <= i < v.len(),
    ensures candidate(v[i],endpoint_rule(v,lower,reverse,allow_stop)(i)),
        !allow_stop ==> (endpoint_rule(v,lower,reverse,allow_stop)(i)).is_some(),
{
    let flip = if lower { !reverse } else { reverse };
    let e = extreme(v,flip);
    let r = exact::total(e,true);
    let t = exact::total(e,false);
    let left = if flip { Time::Late } else { Time::Early };
    let right = if flip { Time::Early } else { Time::Late };
    let view = project_view(v[i],left,right);
    assert(e[i] == view);
    let base = if allow_stop { 0nat } else { 1nat };
    let start = exact::best(view,r,t,reverse,view.source,base);
    let d = exact::best(view,r,t,reverse,view.ideal,start);
    best_candidate(view,view.source,r,t,reverse,base);
    best_candidate(view,view.ideal,r,t,reverse,start);
    if allow_stop {
        assert(exact::best_deadline(view,r,t,reverse) == d) by { reveal(exact::best_deadline); }
    }
    if d != base {
        if d == start {
            projected_endpoint(v[i].source,left,d);
        } else {
            projected_endpoint(v[i].ideal,right,d);
        }
    }
}

pub proof fn upper_attained(v: Seq<View>, reverse: bool, allow_stop: bool)
    requires valid(v),
    ensures valid(realize(v,reverse)),
        scoring(actual(realize(v,reverse)),endpoint_rule(v,false,reverse,allow_stop),reverse)
            == scoring(extreme(v,reverse),endpoint_rule(v,false,reverse,allow_stop),reverse),
{
    endpoint_completion(v,reverse);
}
}
