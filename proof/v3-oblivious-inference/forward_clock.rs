//! Exact elapsed-time support for a serial public forwarding schedule.
use crate::public_timing::release;
use vstd::prelude::*;

verus! {
pub struct Stage {
    pub gap_min:nat,pub gap_max:nat,pub target:nat,pub early:nat,pub late:nat,
}
pub struct Interval {pub low:nat,pub high:nat}
pub open spec fn inside(i:Interval,t:nat)->bool {i.low<=t<=i.high}
pub open spec fn step(s:Stage,prev:nat,gap:nat,done:nat)->bool {
    let ready=prev+gap;
    let planned=release(ready,s.target);
    &&& s.gap_min<=gap<=s.gap_max
    &&& ready<=done && planned<=done+s.early && done<=planned+s.late
}
pub open spec fn extend(i:Interval,s:Stage)->Interval {
    let earliest=if s.target>s.early {(s.target-s.early) as nat} else {0};
    Interval{low:release(i.low+s.gap_min,earliest),
        high:release(i.high+s.gap_max,s.target)+s.late}
}

pub proof fn one(i:Interval,s:Stage,t:nat)
    requires i.low<=i.high,s.gap_min<=s.gap_max,
    ensures extend(i,s).low<=extend(i,s).high,
        inside(extend(i,s),t)==(exists|p:nat,g:nat| inside(i,p) && #[trigger] step(s,p,g,t)),
{
    if inside(extend(i,s),t) {
        let ready=if t<i.high+s.gap_max {t} else {i.high+s.gap_max};
        let p=if ready>=i.high+s.gap_min {i.high} else {(ready-s.gap_min) as nat};
        let g=(ready-p) as nat;
        assert(inside(i,p) && step(s,p,g,t));
    }
    if exists|p:nat,g:nat| inside(i,p) && #[trigger] step(s,p,g,t) {
        let (p,g)=choose|p:nat,g:nat| inside(i,p) && #[trigger] step(s,p,g,t);
        assert(i.low+s.gap_min<=p+g<=i.high+s.gap_max);
        assert(inside(extend(i,s),t));
    }
}

pub open spec fn valid(stages:Seq<Stage>)->bool {
    forall|i:int| 0<=i<stages.len() ==> (#[trigger] stages[i]).gap_min<=stages[i].gap_max
}
pub open spec fn envelope(start:nat,stages:Seq<Stage>)->Interval decreases stages.len() {
    if stages.len()==0 {Interval{low:start,high:start}}
    else {extend(envelope(start,stages.drop_last()),stages.last())}
}
pub open spec fn reachable(start:nat,stages:Seq<Stage>,t:nat)->bool decreases stages.len() {
    if stages.len()==0 {t==start} else {
        exists|p:nat,g:nat| reachable(start,stages.drop_last(),p) && #[trigger] step(stages.last(),p,g,t)
    }
}

// Exact for the declared independent ranges. An original joint law may
// correlate consecutive stages and realize a strict subset of these times.
pub proof fn support(start:nat,stages:Seq<Stage>,t:nat)
    requires valid(stages),
    ensures inside(envelope(start,stages),t)==reachable(start,stages,t),
        envelope(start,stages).low<=envelope(start,stages).high,
    decreases stages.len(),
{
    if stages.len()>0 {
        let prior=stages.drop_last();let s=stages.last();let i=envelope(start,prior);
        assert(valid(prior)) by {
            assert forall|k:int| 0<=k<prior.len() implies (#[trigger] prior[k]).gap_min<=prior[k].gap_max
                by {assert(prior[k]==stages[k]);}
        }
        assert(s==stages[stages.len()-1]);
        support(start,prior,0);
        one(i,s,t);
        if inside(extend(i,s),t) {
            let (p,g)=choose|p:nat,g:nat| inside(i,p) && #[trigger] step(s,p,g,t);
            support(start,prior,p);
            assert(reachable(start,prior,p) && step(s,p,g,t));
        }
        if reachable(start,stages,t) {
            let (p,g)=choose|p:nat,g:nat| reachable(start,prior,p) && #[trigger] step(s,p,g,t);
            support(start,prior,p);
            assert(inside(i,p) && step(s,p,g,t));
        }
    }
}

pub proof fn readiness(start:nat,stages:Seq<Stage>,clock:nat)
    requires valid(stages),
    ensures ({
        let i=envelope(start,stages);
        let split=exists|a:nat,b:nat| reachable(start,stages,a) && reachable(start,stages,b) && a<=clock<b;
        &&& split==(i.low<=clock<i.high)
    }),
{
    let i=envelope(start,stages);
    support(start,stages,i.low);support(start,stages,i.high);
    if exists|a:nat,b:nat| reachable(start,stages,a) && reachable(start,stages,b) && a<=clock<b {
        let (a,b)=choose|a:nat,b:nat| reachable(start,stages,a) && reachable(start,stages,b) && a<=clock<b;
        support(start,stages,a);support(start,stages,b);
    }
}
}

use crate::release_jitter::line;

verus! {
pub open spec fn mass(weights:Seq<nat>)->nat decreases weights.len() {
    if weights.len()==0 {0} else {mass(weights.drop_last())+weights.last()}
}
pub open spec fn least(weights:Seq<nat>)->nat decreases weights.len() {
    if weights.len()<=1 {0} else {
        let k=least(weights.drop_last());
        if weights[k as int]<=weights.last() {k} else {(weights.len()-1) as nat}
    }
}
proof fn light(weights:Seq<nat>)
    requires weights.len()>0,
    ensures least(weights)<weights.len(),weights.len()*weights[least(weights) as int]<=mass(weights),
    decreases weights.len(),
{
    if weights.len()>1 {
        let p=weights.drop_last();light(p);
        let k=least(p);let w=weights[least(weights) as int];
        assert(weights[k as int]==p[k as int]);
        assert(p.len()*w<=p.len()*p[k as int]) by(nonlinear_arith) requires w<=p[k as int];
        assert(weights.len()*w==p.len()*w+w) by(nonlinear_arith) requires weights.len()==p.len()+1;
    } else {assert(weights.drop_last().len()==0);}
}

proof fn ticket(lo:nat,n:nat,t:nat,test:spec_fn(nat)->bool)
    ensures line(lo,n,test)<=n,
        lo<=t<lo+n ==> (test(t) ==> line(lo,n,test)>0) && (!test(t) ==> line(lo,n,test)<n),
    decreases n,
{
    if n>0 {ticket(lo,(n-1) as nat,t,test);}
}

// A uniform clock on all feasible integer completions misses at most
// (N-1)/N against any supported point clock, for every timestamp test.
pub proof fn uniform_point(start:nat,stages:Seq<Stage>,t:nat,test:spec_fn(nat)->bool)
    requires valid(stages),reachable(start,stages,t),
    ensures ({
        let i=envelope(start,stages);let n=(i.high-i.low+1) as nat;
        let votes=line(i.low,n,test);let actual=if test(t) {n} else {0nat};
        &&& n>0 && actual<=votes+n-1 && votes<=actual+n-1
    }),
{
    let i=envelope(start,stages);
    support(start,stages,t);ticket(i.low,(i.high-i.low+1) as nat,t,test);
}

// Even a finite sampler placing some mass outside the feasible interval
// must assign one feasible point probability at most 1/N. Testing equality
// to that point has gap (total - weight[t])/total against its point law.
pub proof fn minimax_point(start:nat,stages:Seq<Stage>,weights:Seq<nat>,total:nat)
    requires valid(stages),total>0,total>=mass(weights),
        weights.len()==envelope(start,stages).high-envelope(start,stages).low+1,
    ensures ({
        let i=envelope(start,stages);let n=weights.len();let k=least(weights);
        let w=weights[k as int];
        &&& k<n && reachable(start,stages,i.low+k)
        &&& n*(total as int-w as int)>=(n-1)*total
    }),
{
    let i=envelope(start,stages);support(start,stages,i.low);
    light(weights);
    let k=least(weights);let n=weights.len();let w=weights[k as int];
    support(start,stages,i.low+k);
    assert(n*(total as int-w as int)>=(n-1)*total) by(nonlinear_arith) requires n*w<=total;
}
}

use crate::write_continuation::weighted;

verus! {
// Normalize by N times total mass: the worst-case advantage is at most
// 1 - covered_mass/(N * total_mass). This is a single milestone projection.
pub proof fn law(start:nat,stages:Seq<Stage>,rows:Seq<(nat,nat)>,test:spec_fn(nat)->bool)
    requires valid(stages),
    ensures ({
        let i=envelope(start,stages);let n=(i.high-i.low+1) as nat;
        let yes=weighted(rows,|t:nat| if test(t) {1nat} else {0});
        let total=weighted(rows,|_:nat| 1nat);
        let covered=weighted(rows,|t:nat| if inside(i,t) {1nat} else {0});
        let simulated=total*line(i.low,n,test);
        &&& n*yes+covered<=simulated+n*total
        &&& simulated+covered<=n*yes+n*total
    }),
    decreases rows.len(),
{
    let i=envelope(start,stages);support(start,stages,i.low);
    let n=(i.high-i.low+1) as nat;let v=line(i.low,n,test);
    if rows.len()==0 {
        assert(0nat*v==0 && n*0nat==0) by(nonlinear_arith);
    } else {
        let (t,w)=rows[0];let rest=rows.drop_first();
        let inside_bit=if inside(i,t) {1nat} else {0};
        let bit=if test(t) {1nat} else {0};
        ticket(i.low,n,t,test);
        if inside(i,t) {support(start,stages,t);uniform_point(start,stages,t,test);}
        let y=weighted(rest,|t:nat| if test(t) {1nat} else {0});
        let c=weighted(rest,|t:nat| if inside(i,t) {1nat} else {0});
        let m=weighted(rest,|_:nat| 1nat);
        law(start,stages,rest,test);
        add_row(n,v,w,bit,inside_bit,y,c,m);
        assert(weighted(rows,|t:nat| if test(t) {1nat} else {0})==y+w*bit);
        assert(weighted(rows,|t:nat| if inside(i,t) {1nat} else {0})==c+w*inside_bit);
        assert(weighted(rows,|_:nat| 1nat)==m+w);
        assert(n*(y+w*bit)+(c+w*inside_bit)<=(m+w)*v+n*(m+w));
        assert((m+w)*v+(c+w*inside_bit)<=n*(y+w*bit)+n*(m+w));
    }
}

proof fn add_row(n:nat,v:nat,w:nat,bit:nat,b:nat,y:nat,c:nat,m:nat)
    requires n*bit+b<=v+n,v+b<=n*bit+n,n*y+c<=m*v+n*m,m*v+c<=n*y+n*m,
    ensures n*(y+w*bit)+c+w*b<=(m+w)*v+n*(m+w),
        (m+w)*v+c+w*b<=n*(y+w*bit)+n*(m+w),
{
    assert(w*(n*bit+b)<=w*(v+n) && w*(v+b)<=w*(n*bit+n)) by(nonlinear_arith)
        requires n*bit+b<=v+n,v+b<=n*bit+n;
    assert(n*(y+w*bit)+c+w*b==(n*y+c)+w*(n*bit+b) &&
        (m+w)*v+n*(m+w)==(m*v+n*m)+w*(v+n) &&
        (m+w)*v+c+w*b==(m*v+c)+w*(v+b) &&
        n*(y+w*bit)+n*(m+w)==(n*y+n*m)+w*(n*bit+n)) by(nonlinear_arith);
}
}
