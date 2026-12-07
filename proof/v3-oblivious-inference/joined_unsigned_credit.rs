//! Native generator retirement from events already present at an arbitrary cut.
use super::{after,begin,bounded,cut::{Event,Phase,State},end,observed,ordinal,Point};
use vstd::prelude::*;
verus! {
pub open spec fn seen(e:Seq<Event>,j:nat,v:Event)->bool decreases j {
    j>0 && (e[j as int-1]==v || seen(e,(j-1) as nat,v))
}
pub open spec fn residual(e:Seq<Event>,lo:nat,hi:nat)->nat decreases hi-lo {
    if lo>=hi {0} else {residual(e,lo,(hi-1) as nat)+match e[hi as int-1] {Event::Other(n)=>n,_=>0}}
}
pub open spec fn start(s:Seq<State>,p:Seq<Point>)->bool {
    s[0].phase==Phase::Before && s[0].model==0 && p[0]==begin()
}
// Track authentication, call entry, ordinary return and skip independently.
// In particular, a service worker can terminate after taking the skip path.
pub proof fn classify(s:Seq<State>,e:Seq<Event>,p:Seq<Point>,j:nat)
    requires observed(s,e,p),start(s,p),j<=e.len(),
    ensures ({
        let ph=s[j as int].phase;let pt=p[j as int];
        let job=seen(e,j,Event::AuthenticatedJob);let call=seen(e,j,Event::BeginGenerate);
        let ret=seen(e,j,Event::EndGenerate);let skip=seen(e,j,Event::Skip);
        &&& job==(!matches!(ph,Phase::Before|Phase::Open))
        &&& call==(ph==Phase::Running || ret)
        &&& after(ph)==(ret || skip)
        &&& !(call && skip)
        &&& !call ==> pt==begin()
        &&& ret ==> pt==end()
        &&& s[j as int].model==ordinal(pt)<=2_015_148_178_841
    }),
    decreases j,
{
    if j>0 {
        let i=j as int-1;classify(s,e,p,i as nat);
        assert(super::cut::step(s[i],e[i],s[i+1]));
        assert(super::native(p[i],e[i],p[i+1]));
        match e[i] {
            Event::GenerateRun(_)|Event::Other(_)|Event::Open|Event::Sign=>{},
            _=>{match s[i].phase {_=>{}}}
        }
    }
    bounded(s,e,p,j);
}

pub proof fn interval(s:Seq<State>,e:Seq<Event>,p:Seq<Point>,lo:nat,hi:nat)
    requires observed(s,e,p),start(s,p),lo<=hi<=e.len(),
    ensures ({
        let a=s[lo as int];let b=s[hi as int];let before=seen(e,lo,Event::BeginGenerate);
        let completed=seen(e,hi,Event::EndGenerate);let skip=seen(e,hi,Event::Skip);
        &&& a.model<=b.model && b.model==ordinal(p[hi as int]) && a.model==ordinal(p[lo as int])
        &&& b.all+a.model==a.all+b.model+residual(e,lo,hi)
        &&& (!seen(e,hi,Event::AuthenticatedJob) || !seen(e,hi,Event::BeginGenerate) || skip) ==> b.model==0
        &&& completed ==> b.model==2_015_148_178_841
        &&& !before && completed ==> b.all==a.all+2_015_148_178_841+residual(e,lo,hi)
        &&& (seen(e,lo,Event::EndGenerate) || skip) ==> b.all==a.all+residual(e,lo,hi)
    }),
    decreases hi-lo,
{
    classify(s,e,p,lo);classify(s,e,p,hi);
    assert(ordinal(begin())==0 && ordinal(end())==2_015_148_178_841) by(compute_only);
    if hi>lo {
        let i=hi as int-1;
        interval(s,e,p,lo,i as nat);
        assert(super::cut::step(s[i],e[i],s[i+1]));
        match e[i] {Event::Other(_)|Event::GenerateRun(_)|Event::Open|Event::Sign=>{},_=>{match s[i].phase {_=>{}}}}
    }
}
// A worker that terminated and joined can have consumed zero generator work.
pub proof fn skipped_worker()
    ensures exists|s:Seq<State>,e:Seq<Event>,p:Seq<Point>| #[trigger] observed(s,e,p)
        && start(s,p) && s.last().phase==Phase::Joined && s.last().model==0
        && seen(e,e.len(),Event::AuthenticatedJob) && seen(e,e.len(),Event::Skip)
        && !seen(e,e.len(),Event::EndGenerate),
{
    let init=State{phase:Phase::Before,all:0,open:0,model:0,sign:0};
    let e=seq![Event::Open,Event::AuthenticatedJob,Event::Skip,Event::Terminate,Event::Join];
    let s=seq![init,State{phase:Phase::Open,..init},State{phase:Phase::Queued,..init},
        State{phase:Phase::Returned,..init},State{phase:Phase::Terminated,..init},State{phase:Phase::Joined,..init}];
    let p=Seq::new(6,|_:int|begin());
    assert forall|i:int| 0<=i<5 implies #[trigger] super::cut::step(s[i],e[i],s[i+1]) by {
        if i==0 {} else if i==1 {} else if i==2 {} else if i==3 {} else {}
    }
    assert forall|i:int| 0<=i<5 implies #[trigger] super::native(p[i],e[i],p[i+1]) by {
        if i==0 {} else if i==1 {} else if i==2 {} else if i==3 {} else {}
    }
    reveal_with_fuel(seen,6);
    assert(observed(s,e,p));
}

}
