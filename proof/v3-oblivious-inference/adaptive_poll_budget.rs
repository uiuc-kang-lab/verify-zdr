//! Optimal finite-budget adaptive tests of two persistent recipient pipe flags.
use crate::buffered_publication::on_grid;
use crate::read_private_prefix::{released_by,StageCuts,StageFlags};
use crate::read_risk::{sum,event_mass};
use vstd::prelude::*;

verus! {
pub open spec fn flags(c:StageCuts,t:int)->StageFlags {
    (released_by(c.0,t),released_by(c.1,t))
}
pub type Law=spec_fn(nat)->real;
pub type Atoms=spec_fn(nat)->StageCuts;
pub open spec fn restrict(w:Law,c:Atoms,t:int,f:StageFlags)->Law {
    |i:nat|if flags(c(i),t)==f {w(i)} else {0real}
}
pub open spec fn four(v:spec_fn(StageFlags)->real)->real {
    v((false,false))+v((false,true))+v((true,false))+v((true,true))
}
pub enum Plan {
    Accept, Reject, Skip(Box<Plan>), Poll(Box<Plan>,Box<Plan>,Box<Plan>,Box<Plan>)
}
pub open spec fn child(p:Plan,f:StageFlags)->Plan recommends p is Poll {
    match p {
        Plan::Poll(a,b,c,d)=>match f {
            (false,false)=>*a,(false,true)=>*b,(true,false)=>*c,(true,true)=>*d,
        },
        _=>Plan::Reject,
    }
}
pub open spec fn accepts(p:Plan,c:StageCuts,g:Seq<int>,k:nat)->bool decreases g.len() {
    match p {
        Plan::Accept=>true,Plan::Reject=>false,
        Plan::Skip(rest)=>g.len()>0 && accepts(*rest,c,g.drop_first(),k),
        _=>g.len()>0 && k>0 && accepts(child(p,flags(c,g[0])),c,g.drop_first(),(k-1) as nat),
    }
}
pub open spec fn score(n:nat,w:Law,c:Atoms,g:Seq<int>,k:nat,p:Plan)->real {
    event_mass(n,w,|i:nat|accepts(p,c(i),g,k))
}
pub proof fn partition_poll(n:nat,w:Law,c:Atoms,g:Seq<int>,k:nat,p:Plan)
    requires g.len()>0,k>0,p is Poll,
    ensures score(n,w,c,g,k,p)==four(|f:StageFlags|
        score(n,restrict(w,c,g[0],f),c,g.drop_first(),(k-1) as nat,child(p,f))),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;partition_poll(i,w,c,g,k,p);
        let f=flags(c(i),g[0]);
        if f.0 {if f.1 {assert(f==(true,true));} else {assert(f==(true,false));}}
        else {if f.1 {assert(f==(false,true));} else {assert(f==(false,false));}}
    }
}
pub open spec fn stop_value(n:nat,w:Law)->real {
    if sum(n,w)>0real {sum(n,w)} else {0real}
}
pub open spec fn optimum(n:nat,w:Law,c:Atoms,g:Seq<int>,k:nat)->real decreases g.len() {
    if g.len()==0 || k==0 {stop_value(n,w)} else {
        let skip=optimum(n,w,c,g.drop_first(),k);
        let query=four(|f:StageFlags|optimum(n,restrict(w,c,g[0],f),c,g.drop_first(),(k-1) as nat));
        if skip>=query {skip} else {query}
    }
}
pub proof fn stop_available(n:nat,w:Law,c:Atoms,g:Seq<int>,k:nat)
    ensures optimum(n,w,c,g,k)>=stop_value(n,w),
    decreases g.len(),
{
    if g.len()>0 && k>0 {stop_available(n,w,c,g.drop_first(),k);}
}
pub proof fn constant_score(n:nat,w:Law,c:Atoms,g:Seq<int>,k:nat,p:Plan)
    requires p is Accept || p is Reject || (g.len()==0 && !(p is Accept)) || (k==0 && p is Poll),
    ensures score(n,w,c,g,k,p)==if p is Accept {sum(n,w)} else {0real},
    decreases n,
{if n>0 {constant_score((n-1) as nat,w,c,g,k,p);}}
pub proof fn upper(n:nat,w:Law,c:Atoms,g:Seq<int>,k:nat,p:Plan)
    ensures score(n,w,c,g,k,p)<=optimum(n,w,c,g,k),
    decreases g.len(),
{
    stop_available(n,w,c,g,k);
    if g.len()==0 || p is Accept || p is Reject || (k==0 && p is Poll) {
        constant_score(n,w,c,g,k,p);
        assert(score(n,w,c,g,k,p)<=stop_value(n,w));
    } else if let Plan::Skip(rest)=p {
        upper(n,w,c,g.drop_first(),k,*rest);
        assert((|i:nat|accepts(p,c(i),g,k)) =~= (|i:nat|accepts(*rest,c(i),g.drop_first(),k)));
        assert(score(n,w,c,g,k,p)==score(n,w,c,g.drop_first(),k,*rest));
        assert(optimum(n,w,c,g.drop_first(),k)<=optimum(n,w,c,g,k)) by {reveal_with_fuel(optimum,2);}
    } else {
        partition_poll(n,w,c,g,k,p);
        assert forall|f:StageFlags| score(n,restrict(w,c,g[0],f),c,g.drop_first(),(k-1) as nat,child(p,f))
            <= #[trigger] optimum(n,restrict(w,c,g[0],f),c,g.drop_first(),(k-1) as nat) by {
            upper(n,restrict(w,c,g[0],f),c,g.drop_first(),(k-1) as nat,child(p,f));
        }
        let query=four(|f:StageFlags|optimum(n,restrict(w,c,g[0],f),c,g.drop_first(),(k-1) as nat));
        assert(score(n,w,c,g,k,p)<=query);
        assert(query<=optimum(n,w,c,g,k));
    }
}
pub open spec fn best_plan(n:nat,w:Law,c:Atoms,g:Seq<int>,k:nat)->Plan decreases g.len() {
    if g.len()==0 || k==0 {
        if sum(n,w)>0real {Plan::Accept} else {Plan::Reject}
    } else {
        let tail=g.drop_first();let next=(k-1) as nat;
        let query=four(|f:StageFlags|optimum(n,restrict(w,c,g[0],f),c,tail,next));
        if optimum(n,w,c,tail,k)>=query {Plan::Skip(Box::new(best_plan(n,w,c,tail,k)))}
        else {
            let branch=|f:StageFlags|Box::new(best_plan(n,restrict(w,c,g[0],f),c,tail,next));
            Plan::Poll(branch((false,false)),branch((false,true)),branch((true,false)),branch((true,true)))
        }
    }
}
pub proof fn attained(n:nat,w:Law,c:Atoms,g:Seq<int>,k:nat)
    ensures score(n,w,c,g,k,best_plan(n,w,c,g,k))==optimum(n,w,c,g,k),
    decreases g.len(),
{
    let p=best_plan(n,w,c,g,k);
    if g.len()==0 || k==0 {constant_score(n,w,c,g,k,p);} else {
        let tail=g.drop_first();let next=(k-1) as nat;
        let query=four(|f:StageFlags|optimum(n,restrict(w,c,g[0],f),c,tail,next));
        if optimum(n,w,c,tail,k)>=query {
            let q=best_plan(n,w,c,tail,k);
            attained(n,w,c,tail,k);
            assert((|i:nat|accepts(p,c(i),g,k)) =~= (|i:nat|accepts(q,c(i),tail,k)));
        } else {
            partition_poll(n,w,c,g,k,p);
            assert forall|f:StageFlags| score(n,restrict(w,c,g[0],f),c,tail,next,child(p,f))
                == #[trigger] optimum(n,restrict(w,c,g[0],f),c,tail,next) by {
                let sub=restrict(w,c,g[0],f);
                if f.0 {if f.1 {assert(f==(true,true));} else {assert(f==(true,false));}}
                else {if f.1 {assert(f==(false,true));} else {assert(f==(false,false));}}
                assert(child(p,f)==best_plan(n,sub,c,tail,next));
                attained(n,sub,c,tail,next);
            }
        }
    }
}
// Event times need not be rounded. A probe before every support time has
// the same flags in every arm; elsewhere the last reached support time
// determines both flags, independently of the distance to the next event.
pub proof fn between_events(c:StageCuts,support:Seq<int>,t:int,last:Option<int>)
    requires on_grid(c.0,support),on_grid(c.1,support),
        last matches Some(x) ==> x<=t,
        forall|i:int|0<=i<support.len() && #[trigger] support[i]<=t ==> (last matches Some(x) && support[i]<=x),
    ensures flags(c,t)==match last {Some(x)=>flags(c,x),None=>(false,false)},
{
    if let Some(x)=c.0 {assert(support.contains(x));}
    if let Some(x)=c.1 {assert(support.contains(x));}
}
}

verus! {
// Complement even a stopped or out-of-budget plan; an unavailable poll
// was defined to reject. This turns the maximized signed gap into the
// usual absolute distinguishing advantage for normalized arms.
pub open spec fn complement(p:Plan,g:Seq<int>,k:nat)->Plan decreases g.len() {
    if p is Accept {Plan::Reject}
    else if g.len()==0 || p is Reject || (k==0 && p is Poll) {Plan::Accept}
    else if let Plan::Skip(rest)=p {Plan::Skip(Box::new(complement(*rest,g.drop_first(),k)))}
    else {
        let branch=|f:StageFlags|Box::new(complement(child(p,f),g.drop_first(),(k-1) as nat));
        Plan::Poll(branch((false,false)),branch((false,true)),branch((true,false)),branch((true,true)))
    }
}
pub proof fn opposite(p:Plan,c:StageCuts,g:Seq<int>,k:nat)
    ensures accepts(complement(p,g,k),c,g,k)!=accepts(p,c,g,k),
    decreases g.len(),
{
    if g.len()>0 && !(p is Accept) && !(p is Reject) {
        if let Plan::Skip(rest)=p {opposite(*rest,c,g.drop_first(),k);}
        else if k>0 {
            let f=flags(c,g[0]);
            if f.0 {if f.1 {assert(f==(true,true));} else {assert(f==(true,false));}}
            else {if f.1 {assert(f==(false,true));} else {assert(f==(false,false));}}
            opposite(child(p,f),c,g.drop_first(),(k-1) as nat);
        }
    }
}
pub proof fn arm_difference(n:nat,l:Law,r:Law,c:Atoms,g:Seq<int>,k:nat,p:Plan)
    ensures ({
        let w=|i:nat|l(i)-r(i);
        &&& score(n,w,c,g,k,p)==score(n,l,c,g,k,p)-score(n,r,c,g,k,p)
        &&& score(n,w,c,g,k,complement(p,g,k))+score(n,w,c,g,k,p)==sum(n,l)-sum(n,r)
    }),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;arm_difference(i,l,r,c,g,k,p);opposite(p,c(i),g,k);
    }
}
pub proof fn exact_advantage(n:nat,l:Law,r:Law,c:Atoms,g:Seq<int>,k:nat,p:Plan)
    requires sum(n,l)==1real,sum(n,r)==1real,
    ensures ({
        let w=|i:nat|l(i)-r(i);
        let v=optimum(n,w,c,g,k);let best=best_plan(n,w,c,g,k);
        let gap=score(n,l,c,g,k,p)-score(n,r,c,g,k,p);
        &&& -v<=gap<=v
        &&& score(n,l,c,g,k,best)-score(n,r,c,g,k,best)==v
    }),
{
    let w=|i:nat|l(i)-r(i);
    upper(n,w,c,g,k,p);upper(n,w,c,g,k,complement(p,g,k));
    arm_difference(n,l,r,c,g,k,p);
    attained(n,w,c,g,k);arm_difference(n,l,r,c,g,k,best_plan(n,w,c,g,k));
}
}

verus! {
// An observation path gives one open lower and one closed upper bound
// for each event. A missing upper bound includes a never-observed event.
pub struct Interval {pub after:Option<int>,pub by:Option<int>}
pub type Rect=(Interval,Interval);
pub open spec fn inside(t:Option<int>,i:Interval)->bool {
    (match i.after {Some(a)=>!released_by(t,a),None=>true})
    && (match i.by {Some(b)=>released_by(t,b),None=>true})
}
pub open spec fn member(c:StageCuts,r:Rect)->bool {inside(c.0,r.0) && inside(c.1,r.1)}
pub open spec fn narrow(i:Interval,t:int,seen:bool)->Interval {
    if seen {
        Interval{by:Some(match i.by {Some(b) if b<t=>b,_=>t}),..i}
    } else {
        Interval{after:Some(match i.after {Some(a) if a>t=>a,_=>t}),..i}
    }
}
pub open spec fn next_rect(r:Rect,t:int,f:StageFlags)->Rect {
    (narrow(r.0,t,f.0),narrow(r.1,t,f.1))
}
pub proof fn rectangle_step(c:StageCuts,r:Rect,t:int,f:StageFlags)
    ensures member(c,next_rect(r,t,f))==(member(c,r) && flags(c,t)==f),
{}
pub open spec fn rect_weight(w:Law,c:Atoms,r:Rect)->Law {
    |i:nat|if member(c(i),r) {w(i)} else {0real}
}
pub proof fn restrict_rect(w:Law,c:Atoms,r:Rect,t:int,f:StageFlags)
    ensures restrict(rect_weight(w,c,r),c,t,f) =~= rect_weight(w,c,next_rect(r,t,f)),
{
    assert forall|i:nat| #[trigger] restrict(rect_weight(w,c,r),c,t,f)(i)==
        rect_weight(w,c,next_rect(r,t,f))(i) by {rectangle_step(c(i),r,t,f);}
}
// Count leaves that can still carry mass. With both flags initially false,
// k chronological polls yield at most (k+1)^2 distinct paths.
pub open spec fn leaf_cap(k:nat,f:StageFlags)->nat {
    (if f.0 {1nat} else {k+1})*(if f.1 {1nat} else {k+1})
}
pub open spec fn possible(prev:StageFlags,next:StageFlags)->bool {
    (!prev.0 || next.0) && (!prev.1 || next.1)
}
pub proof fn leaf_split(k:nat,prev:StageFlags)
    requires k>0,
    ensures ({
        let tail=(k-1) as nat;
        let n=|f:StageFlags|if possible(prev,f) {leaf_cap(tail,f)} else {0nat};
        n((false,false))+n((false,true))+n((true,false))+n((true,true))==leaf_cap(k,prev)
    }),
{
    assert((k+1)*(k+1)==k*k+2*k+1) by(nonlinear_arith);
}
}

verus! {
pub open spec fn chronological(g:Seq<int>)->bool {
    forall|i:int,j:int|0<=i<j<g.len() ==> #[trigger] g[i]<=#[trigger] g[j]
}
pub open spec fn reachable(n:nat,c:Atoms,r:Rect,g:Seq<int>,prev:StageFlags)->bool {
    forall|i:nat,j:int|i<n && 0<=j<g.len() && member(#[trigger] c(i),r)
        ==> possible(prev,flags(c(i),#[trigger] g[j]))
}
pub open spec fn rect_error(n:nat,w:Law,c:Atoms,d:real)->bool {
    forall|r:Rect| -d<=#[trigger] sum(n,rect_weight(w,c,r))<=d
}
pub open spec fn centered(n:nat,w:Law,c:Atoms,g:Seq<int>,k:nat,p:Plan)->real {
    2real*score(n,w,c,g,k,p)-sum(n,w)
}
pub proof fn partition_weight(n:nat,w:Law,c:Atoms,t:int)
    ensures sum(n,w)==four(|f:StageFlags|sum(n,restrict(w,c,t,f))),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;partition_weight(i,w,c,t);
        let f=flags(c(i),t);
        if f.0 {if f.1 {assert(f==(true,true));} else {assert(f==(true,false));}}
        else {if f.1 {assert(f==(false,true));} else {assert(f==(false,false));}}
    }
}
pub proof fn no_mass(n:nat,w:Law,c:Atoms,g:Seq<int>,k:nat,p:Plan)
    requires forall|i:nat| i<n ==> #[trigger] w(i)==0real,
    ensures score(n,w,c,g,k,p)==0real && sum(n,w)==0real,
    decreases n,
{if n>0 {no_mass((n-1) as nat,w,c,g,k,p);}}

// d bounds the unnormalized probability difference on any rectangle of
// event times. The caller need not give a coupling or a clock strategy law.
pub proof fn rect_strategy_bound(n:nat,w:Law,c:Atoms,r:Rect,g:Seq<int>,k:nat,prev:StageFlags,p:Plan,d:real)
    requires d>=0real,rect_error(n,w,c,d),chronological(g),reachable(n,c,r,g,prev),
    ensures centered(n,rect_weight(w,c,r),c,g,k,p)<= (leaf_cap(k,prev) as real)*d,
    decreases g.len(),
{
    let v=rect_weight(w,c,r);
    if g.len()==0 || p is Accept || p is Reject || (k==0 && p is Poll) {
        constant_score(n,v,c,g,k,p);
        assert(-d<=sum(n,v)<=d);
        assert(leaf_cap(k,prev)>=1) by(nonlinear_arith)
            requires (if prev.0 {1nat} else {k+1})>=1,(if prev.1 {1nat} else {k+1})>=1;
        assert(d<=(leaf_cap(k,prev) as real)*d) by(nonlinear_arith)
            requires d>=0real,leaf_cap(k,prev)>=1;
    } else {
        let tail=g.drop_first();
        assert forall|i:int,j:int|0<=i<j<tail.len() implies #[trigger] tail[i]<=#[trigger] tail[j]
            by {assert(tail[i]==g[i+1] && tail[j]==g[j+1]);}
        if let Plan::Skip(rest)=p {
            assert forall|i:nat,j:int| i<n && 0<=j<tail.len() && member(#[trigger] c(i),r)
                implies possible(prev,flags(c(i),#[trigger] tail[j])) by {assert(tail[j]==g[j+1]);}
            rect_strategy_bound(n,w,c,r,tail,k,prev,*rest,d);
            assert((|i:nat|accepts(p,c(i),g,k)) =~= (|i:nat|accepts(*rest,c(i),tail,k)));
        } else {
            let t=g[0];let next=(k-1) as nat;
            let val=|f:StageFlags|centered(n,restrict(v,c,t,f),c,tail,next,child(p,f));
            let cap=|f:StageFlags|if possible(prev,f) {leaf_cap(next,f)} else {0nat};
            partition_poll(n,v,c,g,k,p);partition_weight(n,v,c,t);
            assert(centered(n,v,c,g,k,p)==four(val));
            assert forall|f:StageFlags| #[trigger] val(f)<=(cap(f) as real)*d by {
                let sub=next_rect(r,t,f);restrict_rect(w,c,r,t,f);
                if possible(prev,f) {
                    assert forall|i:nat,j:int|i<n && 0<=j<tail.len() && member(#[trigger] c(i),sub)
                        implies possible(f,flags(c(i),#[trigger] tail[j])) by {
                        rectangle_step(c(i),r,t,f);assert(tail[j]==g[j+1] && g[0]<=g[j+1]);
                    }
                    rect_strategy_bound(n,w,c,sub,tail,next,f,child(p,f),d);
                    assert(val(f)==centered(n,rect_weight(w,c,sub),c,tail,next,child(p,f)));
                    assert(cap(f)==leaf_cap(next,f));
                    assert(val(f)<=(cap(f) as real)*d);
                } else {
                    assert forall|i:nat| i<n implies #[trigger] restrict(v,c,t,f)(i)==0real by {
                        if member(c(i),r) {assert(possible(prev,flags(c(i),g[0])));}
                    }
                    no_mass(n,restrict(v,c,t,f),c,tail,next,child(p,f));
                    assert(val(f)==0real && cap(f)==0nat);
                    assert((0real)*d==0real) by(nonlinear_arith);
                    assert(val(f)<=(cap(f) as real)*d);
                }
            }
            leaf_split(k,prev);
            let a=cap((false,false)) as real;let b=cap((false,true)) as real;
            let x=cap((true,false)) as real;let y=cap((true,true)) as real;
            assert(a*d+b*d+x*d+y*d==(a+b+x+y)*d) by(nonlinear_arith);
        }
    }
}
pub proof fn rectangular_advantage(n:nat,l:Law,r:Law,c:Atoms,g:Seq<int>,k:nat,d:real)
    requires sum(n,l)==1real,sum(n,r)==1real,chronological(g),d>=0real,
        rect_error(n,|i:nat|l(i)-r(i),c,d),
    ensures 2real*optimum(n,|i:nat|l(i)-r(i),c,g,k)<=(((k+1)*(k+1)) as real)*d,
{
    let w=|i:nat|l(i)-r(i);let p=best_plan(n,w,c,g,k);
    let all=Interval{after:None,by:None};let root=(all,all);
    assert(rect_weight(w,c,root) =~= w);
    rect_strategy_bound(n,w,c,root,g,k,(false,false),p,d);
    attained(n,w,c,g,k);arm_difference(n,l,r,c,g,k,p);
    arm_difference(n,l,r,c,g,k,Plan::Accept);
    constant_score(n,w,c,g,k,Plan::Accept);
    constant_score(n,l,c,g,k,Plan::Accept);constant_score(n,r,c,g,k,Plan::Accept);
}
}
