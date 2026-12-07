//! Remove only the measured generation progress from each physical sweep interval.
use crate::{retired_epoch as ep,generate_instruction_count as gen,worker_instruction_count as worker,
    sidecar_instruction_count as gate,two_guest_retirement as scope,host_counter_partition::{self as pmu,sweeps}};
use crate::{instruction_count_game as game,retirement_calendar::raw::{self,stream},joint as j,
    receipt_time_profile as receipt};
use vstd::prelude::*;
#[path="service_generation_grants.rs"]
pub mod grants;
verus! {
pub open spec fn generator(c:ep::Component)->bool {
    c is Generate || c is Step || c is Reset
}
// Count remaining service instructions directly from run labels and invocation identity.
// A concurrent invocation is never silently removed.
pub open spec fn other(id:nat,v:ep::Invocation,r:Seq<ep::Run>)->nat decreases r.len() {
    if r.len()==0 {0} else {
        let x=r.last();other(id,v,r.drop_last())+
            if x.user_mode && x.task.domain==id &&
                !(x.task==v.task && x.worker_invocation==Some(v.number) && generator(x.component)) {x.n} else {0}
    }
}
pub open spec fn sub(reg:ep::Registry,r:Seq<ep::Run>)->nat {
    ep::amount(reg,r,Some(ep::Component::Generate))+ep::amount(reg,r,Some(ep::Component::Step))
        +ep::amount(reg,r,Some(ep::Component::Reset))
}
proof fn split(d:scope::Domains,h:scope::HostTree,roles:spec_fn(ep::Task)->scope::GuestRole,
    r:Seq<ep::Run>,v:ep::Invocation)
    requires scope::separated(d),v.task.domain==d.service,
        forall|i:int| 0<=i<r.len() && ep::included(scope::registry(d,h,roles),#[trigger] r[i])
            && generator(r[i].component) ==> r[i].task==v.task && r[i].worker_invocation==Some(v.number),
    ensures pmu::domain(d.service,r)==other(d.service,v,r)+sub(scope::registry(d,h,roles),r),
    decreases r.len(),
{
    if r.len()>0 {
        let pre=r.drop_last();assert forall|i:int| 0<=i<pre.len() implies #[trigger] pre[i]==r[i] by {}
        split(d,h,roles,pre,v);
        let x=r.last();assert(x==r[r.len()-1]);
    }
}
pub struct Arm {
    pub c:sweeps::Capture,pub v:ep::Capture,pub roles:spec_fn(ep::Task)->scope::GuestRole,
}
// Only the worker ordering and the three disjoint native generation classes
// need labels. Other components may remain unclassified.
pub open spec fn measured(reg:ep::Registry,v:ep::Capture)->bool {
    let g=v.cut.service;let s=v.cut.step;
    &&& v.worker_scope.is_some() && ep::ordered_worker(reg,v)
    &&& gen::count(g)==ep::amount(reg,v.runs,Some(ep::Component::Generate))
    &&& gen::decoder_steps(g,s)==ep::amount(reg,v.runs,Some(ep::Component::Step))
    &&& gen::resets(g,s)==ep::amount(reg,v.runs,Some(ep::Component::Reset))
}
pub proof fn from_windows(p:gate::Profile,reg:ep::Registry,v:ep::Capture)
    requires ep::matches_windows(p,reg,v),v.worker_scope.is_some(),
    ensures measured(reg,v),
{}
pub open spec fn valid(a:Arm)->bool {
    let c=a.c;let v=a.v;
    &&& sweeps::valid(c) && v.runs==c.runs.subrange(c.begin,c.end)
    &&& measured(scope::registry(c.d,c.h,a.roles),v)
}
pub open spec fn progress(v:ep::Capture)->nat {
    let g=v.cut.service;let s=v.cut.step;
    (worker::child_position(g.end,s.end)-worker::child_position(g.begin,s.begin)) as nat
}
pub open spec fn completed(v:ep::Capture)->bool {
    let w=v.cut.worker;let k=worker::call_position(w.control);
    worker::calls_generate(w.control) && worker::offset(w.control,w.begin)<k<worker::offset(w.control,w.end)
}
pub open spec fn rest(a:Arm)->nat {
    other(a.c.d.service,a.v.worker_scope.unwrap(),a.v.runs)+pmu::domain(a.c.d.recipient,a.v.runs)
}
pub proof fn one(a:Arm)
    requires valid(a),
    ensures sweeps::guests(a.c)==rest(a)+progress(a.v),
        completed(a.v) ==> progress(a.v)==2_015_148_178_841,
{
    let c=a.c;let v=a.v;let reg=scope::registry(c.d,c.h,a.roles);let inv=v.worker_scope.unwrap();
    worker::projected_window(v.cut.worker,v.cut.service,v.cut.step);
    worker::child_extents();
    assert(inv.task.domain==c.d.service);
    split(c.d,c.h,a.roles,v.runs,inv);
    gen::split_children(v.cut.service,v.cut.step);
}
pub proof fn pair(a:Arm,b:Arm)
    requires valid(a),valid(b),
    ensures ({
        let ha=sweeps::host_bounds(a.c);let hb=sweeps::host_bounds(b.c);
        let dt=sweeps::total(b.c).unwrap() as int-sweeps::total(a.c).unwrap() as int;
        let rem=rest(b) as int-rest(a) as int;
        let dg=progress(b.v) as int-progress(a.v) as int;
        &&& sweeps::total(a.c).is_some() && sweeps::total(b.c).is_some()
        &&& rem+hb.low as int-ha.high as int<=dt-dg<=rem+hb.high as int-ha.low as int
        &&& completed(a.v) && completed(b.v) ==> dg==0
    }),
{ one(a);one(b);sweeps::paired(a.c,b.c); }

pub struct Stop {pub arm:Arm,pub lower:nat,pub upper:nat}
pub open spec fn certificate(x:stream::Trace,end:int,s:Stop,reading:nat)->bool {
    let a=s.arm;let c=a.c;let g=progress(a.v);let h=sweeps::host_bounds(c);
    &&& valid(a) && c.d==x.d && c.h==x.host && c.runs==x.runs && c.begin==0 && c.end==end
    &&& s.lower<=rest(a)<=s.upper
    &&& x.opening+g+s.upper+h.high<=reading<=x.opening+g+s.lower+h.low
}
// Each reached history chooses a stop before seeing any later observations.
// There is no deduction from a subsequent completion back to an earlier cut.
pub open spec fn reached<M,R,A,T>(z:game::Model<M,R,A,T>,src:raw::Source<M,R,A,T>,x:stream::Trace,
    begin:int,ends:Seq<int>,stops:Seq<Stop>,s:game::State<M,R>,env:j::Env<game::Public,game::Request>,
    host:j::Host<game::Public,A>,h:j::History<game::Public>,t:Seq<(bool,T)>)->bool
    decreases t.len(),
{
    if t.len()==0 || env(h).is_none() {true} else {
        let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);let c=t[0];let end=ends[0];
        let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
        let reg=scope::registry(x.d,x.host,x.roles);let next=j::advance(raw::world(z,reg,src),host,s,h,cmd,c);
        &&& ends.len()>0 && stops.len()>0 && begin<=end<=x.runs.len()
        &&& src(s,cmd.0,a,c,p)==x.runs.subrange(begin,end)
        &&& certificate(x,end,stops[0],s.0.core.machine.1+game::public_cost(z.profile,p))
        &&& reached(z,src,x,end,ends.skip(1),stops.skip(1),next.0,env,host,h.push(next.1),t.skip(1))
    }
}
pub proof fn adaptive<M,R,A,T>(z:game::Model<M,R,A,T>,src:raw::Source<M,R,A,T>,x:stream::Trace,
    begin:int,ends:Seq<int>,stops:Seq<Stop>,s:game::State<M,R>,env:j::Env<game::Public,game::Request>,
    host:j::Host<game::Public,A>,h:j::History<game::Public>,t:Seq<(bool,T)>)
    requires reached(z,src,x,begin,ends,stops,s,env,host,h,t),
    ensures stream::matches(z,src,x,begin,ends,s,env,host,h,t),
        scope::separated(x.d) && 0<=begin<=x.runs.len() && stream::reading(x,begin)==Some(s.0.core.machine.1)
            && receipt::valid(s.0) ==> j::run(raw::world(z,scope::registry(x.d,x.host,x.roles),src),env,host,s,h,t)
                ==j::run(game::ideal(z),env,host,(receipt::corresponding(s.0),s.1),h,t),
    decreases t.len(),
{
    if t.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();let action=host(j::host_history(h),cmd.1);let c=t[0];let k=stops[0];
        let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,action,c.1).1.observation;
        let price=s.0.core.machine.1+game::public_cost(z.profile,p);
        one(k.arm);let g=progress(k.arm.v);
        stream::prefix(x,k.arm.c,g+k.lower,g+k.upper,(price-x.opening) as nat);
        let next=j::advance(raw::world(z,scope::registry(x.d,x.host,x.roles),src),host,s,h,cmd,c);
        adaptive(z,src,x,ends[0],ends.skip(1),stops.skip(1),next.0,env,host,h.push(next.1),t.skip(1));
    }
    if scope::separated(x.d) && 0<=begin<=x.runs.len() && stream::reading(x,begin)==Some(s.0.core.machine.1)
        && receipt::valid(s.0) {stream::stopped(z,src,x,begin,ends,s,env,host,h,t);}
}

// Even inside one native decoder step, adjacent stop coordinates differ by one.
pub proof fn partial_control()
    ensures ({
        let at=gen::Cursor::Round(0,gen::Phase::StepCall,gen::STEP_CALL as nat);
        worker::child_position(at,1)==1+worker::child_position(at,0)
    }),
{
    assert(gen::step_span(0)>=1) by(compute_only);
    gen::inside_step(0,0,1);
}
}
