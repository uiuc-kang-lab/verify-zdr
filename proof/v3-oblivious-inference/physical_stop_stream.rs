//! Reconstruct reached application cuts from cumulative counts on one physical run stream.
use super::*;
use crate::host_counter_partition::sweeps as pmu;
use vstd::prelude::*;
verus! {
pub struct Trace {
    pub d:scope::Domains,pub host:scope::HostTree,pub roles:spec_fn(epoch::Task)->scope::GuestRole,
    pub runs:Seq<epoch::Run>,pub opening:nat,
}
pub open spec fn count(x:Trace,end:int)->Option<nat> {
    scope::physical(x.d,x.host,x.runs.take(end))
}
pub open spec fn reading(x:Trace,end:int)->Option<nat> {
    match count(x,end) {Some(n)=>Some(x.opening+n),None=>None}
}
// A host sweep from the launch boundary and an independent bound on the
// combined guest work can certify one prefix, even if their shares vary.
pub proof fn prefix(x:Trace,c:pmu::Capture,lower:nat,upper:nat,price:nat)
    requires c.d==x.d,c.h==x.host,c.runs==x.runs,c.begin==0,pmu::valid(c),
        lower<=pmu::guests(c)<=upper,
        price<=lower+pmu::host_bounds(c).low,upper+pmu::host_bounds(c).high<=price,
    ensures count(x,c.end)==Some(price),reading(x,c.end)==Some(x.opening+price),
{
    assert(c.runs.subrange(0,c.end) =~= x.runs.take(c.end));
    pmu::physical(c.d,c.h,c.terminal,c.runs,c.begin,c.end,c.open,c.close);
}
pub open spec fn matches<M,R,A,T>(z:game::Model<M,R,A,T>,src:Source<M,R,A,T>,x:Trace,
    begin:int,ends:Seq<int>,s:game::State<M,R>,env:j::Env<game::Public,game::Request>,
    host:j::Host<game::Public,A>,h:j::History<game::Public>,tape:Seq<(bool,T)>)->bool
    decreases tape.len(),
{
    if tape.len()==0 || env(h).is_none() {true} else {
        let end=ends[0];let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);let c=tape[0];
        let plan=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
        let reg=scope::registry(x.d,x.host,x.roles);
        let next=j::advance(world(z,reg,src),host,s,h,cmd,c);
        &&& ends.len()>0 && begin<=end<=x.runs.len()
        &&& src(s,cmd.0,a,c,plan)==x.runs.subrange(begin,end)
        &&& reading(x,end)==Some(s.0.core.machine.1+game::public_cost(z.profile,plan))
        &&& matches(z,src,x,end,ends.skip(1),next.0,env,host,h.push(next.1),tape.skip(1))
    }
}
pub proof fn stopped<M,R,A,T>(z:game::Model<M,R,A,T>,src:Source<M,R,A,T>,x:Trace,
    begin:int,ends:Seq<int>,s:game::State<M,R>,env:j::Env<game::Public,game::Request>,
    host:j::Host<game::Public,A>,h:j::History<game::Public>,tape:Seq<(bool,T)>)
    requires scope::separated(x.d),0<=begin<=x.runs.len(),reading(x,begin)==Some(s.0.core.machine.1),
        receipt::valid(s.0),matches(z,src,x,begin,ends,s,env,host,h,tape),
    ensures j::run(world(z,scope::registry(x.d,x.host,x.roles),src),env,host,s,h,tape)==
        j::run(game::ideal(z),env,host,(receipt::corresponding(s.0),s.1),h,tape),
    decreases tape.len(),
{
    if tape.len()>0 && env(h).is_some() {
        let end=ends[0];let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);let c=tape[0];
        let plan=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
        let reg=scope::registry(x.d,x.host,x.roles);
        let pre=x.runs.take(begin);let slice=x.runs.subrange(begin,end);
        assert(x.runs.take(end) =~= pre+slice);
        scope::whole_cut(x.d,x.host,x.roles,pre);
        scope::whole_cut(x.d,x.host,x.roles,x.runs.take(end));
        epoch::joined(reg,pre,slice,None);
        assert(epoch::amount(reg,slice,None)==game::public_cost(z.profile,plan));
        receipt::one_step(game::metered(z.plan,|p|game::public_cost(z.profile,p)),game::receiver(z.arrival),
            qwen::evaluator(z.weights),z.done,z.address,s.0,cmd.0.0,a,c);
        let next=j::advance(world(z,reg,src),host,s,h,cmd,c);
        stopped(z,src,x,end,ends.skip(1),next.0,env,host,h.push(next.1),tape.skip(1));
    }
}
}
