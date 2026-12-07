//! Direct instruction-count observation of the complete enrolled run sequence.
use crate::{instruction_count_game as game, isolated_qwen as qwen, joint as j,
    receipt_time_profile as receipt, retired_epoch as epoch, retirement_budget as budget};
use crate::two_guest_retirement as scope;
use super::{after, Calendar, checked, conservation, covered, flatten, forecast, lower_forecast,
    PrivateCalendar, quotas, Witness};
#[path="physical_stop_stream.rs"]
pub mod stream;
#[path="public_host_retirement.rs"]
pub mod host;
use vstd::prelude::*;

verus! {

pub type Source<M,R,A,T>=spec_fn(game::State<M,R>,game::Request,A,(bool,T),game::Charge)->Seq<epoch::Run>;

pub open spec fn world<M,R,A,T>(z:game::Model<M,R,A,T>,reg:epoch::Registry,src:Source<M,R,A,T>)
    ->j::World<game::State<M,R>,(bool,T),game::Public,game::Request,A> {
    |s:game::State<M,R>,u:game::Request,a:A,c:(bool,T)|{
        let cost=|p:game::Charge|epoch::amount(reg,src(s,u,a,c,p),None);
        receipt::sealed_recipient(receipt::real(game::metered(z.plan,cost),game::receiver(z.arrival),
            qwen::evaluator(z.weights),z.done,z.address),z.address,|b|crate::sealed_reader::text(b))(s,u,a,c)
    }
}

pub proof fn observed<M,R,A,T>(z:game::Model<M,R,A,T>,reg:epoch::Registry,src:Source<M,R,A,T>,
    s:game::State<M,R>,u:game::Request,a:A,c:(bool,T))
    ensures ({
        let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
        world(z,reg,src)(s,u,a,c).1.0.0==s.0.core.machine.1+epoch::amount(reg,src(s,u,a,c,p),None)
    }),
{}

// A producer may supply just the lifetime, execution mode and count. The tag
// value used to embed this run is immaterial to the aggregate observer.
pub struct Record {pub task:epoch::Task,pub user_mode:bool,pub instructions:nat}
pub open spec fn embed(records:Seq<Record>)->Seq<epoch::Run> {
    records.map(|_,x:Record|epoch::Run{task:x.task,user_mode:x.user_mode,n:x.instructions,
        helper_return:None,worker_invocation:None,component:epoch::Component::Residual})
}
pub open spec fn records(r:Seq<epoch::Run>)->Seq<Record> {
    r.map(|_,x:epoch::Run|Record{task:x.task,user_mode:x.user_mode,instructions:x.n})
}
pub proof fn erasing_labels(reg:epoch::Registry,r:Seq<epoch::Run>)
    ensures epoch::amount(reg,embed(records(r)),None)==epoch::amount(reg,r,None),
    decreases r.len(),
{
    if r.len()>0 {
        assert(embed(records(r)).drop_last() =~= embed(records(r.drop_last())));
        assert(embed(records(r)).last()==embed(records(r))[r.len()-1]);
        assert(r.last()==r[r.len()-1]);
        erasing_labels(reg,r.drop_last());
    }
}

pub proof fn domains<M,R,A,T>(z:game::Model<M,R,A,T>,d:scope::Domains,h:scope::HostTree,
    role:spec_fn(epoch::Task)->scope::GuestRole,src:Source<M,R,A,T>,s:game::State<M,R>,
    u:game::Request,a:A,c:(bool,T))
    requires scope::separated(d),
    ensures ({
        let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
        let r=src(s,u,a,c,p);let x=world(z,scope::registry(d,h,role),src)(s,u,a,c);
        &&& scope::resolved(d,h,r)==scope::physical(d,h,r).is_some()
        &&& scope::resolved(d,h,r) ==> x.1.0.0==s.0.core.machine.1+scope::physical(d,h,r).unwrap()
    }),
{
    let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
    scope::whole_cut(d,h,role,src(s,u,a,c,p));
    observed(z,scope::registry(d,h,role),src,s,u,a,c);
}

// The existing native stage proofs remain usable when they are available.
// Agreement here includes the successor state, receipt observation and private output.
pub proof fn agrees_with_windows<M,R,A,T>(z:game::Model<M,R,A,T>,reg:epoch::Registry,src:epoch::Source<M,R,A,T>,
    s:game::State<M,R>,u:game::Request,a:A,c:(bool,T))
    requires ({
        let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
        epoch::matches_windows(z.profile,reg,src(s,u,a,c,p))
    }),
    ensures world(z,reg,|ss,uu,aa,cc,p|src(ss,uu,aa,cc,p).runs)(s,u,a,c)
        ==game::native(epoch::model(z,reg,src))(s,u,a,c),
{
    epoch::observed(z,reg,src,s,u,a,c);
}

// A new thread can be enrolled between host actions. Registration starts it
// with zero balance; a later checked release grants actual runnable work.
pub type Enrollment<M,R,A,T>=spec_fn(game::State<M,R>,game::Request,A,(bool,T),game::Charge)->budget::Roster;
pub open spec fn opening(cap:Seq<nat>,r:budget::Roster)->Seq<nat> {
    cap+Seq::new((r.tasks.len()-cap.len()) as nat,|_:int|0nat)
}
pub open spec fn extends(old:budget::Roster,next:budget::Roster,cap:Seq<nat>)->bool {
    &&& old.tasks.len()<=next.tasks.len()
    &&& old.tasks==next.tasks.take(old.tasks.len() as int)
    &&& budget::canonical(next,opening(cap,next))
}
proof fn zero_extension(cap:Seq<nat>,n:nat)
    ensures budget::available(cap+Seq::new(n,|_:int|0nat))==budget::available(cap),
    decreases n,
{
    let added=Seq::new(n,|_:int|0nat);
    if n>0 {
        assert((cap+added).drop_last() =~= cap+Seq::new((n-1) as nat,|_:int|0nat));
        assert((cap+added).last()==added[n-1]);
        zero_extension(cap,(n-1) as nat);
    } else {assert(cap+added =~= cap);}
}
pub proof fn registration(old:budget::Roster,next:budget::Roster,cap:Seq<nat>)
    requires budget::canonical(old,cap),extends(old,next,cap),
    ensures budget::available(opening(cap,next))==budget::available(cap),
        forall|i:int| 0<=i<cap.len() ==> #[trigger] opening(cap,next)[i]==cap[i]
            && next.tasks[i]==old.tasks[i] && (next.slot)(old.tasks[i])==i,
        forall|i:int| cap.len()<=i<next.tasks.len() ==> #[trigger] opening(cap,next)[i]==0,
{
    zero_extension(cap,(next.tasks.len()-cap.len()) as nat);
    assert forall|i:int| 0<=i<cap.len() implies #[trigger] opening(cap,next)[i]==cap[i]
        && next.tasks[i]==old.tasks[i] && (next.slot)(old.tasks[i])==i by {
        assert(next.tasks.take(old.tasks.len() as int)[i]==next.tasks[i]);
        assert((next.slot)(next.tasks[i])==i);
    }
}

pub proof fn first_worker(parent:epoch::Task,child:epoch::Task)
    requires parent!=child,
    ensures ({
        let old=budget::decoder_roster(parent);
        let next=budget::Roster{tasks:seq![parent,child],slot:|t:epoch::Task|if t==child {1int} else {0int}};
        let reg:epoch::Registry=|_|epoch::Role::Client;
        let cap=opening(seq![2nat],next);
        let r=embed(seq![Record{task:child,user_mode:true,instructions:1}]);
        let slot=super::Slot{releases:seq![1nat],quantum:1};
        let batch=super::Batch{owners:seq![1int],runs:r};
        &&& extends(old,next,seq![2nat]) && cap==seq![2nat,0nat]
        &&& !budget::checked(reg,next,cap,1,r)
        &&& checked(reg,next,cap,seq![slot],seq![batch])
        &&& after(reg,next,cap,seq![slot],seq![batch])==seq![2nat,0nat]
    }),
{
    let next=budget::Roster{tasks:seq![parent,child],slot:|t:epoch::Task|if t==child {1int} else {0int}};
    let cap=opening(seq![2nat],next);
    assert(cap =~= seq![2nat,0nat]);
    assert(next.tasks.take(1) =~= seq![parent]);
    assert forall|i:int| 0<=i<2 implies (next.slot)(#[trigger] next.tasks[i])==i by {
        assert(i==0 || i==1);
    }
    let r=embed(seq![Record{task:child,user_mode:true,instructions:1}]);
    assert(r.skip(1) =~= Seq::<epoch::Run>::empty());
    let credited=super::deposit(cap,seq![1nat],seq![1int]);
    assert(credited =~= seq![2nat,1nat]) by {reveal_with_fuel(super::deposit,2);}
    assert(credited.update(1,0nat) =~= cap);
    reveal_with_fuel(budget::checked,2);
    reveal_with_fuel(budget::remaining,2);
    reveal_with_fuel(checked,2);
    reveal_with_fuel(after,2);
}

// Capacity and ownership are checked on the real runs. The observer's price is
// determined by the public history and plan. No stage-label totals occur here.
pub open spec fn funded<M,R,A,T>(z:game::Model<M,R,A,T>,reg:epoch::Registry,src:Source<M,R,A,T>,
    public:Calendar,actual:PrivateCalendar<M,R,A,T>,wit:Witness<M,R,A,T>,enroll:Enrollment<M,R,A,T>,roster:budget::Roster,
    cap:Seq<nat>,floor:nat,s:game::State<M,R>,env:j::Env<game::Public,game::Request>,
    host:j::Host<game::Public,A>,h:j::History<game::Public>,t:Seq<(bool,T)>)->bool decreases t.len() {
    if t.len()==0 || env(h).is_none() {true} else {
        let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);let c=t[0];
        let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
        let slots=actual(s,cmd.0,a,c,p);let batches=wit(s,cmd.0,a,c,p);
        let next=enroll(s,cmd.0,a,c,p);let start=opening(cap,next);
        let x=j::advance(world(z,reg,src),host,s,h,cmd,c);
        &&& flatten(batches)==src(s,cmd.0,a,c,p)
        &&& extends(roster,next,cap) && checked(reg,next,start,slots,batches) && covered(floor,public(p),slots)
        &&& game::public_cost(z.profile,p)==quotas(public(p))
        &&& funded(z,reg,src,public,actual,wit,enroll,next,after(reg,next,start,slots,batches),
            forecast(floor,public(p)).1,x.0,env,host,h.push(x.1),t.skip(1))
    }
}

pub proof fn stopped<M,R,A,T>(z:game::Model<M,R,A,T>,reg:epoch::Registry,src:Source<M,R,A,T>,
    public:Calendar,actual:PrivateCalendar<M,R,A,T>,wit:Witness<M,R,A,T>,enroll:Enrollment<M,R,A,T>,roster:budget::Roster,
    cap:Seq<nat>,floor:nat,s:game::State<M,R>,env:j::Env<game::Public,game::Request>,
    host:j::Host<game::Public,A>,h:j::History<game::Public>,t:Seq<(bool,T)>)
    requires receipt::valid(s.0),budget::canonical(roster,cap),floor<=budget::available(cap),
        funded(z,reg,src,public,actual,wit,enroll,roster,cap,floor,s,env,host,h,t),
    ensures j::run(world(z,reg,src),env,host,s,h,t)==
        j::run(game::ideal(z),env,host,(receipt::corresponding(s.0),s.1),h,t),
    decreases t.len(),
{
    if t.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);let c=t[0];
        let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
        let slots=actual(s,cmd.0,a,c,p);let batches=wit(s,cmd.0,a,c,p);
        let next=enroll(s,cmd.0,a,c,p);let start=opening(cap,next);
        registration(roster,next,cap);
        conservation(reg,next,start,slots,batches);
        lower_forecast(floor,budget::available(cap),public(p),slots);
        receipt::one_step(game::metered(z.plan,|p|game::public_cost(z.profile,p)),game::receiver(z.arrival),
            qwen::evaluator(z.weights),z.done,z.address,s.0,cmd.0.0,a,c);
        let x=j::advance(world(z,reg,src),host,s,h,cmd,c);
        stopped(z,reg,src,public,actual,wit,enroll,next,after(reg,next,start,slots,batches),
            forecast(floor,public(p)).1,x.0,env,host,h.push(x.1),t.skip(1));
    }
}
}
