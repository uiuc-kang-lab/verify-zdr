//! Public launcher work may depend on the action and earlier observations at every stop.
use crate::{joint as j,instruction_count_game as game,receipt_time_profile as receipt,
    host_counter_partition as pmu,two_guest_retirement as scope,retired_epoch::Run};
use crate::isolated_application as app;
use confined_boundary::finite_oracle as prob;
#[path="wire_host_retirement.rs"]
pub mod wire;
#[path="stopped_host_work.rs"]
pub mod measured;
use vstd::prelude::*;
verus! {

pub struct Ledger<L> {pub local:L,pub work:nat}
pub type Step<L,A>=spec_fn(L,A,game::Public)->(L,nat);

// The game stamps its first qualified receipt at the current cumulative count.
// The stamp is public only on that round. Later host work does not reissue it.
pub open spec fn account<L,A>(step:Step<L,A>,before:Ledger<L>,a:A,p:game::Public)->(Ledger<L>,game::Public) {
    let next=step(before.local,a,p);let work=before.work+next.1;
    let stamp=match p.1 {None=>None,Some(t)=>Some(t+work)};
    (Ledger{local:next.0,work},((p.0.0+work,p.0.1,p.0.2),stamp))
}
pub open spec fn metered<S,C,U,A,L>(w:j::World<S,C,game::Public,U,A>,step:Step<L,A>)
    ->j::World<(S,Ledger<L>),C,game::Public,U,A> {
    |s:(S,Ledger<L>),u:U,a:A,c:C| {
        let r=w(s.0,u,a,c);let v=account(step,s.1,a,r.1);
        ((r.0,v.0),v.1,r.2)
    }
}
pub open spec fn transcript<L,A>(step:Step<L,A>,init:Ledger<L>,host:j::Host<game::Public,A>,
    rows:j::HostHistory<game::Public>)->(Ledger<L>,j::HostHistory<game::Public>)
    decreases rows.len(),
{
    if rows.len()==0 {(init,seq![])} else {
        let old=transcript(step,init,host,rows.drop_last());
        let r=rows.last();let next=account(step,old.0,host(old.1,r.0),r.1);
        (next.0,old.1.push((r.0,next.1)))
    }
}
pub open spec fn converted<L,A>(step:Step<L,A>,init:Ledger<L>,host:j::Host<game::Public,A>,
    h:j::History<game::Public>)->j::History<game::Public> {
    let public=transcript(step,init,host,j::host_history(h)).1;
    h.map(|i:int,r:j::Round<game::Public>|j::Round{signal:r.signal,public:public[i].1,private:r.private})
}
proof fn shape<L,A>(step:Step<L,A>,init:Ledger<L>,host:j::Host<game::Public,A>,rows:j::HostHistory<game::Public>)
    ensures ({
        let out=transcript(step,init,host,rows).1;
        &&& out.len()==rows.len()
        &&& forall|i:int| 0<=i<rows.len() ==> (#[trigger] out[i]).0==rows[i].0
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        shape(step,init,host,rows.drop_last());
        assert(rows.last()==rows[rows.len()-1]);
        assert forall|i:int| 0<=i<rows.drop_last().len() implies rows.drop_last()[i]==rows[i] by {}
    }
}
pub open spec fn pull_host<L,A>(step:Step<L,A>,init:Ledger<L>,host:j::Host<game::Public,A>)
    ->j::Host<game::Public,A> {
    |h:j::HostHistory<game::Public>,signal:j::Bytes|host(transcript(step,init,host,h).1,signal)
}
pub open spec fn pull_env<L,A,U>(step:Step<L,A>,init:Ledger<L>,host:j::Host<game::Public,A>,
    env:j::Env<game::Public,U>)->j::Env<game::Public,U> {
    |h:j::History<game::Public>|env(converted(step,init,host,h))
}
// One transformation of the adaptive experiment works for every world. Consequently
// the same guest-only experiment and transformed test apply to real and ideal.
pub proof fn stopped<S,C,U,A,L>(w:j::World<S,C,game::Public,U,A>,step:Step<L,A>,init:Ledger<L>,
    host:j::Host<game::Public,A>,env:j::Env<game::Public,U>,s:S,h:j::History<game::Public>,tape:Seq<C>)
    ensures ({
        let v=converted(step,init,host,h);let ledger=transcript(step,init,host,j::host_history(h)).0;
        j::run(metered(w,step),env,host,(s,ledger),v,tape)
        ==converted(step,init,host,j::run(w,pull_env(step,init,host,env),pull_host(step,init,host),s,h,tape))
    }),
    decreases tape.len(),
{
    let raw=j::host_history(h);let prefix=transcript(step,init,host,raw);
    let visible=converted(step,init,host,h);
    shape(step,init,host,raw);
    assert(j::host_history(visible) =~= prefix.1);
    if tape.len()>0 && env(visible).is_some() {
        let cmd=env(visible).unwrap();let act=host(prefix.1,cmd.1);
        let n=j::advance(w,pull_host(step,init,host),s,h,cmd,tape[0]);
        let m=j::advance(metered(w,step),host,(s,prefix.0),visible,cmd,tape[0]);
        let next=h.push(n.1);let extended=raw.push((cmd.1,n.1.public));
        assert(j::host_history(next) =~= extended);
        assert(extended.drop_last() =~= raw);
        assert(extended.last()==(cmd.1,n.1.public));
        assert(transcript(step,init,host,extended).1==prefix.1.push((cmd.1,m.1.public)));
        assert(converted(step,init,host,next) =~= visible.push(m.1));
        stopped(w,step,init,host,env,n.0,next,tape.skip(1));
    }
}
pub proof fn application<M,R,A,T,L>(z:game::Model<M,R,A,T>,step:Step<L,A>,init:Ledger<L>,
    host:j::Host<game::Public,A>,env:j::Env<game::Public,game::Request>,s:game::State<M,R>,tape:Seq<(bool,T)>)
    requires receipt::valid(s.0),
        game::reached(z,s,pull_env(step,init,host,env),pull_host(step,init,host),seq![],tape),
    ensures j::run(metered(game::native(z),step),env,host,(s,init),seq![],tape)
        ==j::run(metered(game::ideal(z),step),env,host,((receipt::corresponding(s.0),s.1),init),seq![],tape),
{
    let h:j::History<game::Public>=seq![];
    assert(j::host_history(h) =~= seq![]);
    assert(converted(step,init,host,h) =~= h);
    stopped(game::native(z),step,init,host,env,s,h,tape);
    stopped(game::ideal(z),step,init,host,env,(receipt::corresponding(s.0),s.1),h,tape);
    game::stopped(z,s,pull_env(step,init,host,env),pull_host(step,init,host),h,tape);
}
// The host-charge prediction must be checked against every covered launcher
// lifetime, including helpers. Its value may vary across public histories.
pub proof fn physical<L,A>(d:scope::Domains,h:scope::HostTree,reads:Seq<pmu::Reading>,runs:Seq<Run>,
    step:Step<L,A>,ledger:Ledger<L>,a:A,p:game::Public,prior_guest:nat)
    requires scope::separated(d),pmu::measured(reads,d,h),pmu::covered(d,h,pmu::keys(reads),runs),
        p.0.0==prior_guest+pmu::domain(d.service,runs)+pmu::domain(d.recipient,runs),
        p.1.is_some() ==> p.1==Some(p.0.0),
        step(ledger.local,a,p).1==pmu::host_work(pmu::keys(reads),runs),
    ensures ({
        let total=scope::physical(d,h,runs);
        let out=account(step,ledger,a,p).1;
        &&& total.is_some() && out.0.0==prior_guest+ledger.work+total.unwrap()
        &&& out.1==(if p.1.is_some() {Some(out.0.0)} else {None})
        &&& out.0.1==p.0.1 && out.0.2==p.0.2
    }),
{
    pmu::partition(d,h,reads,runs);
}

pub open spec fn vote<M,R,A,T,L>(z:game::Model<M,R,A,T>,m:M,seeds:spec_fn(nat)->T,
    step:Step<L,A>,init:Ledger<L>,e:game::Trial<R,A>,genuine:bool)->nat {
    let s=receipt::Real{core:app::Real{machine:(m,0nat),worker:app::empty(),latch:None,consumed:false},
        receiver:e.state,seen:None};
    let tape=Seq::new(e.tape.len(),|i:int|(e.tape[i],seeds(i as nat)));
    let rows=if genuine {j::run(metered(game::native(game::scheduled(z)),step),e.env,e.host,
        ((s,receipt::SealedReader::Waiting),init),seq![],tape)}
    else {j::run(metered(game::ideal(z),step),e.env,e.host,
        ((receipt::corresponding(s),receipt::SealedReader::Waiting),init),seq![],tape)};
    if (e.test)(rows) {1} else {0}
}
pub proof fn isolated<M,R,A,T,L>(z:game::Model<M,R,A,T>,m:M,seeds:spec_fn(nat)->T,
    step:Step<L,A>,init:Ledger<L>,law:prob::Law<game::Trial<R,A>>)
    requires prob::weight(law)>0,
    ensures ({
        let l=prob::expectation(law,|e|vote(z,m,seeds,step,init,e,true));
        let r=prob::expectation(law,|e|vote(z,m,seeds,step,init,e,false));
        (l as real)/(prob::weight(law) as real)-(r as real)/(prob::weight(law) as real)==0real
    }),
{
    let l=|e:game::Trial<R,A>|vote(z,m,seeds,step,init,e,true);
    let r=|e:game::Trial<R,A>|vote(z,m,seeds,step,init,e,false);
    assert forall|e:game::Trial<R,A>| #[trigger] l(e)==r(e) by {
        let core=receipt::Real{core:app::Real{machine:(m,0nat),worker:app::empty(),latch:None,consumed:false},
            receiver:e.state,seen:None};
        let s=(core,receipt::SealedReader::Waiting);
        let tape=Seq::new(e.tape.len(),|i:int|(e.tape[i],seeds(i as nat)));
        game::scheduled_cuts(z,s,pull_env(step,init,e.host,e.env),pull_host(step,init,e.host),seq![],tape);
        application(game::scheduled(z),step,init,e.host,e.env,s,tape);
    }
    prob::agree(law,l,r);
}
}
