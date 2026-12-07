//! Replace predicted launcher retirement by measured work and charge the first discrepancy.
use super::*;
use vstd::prelude::*;
#[path="public_bootstrap.rs"]
pub mod bootstrap;
verus! {
pub type Charge<S,C,U,A,L>=spec_fn(S,Ledger<L>,U,A,C)->nat;
pub open spec fn observed<S,C,U,A,L>(w:j::World<S,C,game::Public,U,A>,step:Step<L,A>,cost:Charge<S,C,U,A,L>)
    ->j::World<(S,Ledger<L>),C,game::Public,U,A> {
    |state:(S,Ledger<L>),u:U,a:A,c:C|{
        let r=w(state.0,u,a,c);
        let actual=cost(state.0,state.1,u,a,c);
        let next=account(|s,act,p|(step(s,act,p).0,actual),state.1,a,r.1);
        ((r.0,next.0),next.1,r.2)
    }
}
pub proof fn counter<S,C,U,A,L>(w:j::World<S,C,game::Public,U,A>,step:Step<L,A>,cost:Charge<S,C,U,A,L>,
    d:scope::Domains,h:scope::HostTree,reads:Seq<pmu::Reading>,runs:Seq<Run>,s:(S,Ledger<L>),u:U,a:A,c:C,prior_guest:nat)
    requires scope::separated(d),pmu::measured(reads,d,h),pmu::covered(d,h,pmu::keys(reads),runs),
        w(s.0,u,a,c).1.0.0==prior_guest+pmu::domain(d.service,runs)+pmu::domain(d.recipient,runs),
        w(s.0,u,a,c).1.1.is_some() ==> w(s.0,u,a,c).1.1==Some(w(s.0,u,a,c).1.0.0),
        cost(s.0,s.1,u,a,c)==pmu::host_work(pmu::keys(reads),runs),
    ensures ({
        let x=observed(w,step,cost)(s,u,a,c).1;
        &&& scope::physical(d,h,runs).is_some()
        &&& x.0.0==prior_guest+s.1.work+scope::physical(d,h,runs).unwrap()
        &&& x.1==(if w(s.0,u,a,c).1.1.is_some() {Some(x.0.0)} else {None})
    }),
{
    super::physical(d,h,reads,runs,|local,act,p|(step(local,act,p).0,cost(s.0,s.1,u,a,c)),
        s.1,a,w(s.0,u,a,c).1,prior_guest);
}
pub open spec fn agrees<S,C,U,A,L>(w:j::World<S,C,game::Public,U,A>,step:Step<L,A>,cost:Charge<S,C,U,A,L>,
    env:j::Env<game::Public,U>,host:j::Host<game::Public,A>,state:(S,Ledger<L>),
    h:j::History<game::Public>,tape:Seq<C>)->bool
    decreases tape.len(),
{
    if tape.len()==0 || env(h).is_none() {true} else {
        let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);let c=tape[0];
        let raw=w(state.0,cmd.0,a,c);
        let next=j::advance(observed(w,step,cost),host,state,h,cmd,c);
        &&& cost(state.0,state.1,cmd.0,a,c)==step(state.1.local,a,raw.1).1
        &&& agrees(w,step,cost,env,host,next.0,h.push(next.1),tape.skip(1))
    }
}
pub proof fn history<S,C,U,A,L>(w:j::World<S,C,game::Public,U,A>,step:Step<L,A>,cost:Charge<S,C,U,A,L>,
    env:j::Env<game::Public,U>,host:j::Host<game::Public,A>,state:(S,Ledger<L>),
    h:j::History<game::Public>,tape:Seq<C>)
    requires agrees(w,step,cost,env,host,state,h,tape),
    ensures j::run(observed(w,step,cost),env,host,state,h,tape)==j::run(metered(w,step),env,host,state,h,tape),
    decreases tape.len(),
{
    if tape.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();let n=j::advance(observed(w,step,cost),host,state,h,cmd,tape[0]);
        history(w,step,cost,env,host,n.0,h.push(n.1),tape.skip(1));
    }
}
pub(super) proof fn sum<X>(law:prob::Law<X>,score:spec_fn(X)->(nat,nat,nat))
    requires forall|e:X| ({
        let v=#[trigger] score(e);v.0<=v.1+v.2 && v.1<=v.0+v.2
    }),
    ensures ({
        let x=prob::expectation(law,|e|score(e).0);
        let y=prob::expectation(law,|e|score(e).1);
        let bad=prob::expectation(law,|e|score(e).2);
        &&& x<=y+bad && y<=x+bad
    }),
    decreases law.len(),
{
    if law.len()>0 {
        let v=score(law.last().0);let weight=law.last().1;
        assert(weight*v.0<=weight*v.1+weight*v.2 && weight*v.1<=weight*v.0+weight*v.2) by (nonlinear_arith)
            requires v.0<=v.1+v.2,v.1<=v.0+v.2;
        sum(law.drop_last(),score);
    }
}
pub open spec fn application_trial<M,R,A,T,L>(z:game::Model<M,R,A,T>,m:M,seeds:spec_fn(nat)->T,
    step:Step<L,A>,cost:Charge<game::State<M,R>,(bool,T),game::Request,A,L>,init:Ledger<L>,e:game::Trial<R,A>)
    ->(nat,nat,nat) {
    let core=receipt::Real{core:app::Real{machine:(m,0nat),worker:app::empty(),latch:None,consumed:false},
        receiver:e.state,seen:None};
    let s=(core,receipt::SealedReader::Waiting);
    let tape=Seq::new(e.tape.len(),|i:int|(e.tape[i],seeds(i as nat)));
    let actual=j::run(observed(game::native(z),step,cost),e.env,e.host,(s,init),seq![],tape);
    let ideal=j::run(metered(game::ideal(z),step),e.env,e.host,
        ((receipt::corresponding(core),s.1),init),seq![],tape);
    let host_ok=agrees(game::native(z),step,cost,e.env,e.host,(s,init),seq![],tape);
    let guest_ok=game::reached(z,s,pull_env(step,init,e.host,e.env),pull_host(step,init,e.host),seq![],tape);
    (if (e.test)(actual) {1} else {0},if (e.test)(ideal) {1} else {0},
        if host_ok && guest_ok {0} else {1})
}
// Both failure tests concern only reached observations. No independence between
// the guest failure and host discrepancy is required.
pub proof fn advantage<M,R,A,T,L>(z:game::Model<M,R,A,T>,m:M,seeds:spec_fn(nat)->T,
    step:Step<L,A>,cost:Charge<game::State<M,R>,(bool,T),game::Request,A,L>,init:Ledger<L>,law:prob::Law<game::Trial<R,A>>)
    ensures ({
        let score=|e|application_trial(z,m,seeds,step,cost,init,e);
        let actual=prob::expectation(law,|e|score(e).0);
        let ideal=prob::expectation(law,|e|score(e).1);
        let failed=prob::expectation(law,|e|score(e).2);
        &&& actual<=ideal+failed && ideal<=actual+failed
    }),
{
    let score=|e|application_trial(z,m,seeds,step,cost,init,e);
    assert forall|e:game::Trial<R,A>| ({
        let v=#[trigger] score(e);v.0<=v.1+v.2 && v.1<=v.0+v.2
    }) by {
        let core=receipt::Real{core:app::Real{machine:(m,0nat),worker:app::empty(),latch:None,consumed:false},
            receiver:e.state,seen:None};
        let s=(core,receipt::SealedReader::Waiting);
        let tape=Seq::new(e.tape.len(),|i:int|(e.tape[i],seeds(i as nat)));
        if score(e).2==0 {
            history(game::native(z),step,cost,e.env,e.host,(s,init),seq![],tape);
            super::application(z,step,init,e.host,e.env,s,tape);
        }
    }
    sum(law,score);
}
}
