//! Causal host accounting on the joint ciphertext/guest view.
use super::{game,j,pmu,scope,prob,Ledger,Run};
use vstd::prelude::*;
#[path="wire_count_reconstruction.rs"]
pub mod reconstruction;
#[path="wire_cleanup.rs"]
pub mod cleanup;
#[path="seeded_wire_count.rs"]
pub mod seeded;
#[path="relay_wire_release.rs"]
pub mod relays;
verus! {
// Ordered fragments may use any public tags G for direction, grant, retry,
// completion or other available transport metadata. Only reached data belong here.
pub struct Wire<G> { pub fragments:Seq<(G,Seq<u8>)>,pub guest:game::Public }
pub type Step<L,A,G>=spec_fn(L,A,Wire<G>)->(L,nat);
pub open spec fn account<L,A,G>(step:Step<L,A,G>,s:Ledger<L>,a:A,p:Wire<G>)->(Ledger<L>,Wire<G>) {
    let (l,v)=super::account(|l,a,_|step(l,a,p),s,a,p.guest);
    (l,Wire{guest:v,..p})
}
pub open spec fn metered<S,C,U,A,L,G>(w:j::World<S,C,Wire<G>,U,A>,step:Step<L,A,G>)
    ->j::World<(S,Ledger<L>),C,Wire<G>,U,A> {
    |s:(S,Ledger<L>),u:U,a:A,c:C| {
        let r=w(s.0,u,a,c);let v=account(step,s.1,a,r.1);
        ((r.0,v.0),v.1,r.2)
    }
}
pub open spec fn prefix<L,A,G>(step:Step<L,A,G>,s:Ledger<L>,host:j::Host<Wire<G>,A>,
    rows:j::HostHistory<Wire<G>>)->(Ledger<L>,j::HostHistory<Wire<G>>)
    decreases rows.len(),
{
    if rows.len()==0 {(s,seq![])} else {
        let before=prefix(step,s,host,rows.drop_last());
        let r=rows.last();let next=account(step,before.0,host(before.1,r.0),r.1);
        (next.0,before.1.push((r.0,next.1)))
    }
}
pub open spec fn converted<L,A,G>(step:Step<L,A,G>,s:Ledger<L>,host:j::Host<Wire<G>,A>,
    rows:j::History<Wire<G>>)->j::History<Wire<G>> {
    let pubrows=prefix(step,s,host,j::host_history(rows)).1;
    rows.map(|i:int,r:j::Round<Wire<G>>|j::Round{signal:r.signal,public:pubrows[i].1,private:r.private})
}
pub open spec fn pull_host<L,A,G>(step:Step<L,A,G>,s:Ledger<L>,host:j::Host<Wire<G>,A>)->j::Host<Wire<G>,A> {
    |h:j::HostHistory<Wire<G>>,signal:j::Bytes|host(prefix(step,s,host,h).1,signal)
}
pub open spec fn pull_env<L,A,G,U>(step:Step<L,A,G>,s:Ledger<L>,host:j::Host<Wire<G>,A>,
    env:j::Env<Wire<G>,U>)->j::Env<Wire<G>,U> {
    |h:j::History<Wire<G>>|env(converted(step,s,host,h))
}
proof fn shape<L,A,G>(step:Step<L,A,G>,s:Ledger<L>,host:j::Host<Wire<G>,A>,r:j::HostHistory<Wire<G>>)
    ensures ({
        let x=prefix(step,s,host,r).1;
        &&& x.len()==r.len()
        &&& forall|i:int| 0<=i<r.len() ==> (#[trigger] x[i]).0==r[i].0 && x[i].1.fragments==r[i].1.fragments
    }), decreases r.len(),
{
    if r.len()>0 {
        shape(step,s,host,r.drop_last());assert(r.last()==r[r.len()-1]);
        assert forall|i:int| 0<=i<r.drop_last().len() implies #[trigger] r.drop_last()[i]==r[i] by {}
    }
}
pub proof fn online<S,C,U,A,L,G>(w:j::World<S,C,Wire<G>,U,A>,step:Step<L,A,G>,s:Ledger<L>,
    host:j::Host<Wire<G>,A>,env:j::Env<Wire<G>,U>,state:S,h:j::History<Wire<G>>,t:Seq<C>)
    ensures ({
        let v=converted(step,s,host,h);let ledger=prefix(step,s,host,j::host_history(h)).0;
        j::run(metered(w,step),env,host,(state,ledger),v,t)
            ==converted(step,s,host,j::run(w,pull_env(step,s,host,env),pull_host(step,s,host),state,h,t))
    }), decreases t.len(),
{
    let raw=j::host_history(h);let p=prefix(step,s,host,raw);let v=converted(step,s,host,h);
    shape(step,s,host,raw);assert(j::host_history(v) =~= p.1);
    if t.len()>0 && env(v).is_some() {
        let cmd=env(v).unwrap();
        let n=j::advance(w,pull_host(step,s,host),state,h,cmd,t[0]);
        let m=j::advance(metered(w,step),host,(state,p.0),v,cmd,t[0]);
        let next=h.push(n.1);let rows=raw.push((cmd.1,n.1.public));
        assert(j::host_history(next) =~= rows);assert(rows.drop_last() =~= raw);assert(rows.last()==(cmd.1,n.1.public));
        assert(prefix(step,s,host,rows).1==p.1.push((cmd.1,m.1.public)));
        assert(converted(step,s,host,next) =~= v.push(m.1));
        online(w,step,s,host,env,n.0,next,t.skip(1));
    }
}
// Apply separately on each real/ideal population. The pulled-back host,
// environment and test are the same for both, regardless of their state or coin types.
pub proof fn votes<S,C,U,A,L,G>(w:j::World<S,C,Wire<G>,U,A>,step:Step<L,A,G>,s:Ledger<L>,
    host:j::Host<Wire<G>,A>,env:j::Env<Wire<G>,U>,test:j::Test<Wire<G>>,law:prob::Law<(S,Seq<C>)>)
    ensures prob::expectation(law,|x:(S,Seq<C>)|if test(j::run(metered(w,step),env,host,(x.0,s),seq![],x.1)) {1} else {0})
        ==prob::expectation(law,|x:(S,Seq<C>)|if test(converted(step,s,host,
            j::run(w,pull_env(step,s,host,env),pull_host(step,s,host),x.0,seq![],x.1))) {1} else {0}),
{
    let l=|x:(S,Seq<C>)|if test(j::run(metered(w,step),env,host,(x.0,s),seq![],x.1)) {1nat} else {0nat};
    let r=|x:(S,Seq<C>)|if test(converted(step,s,host,j::run(w,pull_env(step,s,host,env),
        pull_host(step,s,host),x.0,seq![],x.1))) {1nat} else {0nat};
    let empty:j::History<Wire<G>>=seq![];
    assert(j::host_history(empty) =~= seq![]);assert(converted(step,s,host,empty) =~= empty);
    assert forall|x:(S,Seq<C>)| #[trigger] l(x)==r(x) by {online(w,step,s,host,env,x.0,empty,x.1);}
    prob::agree(law,l,r);
}
pub proof fn physical<G,L,A>(d:scope::Domains,h:scope::HostTree,reads:Seq<pmu::Reading>,runs:Seq<Run>,
    step:Step<L,A,G>,s:Ledger<L>,a:A,p:Wire<G>,prior:nat)
    requires scope::separated(d),pmu::measured(reads,d,h),pmu::covered(d,h,pmu::keys(reads),runs),
        p.guest.0.0==prior+pmu::domain(d.service,runs)+pmu::domain(d.recipient,runs),
        p.guest.1.is_some() ==> p.guest.1==Some(p.guest.0.0),
        step(s.local,a,p).1==pmu::host_work(pmu::keys(reads),runs),
    ensures ({
        let out=account(step,s,a,p).1;let n=scope::physical(d,h,runs);
        &&& n.is_some() && out.guest.0.0==prior+s.work+n.unwrap()
        &&& out.guest.1==if p.guest.1.is_some() {Some(out.guest.0.0)} else {None}
        &&& out.fragments==p.fragments
    }),
{super::physical(d,h,reads,runs,|l,a,_|step(l,a,p),s,a,p.guest,prior);}

// Uniform wire bit and guest count marginals in both arms; the paired
// correlation changes, and a byte-dependent host charge exposes it.
pub open spec fn draw(b:bool,flip:bool)->Wire<()> {
    Wire{guest:((if b {1} else {0},None,None),None),
        fragments:seq![((),seq![if b!=flip {1u8} else {0u8}])]}
}
pub proof fn marginals()
    ensures ({
        let cost:Step<(),(),()>=|_,_,p:Wire<()>|((),p.fragments[0].1[0] as nat);
        let s=Ledger{local:(),work:0};
        let n=|b:bool,f:bool|account(cost,s,(),draw(b,f)).1.guest.0.0;
        &&& forall|b:bool| (#[trigger] draw(b,false)).guest==draw(b,true).guest
            && draw(b,false).fragments==draw(!b,true).fragments
        &&& n(false,false)==0 && n(true,false)==2 && n(false,true)==1 && n(true,true)==1
    }),
{}
}
