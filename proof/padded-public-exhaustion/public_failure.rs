//! The stopped retry report stays in the trusted compartment. Only an outstanding read's public terminal fault invokes recovery.
use vstd::prelude::*;
use crate::{actors as a,exhaustion as e,failed as f,joint as g,mixed_application as app,
    pending,stops,timed as t,wire_port as wire,workers as w};
verus! {
pub type Act=t::Action<a::Command>;
pub struct Watch<P>{pub local:P,pub seen:Seq<a::Event>,pub pending:Map<usize,wire::Read>}
pub open spec fn fresh<P>(public:P)->Watch<P>{Watch{local:public,seen:seq![],pending:Map::empty()}}
pub type Recovery<P>=spec_fn(P,Seq<a::Event>,wire::Read)->P;
pub open spec fn occupied(p:Map<usize,wire::Read>,k:wire::Read)->bool {p.contains_key(k.socket) && p[k.socket]==k}
pub open spec fn released(p:Map<usize,wire::Read>,act:Act,event:a::Event)->Option<wire::Read>{
    match act {
        t::Action::Poll(k) if occupied(p,k)=>match event {t::Visible::Fault(key) if key==k=>Some(k),_=>None},
        _=>None
    }
}
pub open spec fn next(p:Map<usize,wire::Read>,act:Act,event:a::Event)->Map<usize,wire::Read>{
    match (act,event){
        (t::Action::Begin(k),t::Visible::Wait(j)) if k==j && !p.contains_key(k.socket)=>p.insert(k.socket,k),
        (t::Action::Poll(k),t::Visible::Fault(j)) if k==j && occupied(p,k)=>p.remove(k.socket),
        (t::Action::Poll(k),t::Visible::Returned(j,_)) if k==j && occupied(p,k)=>p.remove(k.socket),
        _=>p
    }
}
pub open spec fn update<P>(s:Watch<P>,recover:Recovery<P>,act:Act,event:a::Event)->Watch<P>{
    let local=match released(s.pending,act,event){Some(k)=>recover(s.local,s.seen,k),None=>s.local};
    Watch{local,seen:s.seen.push(event),pending:next(s.pending,act,event)}
}
pub proof fn only_matching<P>(s:Watch<P>,recover:Recovery<P>,act:Act,event:a::Event)
    ensures ({
        let permit=released(s.pending,act,event);let n=update(s,recover,act,event);
        &&& permit matches Some(k) ==> act==t::Action::Poll(k) && event==t::Visible::Fault(k) &&
            occupied(s.pending,k) && !n.pending.contains_key(k.socket) && n.local==recover(s.local,s.seen,k)
        &&& permit.is_none() ==> n.local==s.local
    }),
{}
pub proof fn quiet<P>(s:Watch<P>,recover:Recovery<P>,k:wire::Read)
    ensures update(s,recover,t::Action::Poll(k),t::Visible::Wait(k)).local==s.local,
        update(s,recover,t::Action::Poll(k),t::Visible::Wait(k)).pending==s.pending,
        released(s.pending,t::Action::Poll(k),t::Visible::Wait(k)).is_none(),
        released(s.pending,t::Action::Halt,t::Visible::Halt).is_none(),
{}
pub proof fn one_terminal<P>(s:Watch<P>,recover:Recovery<P>,k:wire::Read)
    requires !s.pending.contains_key(k.socket),
    ensures ({
        let begun=update(s,recover,t::Action::Begin(k),t::Visible::Wait(k));
        let waited=update(begun,recover,t::Action::Poll(k),t::Visible::Wait(k));
        let end=update(waited,recover,t::Action::Poll(k),t::Visible::Fault(k));
        &&& begun.local==s.local && waited.local==s.local && occupied(waited.pending,k)
        &&& end.local==recover(s.local,waited.seen,k) && !end.pending.contains_key(k.socket)
        &&& released(end.pending,t::Action::Poll(k),t::Visible::Fault(k)).is_none()
    }),{}
// Run the original affine physical poll. Its returned event can supply the matching public observation.
pub fn physical<B:pending::Backend>(table:&mut pending::Table<B>,k:wire::Read)->(ev:pending::Event)
    requires old(table).valid(),
    ensures final(table).valid(),final(table).local(old(table),k.socket),
        ev matches pending::Event::Fault(key) ==> {
            &&& key==k && !old(table).stopped() && k.socket<old(table).seats().len()
            &&& old(table).seats()[k.socket as int].key()==Some(k)
            &&& final(table).seats()[k.socket as int].key().is_none() && final(table).seats()[k.socket as int].failed()
            &&& final(table).seats()[k.socket as int].device().finished()==old(table).seats()[k.socket as int].device().finished()+1
        },
        ev matches pending::Event::Wait(key) ==> key==k && final(table).seats()[k.socket as int].key()==Some(k),
{table.poll(k)}
pub proof fn visible<P,S,B,C,K>(watch:Watch<P>,recover:Recovery<P>,k:wire::Read,e:pending::Event,
    core:g::World<S,K,crate::schedule::Public,g::Bytes,crate::schedule::Action>,p:t::Policy<B,a::Command,a::Output,C>,s:S,b:B,input:g::Bytes,coin:K)
    requires occupied(watch.pending,k), e==pending::Event::Fault(k) || e==pending::Event::Wait(k),
    ensures ({
        let v=t::returned(core,p,s,b,k,e,input,coin,true).1;let after=update(watch,recover,t::Action::Poll(k),v);
        &&& e==pending::Event::Fault(k) ==> v==t::Visible::Fault(k) && after.local==recover(watch.local,watch.seen,k)
        &&& e==pending::Event::Wait(k) ==> v==t::Visible::Wait(k) && after.local==watch.local && occupied(after.pending,k)
    }),
{}
// The underlying functionality gets the public controller value as its simulator directive.
// Its honest input, protected state, and private returns never enter the recovery callback.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(K)]
pub struct Policy<T,P,K>{
    pub recover:Recovery<P>,
    pub core:spec_fn((T,a::Local),g::Bytes,Act,P,K)->((T,a::Local),a::Event,Seq<g::PrivateReply>),
}
pub type PublicState<T,P>=(T,a::System<Watch<P>>);
pub type Hidden<T,P>=(T,a::System<(Watch<P>,Option<f::Failure>)>);
pub open spec fn bare<T,P,K>(policy:Policy<T,P,K>)->app::World<PublicState<T,P>,K>{
    |st:PublicState<T,P>,input:g::Bytes,act:Act,coin:K|{
        let (n,v,r)=(policy.core)((st.0,st.1.1),input,act,st.1.0.local,coin);
        ((n.0,(update(st.1.0,policy.recover,act,v),n.1)),v,r)
    }
}
pub open spec fn erase<T,P>(s:Hidden<T,P>)->PublicState<T,P>{(s.0,(s.1.0.0,s.1.1))}
pub open spec fn retain<T,P>(s:PublicState<T,P>,notice:Option<f::Failure>)->Hidden<T,P>{(s.0,((s.1.0,notice),s.1.1))}
pub open spec fn hidden<T,P,K>(policy:Policy<T,P,K>)->app::World<Hidden<T,P>,K>{
    |st:Hidden<T,P>,input:g::Bytes,act:Act,coin:K|{
        let (n,v,r)=bare(policy)(erase(st),input,act,coin);
        (retain(n,st.1.0.1),v,r)
    }
}
pub proof fn one_hidden<T,P,K>(policy:Policy<T,P,K>,s:Hidden<T,P>,input:g::Bytes,act:Act,coin:K)
    ensures ({
        let x=hidden(policy)(s,input,act,coin);let y=bare(policy)(erase(s),input,act,coin);
        &&& x.0==retain(y.0,s.1.0.1) && x.1==y.1 && x.2==y.2
    }),
{}
pub proof fn erase_run<T,P,K>(policy:Policy<T,P,K>,s:Hidden<T,P>,z:t::Protocol<a::Command,a::Output>,quota:nat,h:a::Full,coins:Seq<K>)
    ensures g::run(hidden(policy),t::environment(z,quota),z.host,s,h,coins)==g::run(bare(policy),t::environment(z,quota),z.host,erase(s),h,coins),
    decreases coins.len(),
{
    if coins.len()>0 {if let Some(cmd)=t::environment(z,quota)(h) {
        let act=(z.host)(g::host_history(h),cmd.1);
        one_hidden(policy,s,cmd.0,act,coins[0]);let (n,row)=g::advance(hidden(policy),z.host,s,h,cmd,coins[0]);
        erase_run(policy,n,z,quota,h.push(row),coins.skip(1));
    }}
}
pub struct Protected{reports:Option<Vec<e::Report>>}
impl Protected{pub closed spec fn diagnostic(&self)->Option<f::Failure>{f::notice(self.reports)}}
pub fn prepare(inputs:&[e::Input],Ghost(ws):Ghost<w::Workers>,Ghost(tape):Ghost<stops::Tape>,Ghost(c):Ghost<a::Config>)->(out:Protected)
    requires e::valid(ws,tape,inputs@),
    ensures out.diagnostic()==f::failure(e::scan(ws,tape,0)),
{
    let reports=f::prepare::<(),(),()>(inputs,Ghost(ws),Ghost(tape),Ghost(()),Ghost(c),Ghost(f::halt::<(),()>(())));Protected{reports}
}

// Reconstruct outstanding observations from only host-visible rounds and the host's previous actions.
pub open spec fn prior<P>(base:P,host:g::Host<a::Event,Act>,h:g::HostHistory<a::Event>)->Watch<P>
    decreases h.len(),
{
    if h.len()==0{fresh(base)}else{
        let before=h.drop_last();let s=prior(base,host,before);let (signal,ev)=h.last();
        Watch{local:base,seen:s.seen.push(ev),pending:next(s.pending,host(before,signal),ev)}
    }
}
pub proof fn earlier_pending<P>(base:P,host:g::Host<a::Event,Act>,h:g::HostHistory<a::Event>,s:g::Bytes,k:wire::Read)
    requires host(h,s)==t::Action::Begin(k),!prior(base,host,h).pending.contains_key(k.socket),
    ensures occupied(prior(base,host,h.push((s,t::Visible::Wait(k)))).pending,k),
{
    assert(h.push((s,t::Visible::Wait(k))).drop_last() =~= h);
}
// Same one-worker tape shape, different reached sides. A diagnostic-dependent predecessor callback can distinguish them.
pub proof fn different(w:w::Worker)
    requires crate::joint_law::bound(w.law)>0,
    ensures ({
        let m=crate::joint_law::bound(w.law);let n=roster::product::rows::width(w.law);let ws=seq![w];
        let x=seq![(seq![m],seq![n])];let y=seq![(seq![0nat],seq![n])];
        let side=f::Continuation{fresh:false,resume:|d:f::Failure|(d.exhausted.side==e::Side::Key,Seq::<()>::empty())};
        let c=e::scan(ws,x,0);let k=e::scan(ws,y,0);
        &&& c.end==e::End::Exhausted && k.end==e::End::Exhausted
        &&& !(side.resume)(f::failure(c).unwrap()).0 && (side.resume)(f::failure(k).unwrap()).0
    }),
{
    reveal_with_fuel(crate::joint_law::first,2);reveal_with_fuel(e::scan,2);
}
}
