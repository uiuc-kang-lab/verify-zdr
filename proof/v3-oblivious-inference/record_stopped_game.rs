//! Online expansion inside the original application's host and private interfaces.
use crate::{joint as j,record_stopped_view as v};
use vstd::prelude::*;

verus! {
pub type Compact<O>=(nat,O);
pub type Full<A,O>=v::Interval<A,O>;

pub open spec fn interval<K,A,O>(s:spec_fn(K,nat)->A,k:K,pos:nat,c:Compact<O>)->Full<A,O> {
    v::Interval{instructions:Seq::new(c.0,|i:int| s(k,(pos+i) as nat)),observation:c.1}
}

pub open spec fn progress<O>(h:j::HostHistory<Compact<O>>)->nat decreases h.len() {
    if h.len()==0 {0} else {progress(h.drop_last())+h.last().1.0}
}

// Both reconstructions use exclusively the visible progress counts. Private
// replies stay in the environment's history; the host never receives them.
pub open spec fn expand_host<K,A,O>(s:spec_fn(K,nat)->A,k:K,
    h:j::HostHistory<Compact<O>>)->j::HostHistory<Full<A,O>> decreases h.len() {
    if h.len()==0 {Seq::empty()} else {
        let p=h.drop_last();let row=h.last();
        expand_host(s,k,p).push((row.0,interval(s,k,progress(p),row.1)))
    }
}

pub open spec fn expand_env<K,A,O>(s:spec_fn(K,nat)->A,k:K,
    h:j::History<Compact<O>>)->j::History<Full<A,O>> decreases h.len() {
    if h.len()==0 {Seq::empty()} else {
        let p=h.drop_last();let row=h.last();
        expand_env(s,k,p).push(j::Round{signal:row.signal,
            public:interval(s,k,progress(j::host_history(p)),row.public),private:row.private})
    }
}

proof fn append_host<P>(h:j::History<P>,row:j::Round<P>)
    ensures j::host_history(h.push(row))==j::host_history(h).push((row.signal,row.public)),
{assert(j::host_history(h.push(row)) =~= j::host_history(h).push((row.signal,row.public)));}

pub proof fn public_only<K,A,O>(s:spec_fn(K,nat)->A,k:K,h:j::History<Compact<O>>)
    ensures j::host_history(expand_env(s,k,h))==expand_host(s,k,j::host_history(h)),
    decreases h.len(),
{
    if h.len()>0 {
        let p=h.drop_last();let row=h.last();
        assert(h =~= p.push(row));
        append_host(p,row);
        assert(j::host_history(h).drop_last() =~= j::host_history(p));
        public_only(s,k,p);
        append_host(expand_env(s,k,p),expand_env(s,k,h).last());
    } else {
        assert(j::host_history(h) =~= Seq::empty());
        assert(j::host_history(expand_env(s,k,h)) =~= Seq::empty());
    }
}

pub open spec fn machine<S,C,K,A,O,U,H>(s:spec_fn(K,nat)->A,k:K,w:j::World<S,C,Compact<O>,U,H>)
    ->j::World<(S,nat),C,Full<A,O>,U,H> {
    |st:(S,nat),u:U,a:H,c:C| {
        let (z,visible,delivered)=w(st.0,u,a,c);
        ((z,st.1+visible.0),interval(s,k,st.1,visible),delivered)
    }
}

pub open spec fn env<K,A,O,U>(s:spec_fn(K,nat)->A,k:K,e:j::Env<Full<A,O>,U>)
    ->j::Env<Compact<O>,U> { |h:j::History<Compact<O>>| e(expand_env(s,k,h)) }
pub open spec fn host<K,A,O,H>(s:spec_fn(K,nat)->A,k:K,f:j::Host<Full<A,O>,H>)
    ->j::Host<Compact<O>,H> { |h:j::HostHistory<Compact<O>>,signal:j::Bytes| f(expand_host(s,k,h),signal) }

// Identical actions, signals, addressed deliveries and stopping choices
// for every finite tape. No coupling, independence or equal timing premise.
pub proof fn adaptive_run<S,C,K,A,O,U,H>(s:spec_fn(K,nat)->A,k:K,w:j::World<S,C,Compact<O>,U,H>,
    e:j::Env<Full<A,O>,U>,f:j::Host<Full<A,O>,H>,state:S,h:j::History<Compact<O>>,tape:Seq<C>)
    ensures j::run(machine(s,k,w),e,f,(state,progress(j::host_history(h))),expand_env(s,k,h),tape)
        ==expand_env(s,k,j::run(w,env(s,k,e),host(s,k,f),state,h,tape)),
    decreases tape.len(),
{
    public_only(s,k,h);
    if tape.len()>0 {
        if let Some(cmd)=env(s,k,e)(h) {
            let (z,row)=j::advance(w,host(s,k,f),state,h,cmd,tape[0]);
            append_host(h,row);
            assert(h.push(row).drop_last() =~= h);
            assert(j::host_history(h.push(row)).drop_last() =~= j::host_history(h));
            adaptive_run(s,k,w,e,f,z,h.push(row),tape.skip(1));
        }
    }
}

pub open spec fn project<S,C,A,O,U,H>(w:j::World<S,C,Full<A,O>,U,H>)->j::World<S,C,Compact<O>,U,H> {
    |st:S,u:U,a:H,c:C| {
        let (z,visible,delivered)=w(st,u,a,c);
        (z,(visible.instructions.len(),visible.observation),delivered)
    }
}

// Check only reached rows on the original world's own tape. No restriction
// on the times, sizes of intervals, failures or other observations.
pub open spec fn conforms<S,C,K,A,O,U,H>(s:spec_fn(K,nat)->A,k:K,w:j::World<S,C,Full<A,O>,U,H>,
    e:j::Env<Full<A,O>,U>,f:j::Host<Full<A,O>,H>,state:S,h:j::History<Full<A,O>>,pos:nat,tape:Seq<C>)->bool
    decreases tape.len(),
{
    tape.len()==0 || match e(h) {
        None=>true,
        Some(cmd)=>{
            let (z,row)=j::advance(w,f,state,h,cmd,tape[0]);
            let n=row.public.instructions.len();
            &&& row.public==interval(s,k,pos,(n,row.public.observation))
            &&& conforms(s,k,w,e,f,z,h.push(row),pos+n,tape.skip(1))
        },
    }
}

pub proof fn original_run<S,C,K,A,O,U,H>(s:spec_fn(K,nat)->A,k:K,w:j::World<S,C,Full<A,O>,U,H>,
    e:j::Env<Full<A,O>,U>,f:j::Host<Full<A,O>,H>,state:S,h:j::History<Compact<O>>,tape:Seq<C>)
    requires conforms(s,k,w,e,f,state,expand_env(s,k,h),progress(j::host_history(h)),tape),
    ensures j::run(w,e,f,state,expand_env(s,k,h),tape)
        ==expand_env(s,k,j::run(project(w),env(s,k,e),host(s,k,f),state,h,tape)),
    decreases tape.len(),
{
    public_only(s,k,h);
    if tape.len()>0 {
        if let Some(cmd)=env(s,k,e)(h) {
            let (z,row)=j::advance(project(w),host(s,k,f),state,h,cmd,tape[0]);
            append_host(h,row);
            assert(h.push(row).drop_last() =~= h);
            assert(j::host_history(h.push(row)).drop_last() =~= j::host_history(h));
            original_run(s,k,w,e,f,z,h.push(row),tape.skip(1));
        }
    }
}

// Expanding the simulator's publication is a legal simulator: proposal
// sees its existing state, host action and own coins; publication additionally
// sees only the permitted release. The functionality is unchanged.
pub open spec fn proposal<M,H,T,D>(p:j::Propose<M,H,T,D>)->j::Propose<(M,nat),H,T,D> {
    |state:(M,nat),action:H,coin:T| p(state.0,action,coin)
}
pub open spec fn publication<M,H,D,L,T,K,A,O>(s:spec_fn(K,nat)->A,k:K,b:j::Publish<M,H,D,L,T,Compact<O>>)
    ->j::Publish<(M,nat),H,D,L,T,Full<A,O>> {
    |state:(M,nat),action:H,d:D,l:L,coin:T| {
        let (m,c)=b(state.0,action,d,l,coin);
        ((m,state.1+c.0),interval(s,k,state.1,c))
    }
}
pub proof fn ideal_step<F,M,T,B,K,A,O,U,H,D,L>(s:spec_fn(K,nat)->A,k:K,
    p:j::Propose<M,H,T,D>,g:j::Functionality<F,U,H,D,B,L>,b:j::Publish<M,H,D,L,T,Compact<O>>,
    fs:F,ms:M,pos:nat,u:U,h:H,fc:B,sc:T)
    ensures ({
        let full=j::ideal(proposal(p),g,publication(s,k,b))((fs,(ms,pos)),u,h,(fc,sc));
        let lifted=machine(s,k,j::ideal(p,g,b))(((fs,ms),pos),u,h,(fc,sc));
        &&& full.1==lifted.1 && full.2==lifted.2
        &&& full.0==(lifted.0.0.0,(lifted.0.0.1,lifted.0.1))
    }),
{}

pub proof fn ideal_run<F,M,T,B,K,A,O,U,H,D,L>(s:spec_fn(K,nat)->A,k:K,
    p:j::Propose<M,H,T,D>,g:j::Functionality<F,U,H,D,B,L>,b:j::Publish<M,H,D,L,T,Compact<O>>,
    e:j::Env<Full<A,O>,U>,f:j::Host<Full<A,O>,H>,fs:F,ms:M,pos:nat,h:j::History<Full<A,O>>,tape:Seq<(B,T)>)
    ensures j::run(j::ideal(proposal(p),g,publication(s,k,b)),e,f,(fs,(ms,pos)),h,tape)
        ==j::run(machine(s,k,j::ideal(p,g,b)),e,f,((fs,ms),pos),h,tape),
    decreases tape.len(),
{
    if tape.len()>0 {
        if let Some(cmd)=e(h) {
            let action=f(j::host_history(h),cmd.1);
            ideal_step(s,k,p,g,b,fs,ms,pos,cmd.0,action,tape[0].0,tape[0].1);
            let (z,row)=j::advance(machine(s,k,j::ideal(p,g,b)),f,((fs,ms),pos),h,cmd,tape[0]);
            ideal_run(s,k,p,g,b,e,f,z.0.0,z.0.1,z.1,h.push(row),tape.skip(1));
        }
    }
}

pub open spec fn erase_env<A,O>(h:j::History<Full<A,O>>)->j::History<Compact<O>> {
    h.map(|_:int,r:j::Round<Full<A,O>>| j::Round{signal:r.signal,
        public:(r.public.instructions.len(),r.public.observation),private:r.private})
}

pub proof fn inverse<K,A,O>(s:spec_fn(K,nat)->A,k:K,h:j::History<Compact<O>>)
    ensures erase_env(expand_env(s,k,h))==h,
    decreases h.len(),
{
    if h.len()>0 {
        let p=h.drop_last();inverse(s,k,p);
        let a=expand_env(s,k,p);let row=expand_env(s,k,h).last();
        assert(erase_env(a.push(row)).drop_last() =~= erase_env(a));
        assert(h =~= p.push(h.last()));
        assert(erase_env(a.push(row)) =~= h);
    }
}

// Pointwise on independently chosen tapes: the real experiment is the given
// original world and the ideal experiment uses a legal proposal/functionality/
// publication. All subsequent tests and weighted execution laws inherit the
// same two views under deterministic expansion, including adaptive stops.
pub proof fn both_arms<S,C,F,M,T,B,K,A,O,U,H,D,L>(s:spec_fn(K,nat)->A,k:K,
    w:j::World<S,C,Full<A,O>,U,H>,p:j::Propose<M,H,T,D>,g:j::Functionality<F,U,H,D,B,L>,
    b:j::Publish<M,H,D,L,T,Compact<O>>,e:j::Env<Full<A,O>,U>,f:j::Host<Full<A,O>,H>,
    state:S,fs:F,ms:M,lc:Seq<C>,rc:Seq<(B,T)>)
    requires conforms(s,k,w,e,f,state,Seq::empty(),0,lc),
    ensures ({
        let eh=env(s,k,e);let fh=host(s,k,f);
        let original=j::run(w,e,f,state,Seq::empty(),lc);
        let ideal=j::run(j::ideal(proposal(p),g,publication(s,k,b)),e,f,(fs,(ms,0nat)),Seq::empty(),rc);
        let x=j::run(project(w),eh,fh,state,Seq::empty(),lc);
        let y=j::run(j::ideal(p,g,b),eh,fh,(fs,ms),Seq::empty(),rc);
        &&& original==expand_env(s,k,x) && ideal==expand_env(s,k,y)
        &&& erase_env(original)==x && erase_env(ideal)==y
        &&& (original==ideal <==> x==y)
    }),
{
    let h=Seq::<j::Round<Compact<O>>>::empty();
    assert(j::host_history(h) =~= Seq::empty());
    original_run(s,k,w,e,f,state,h,lc);
    adaptive_run(s,k,j::ideal(p,g,b),e,f,(fs,ms),h,rc);
    ideal_run(s,k,p,g,b,e,f,fs,ms,0,Seq::empty(),rc);
    inverse(s,k,j::run(project(w),env(s,k,e),host(s,k,f),state,h,lc));
    inverse(s,k,j::run(j::ideal(p,g,b),env(s,k,e),host(s,k,f),(fs,ms),h,rc));
}
}
