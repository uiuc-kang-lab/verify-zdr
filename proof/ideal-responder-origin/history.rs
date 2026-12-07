// Replay all finite adaptive histories of the original two-interface experiment.
// The ghost sidecar records protected resource effects and is never supplied to
// the environment, public host, propose, original publisher, or functionality.
use vstd::prelude::*;
use crate::{resource_joint as game,responder_public::{self as public,Command,Effect}};

verus! {
pub type Decode<M,A,D,L,T> = spec_fn(M,A,D,L,T)->Seq<Command>;
pub open spec fn prop<M,A,T,D>(p:game::Propose<M,A,T,D>)->game::Propose<(M,Seq<Effect>),A,T,D>{
    |s:(M,Seq<Effect>),a:A,t:T|p(s.0,a,t)
}
pub open spec fn emit<M,A,D,L,T,P>(p:game::Publish<M,A,D,L,T,P>,decode:Decode<M,A,D,L,T>)
    ->game::Publish<(M,Seq<Effect>),A,D,L,T,P>
{
    |s:(M,Seq<Effect>),a:A,d:D,l:L,t:T|{
        let (next,pubrow)=p(s.0,a,d,l,t);
        ((next,s.1+public::empty_word(decode(s.0,a,d,l,t))),pubrow)
    }
}
pub open spec fn final_state<S,C,P,U,A>(world:game::World<S,C,P,U,A>,env:game::Env<P,U>,host:game::Host<P,A>,
                         s:S,h:game::History<P>,coins:Seq<C>)->S decreases coins.len(),
{
    if coins.len()==0{s}else{match env(h){None=>s,Some(cmd)=>{
        let (next,row)=game::advance(world,host,s,h,cmd,coins[0]);
        final_state(world,env,host,next,h.push(row),coins.skip(1))
    }}}
}
proof fn append(h:Seq<Effect>,cmds:Seq<Command>)
    requires public::unmaterialized(h),
    ensures public::unmaterialized(h+public::empty_word(cmds)),
{
    let a=public::empty_word(cmds);let s=h+a;
    assert forall|i:int| 0<=i<s.len() implies !(#[trigger] s[i] is Allocated) && !(s[i] is Entered) by {
        if i<h.len(){assert(s[i]==h[i]);}else{
            assert(s[i]==public::empty_effect(cmds[i-h.len()]));
        }
    }
}

pub proof fn public_erasure<F,M,K,T,P,U,A,D,L>(propose:game::Propose<M,A,T,D>,
        functionality:game::Functionality<F,U,A,D,K,L>,publish:game::Publish<M,A,D,L,T,P>,decode:Decode<M,A,D,L,T>,
        env:game::Env<P,U>,host:game::Host<P,A>,f:F,m:M,history:game::History<P>,audit:Seq<Effect>,coins:Seq<(K,T)>)
    requires public::unmaterialized(audit),
    ensures ({
        let orig=game::ideal(propose,functionality,publish);
        let checked=game::ideal(prop(propose),functionality,emit(publish,decode));
        let o=final_state(orig,env,host,(f,m),history,coins);
        let a=final_state(checked,env,host,(f,(m,audit)),history,coins);
        &&& game::run(checked,env,host,(f,(m,audit)),history,coins)==game::run(orig,env,host,(f,m),history,coins)
        &&& o.0==a.0 && o.1==a.1.0 && public::unmaterialized(a.1.1) && audit.is_prefix_of(a.1.1)
    }),
    decreases coins.len(),
{
    let orig=game::ideal(propose,functionality,publish);
    let traced=game::ideal(prop(propose),functionality,emit(publish,decode));
    if coins.len()>0 {
        if let Some(cmd)=env(history){
            let a=host(game::host_history(history),cmd.1);let (k,t)=coins[0];
            let d=propose(m,a,t);let l=functionality(f,cmd.0,a,d,k).1;
            let nextaudit=audit+public::empty_word(decode(m,a,d,l,t));
            append(audit,decode(m,a,d,l,t));
            let (next,row)=game::advance(orig,host,(f,m),history,cmd,coins[0]);
            let (checked,crow)=game::advance(traced,host,(f,(m,audit)),history,cmd,coins[0]);
            assert(crow==row && checked==(next.0,(next.1,nextaudit)));
            public_erasure(propose,functionality,publish,decode,env,host,next.0,next.1,history.push(row),nextaudit,coins.skip(1));
            let tail=final_state(traced,env,host,checked,history.push(row),coins.skip(1)).1.1;
            assert(audit.is_prefix_of(tail)) by{
                assert(tail.take(audit.len() as int) =~= audit);
            }
        }
    }
}
}
