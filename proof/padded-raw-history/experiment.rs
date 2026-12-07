//! A finite experiment where the next choice precedes observation of its socket outcome.
use vstd::prelude::*;
use confined_boundary::stream::Raw;
use crate::{actors as a,demand as d,ideal,joint as g,pending,raw_history as h,schedule,timed,wire_port};
verus! {
#[verifier::reject_recursive_types(B)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(K)]
pub struct Runtime<T,K,B,C> {
    pub config:a::Config,pub observer:h::Observer,pub ports:a::Ports<B,C>,
    pub core:g::World<T,K,schedule::Public,g::Bytes,schedule::Action>,pub memory:spec_fn(T)->ideal::Memory,
}
pub struct State<S:Raw,T,B>{
    pub lanes:Seq<d::Lane<S>>,pub core:T,pub actor:a::System<B>,pub history:h::Full,
}
pub struct Tick<S:Raw,K,C> {pub after:Seq<d::Lane<S>>,pub observed:d::Observation,pub coin:(K,C)}
pub open spec fn separate<A>(act:timed::Action<A>,lanes:nat)->bool{
    match act {
        timed::Action::Begin(k) | timed::Action::Poll(k)=>k.socket>=lanes,
        timed::Action::Ordinary(schedule::Action::Read(q))=>q.address>=lanes,
        _=>true,
    }
}
pub open spec fn step<S:Raw,T,K,B,C>(p:Runtime<T,K,B,C>,s:State<S,T,B>,x:Tick<S,K,C>)->Option<State<S,T,B>>{
    match h::turn(p.observer,s.history).0 {
        None=>None,
        Some((b,signal,h::Choice::Original(act)))=>{
            if !separate(act,s.lanes.len()){None}else{
                let w=timed::lift(p.core,p.memory,a::policy(p.config,p.ports),true);
                let (n,e,private)=w((s.core,s.actor),b,act,x.coin);
                Some(State{lanes:s.lanes,core:n.0,actor:n.1,history:s.history.push(h::ordinary(signal,e,private))})
            }
        },
        Some((_,_,h::Choice::Receive(k))) | Some((_,_,h::Choice::Finish(k)))=>{
            if wire_port::query((p.memory)(s.core),pending::query(k))!=Some(k){None}else{
                if let Some(raw)=h::physical(p.observer,s.history,s.lanes,x.after,x.observed){
                    Some(State{lanes:x.after,history:s.history.push(raw),..s})
                }else{match h::completed(p.observer,s.history,s.lanes,x.after,x.observed,
                    p.core,p.config,p.ports,s.core,s.actor,x.coin.0){
                    Some((n,e))=>Some(State{lanes:x.after,core:n.0,actor:n.1,history:s.history.push(e)}),
                    None=>None,
                }}
            }
        },
    }
}
pub proof fn one<S:Raw,T,K,B,C>(p:Runtime<T,K,B,C>,s:State<S,T,B>,x:Tick<S,K,C>)
    requires s.actor.1==a::replay(p.config,h::project(s.history)),step(p,s,x).is_some(),
    ensures ({let t=step(p,s,x).unwrap();
        &&& t.actor.1==a::replay(p.config,h::project(t.history))
        &&& t.history.drop_last()==s.history
        &&& h::decisions(p.observer,t.history)==h::decisions(p.observer,s.history)+h::turn(p.observer,s.history).1
        &&& t.history.last().public is Physical ==> t.core==s.core && t.actor==s.actor && t.history.last().private.len()==0
    }),
{
    let t=step(p,s,x).unwrap();let prev=h::project(s.history);
    let (b,signal,act)=h::turn(p.observer,s.history).0.unwrap();
    match act {
        h::Choice::Original(orig)=>{
            a::reached(p.config,p.ports,p.core,p.memory,s.core,s.actor,orig,b,x.coin,prev,true);
            let w=timed::lift(p.core,p.memory,a::policy(p.config,p.ports),true);
            let (_,e,private)=w((s.core,s.actor),b,orig,x.coin);
            let xrow=g::Round{signal:b,public:e,private};
            let yrow=g::Round{signal,public:e,private};
            assert(t.history.drop_last() =~= s.history);
            assert(h::project(t.history)==prev.push(yrow));
            assert(prev.push(xrow).drop_last() =~= prev);assert(prev.push(yrow).drop_last() =~= prev);
            assert(a::next(p.config,s.actor.1,xrow)==a::next(p.config,s.actor.1,yrow));
        },
        h::Choice::Receive(k)=>{
            h::reached(p.observer,s.history,s.lanes,x.after,x.observed,p.config);
            assert(t.history.drop_last() =~= s.history);
        },
        h::Choice::Finish(k)=>{
            let v=x.observed->Complete_1;
            h::delivered(p.observer,s.history,s.lanes,x.after,k,v,p.core,p.config,p.ports,s.core,s.actor,x.coin.0);
            assert(t.history.drop_last() =~= s.history);
        },
    }
}
pub open spec fn run<S:Raw,T,K,B,C>(p:Runtime<T,K,B,C>,s:State<S,T,B>,tape:Seq<Tick<S,K,C>>)
    ->Option<(State<S,T,B>,bool)> decreases tape.len(){
    if tape.len()==0{Some((s,false))}
    else if h::turn(p.observer,s.history).0.is_none(){Some((s,true))}
    else{match step(p,s,tape[0]){None=>None,Some(n)=>run(p,n,tape.skip(1))}}
}
pub proof fn retained<S:Raw,T,K,B,C>(p:Runtime<T,K,B,C>,s:State<S,T,B>,tape:Seq<Tick<S,K,C>>)
    requires s.actor.1==a::replay(p.config,h::project(s.history)),
    ensures run(p,s,tape) matches Some((t,stopped)) ==> t.actor.1==a::replay(p.config,h::project(t.history))
        && (stopped ==> h::turn(p.observer,t.history).0.is_none()),
    decreases tape.len(),
{
    if tape.len()>0 && h::turn(p.observer,s.history).0.is_some(){
        if let Some(n)=step(p,s,tape[0]){one(p,s,tape[0]);retained(p,n,tape.skip(1));}
    }
}
pub open spec fn evaluate<S:Raw,T,K,B,C>(p:Runtime<T,K,B,C>,s:State<S,T,B>,tape:Seq<Tick<S,K,C>>)
    ->Option<(bool,crate::mixed::Trace)> {
    match run(p,s,tape){Some((t,stopped))=>Some(h::score(p.config,p.observer,t.history,stopped)),None=>None}
}

pub proof fn exact<S:Raw,T,K,B,C>(p:Runtime<T,K,B,C>,s:State<S,T,B>,tape:Seq<Tick<S,K,C>>,z:a::Observer)
    requires p.observer==h::lift(z),s.lanes.len()==0,
    ensures ({
        let w=timed::lift(p.core,p.memory,a::policy(p.config,p.ports),true);
        let out=run(p,s,tape);let coins=tape.map(|_,v:Tick<S,K,C>|v.coin);
        &&& out.is_some()
        &&& h::project(out.unwrap().0.history)==g::run(w,z.env,z.host,(s.core,s.actor),h::project(s.history),coins)
        &&& h::accounting(out.unwrap().0.history)==h::accounting(s.history)
    }),
    decreases tape.len(),
{
    h::projects(s.history);
    if tape.len()>0 {
        if let Some(cmd)=(z.env)(h::project(s.history)){
            let w=timed::lift(p.core,p.memory,a::policy(p.config,p.ports),true);
            let (n,r)=g::advance(w,z.host,(s.core,s.actor),h::project(s.history),cmd,tape[0].coin);
            let t=step(p,s,tape[0]).unwrap();assert(t.history.drop_last() =~= s.history);
            assert(h::project(t.history)==h::project(s.history).push(r));
            assert(tape.map(|_,v:Tick<S,K,C>|v.coin).skip(1) =~= tape.skip(1).map(|_,v:Tick<S,K,C>|v.coin));
            exact(p,t,tape.skip(1),z);
        }
    }
}
pub proof fn adaptive_stop<S:Raw,T,K,B,C>(p:Runtime<T,K,B,C>,s:State<S,T,B>,tape:Seq<Tick<S,K,C>>,z:a::Observer,k:wire_port::Read,
    cut:usize,physical_demand:usize,bytes:Vec<u8>,marker:u8)
    requires p.observer==h::sample(z,k,marker),tape.len()>=2,0<bytes.len()<physical_demand,bytes[0]==marker,
        tape[0].observed==d::Observation::Raw(k,cut,physical_demand,d::RawRow::Bytes(bytes)),
        h::physical(p.observer,s.history,s.lanes,tape[0].after,tape[0].observed).is_some(),
        wire_port::query((p.memory)(s.core),pending::query(k))==Some(k),
    ensures ({let out=run(p,s,tape);let t=out.unwrap().0;
        &&& out.is_some() && out.unwrap().1 && t==step(p,s,tape[0]).unwrap()
        &&& t.core==s.core && t.actor==s.actor && t.history.len()==s.history.len()+1
        &&& h::project(t.history)==h::project(s.history)
    }),
{
    h::adaptive(z,s.history,s.lanes,tape[0].after,k,cut,physical_demand,bytes,marker);
    h::reached(p.observer,s.history,s.lanes,tape[0].after,tape[0].observed,p.config);
    reveal_with_fuel(run,2);
}
}
