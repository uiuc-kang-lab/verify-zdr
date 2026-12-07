//! Causal ideal scheduler for a pre-EOF session with no authorized record.
use crate::{addressed::Address,jittered_recipient::Clock,joint as j,paired_failure as pair,
    pre_eof_failure as f,reader_tail as r,terminal_output as o,write_skew::Probe};
use vstd::prelude::*;

verus! {
// Retain the backend's exact public output. Only the deadline opportunity
// is needed by the protected recipient; its reply stays off the public wire.
pub open spec fn ideal<S,A,C,P>(owner:Address,deadline:nat,net:Clock<S,A,C,P>)
    ->j::World<(r::Reader,S),((),C),P,Probe,A> {
    let propose=|s:S,a:A,c:C| {let (next,p,now,_,dispatch)=net(s,a,c);
        (next,p,now>=deadline && dispatch)};
    let receive=|pipe:r::Reader,req:Probe,_a:A,d:(S,P,bool),_k:()| {
        let (reader,rows)=r::step(owner,pipe,d.2,req);
        (reader,(),rows)
    };
    let publish=|_s:S,_a:A,d:(S,P,bool),_release:(),_c:C| (d.0,d.1);
    j::ideal(propose,receive,publish)
}

// Drop the internal failure notification. The simulator receives only its
// own backend coin; the no-record functionality takes no private coin.
pub open spec fn coins<C>(t:pair::Tape<C>)->Seq<((),C)> {
    t.map(|_:int,c:(C,bool)| ((),c.0))
}

pub proof fn implements<S,A,C,P>(owner:Address,deadline:nat,net:Clock<S,A,C,P>,env:j::Env<P,Probe>,
    host:j::Host<P,A>,s:S,pipe:r::Reader,h:j::History<P>,t:pair::Tape<C>)
    ensures j::run(ideal(owner,deadline,net),env,host,(pipe,s),h,coins(t))==
        j::run(f::world(owner,deadline,net),env,host,(s,pipe,true),h,t),
    decreases t.len(),
{
    if t.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();
        let (next,x)=j::advance(ideal(owner,deadline,net),host,(pipe,s),h,cmd,coins(t)[0]);
        let (v,y)=j::advance(f::world(owner,deadline,net),host,(s,pipe,true),h,cmd,t[0]);
        assert(v==(next.1,next.0,true) && x==y);
        assert(coins(t).skip(1) =~= coins(t.skip(1)));
        implements(owner,deadline,net,env,host,next.1,next.0,h.push(x),t.skip(1));
    }
}

// Connect the factored recipient to the established terminal absent-record
// experiment, including an arbitrary adaptive prefix and addressed probes.
pub proof fn absent<S,A,C,P>(owner:Address,deadline:nat,page:nat,slots:nat,net:Clock<S,A,C,P>,env:j::Env<P,Probe>,
    host:j::Host<P,A>,s:S,pipe:r::Reader,h:j::History<P>,t:pair::Tape<C>)
    ensures j::run(ideal(owner,deadline,net),env,host,(pipe,s),h,coins(t))==
        j::run(o::world(owner,page,slots,f::gate(deadline,net)),env,host,
            (s,o::State::Absent{pipe,finished:true,passed:true}),h,t),
{
    implements(owner,deadline,net,env,host,s,pipe,h,t);
    ready(owner,deadline,net,env,host,s,pipe,h,t);
    f::refinement(owner,deadline,net,env,host,(s,pipe,true),h,t);
    o::timeout_suffix(owner,page,slots,f::gate(deadline,net),env,host,s,pipe,true,h,t);
}

proof fn ready<S,A,C,P>(owner:Address,deadline:nat,net:Clock<S,A,C,P>,env:j::Env<P,Probe>,
    host:j::Host<P,A>,s:S,pipe:r::Reader,h:j::History<P>,t:pair::Tape<C>)
    ensures !f::missed(owner,deadline,net,env,host,(s,pipe,true),h,t),
    decreases t.len(),
{
    if t.len()>0 && env(h).is_some() {
        let (v,row)=j::advance(f::world(owner,deadline,net),host,(s,pipe,true),h,env(h).unwrap(),t[0]);
        ready(owner,deadline,net,env,host,v.0,v.1,h.push(row),t.skip(1));
    }
}

pub proof fn comparison<S,R,C,T,A,P>(owner:Address,page:nat,slots:nat,ld:nat,rd:nat,
    left:Clock<S,A,C,P>,right:Clock<R,A,T,P>,env:j::Env<P,Probe>,host:j::Host<P,A>,
    s:pair::State<S>,v:R,pipe:r::Reader,h:j::History<P>,lc:pair::Tape<C>,rc:pair::Tape<T>)
    requires r::valid(s.1,page,slots),r::valid(pipe,page,slots),s.1.data==pipe.data,
    ensures ({
        let actual=j::run(f::world(owner,ld,left),env,host,s,h,lc);
        let simulated=j::run(ideal(owner,rd,right),env,host,(pipe,v),h,coins(rc));
        &&& (actual!=simulated)==pair::first(owner,ld,rd,left,right,env,host,
            s,v,true,pipe.closed,h,lc,rc).is_some()
    }),
{
    implements(owner,rd,right,env,host,v,pipe,h,rc);
    pair::exact(owner,page,slots,ld,rd,left,right,env,host,s,(v,pipe,true),h,lc,rc);
}
}
