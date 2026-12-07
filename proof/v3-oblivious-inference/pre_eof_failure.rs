//! Recipient pipe while forwarding has not reached a client EOF.
use crate::{addressed::Address,deferred_publication as dep,jittered_recipient::Clock,joint as j,reader_tail as r,
    staged_output as st,terminal_output as o,queue_publication as q,write_skew as skew};
use vstd::prelude::*;

verus! {
// The deadline and dispatch bit use the local clock. The second coin is
// the arm's own pre-EOF failure notification. It is never a public row.
pub open spec fn world<S,A,C,P>(owner:Address,deadline:nat,net:Clock<S,A,C,P>)
    ->j::World<(S,r::Reader,bool),(C,bool),P,skew::Probe,A> {
    |s:(S,r::Reader,bool),req:skew::Probe,a:A,c:(C,bool)| {
        let (next,p,now,_,dispatch)=net(s.0,a,c.0);
        let failed=s.2 || c.1;
        let (reader,rows)=r::step(owner,s.1,failed && now>=deadline && dispatch,req);
        ((next,reader,failed),p,rows)
    }
}

pub open spec fn gate<S,A,C,P>(deadline:nat,net:Clock<S,A,C,P>)->st::Backend<S,A,C,P> {
    |s:S,a:A,c:C| {let (next,p,now,_,dispatch)=net(s,a,c);
        (next,p,true,now>=deadline && dispatch)}
}

// Follow the actually reached prefix. A failure is late only if a close
// could have been dispatched while the collector was still running.
pub open spec fn missed<S,A,C,P>(owner:Address,deadline:nat,net:Clock<S,A,C,P>,env:j::Env<P,skew::Probe>,
    host:j::Host<P,A>,s:(S,r::Reader,bool),h:j::History<P>,t:Seq<(C,bool)>)->bool
    decreases t.len(),
{
    if t.len()==0 || env(h).is_none() {false} else {
        let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);
        let (_,_,_,close)=gate(deadline,net)(s.0,a,t[0].0);
        let (next,row)=j::advance(world(owner,deadline,net),host,s,h,cmd,t[0]);
        (!s.1.closed && !next.2 && close) || missed(owner,deadline,net,env,host,next,h.push(row),t.skip(1))
    }
}

// The reference arm always passes the empty write. Prior to the first
// close opportunity the real arm may still be running on any round.
pub proof fn refinement<S,A,C,P>(owner:Address,deadline:nat,net:Clock<S,A,C,P>,env:j::Env<P,skew::Probe>,
    host:j::Host<P,A>,s:(S,r::Reader,bool),h:j::History<P>,t:Seq<(C,bool)>)
    requires !missed(owner,deadline,net,env,host,s,h,t),
    ensures j::run(world(owner,deadline,net),env,host,s,h,t)==j::run(o::timed_out(owner,gate(deadline,net)),
        env,host,(s.0,s.1,true),h,t),
    decreases t.len(),
{
    if t.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();
        let (next,row)=j::advance(world(owner,deadline,net),host,s,h,cmd,t[0]);
        let (v,y)=j::advance(o::timed_out(owner,gate(deadline,net)),host,(s.0,s.1,true),h,cmd,t[0]);
        assert(v==(next.0,next.1,true) && row==y);
        refinement(owner,deadline,net,env,host,next,h.push(row),t.skip(1));
    }
}

// Only a recipient probe that can see different close bits distinguishes
// a late failure from a worker that was ready by its first deadline.
pub open spec fn sampled<S,A,C,P>(owner:Address,deadline:nat,net:Clock<S,A,C,P>,env:j::Env<P,skew::Probe>,
    host:j::Host<P,A>,s:(S,r::Reader,bool),closed:bool,h:j::History<P>,t:Seq<(C,bool)>)->bool
    decreases t.len(),
{
    if t.len()==0 || env(h).is_none() {false} else {
        let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);
        let last=closed || gate(deadline,net)(s.0,a,t[0].0).3;
        let (next,row)=j::advance(world(owner,deadline,net),host,s,h,cmd,t[0]);
        (next.1.closed!=last && r::samples_close(owner,s.1.data.len(),cmd.0)) ||
            sampled(owner,deadline,net,env,host,next,last,h.push(row),t.skip(1))
    }
}

pub proof fn exact<S,A,C,P>(owner:Address,deadline:nat,page:nat,slots:nat,net:Clock<S,A,C,P>,
    env:j::Env<P,skew::Probe>,host:j::Host<P,A>,s:(S,r::Reader,bool),v:r::Reader,h:j::History<P>,t:Seq<(C,bool)>)
    requires r::valid(s.1,page,slots),r::valid(v,page,slots),s.1.data==v.data,
    ensures ({
        let l=world(owner,deadline,net);let rr=o::timed_out(owner,gate(deadline,net));
        let diff=j::run(l,env,host,s,h,t)!=j::run(rr,env,host,(s.0,v,true),h,t);
        &&& diff==sampled(owner,deadline,net,env,host,s,v.closed,h,t)
    }),
    decreases t.len(),
{
    let l=world(owner,deadline,net);let rr=o::timed_out(owner,gate(deadline,net));
    j::exact_first(l,rr,env,host,s,(s.0,v,true),h,t,t);
    if t.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);
        let close=gate(deadline,net)(s.0,a,t[0].0).3;
        let (next,x)=j::advance(l,host,s,h,cmd,t[0]);
        let (q,y)=j::advance(rr,host,(s.0,v,true),h,cmd,t[0]);
        r::same_bytes(owner,s.1,v,page,slots,next.2 && close,close,cmd.0);
        if x==y {exact(owner,deadline,page,slots,net,env,host,next,q.1,h.push(x),t.skip(1));}
    }
}

// The opposite arm may publish its genuine answer. A late failure on this arm
// is charged only when sampled, separately from the reached public, admission, and close differences.
pub proof fn asymmetric<S,R,A,C,T,P>(owner:Address,deadline:nat,page:nat,slots:nat,weights:Seq<f32>,
    request:Seq<u8>,s:(S,r::Reader,bool),rs:R,rp:r::Reader,v:dep::ProtectedResult,stop:bool,
    net:Clock<S,A,C,P>,right:st::Backend<R,A,T,P>,env:j::Env<P,skew::Probe>,host:j::Host<P,A>,
    h:j::History<P>,lc:Seq<(C,bool)>,rc:Seq<dep::Tick<T>>)
    requires dep::initial(owner,v,stop,weights,request,rp,page,slots),r::valid(s.1,page,slots),
        s.1.data==rp.data,lc.len()==rc.len(),
    ensures ({
        let a=j::run(world(owner,deadline,net),env,host,s,h,lc);
        let b=j::run(dep::world(owner,page,slots,v,right),env,host,(rs,dep::Phase::Waiting(rp)),h,rc);
        let late=sampled(owner,deadline,net,env,host,s,s.1.closed,h,lc);
        let hit=o::first(owner,page,slots,gate(deadline,net),right,env,host,
            (s.0,o::State::Absent{pipe:s.1,finished:true,passed:true}),
            (rs,dep::project(owner,v,dep::Phase::Waiting(rp))),h,lc,dep::projected_tape(false,rc));
        &&& a!=b ==> late || hit.is_some()
        &&& !late && q::released(v.reply,v.published,v.successful).unwrap_or(seq![]).len()==0
            ==> (a!=b)==hit.is_some()
    }),
{
    if !sampled(owner,deadline,net,env,host,s,s.1.closed,h,lc) {
        exact(owner,deadline,page,slots,net,env,host,s,s.1,h,lc);
        dep::asymmetric_timeout(owner,page,slots,weights,request,s.0,s.1,true,rs,rp,v,stop,
            gate(deadline,net),right,env,host,h,lc,rc);
    }
}
}
