//! Start the recipient comparison before either protected publication decision.
use crate::{addressed::{self,Address},experiment as e,joint as j,queue_publication as q,
    reader_tail as r,staged_output as st,terminal_output as o,write_skew as skew};
use confined_inference::v3_wire as wire;
use vstd::prelude::*;

verus! {
pub struct ProtectedResult {pub queue:e::State<()>,pub reply:Seq<u8>,pub published:bool,pub successful:bool}
pub enum Phase { Waiting(r::Reader), Resolved(o::State) }
pub type Tick<C>=(C,bool,bool); // public backend coin, private resolution, protected completion

pub open spec fn project(owner:Address,private:ProtectedResult,state:Phase)->o::State {
    match state {
        Phase::Waiting(pipe)=>q::disposition(owner,private.queue,private.reply,private.published,
            private.successful,pipe),
        Phase::Resolved(out)=>out,
    }
}

pub open spec fn world<S,A,C,P>(owner:Address,page:nat,slots:nat,private:ProtectedResult,
    net:st::Backend<S,A,C,P>)->j::World<(S,Phase),Tick<C>,P,skew::Probe,A> {
    |s:(S,Phase),req:skew::Probe,act:A,t:Tick<C>| {
        match s.1 {
            Phase::Waiting(pipe) if !t.1=>{
                let (next,public,_,_)=net(s.0,act,t.0);
                let (pipe,rows)=r::step(owner,pipe,false,req);
                ((next,Phase::Waiting(pipe)),public,rows)
            },
            _=>{
                let (next,public,rows)=o::world(owner,page,slots,net)((s.0,project(owner,private,s.1)),
                    req,act,(t.0,t.2));
                ((next.0,Phase::Resolved(next.1)),public,rows)
            },
        }
    }
}

// This is a proof projection onto the established terminal game. Its
// activation bit is never sent to the host or to the other arm.
pub open spec fn projected_tape<C>(resolved:bool,t:Seq<Tick<C>>)->Seq<(C,bool)>
    decreases t.len(),
{
    if t.len()==0 {seq![]} else {
        let active=resolved || t[0].1;
        seq![(t[0].0,active && t[0].2)]+projected_tape(active,t.skip(1))
    }
}

pub proof fn refinement<S,A,C,P>(owner:Address,page:nat,slots:nat,private:ProtectedResult,
    net:st::Backend<S,A,C,P>,env:j::Env<P,skew::Probe>,host:j::Host<P,A>,s:(S,Phase),
    h:j::History<P>,t:Seq<Tick<C>>)
    ensures j::run(world(owner,page,slots,private,net),env,host,s,h,t)==
        j::run(o::world(owner,page,slots,net),env,host,(s.0,project(owner,private,s.1)),h,
            projected_tape(s.1 is Resolved,t)),
    decreases t.len(),
{
    if t.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();
        let w=world(owner,page,slots,private,net);let ow=o::world(owner,page,slots,net);
        let pt=projected_tape(s.1 is Resolved,t);
        let (l,x)=j::advance(w,host,s,h,cmd,t[0]);
        let (v,y)=j::advance(ow,host,(s.0,project(owner,private,s.1)),h,cmd,pt[0]);
        assert(pt.skip(1) =~= projected_tape(l.1 is Resolved,t.skip(1)));
        assert(project(owner,private,l.1)==v.1 && x==y && l.0==v.0);
        refinement(owner,page,slots,private,net,env,host,l,h.push(x),t.skip(1));
    }
}

pub open spec fn initial(owner:Address,p:ProtectedResult,stop:bool,weights:Seq<f32>,request:Seq<u8>,
    pipe:r::Reader,page:nat,slots:nat)->bool {
    let m=q::released(p.reply,p.published,p.successful);
    &&& e::coherent(p.queue) && !p.queue.0.used.contains(addressed::key(owner))
    &&& p.published && p.successful ==> wire::genuine(weights,request,p.reply,stop)
    &&& r::valid(pipe,page,slots) && !pipe.closed && slots>0
    &&& m.is_some() ==> m.unwrap().len()<page && pipe.data.len()+m.unwrap().len()<=i32::MAX
}

proof fn start(owner:Address,p:ProtectedResult,stop:bool,weights:Seq<f32>,request:Seq<u8>,
    sink:r::Reader,page:nat,slots:nat)
    requires initial(owner,p,stop,weights,request,sink,page,slots),
    ensures ({
        let state=project(owner,p,Phase::Waiting(sink));
        let m=q::released(p.reply,p.published,p.successful);
        &&& o::valid(owner,state,m,page,slots) && o::pipe(state)==sink
        &&& stop ==> m.is_none()
    }),
{
    if p.published && p.successful {
        q::terminal_publication(owner,p.queue,weights,request,p.reply,stop,true,true,sink,page,slots);
    } else {
        assert(!p.queue.0.awaiting_receipt.contains_key(addressed::key(owner)));
    }
}

pub proof fn both<S,R,A,C,T,P>(owner:Address,page:nat,slots:nat,weights:Seq<f32>,request:Seq<u8>,
    l:ProtectedResult,v:ProtectedResult,stop_l:bool,stop_r:bool,ls:S,rs:R,lp:r::Reader,rp:r::Reader,
    left:st::Backend<S,A,C,P>,right:st::Backend<R,A,T,P>,env:j::Env<P,skew::Probe>,
    host:j::Host<P,A>,h:j::History<P>,lc:Seq<Tick<C>>,rc:Seq<Tick<T>>)
    requires initial(owner,l,stop_l,weights,request,lp,page,slots),
        initial(owner,v,stop_r,weights,request,rp,page,slots),lp.data==rp.data,lc.len()==rc.len(),
    ensures ({
        let a=j::run(world(owner,page,slots,l,left),env,host,(ls,Phase::Waiting(lp)),h,lc);
        let b=j::run(world(owner,page,slots,v,right),env,host,(rs,Phase::Waiting(rp)),h,rc);
        let hit=o::first(owner,page,slots,left,right,env,host,(ls,project(owner,l,Phase::Waiting(lp))),
            (rs,project(owner,v,Phase::Waiting(rp))),h,projected_tape(false,lc),projected_tape(false,rc));
        let lm=q::released(l.reply,l.published,l.successful);
        let rm=q::released(v.reply,v.published,v.successful);
        &&& lm.is_some() && rm.is_some() ==> lm==rm
        &&& a!=b ==> hit.is_some()
        &&& q::released(l.reply,l.published,l.successful).unwrap_or(seq![]).len()==0 &&
            q::released(v.reply,v.published,v.successful).unwrap_or(seq![]).len()==0 ==> (a!=b)==hit.is_some()
    }),
{
    refinement(owner,page,slots,l,left,env,host,(ls,Phase::Waiting(lp)),h,lc);
    refinement(owner,page,slots,v,right,env,host,(rs,Phase::Waiting(rp)),h,rc);
    length(false,lc);length(false,rc);
    start(owner,l,stop_l,weights,request,lp,page,slots);
    start(owner,v,stop_r,weights,request,rp,page,slots);
    let lm=q::released(l.reply,l.published,l.successful);let rm=q::released(v.reply,v.published,v.successful);
    if lm.is_some() && rm.is_some() {q::canonical(weights,request,l.reply,v.reply,false);}
    let s=(ls,project(owner,l,Phase::Waiting(lp)));let r=(rs,project(owner,v,Phase::Waiting(rp)));
    let lt=projected_tape(false,lc);let rt=projected_tape(false,rc);
    o::joint(owner,page,slots,left,right,env,host,s,r,lm,rm,h,lt,rt);
    let hit=o::first(owner,page,slots,left,right,env,host,s,r,h,lt,rt);
    if lm.unwrap_or(seq![]).len()==0 && rm.unwrap_or(seq![]).len()==0 {
        assert(hit!=Some(st::Cause::Admission));
        if let Some(c)=hit {match c {st::Cause::Admission=>{},_=>{}}}
    }
}

// A public collection timeout on one arm never suppresses a genuine
// result on the other. Compare from the common prefix at that cut.
pub proof fn asymmetric_timeout<S,R,A,C,T,P>(owner:Address,page:nat,slots:nat,weights:Seq<f32>,
    request:Seq<u8>,ls:S,lp:r::Reader,passed:bool,rs:R,rp:r::Reader,v:ProtectedResult,stop:bool,
    left:st::Backend<S,A,C,P>,right:st::Backend<R,A,T,P>,env:j::Env<P,skew::Probe>,
    host:j::Host<P,A>,h:j::History<P>,lc:Seq<(C,bool)>,rc:Seq<Tick<T>>)
    requires initial(owner,v,stop,weights,request,rp,page,slots),r::valid(lp,page,slots),
        lp.closed ==> passed,lp.data==rp.data,lc.len()==rc.len(),
    ensures ({
        let a=j::run(o::timed_out(owner,left),env,host,(ls,lp,passed),h,lc);
        let b=j::run(world(owner,page,slots,v,right),env,host,(rs,Phase::Waiting(rp)),h,rc);
        let hit=o::first(owner,page,slots,left,right,env,host,
            (ls,o::State::Absent{pipe:lp,finished:true,passed}),
            (rs,project(owner,v,Phase::Waiting(rp))),h,lc,projected_tape(false,rc));
        &&& a!=b ==> hit.is_some()
        &&& q::released(v.reply,v.published,v.successful).unwrap_or(seq![]).len()==0
            ==> (a!=b)==hit.is_some()
    }),
{
    o::timeout_suffix(owner,page,slots,left,env,host,ls,lp,passed,h,lc);
    refinement(owner,page,slots,v,right,env,host,(rs,Phase::Waiting(rp)),h,rc);
    start(owner,v,stop,weights,request,rp,page,slots);
    length(false,rc);
    let l=(ls,o::State::Absent{pipe:lp,finished:true,passed});
    let r=(rs,project(owner,v,Phase::Waiting(rp)));
    let m=q::released(v.reply,v.published,v.successful);
    let t=projected_tape(false,rc);
    o::joint(owner,page,slots,left,right,env,host,l,r,None,m,h,lc,t);
    if m.unwrap_or(seq![]).len()==0 {
        let hit=o::first(owner,page,slots,left,right,env,host,l,r,h,lc,t);
        assert(hit!=Some(st::Cause::Admission));
        if let Some(c)=hit {match c {st::Cause::Admission=>{},_=>{}}}
    }
}

proof fn length<C>(resolved:bool,t:Seq<Tick<C>>)
    ensures projected_tape(resolved,t).len()==t.len(),
    decreases t.len(),
{
    if t.len()>0 {length(resolved || t[0].1,t.skip(1));}
}
}

verus! {
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(P)]
pub struct Trial<S,R,A,C,T,P> {
    pub left:ProtectedResult,pub right:ProtectedResult,pub stop_l:bool,pub stop_r:bool,
    pub weights:Seq<f32>,pub request:Seq<u8>,pub ls:S,pub rs:R,pub lp:r::Reader,pub rp:r::Reader,
    pub env:j::Env<P,skew::Probe>,pub host:j::Host<P,A>,pub test:j::Test<P>,
    pub lc:Seq<Tick<C>>,pub rc:Seq<Tick<T>>,
}

pub open spec fn qualified<S,R,A,C,T,P>(owner:Address,page:nat,slots:nat,z:Trial<S,R,A,C,T,P>)->bool {
    initial(owner,z.left,z.stop_l,z.weights,z.request,z.lp,page,slots) &&
        initial(owner,z.right,z.stop_r,z.weights,z.request,z.rp,page,slots) &&
        z.lp.data==z.rp.data && z.lc.len()==z.rc.len()
}

pub open spec fn vote<S,A,C,P>(owner:Address,page:nat,slots:nat,net:st::Backend<S,A,C,P>,
    p:ProtectedResult,s:S,pipe:r::Reader,t:Seq<Tick<C>>,env:j::Env<P,skew::Probe>,host:j::Host<P,A>,
    test:j::Test<P>)->nat {
    if test(j::run(world(owner,page,slots,p,net),env,host,(s,Phase::Waiting(pipe)),Seq::empty(),t))
        {1nat} else {0}
}

pub open spec fn charge<S,R,A,C,T,P>(owner:Address,page:nat,slots:nat,
    left:st::Backend<S,A,C,P>,right:st::Backend<R,A,T,P>,z:Trial<S,R,A,C,T,P>)->nat {
    let l=(z.ls,project(owner,z.left,Phase::Waiting(z.lp)));
    let r=(z.rs,project(owner,z.right,Phase::Waiting(z.rp)));
    if o::first(owner,page,slots,left,right,z.env,z.host,l,r,Seq::empty(),
        projected_tape(false,z.lc),projected_tape(false,z.rc)).is_some() {1nat} else {0}
}

pub proof fn acceptance<S,R,A,C,T,P>(owner:Address,page:nat,slots:nat,
    left:st::Backend<S,A,C,P>,right:st::Backend<R,A,T,P>,rows:Seq<(Trial<S,R,A,C,T,P>,nat)>)
    requires forall|i:int| 0<=i<rows.len() ==> qualified(owner,page,slots,(#[trigger] rows[i]).0),
    ensures ({
        let x=crate::write_continuation::weighted(rows,|z:Trial<S,R,A,C,T,P>|
            vote(owner,page,slots,left,z.left,z.ls,z.lp,z.lc,z.env,z.host,z.test));
        let y=crate::write_continuation::weighted(rows,|z:Trial<S,R,A,C,T,P>|
            vote(owner,page,slots,right,z.right,z.rs,z.rp,z.rc,z.env,z.host,z.test));
        let risk=crate::write_continuation::weighted(rows,|z:Trial<S,R,A,C,T,P>|
            charge(owner,page,slots,left,right,z));
        &&& x<=y+risk && y<=x+risk
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let (z,w)=rows[0];
        both(owner,page,slots,z.weights,z.request,z.left,z.right,z.stop_l,z.stop_r,z.ls,z.rs,
            z.lp,z.rp,left,right,z.env,z.host,Seq::empty(),z.lc,z.rc);
        let a=vote(owner,page,slots,left,z.left,z.ls,z.lp,z.lc,z.env,z.host,z.test);
        let b=vote(owner,page,slots,right,z.right,z.rs,z.rp,z.rc,z.env,z.host,z.test);
        let e=charge(owner,page,slots,left,right,z);
        assert(w*a<=w*b+w*e && w*b<=w*a+w*e) by(nonlinear_arith)
            requires a<=b+e,b<=a+e,w>=0;
        let rest=rows.drop_first();
        assert forall|i:int| 0<=i<rest.len() implies qualified(owner,page,slots,(#[trigger] rest[i]).0)
            by {assert(rest[i]==rows[i+1]);}
        acceptance(owner,page,slots,left,right,rest);
    }
}
}
