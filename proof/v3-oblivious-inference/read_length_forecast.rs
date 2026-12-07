//! A uniform ticket predicts positive read amounts from the residual public rows.
use crate::{progress_forecast as t,progress_forecast_game as game,isolated_counts as count,
    isolated_qwen as app,isolated_application as core,isolated_stream as st,joint as j,read_risk as risk};
use vstd::prelude::*;

verus! {
pub open spec fn tickets(b:nat)->nat decreases b {
    if b<=1 {1} else {2*tickets((b-1) as nat)}
}
proof fn nonempty(b:nat) ensures tickets(b)>0,decreases b,
{if b>1 {nonempty((b-1) as nat);}}
pub open spec fn capacity<Q>(end:nat)->t::Capacity<Q,nat> {
    |h:t::History<Q,nat>|tickets((end-t::last_count(h)) as nat)
}
pub open spec fn lengths(low:nat,n:nat)->Seq<nat> {
    Seq::new(n,|i:int|(low+1+i) as nat)
}
// None means no positive return, including no read. Other residual fields
// distinguish those cases and retain their exact times.
pub open spec fn menu<Q>(end:nat,request:spec_fn(Q)->Option<nat>)->t::Menu<Q,nat> {
    |h:t::History<Q,nat>,q:Q| {
        let low=t::last_count(h);
        match request(q) {None=>seq![low],Some(r)=>lengths(low,count::min((end-low) as nat,r))}
    }
}
pub proof fn length_span<Q>(h:t::History<Q,nat>,q:Q,end:nat,n:nat)
    requires t::last_count(h)<end,n<=end-t::last_count(h),
    ensures ({
        let low=t::last_count(h);let b=(end-low) as nat;
        t::span(h,q,lengths(low,n),capacity(end))+
            (if n==b {0nat} else {tickets((b-n) as nat)})==tickets(b)
    }),decreases n,
{
    let low=t::last_count(h);let rows=lengths(low,n);
    if n>0 {
        length_span(h,q,end,(n-1) as nat);
        assert(rows.drop_last() =~= lengths(low,(n-1) as nat));
        assert(rows.last()==low+n);
        assert(t::last_count(h.push((q,rows.last())))==low+n);
    }
}
pub proof fn menu_step<Q>(h:t::History<Q,nat>,q:Q,end:nat,request:spec_fn(Q)->Option<nat>,got:nat)
    requires t::last_count(h)+got<=end,
        match request(q) {None=>got==0,Some(r)=>0<got<=r},
    ensures ({
        let rows=menu(end,request)(h,q);
        &&& rows.no_duplicates() && rows.contains(t::last_count(h)+got)
        &&& t::span(h,q,rows,capacity(end))<=capacity(end)(h)
    }),
{
    let low=t::last_count(h);let rows=menu(end,request)(h,q);
    match request(q) {
        Some(r)=>{
            length_span(h,q,end,count::min((end-low) as nat,r));
            assert(rows[got-1]==low+got);
            assert forall|i:int,j:int| 0<=i<j<rows.len() implies #[trigger] rows[i]!=#[trigger] rows[j] by {};
        },
        None=>{
            assert(rows.drop_last() =~= Seq::<nat>::empty());
            assert(rows.last()==low);
            reveal_with_fuel(t::span,2);
        },
    }
}

pub type Residual<O>=(O,Option<(nat,nat,bool)>,Option<bool>,bool);
pub type Row<O>=(nat,Residual<O>);
pub open spec fn split<O>(r:app::FullRow<O>)->Row<O> {
    let ((o,tick),n)=r.0;
    (count::spent(n),(o,match n {Some((req,v))=>Some((req,tick.unwrap(),v>0)),None=>None},r.1,r.2.is_some()))
}
pub open spec fn expand<O>(bit:Option<bool>,row:Row<O>)->(Option<bool>,app::FullRow<O>) {
    let (got,(o,read,cut,present))=row;
    let (tick,n)=match read {Some((req,t,_))=>(Some(t),Some((req,got))),None=>(None,None)};
    app::unpack_receiver(bit,(((o,tick),n),cut,present))
}

pub proof fn lossless_step<M,A,T,O>(weights:Seq<f32>,plan:risk::ClockPlan<M,A,T,O>,
    effect:risk::Effect<M,A,bool,T>,encode:count::Packet<bool>,done:core::Finish<bool>,addr:j::Address,
    s:risk::Left<M>,cmd:st::Request,a:A,c:(bool,T))
    ensures ({
        let (next,row,_)=app::actual(weights,plan,effect,encode,done,addr)(s,cmd,a,c);
        expand(s.0.latch,split(row))==(next.0.latch,row)
    }),
{
    let alt=risk::perturbed(plan,effect,s.0,cmd.0,c);
    let io=alt(s.0.machine.0,s.0.latch,a,c.1).1.observation.1;
    count::count_step(s.0.machine.1,io,encode(s.0.worker,cmd.0,c.0));
}

pub open spec fn positive<A,O>(key:(A,Residual<O>))->Option<nat> {
    match key.1.1 {Some((req,_,true))=>Some(req),_=>None}
}
pub open spec fn split_world<S,C,A,O>(w:j::World<S,C,app::FullRow<O>,st::Request,A>)
    ->j::World<S,C,Row<O>,st::Request,A> {
    |s:S,u:st::Request,a:A,c:C| {let (next,r,privs)=w(s,u,a,c);(next,split(r),privs)}
}

// Derive every visited menu from the modeled byte buffer, with no limit on
// stopped, zero-length or non-read rows.
proof fn covered<M,A,T,O>(weights:Seq<f32>,plan:risk::ClockPlan<M,A,T,O>,
    effect:risk::Effect<M,A,bool,T>,encode:count::Packet<bool>,done:core::Finish<bool>,addr:j::Address,
    env:j::Env<Row<O>,st::Request>,host:j::Host<Row<O>,A>,s:risk::Left<M>,
    h:j::History<Row<O>>,past:t::History<(A,Residual<O>),nat>,coins:Seq<(bool,T)>,end:nat)
    requires t::last_count(past)<=end,count::fits_budget(count::remaining(s.0.machine.1),(end-t::last_count(past)) as nat),
    ensures ({
        let w=split_world(app::actual(weights,plan,effect,encode,done,addr));
        t::covered(past,game::path(w,env,host,s,h,t::last_count(past),coins),menu(end,|key|positive::<A,O>(key)),capacity(end))
    }),decreases coins.len(),
{
    let w=split_world(app::actual(weights,plan,effect,encode,done,addr));
    let low=t::last_count(past);nonempty((end-low) as nat);
    if coins.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);let c=coins[0];
        let (s1,row)=j::advance(w,host,s,h,cmd,c);
        let alt=risk::perturbed(plan,effect,s.0,cmd.0.0,c);
        let io=alt(s.0.machine.0,s.0.latch,a,c.1).1.observation.1;
        count::count_step(s.0.machine.1,io,encode(s.0.worker,cmd.0.0,c.0));
        count::budget_step(count::remaining(s.0.machine.1),io,(end-low) as nat);
        let key=(a,row.public.1);let got=row.public.0;
        menu_step(past,key,end,|key|positive::<A,O>(key),got);
        let more=past.push((key,low+got));assert(t::last_count(more)==low+got);
        let path=game::path(w,env,host,s,h,low,coins);
        let tail=game::path(w,env,host,s1,h.push(row),low+got,coins.skip(1));
        assert(path.drop_first() =~= tail);
        covered(weights,plan,effect,encode,done,addr,env,host,s1,h.push(row),more,coins.skip(1),end);
    }
}

pub proof fn application<M,A,T,O,F,N,V,K,D,L>(weights:Seq<f32>,plan:risk::ClockPlan<M,A,T,O>,
    effect:risk::Effect<M,A,bool,T>,encode:count::Packet<bool>,done:core::Finish<bool>,addr:j::Address,
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,Residual<O>>,
    env:j::Env<Row<O>,st::Request>,host:j::Host<Row<O>,A>,s:risk::Left<M>,fs:F,ms:N,
    lc:Seq<(bool,T)>,rc:Seq<(K,V)>)
    requires count::fits_budget(count::remaining(s.0.machine.1),16),
        game::residual(split_world(app::actual(weights,plan,effect,encode,done,addr)),j::ideal(p,fun,b),
            env,host,s,(fs,ms),seq![],lc,rc),
    ensures ({
        let w=split_world(app::actual(weights,plan,effect,encode,done,addr));
        let start=Seq::<((A,Residual<O>),nat)>::empty();
        let a=menu(16,|key|positive::<A,O>(key));let cap=capacity(16);
        let v=game::path(w,env,host,s,seq![],0,lc);
        let first=t::base(start,v,a,cap);
        &&& cap(v)>0 && first+cap(v)<=32768
        &&& forall|i:nat| i<cap(v) ==> j::run(w,env,host,s,seq![],lc)==
            j::run(j::ideal(game::propose(p),fun,game::publish(b,a,cap)),env,host,
                (fs,(ms,start,#[trigger] game::offset(first,i))),seq![],rc)
    }),
{
    let w=split_world(app::actual(weights,plan,effect,encode,done,addr));
    let start=Seq::<((A,Residual<O>),nat)>::empty();
    let a=menu(16,|key|positive::<A,O>(key));let cap=capacity(16);
    let v=game::path(w,env,host,s,seq![],0,lc);let first=t::base(start,v,a,cap);
    covered(weights,plan,effect,encode,done,addr,env,host,s,seq![],start,lc,16);
    assert(start+v =~= v);nonempty((16-t::last_count(v)) as nat);
    assert(tickets(16)==32768) by(compute);
    t::matching_block(start,v,a,cap,(cap(v)-1) as nat);
    assert forall|i:nat| i<cap(v) implies j::run(w,env,host,s,seq![],lc)==
        j::run(j::ideal(game::propose(p),fun,game::publish(b,a,cap)),env,host,
            (fs,(ms,start,#[trigger] game::offset(first,i))),seq![],rc) by {
        t::matching_block(start,v,a,cap,i);
        game::replay(w,p,fun,b,env,host,s,fs,ms,seq![],start,first+i,a,cap,lc,rc);
    }
}

// Feed any test of the delivered history directly into the finite coupling
// bound. A residual disagreement can always use a block of width zero.
pub proof fn vote<H>(actual:H,simulated:spec_fn(nat)->H,test:spec_fn(H)->bool,
    weight:nat,first:nat,width:nat,total:nat)
    requires first+width<=total,
        forall|i:nat| i<width ==> simulated(#[trigger] game::offset(first,i))==actual,
    ensures t::valid_vote(t::Vote{weight,original:test(actual),predicted:|k|test(simulated(k)),
        base:first,length:width},total),
{
    let predicted=|k:nat|test(simulated(k));
    assert forall|k:nat| first<=k<first+width implies #[trigger] predicted(k)==test(actual) by {
        assert(game::offset(first,(k-first) as nat)==k);
    }
}
}
