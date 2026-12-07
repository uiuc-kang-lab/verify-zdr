//! Executing the common stopped test and pricing its honest challenge observers.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{actors as a,addressed::Address,application as app,confirmation as conf,ideal,joint as g,mixed as m,
    noise,queue_game as queue,schedule as s,timed as t,two,work,workers as w};
verus! {

pub open spec fn end<S,K,B,C>(world:t::World<(S,a::System<B>),(K,C),a::Command,a::Output>,
    env:g::Env<a::Event,g::Bytes>,host:g::Host<a::Event,t::Action<a::Command>>,st:(S,a::System<B>),h:a::Full,tape:Seq<(K,C)>)
    ->((S,a::System<B>),a::Full) decreases tape.len(){
    if tape.len()==0{(st,h)}else{match env(h){
        None=>(st,h),
        Some(cmd)=>{let(next,row)=g::advance(world,host,st,h,cmd,tape[0]);end(world,env,host,next,h.push(row),tape.skip(1))}
    }}
}
pub proof fn live_state<S,K,B,C>(c:a::Config,b:a::Ports<B,C>,core:g::World<S,K,s::Public,g::Bytes,s::Action>,
    mem:spec_fn(S)->ideal::Memory,physical:bool,env:g::Env<a::Event,g::Bytes>,host:g::Host<a::Event,t::Action<a::Command>>,
    st:(S,a::System<B>),h:a::Full,tape:Seq<(K,C)>)
    requires st.1.1==a::replay(c,h),
    ensures ({
        let world=t::lift(core,mem,a::policy(c,b),physical);
        let out=end(world,env,host,st,h,tape);
        &&& out.1==g::run(world,env,host,st,h,tape) && out.0.1.1==a::replay(c,out.1)
    }),
    decreases tape.len(),
{
    if tape.len()>0 { if let Some(cmd)=env(h){
        let world=t::lift(core,mem,a::policy(c,b),physical);
        let act=host(g::host_history(h),cmd.1);
        a::reached(c,b,core,mem,st.0,st.1,act,cmd.0,tape[0],h,physical);
        let(n,row)=g::advance(world,host,st,h,cmd,tape[0]);
        assert(row==g::Round{signal:cmd.1,public:row.public,private:row.private});
        // The host signal is chosen by the environment and can differ from the
        // private ordinary-world input. The register only consumes public and replies.
        let moved=world(st,cmd.0,act,tape[0]);
        let alternate=g::Round{signal:cmd.0,public:moved.1,private:moved.2};
        assert(h.push(row).drop_last() =~= h);assert(h.push(alternate).drop_last() =~= h);
        assert(a::next(c,st.1.1,row)==a::next(c,st.1.1,alternate));
        live_state(c,b,core,mem,physical,env,host,n,h.push(row),tape.skip(1));
    }}
}
pub type Eval=spec_fn(w::Views)->(bool,m::Trace);
pub open spec fn evaluate<D:Hash,B,C>(c:a::Config,b:a::Ports<B,C>,initial:B,idx:Seq<Address>,q:queue::State<()>,
    z:a::Observer,tape:Seq<C>)->Eval{
    |v:w::Views|{
        let pt=a::protocol(c,z);let src=t::source::<D,_,_,_,_>(a::policy(c,b));
        let n=end(src,t::environment(pt,v.len()),pt.host,((v,idx,s::initial(q)),(initial,a::initial(c))),seq![],tape.map(|_:int,x:C|((),x)));
        let saved=a::replay(c,n.1);let vote=(z.vote)(n.1,saved.saved,saved.inbox);
        (vote.0,n.0.1.1.work+saved.work+vote.1)
    }
}
pub proof fn original_test<D:Hash,B,C>(c:a::Config,b:a::Ports<B,C>,initial:B,idx:Seq<Address>,q:queue::State<()>,
    z:a::Observer,tape:Seq<C>,v:w::Views)
    ensures ({
        let pt=a::protocol(c,z);let src=t::source::<D,_,_,_,_>(a::policy(c,b));
        let h=g::run(src,t::environment(pt,v.len()),pt.host,((v,idx,s::initial(q)),(initial,a::initial(c))),seq![],tape.map(|_:int,x:C|((),x)));
        let local=a::replay(c,h);let decision=(z.vote)(h,local.saved,local.inbox);
        let result=evaluate::<D,B,C>(c,b,initial,idx,q,z,tape)(v);
        &&& result.0==t::tester::<D,_,_,_,_>(idx,q,pt,a::policy(c,b),(initial,a::initial(c)),tape)(v)
        &&& result.0==decision.0 && result.1==local.work+local.work+decision.1
    }),
{
    let pt=a::protocol(c,z);let st=((v,idx,s::initial(q)),(initial,a::initial(c)));
    live_state(c,b,conf::source_world::<D>(),|l:app::State|ideal::project(l.2),false,t::environment(pt,v.len()),pt.host,
        st,seq![],tape.map(|_:int,x:C|((),x)));
}

// An induced honest test fixes later honest rows, exactly as original following does.
pub open spec fn suffix<N:noise::Primitives>(c:m::Context,p:m::Program,i:nat,rows:w::Rows,eval:Eval,h:w::Views)
    ->(bool,m::Trace) decreases p.len()-i {
    if i>=p.len(){eval(h)}else{
        let a=p[i as int];let before=p.take(i as int);
        let v=w::view::<N>(m::worker(c,before,a),h,rows[i as int],false);
        let t=suffix::<N>(c,p,i+1,rows,eval,h.push(v));
        (t.0,m::before(c,before,a,h).work+t.1)
    }
}
pub open spec fn pulled<N:noise::Primitives>(c:m::Context,p:m::Program,i:nat,rows:w::Rows,f:w::Test)->w::Test
    decreases p.len()-i {
    if i>=p.len(){f}else{
        w::following::<N>(pulled::<N>(c,p,i+1,rows,f),m::worker(c,p.take(i as int),p[i as int]),rows[i as int])
    }
}
pub proof fn induced<N:noise::Primitives>(c:m::Context,p:m::Program,i:nat,rows:w::Rows,eval:Eval,test:w::Test,h:w::Views,
    cap:work::Charge,votecap:work::Charge,last:work::Charge)
    requires i<=p.len(),h.len()==i,rows.len()==p.len(),work::limited(c,cap,votecap),
        forall|v:w::Views|v.len()==p.len() ==> #[trigger] eval(v).0==test(v) && work::within(work::charge(eval(v).1),last),
    ensures suffix::<N>(c,p,i,rows,eval,h).0==pulled::<N>(c,p,i,rows,test)(h),
        work::within(work::charge(suffix::<N>(c,p,i,rows,eval,h).1),work::plus(work::times(work::steps(p,i),cap),last)),
    decreases p.len()-i,
{
    if i==p.len(){assert(work::times(0,cap)==work::zero()) by(nonlinear_arith);}
    else{
        let a=p[i as int];let prev=p.take(i as int);
        let before=m::before(c,prev,a,h);let v=w::view::<N>(m::worker(c,prev,a),h,rows[i as int],false);
        work::replay_cost(c,prev,h,cap,votecap);work::block_cost(c,m::replay(c,prev,h),a.before,cap,votecap);
        induced::<N>(c,p,i+1,rows,eval,test,h.push(v),cap,votecap,last);
        work::append(before.work,suffix::<N>(c,p,i+1,rows,eval,h.push(v)).1);
        let x=work::slots(prev);let y=a.before;let z=work::steps(p,i+1);
        assert(work::times(work::steps(p,i),cap)==work::plus(work::plus(work::times(x,cap),work::times(y,cap)),work::times(z,cap)))
            by(nonlinear_arith) requires work::steps(p,i)==x+y+z;
    }
}

pub proof fn rich_challenge<N:noise::Primitives,D:Hash,B,C>(c:a::Config,b:a::Ports<B,C>,initial:B,idx:Seq<Address>,
    q:queue::State<()>,z:a::Observer,tape:Seq<C>,p:m::Program,i:nat,rows:w::Rows,h:w::Views,cap:work::Charge,
    vote:work::Charge,last:work::Charge)
    requires a::registered(c,p,idx),w::good::<N>(m::honest(c.parties,p)),i<p.len(),rows.len()==p.len(),h.len()==i,
        work::limited(c.parties,cap,vote),forall|v:w::Views|v.len()==p.len() ==>
        work::within(work::charge(#[trigger] evaluate::<D,B,C>(c,b,initial,idx,q,z,tape)(v).1),last),
    ensures ({
        let ck=c.parties;let ws=m::honest(ck,p);let wk=ws[i as int];
        let f=t::tester::<D,_,_,_,_>(idx,q,a::protocol(c,z),a::policy(c,b),(initial,a::initial(c)),tape);
        let eval=evaluate::<D,B,C>(c,b,initial,idx,q,z,tape);
        let test=w::finish(pulled::<N>(ck,p,i+1,rows,f),h);
        let counts=|arm:bool|roster::product::rows::sum(wk.law,|j:nat|w::value(test(w::view::<N>(wk,h,j,arm))));
        &&& !ck.corrupt.contains_key(p[i as int].id)
        &&& crate::traffic::dist(two::scale()*counts(false),two::scale()*counts(true))<=w::price::<N>(wk,h,test)
        &&& forall|v:two::View| #[trigger] test(v)==suffix::<N>(ck,p,i+1,rows,eval,h.push(v)).0
            && work::within(work::charge(suffix::<N>(ck,p,i+1,rows,eval,h.push(v)).1),
                work::plus(work::times(work::steps(p,i+1),cap),last))
    }),
{
    let ck=c.parties;let ws=m::honest(ck,p);let wk=ws[i as int];
    let f=t::tester::<D,_,_,_,_>(idx,q,a::protocol(c,z),a::policy(c,b),(initial,a::initial(c)),tape);
    let eval=evaluate::<D,B,C>(c,b,initial,idx,q,z,tape);let test=w::finish(pulled::<N>(ck,p,i+1,rows,f),h);
    crate::price::registered(ck,p,i);assert(w::allowed::<N>(wk,h,test));w::one::<N>(wk,h,test);
    assert forall|v:w::Views|v.len()==p.len() implies #[trigger] eval(v).0==f(v) && work::within(work::charge(eval(v).1),last) by {
        original_test::<D,B,C>(c,b,initial,idx,q,z,tape,v);
    }
    assert forall|v:two::View|#[trigger] test(v)==suffix::<N>(ck,p,i+1,rows,eval,h.push(v)).0 &&
        work::within(work::charge(suffix::<N>(ck,p,i+1,rows,eval,h.push(v)).1),work::plus(work::times(work::steps(p,i+1),cap),last)) by {
        induced::<N>(ck,p,i+1,rows,eval,f,h.push(v),cap,vote,last);
    }
}
}
