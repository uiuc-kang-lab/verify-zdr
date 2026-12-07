//! Public reads of one padded response body, composed with private decoded reads.
use crate::{isolated_application as app,isolated_stream as st,joint as j};
use confined_boundary::finite_oracle as prob;
use confined_inference::v3_wire::RESPONSE_BYTES;
use vstd::prelude::*;

verus! {
pub enum State<X> { Waiting, Body(X), Closed }
pub enum Io { Idle, Offer, Read{request:nat,grant:nat}, Close }
pub type Count=Option<(nat,nat)>; // requested and returned, including zero
pub type Frame<O>=(O,Count);
pub type Plan<M,A,T,O>=app::Driver<M,A,T,(O,Io)>;
pub type Packet<K>=spec_fn(app::Secret,Seq<u8>,K)->[u8;RESPONSE_BYTES];

pub open spec fn remaining(b:State<Seq<u8>>)->State<nat> {
    match b { State::Waiting=>State::Waiting, State::Closed=>State::Closed,
        State::Body(v)=>State::Body(v.len()) }
}
pub open spec fn min(a:nat,b:nat)->nat {if a<b {a} else {b}}

// On the byte-backed path a read takes a prefix of the eligible bytes.
pub open spec fn transfer(b:State<Seq<u8>>,op:Io,packet:[u8;RESPONSE_BYTES])->(State<Seq<u8>>,Count) {
    match op {
        Io::Offer if b is Waiting=>(State::Body(packet@),None),
        Io::Close=>(State::Closed,None),
        Io::Read{request,grant}=>match b {
            State::Body(v)=>{
                let eligible=v.take(min(v.len(),grant) as int);
                let fragment=eligible.take(min(eligible.len(),request) as int);
                (State::Body(v.skip(fragment.len() as int)),Some((request,fragment.len())))
            },
            _=>(b,Some((request,0))),
        },
        _=>(b,None),
    }
}
pub open spec fn count(b:State<nat>,op:Io)->(State<nat>,Count) {
    match op {
        Io::Offer if b is Waiting=>(State::Body(RESPONSE_BYTES as nat),None),
        Io::Close=>(State::Closed,None),
        Io::Read{request,grant}=>match b {
            State::Body(left)=>{
                let n=min(left,min(request,grant));
                (State::Body((left-n) as nat),Some((request,n)))
            },
            _=>(b,Some((request,0))),
        },
        _=>(b,None),
    }
}
pub proof fn count_step(b:State<Seq<u8>>,op:Io,packet:[u8;RESPONSE_BYTES])
    ensures ({
        let x=transfer(b,op,packet); let y=count(remaining(b),op);
        &&& remaining(x.0)==y.0 && x.1==y.1
    }),
{
    if let Io::Read{request,grant}=op {
        if let State::Body(v)=b {
            assert(min(min(v.len(),grant),request)==min(v.len(),min(request,grant)));
        }
    }
}

pub open spec fn gate(op:app::Op,drained:bool)->app::Op {
    if op==app::Op::Receipt && !drained {app::Op::Idle} else {op}
}
pub open spec fn counter<M,A,T,O>(plan:Plan<M,A,T,O>)->app::Driver<(M,State<nat>),A,T,Frame<O>> {
    |s:(M,State<nat>),bit,a,t| {
        let (m,e)=plan(s.0,bit,a,t);
        let (b,n)=count(s.1,e.observation.1);
        ((m,b),app::Action{op:gate(e.op,b==State::Body(0)),observation:(e.observation.0,n)})
    }
}
pub open spec fn buffered<M,A,T,O>(plan:Plan<M,A,T,O>,packet:[u8;RESPONSE_BYTES])
    ->app::Driver<(M,State<Seq<u8>>),A,T,Frame<O>> {
    |s:(M,State<Seq<u8>>),bit,a,t| {
        let (m,e)=plan(s.0,bit,a,t);
        let (b,n)=transfer(s.1,e.observation.1,packet);
        ((m,b),app::Action{op:gate(e.op,b==State::Body(seq![])),observation:(e.observation.0,n)})
    }
}
pub type Real<M>=app::Real<(M,State<Seq<u8>>)>;
pub open spec fn project<M>(s:Real<M>)->app::Real<(M,State<nat>)> {
    app::Real{machine:(s.machine.0,remaining(s.machine.1)),worker:s.worker,latch:s.latch,consumed:s.consumed}
}
pub open spec fn body_world<M,A,T,K,O>(plan:Plan<M,A,T,O>,encode:Packet<K>,eval:app::Eval<K>,
    done:app::Finish<K>,addr:j::Address)->j::World<Real<M>,(K,T),app::View<Frame<O>>,Seq<u8>,A> {
    |s:Real<M>,u:Seq<u8>,a:A,c:(K,T)| app::real(buffered(plan,encode(s.worker,u,c.0)),eval,done,addr)(s,u,a,c)
}

// Refine bytes to counts before applying the incremental private-read theorem.
pub proof fn refinement<M,A,T,K,O>(plan:Plan<M,A,T,O>,encode:Packet<K>,eval:app::Eval<K>,done:app::Finish<K>,
    addr:j::Address,s:Real<M>,r:st::Reader,env:j::Env<app::View<Frame<O>>,st::Request>,
    host:j::Host<app::View<Frame<O>>,A>,h:j::History<app::View<Frame<O>>>,tape:Seq<(K,T)>)
    ensures ({
        let w=st::stream(body_world(plan,encode,eval,done,addr),addr,|r,n,a|st::cursor_read(r,n,a));
        let v=st::stream(app::real(counter(plan),eval,done,addr),addr,|r,n,a|st::cursor_read(r,n,a));
        j::run(w,env,host,(s,r),h,tape)==j::run(v,env,host,(project(s),r),h,tape)
    }),
    decreases tape.len(),
{
    if tape.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap(); let a=host(j::host_history(h),cmd.1); let c=tape[0];
        let event=plan(s.machine.0,s.latch,a,c.1).1;
        let packet=encode(s.worker,cmd.0.0,c.0);
        let op=event.observation.1;
        count_step(s.machine.1,op,packet);
        let b=transfer(s.machine.1,op,packet).0;
        if let State::Body(v)=b { if v.len()==0 {assert(v =~= seq![]);} }
        let w=st::stream(body_world(plan,encode,eval,done,addr),addr,|r,n,a|st::cursor_read(r,n,a));
        let v=st::stream(app::real(counter(plan),eval,done,addr),addr,|r,n,a|st::cursor_read(r,n,a));
        let x=j::advance(w,host,(s,r),h,cmd,c);
        let y=j::advance(v,host,(project(s),r),h,cmd,c);
        assert(x.1==y.1 && (project(x.0.0),x.0.1)==y.0);
        refinement(plan,encode,eval,done,addr,x.0.0,x.0.1,env,host,h.push(x.1),tape.skip(1));
    }
}

pub open spec fn genuine_vote<M,A,T,K,O>(plan:Plan<M,A,T,O>,encode:Packet<K>,eval:app::Eval<K>,
    done:app::Finish<K>,addr:j::Address,e:st::Epoch<M,A,T,K,Frame<O>>)->nat {
    let s=app::Real{machine:(e.state,State::Waiting),worker:app::empty(),latch:None,consumed:false};
    let w=st::stream(body_world(plan,encode,eval,done,addr),addr,|r,n,a|st::cursor_read(r,n,a));
    if (e.test)(j::run(w,e.env,e.host,(s,(false,None)),seq![],e.tape)) {1} else {0}
}
pub open spec fn ideal_vote<M,A,T,K,O>(plan:Plan<M,A,T,O>,eval:app::Eval<K>,
    done:app::Finish<K>,addr:j::Address,e:st::Epoch<M,A,T,K,Frame<O>>)->nat {
    let epoch=j::Trial{state:(e.state,State::Waiting),env:e.env,host:e.host,test:e.test,tape:e.tape};
    st::accepts(counter(plan),eval,done,addr,epoch,true)
}

pub proof fn zero_advantage<M,A,T,K,O>(plan:Plan<M,A,T,O>,encode:Packet<K>,eval:app::Eval<K>,
    done:app::Finish<K>,addr:j::Address,law:prob::Law<st::Epoch<M,A,T,K,Frame<O>>>)
    requires prob::weight(law)>0,
    ensures ({
        let left=|e| genuine_vote(plan,encode,eval,done,addr,e);
        let right=|e| ideal_vote(plan,eval,done,addr,e);
        let mass=prob::weight(law) as real;
        (prob::expectation(law,left) as real)/mass-(prob::expectation(law,right) as real)/mass==0real
    }),
{
    let left=|e| genuine_vote(plan,encode,eval,done,addr,e);
    let right=|e| ideal_vote(plan,eval,done,addr,e);
    assert forall|e:st::Epoch<M,A,T,K,Frame<O>>| #[trigger] left(e)==right(e) by {
        let s=app::Real{machine:(e.state,State::Waiting),worker:app::empty(),latch:None,consumed:false};
        refinement(plan,encode,eval,done,addr,s,(false,None),e.env,e.host,seq![],e.tape);
        st::application(counter(plan),eval,done,addr,project(s),(false,None),e.env,e.host,seq![],e.tape);
    }
    prob::agree(law,left,right);
}
// Exercise a stalled read, a short read, a duplicate offer and body exhaustion.
pub proof fn short_reads()
    ensures ({
        let offered=count(State::Waiting,Io::Offer).0;
        let stalled=count(offered,Io::Read{request:5,grant:0});
        let short=count(stalled.0,Io::Read{request:5,grant:3});
        let again=count(short.0,Io::Offer).0;
        let last=count(again,Io::Read{request:20,grant:20});
        &&& stalled.1==Some((5,0)) && short.1==Some((5,3))
        &&& short.0==State::Body(13) && again==short.0
        &&& gate(app::Op::Receipt,again==State::Body(0))==app::Op::Idle
        &&& last.1==Some((20,13)) && last.0==State::Body(0)
        &&& gate(app::Op::Receipt,last.0==State::Body(0))==app::Op::Receipt
        &&& count(last.0,Io::Read{request:5,grant:5}).1==Some((5,0))
        &&& count(count(short.0,Io::Close).0,Io::Offer).0==State::Closed
    }),
{}

}

verus! {
// Upper bound carried by an observer from counts alone. A waiting state
// can still accept its sole offer; a closed one can never refill.
pub open spec fn fits_budget(s:State<nat>,budget:nat)->bool {
    match s {State::Waiting=>RESPONSE_BYTES<=budget, State::Body(left)=>left<=budget,State::Closed=>true}
}
pub open spec fn spent(n:Count)->nat {match n {Some((_,got))=>got,None=>0}}
pub proof fn budget_step(s:State<nat>,io:Io,budget:nat)
    requires fits_budget(s,budget),
    ensures ({
        let (next,n)=count(s,io);let got=spent(n);
        &&& n.is_some()==(io is Read)
        &&& n matches Some((request,returned)) ==> returned<=request
        &&& got<=budget
        &&& fits_budget(next,(budget-got) as nat)
    }),
{}
}
