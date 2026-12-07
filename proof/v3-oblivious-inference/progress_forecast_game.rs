//! Append a public progress forecast to a legal simulator's remaining observations.
use crate::{joint as j,progress_forecast as t,record_stopped_game as g};
use vstd::prelude::*;

verus! {
pub type State<M,H,O>=(M,t::History<(H,O),nat>,nat);

pub open spec fn propose<M,H,T,D,O>(p:j::Propose<M,H,T,D>)->j::Propose<State<M,H,O>,H,T,D> {
    |st:State<M,H,O>,h:H,c:T| p(st.0,h,c)
}
pub open spec fn publish<M,H,D,L,T,O>(b:j::Publish<M,H,D,L,T,O>,
    rows:t::Menu<(H,O),nat>,cap:t::Capacity<(H,O),nat>)->j::Publish<State<M,H,O>,H,D,L,T,g::Compact<O>> {
    |st:State<M,H,O>,action:H,d:D,l:L,coin:T| {
        let (ms,o)=b(st.0,action,d,l,coin);
        let old=t::last_count(st.1);
        let key=(action,o);
        let (progress,ticket)=match t::predict(st.1,key,rows(st.1,key),cap,st.2) {
            Some(pair)=>pair,None=>(old,0nat),
        };
        ((ms,st.1.push((key,progress)),ticket),((progress-old) as nat,o))
    }
}

// Extract the joint progress path from the original world for analysis.
// The executable prediction never receives this path.
pub open spec fn path<S,C,H,O,U>(w:j::World<S,C,g::Compact<O>,U,H>,e:j::Env<g::Compact<O>,U>,
    f:j::Host<g::Compact<O>,H>,state:S,h:j::History<g::Compact<O>>,low:nat,tape:Seq<C>)
    ->t::History<(H,O),nat> decreases tape.len(),
{
    if tape.len()==0 {Seq::empty()} else {
        match e(h) {
            None=>Seq::empty(),
            Some(cmd)=>{
                let a=f(j::host_history(h),cmd.1);
                let (next,row)=j::advance(w,f,state,h,cmd,tape[0]);
                let count=low+row.public.0;
                seq![((a,row.public.1),count)]+path(w,e,f,next,h.push(row),count,tape.skip(1))
            },
        }
    }
}

// The base ideal world produces the full residual observation and addressed
// deliveries on its own coins. This predicate charges all disagreements
// reached while driving it on the real history, including unequal tape ends.
pub open spec fn residual<S,C,Z,V,H,O,U>(w:j::World<S,C,g::Compact<O>,U,H>,b:j::World<Z,V,O,U,H>,
    e:j::Env<g::Compact<O>,U>,f:j::Host<g::Compact<O>,H>,state:S,z:Z,
    h:j::History<g::Compact<O>>,lc:Seq<C>,rc:Seq<V>)->bool decreases lc.len(),
{
    if e(h).is_none() {true} else if lc.len()==0 || rc.len()==0 {lc.len()==rc.len()} else {
        let cmd=e(h).unwrap();let a=f(j::host_history(h),cmd.1);
        let (next,row)=j::advance(w,f,state,h,cmd,lc[0]);
        let (z1,o,private)=b(z,cmd.0,a,rc[0]);
        o==row.public.1 && private==row.private &&
            residual(w,b,e,f,next,z1,h.push(row),lc.skip(1),rc.skip(1))
    }
}

pub proof fn replay<S,C,F,M,H,T,B,D,L,O,U>(w:j::World<S,C,g::Compact<O>,U,H>,
    p:j::Propose<M,H,T,D>,fun:j::Functionality<F,U,H,D,B,L>,b:j::Publish<M,H,D,L,T,O>,
    e:j::Env<g::Compact<O>,U>,f:j::Host<g::Compact<O>,H>,state:S,fs:F,ms:M,
    h:j::History<g::Compact<O>>,past:t::History<(H,O),nat>,ticket:nat,
    menu:t::Menu<(H,O),nat>,cap:t::Capacity<(H,O),nat>,lc:Seq<C>,rc:Seq<(B,T)>)
    requires residual(w,j::ideal(p,fun,b),e,f,state,(fs,ms),h,lc,rc),
        t::matches(past,path(w,e,f,state,h,t::last_count(past),lc),menu,cap,ticket),
    ensures j::run(w,e,f,state,h,lc)==
        j::run(j::ideal(propose(p),fun,publish(b,menu,cap)),e,f,(fs,(ms,past,ticket)),h,rc),
    decreases lc.len(),
{
    if lc.len()>0 && rc.len()>0 {
        if let Some(cmd)=e(h) {
            let a=f(j::host_history(h),cmd.1);
            let (next,row)=j::advance(w,f,state,h,cmd,lc[0]);
            let count=t::last_count(past)+row.public.0;
            let z=j::ideal(p,fun,b)((fs,ms),cmd.0,a,rc[0]).0;
            let tail=path(w,e,f,next,h.push(row),count,lc.skip(1));
            let whole=path(w,e,f,state,h,t::last_count(past),lc);
            let key=(a,row.public.1);
            assert(whole.first()==(key,count));
            assert(whole.drop_first() =~= tail);
            let guess=t::predict(past,key,menu(past,key),cap,ticket).unwrap();
            let more=past.push((key,count));
            assert(guess.0==count && t::last_count(more)==count);
            replay(w,p,fun,b,e,f,next,z.0,z.1,h.push(row),more,guess.1,menu,cap,lc.skip(1),rc.skip(1));
        }
    }
}

// For a completed-kernel counter, one ticket selects the ordinary total.
// Its first public completion publishes the increment; every other poll
// publishes zero. All observations inside the call stay in O if observable.
pub open spec fn completion_propose<M,H,T,D>(p:j::Propose<M,H,T,D>)->j::Propose<(M,bool),H,T,D> {
    |st:(M,bool),action:H,coin:T| p(st.0,action,coin)
}
pub open spec fn completion_publish<M,H,T,D,L,O>(b:j::Publish<M,H,D,L,T,O>,
    done:spec_fn(H,O)->bool,total:nat)->j::Publish<(M,bool),H,D,L,T,g::Compact<O>> {
    |st:(M,bool),a:H,d:D,l:L,coin:T| {
        let (ms,o)=b(st.0,a,d,l,coin);
        let seen=st.1 || done(a,o);
        ((ms,seen),(if seen && !st.1 {total} else {0nat},o))
    }
}

pub open spec fn completion_path<H,O>(path:t::History<(H,O),nat>,done:spec_fn(H,O)->bool,
    seen:bool,total:nat)->bool decreases path.len(),
{
    path.len()==0 || ({
        let ((a,o),count)=path.first();
        let now=seen || done(a,o);
        count==(if now {total} else {0nat}) && completion_path(path.drop_first(),done,now,total)
    })
}

pub proof fn completion_replay<S,C,F,M,H,T,B,D,L,O,U>(w:j::World<S,C,g::Compact<O>,U,H>,
    p:j::Propose<M,H,T,D>,fun:j::Functionality<F,U,H,D,B,L>,b:j::Publish<M,H,D,L,T,O>,
    e:j::Env<g::Compact<O>,U>,f:j::Host<g::Compact<O>,H>,state:S,fs:F,ms:M,
    h:j::History<g::Compact<O>>,done:spec_fn(H,O)->bool,seen:bool,total:nat,lc:Seq<C>,rc:Seq<(B,T)>)
    requires residual(w,j::ideal(p,fun,b),e,f,state,(fs,ms),h,lc,rc),
        completion_path(path(w,e,f,state,h,if seen {total} else {0nat},lc),done,seen,total),
    ensures j::run(w,e,f,state,h,lc)==j::run(j::ideal(completion_propose(p),fun,
        completion_publish(b,done,total)),e,f,(fs,(ms,seen)),h,rc),
    decreases lc.len(),
{
    if lc.len()>0 && rc.len()>0 {
        if let Some(cmd)=e(h) {
            let a=f(j::host_history(h),cmd.1);
            let (next,row)=j::advance(w,f,state,h,cmd,lc[0]);
            let z=j::ideal(p,fun,b)((fs,ms),cmd.0,a,rc[0]).0;
            let now=seen || done(a,row.public.1);
            let prev=if seen {total} else {0nat};
            let v=path(w,e,f,state,h,prev,lc);
            assert(v.first()==((a,row.public.1),prev+row.public.0));
            assert(v.drop_first() =~= path(w,e,f,next,h.push(row),prev+row.public.0,lc.skip(1)));
            completion_replay(w,p,fun,b,e,f,next,z.0,z.1,h.push(row),done,now,total,lc.skip(1),rc.skip(1));
        }
    }
}

// One and the same public simulator works for every original tape. The
// location of its matching block is only a witness for the probability proof.
pub open spec fn offset(lo:nat,i:nat)->nat {lo+i}

pub proof fn certificate<S,C,F,M,H,T,B,D,L,O,U>(w:j::World<S,C,g::Compact<O>,U,H>,
    p:j::Propose<M,H,T,D>,fun:j::Functionality<F,U,H,D,B,L>,b:j::Publish<M,H,D,L,T,O>,
    e:j::Env<g::Compact<O>,U>,f:j::Host<g::Compact<O>,H>,state:S,fs:F,ms:M,
    end:nat,budget:nat,lc:Seq<C>,rc:Seq<(B,T)>)
    requires residual(w,j::ideal(p,fun,b),e,f,state,(fs,ms),Seq::empty(),lc,rc),
        t::monotone(0,end,path(w,e,f,state,Seq::empty(),0,lc)),
        path(w,e,f,state,Seq::empty(),0,lc).len()<=budget,
    ensures ({
        let a=t::count_menu(end);let c=t::capacity(end,budget);
        let h=Seq::<((H,O),nat)>::empty();let v=path(w,e,f,state,Seq::empty(),0,lc);
        let lo=t::base(h,v,a,c);
        &&& c(v)>0 && lo+c(v)<=t::ways(end,budget)
        &&& forall|i:nat| i<c(v) ==>
            j::run(w,e,f,state,Seq::empty(),lc)==
            j::run(j::ideal(propose(p),fun,publish(b,a,c)),e,f,(fs,(ms,h,#[trigger] offset(lo,i))),Seq::empty(),rc)
    }),
{
    let h=Seq::<((H,O),nat)>::empty();let v=path(w,e,f,state,Seq::empty(),0,lc);
    let a=t::count_menu(end);let c=t::capacity(end,budget);
    assert(h+v =~= v);
    t::covers_counts(h,v,end,budget);
    t::positive((end-t::last_count(v)) as nat,(budget-v.len()) as nat);
    t::matching_block(h,v,a,c,(c(v)-1) as nat);
    let lo=t::base(h,v,a,c);
    assert forall|i:nat| i<c(v) implies
        j::run(w,e,f,state,Seq::empty(),lc)==
        j::run(j::ideal(propose(p),fun,publish(b,a,c)),e,f,(fs,(ms,h,#[trigger] offset(lo,i))),Seq::empty(),rc) by {
        t::matching_block(h,v,a,c,i);
        replay(w,p,fun,b,e,f,state,fs,ms,Seq::empty(),h,lo+i,a,c,lc,rc);
    }
}
}
