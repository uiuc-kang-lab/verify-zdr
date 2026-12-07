//! Public release proposals and protected recipient replies for a staged record.
use crate::adaptive_dispatch as a;
use crate::recipient_probes as p;
use crate::release_jitter as j;
use crate::release_slots as slots;
use crate::wake_order as o;
use vstd::prelude::*;

verus! {
pub open spec fn proposal(w:nat,c:nat,g:nat)->(bool,bool) { (g>=w+1,g>=c+1026) }

// At a probe just after a wake return, all earlier callback opportunities
// have finished. The current opportunity may still be in progress.
pub open spec fn completed(g:nat)->nat {if g==0 {0} else {(g-1) as nat}}
pub open spec fn release(w:nat,c:nat,g:nat)->(bool,bool) {proposal(w,c,completed(g))}

// The caller supplies the session's own three-byte random word, packed big
// endian. Both fields are retained across probes.
pub fn gates(word:u32,wakes:u32)->(out:(bool,bool))
    requires word<16777216,
    ensures out==release(slots::slots(word as nat).0,slots::slots(word as nat).1,wakes as nat),
{
    let w=word%1024;
    let c=(word/1024)%1024;
    (wakes>1+w,wakes>1026+c)
}

pub struct Private<S> {pub state:S,pub used:nat,pub w:nat,pub c:nat}
pub open spec fn protected_reply<S>(driver:a::Driver<S>,t:Private<S>,data:Seq<u8>)->p::Reply {
    match (driver.next)(t.state) {
        None=>p::Reply::Again,
        Some((g,cmd))=>{
            let (published,closed)=release(t.w,t.c,g);
            p::result(data,t.used,if closed {2nat} else if published {1nat} else {0nat},cmd)
        }
    }
}
pub open spec fn source<S>(driver:a::Driver<S>,data:Seq<u8>)->o::Source<Private<S>,S> {
    o::Source{
        project:|t:Private<S>| t.state,
        next:|t:Private<S>| (driver.next)(t.state),
        reply:|t:Private<S>| protected_reply(driver,t,data),
        advance:|t:Private<S>| {
            let r=protected_reply(driver,t,data);
            Private{state:(driver.receive)(t.state,r),used:t.used+p::consumed(r),..t}
        },
    }
}
pub open spec fn ordered<S>(driver:a::Driver<S>)->bool {
    forall|s:S,r:p::Reply| #![trigger (driver.receive)(s,r)] match ((driver.next)(s),(driver.next)((driver.receive)(s,r))) {
        (Some((first,_)),Some((second,_)))=>first<=second,_=>true,
    }
}
proof fn follows<S>(driver:a::Driver<S>,t:Private<S>,data:Seq<u8>,last:nat,n:nat)
    requires t.w<1024,ordered(driver), (driver.next)(t.state).is_some() ==> (driver.next)(t.state).unwrap().0>=last,
    ensures !o::deviation(source(driver,data),driver,t,data,t.used,last,t.w+1,t.c+1026,n),
    decreases n,
{
    if n>0 {
        if let Some((g,cmd))=(driver.next)(t.state) {
            let r=protected_reply(driver,t,data);let next=(source(driver,data).advance)(t);
            assert(match ((driver.next)(t.state),(driver.next)((driver.receive)(t.state,r))) {
                (Some((first,_)),Some((second,_)))=>first<=second,_=>true,
            });
            follows(driver,next,data,g,(n-1) as nat);
        }
    }
}

pub open spec fn seed<S>(initial:S)->a::Full<Private<S>> {
    |w:nat,c:nat| Private{state:initial,used:0,w,c}
}
pub proof fn compare<L,S,V>(ls:o::Source<L,S>,lt:a::Full<L>,driver:a::Driver<S>,initial:S,
    data:Seq<u8>,n:nat,view:spec_fn(nat,nat,S)->V,test:spec_fn(V)->bool)
    requires ordered(driver),
    ensures ({
        let real_bad=|w:nat,c:nat| (ls.project)(lt(w,c))!=initial ||
            o::deviation(ls,driver,lt(w,c),data,0,0,w+1,c+1026,n);
        let cost=j::count(slots::domain(),real_bad)+n*2048;
        let left=j::count(slots::domain(),|w:nat,c:nat|
            test(view(w,c,(ls.project)(o::finish(ls,lt(w,c),n)))));
        let src=source(driver,data);
        let right=j::count(slots::domain(),|w:nat,c:nat|
            test(view(w,c,o::finish(src,seed(initial)(w,c),n).state)));
        &&& left<=right+cost && right<=left+cost
    }),
{
    let src=source(driver,data);let rt=seed(initial);
    let both=|w:nat,c:nat| {
        ||| (ls.project)(lt(w,c))!=initial || (src.project)(rt(w,c))!=initial
        ||| o::deviation(ls,driver,lt(w,c),data,0,0,w+1,c+1026,n)
        ||| o::deviation(src,driver,rt(w,c),data,0,0,w+1,c+1026,n)
    };
    let bad=|w:nat,c:nat| (ls.project)(lt(w,c))!=initial ||
        o::deviation(ls,driver,lt(w,c),data,0,0,w+1,c+1026,n);
    assert forall|w:nat,c:nat| w<1024 && #[trigger] both(w,c) implies bad(w,c) by {
        follows(driver,rt(w,c),data,0,n);
    }
    crate::recipient_schedule::grid_order(0,1024,slots::domain().close,both,bad);
    o::original_views(ls,src,lt,rt,driver,initial,data,n,view,test);
    assert((|w:nat,c:nat| test(view(w,c,(src.project)(o::finish(src,rt(w,c),n))))) =~=
        (|w:nat,c:nat| test(view(w,c,o::finish(src,rt(w,c),n).state))));
}
}

verus! {
// The diagnostic recipient counts at 512. On empty it counts at 768,
// otherwise it samples readiness at 1538. The real diagnostic is called
// just before each callback. Early grants represent the alternative that
// makes a release visible immediately upon the selected timer return.
pub enum History { EmptyTwice, EmptyThenData, DataThenOpen, DataThenClosed }
pub open spec fn history(w:nat,c:nat,early:bool)->History {
    let prior=if early {0nat} else {1nat};
    if proposal(w,c,(512-prior) as nat).0 {
        if proposal(w,c,(1538-prior) as nat).1 {History::DataThenClosed} else {History::DataThenOpen}
    } else if proposal(w,c,(768-prior) as nat).0 {History::EmptyThenData} else {History::EmptyTwice}
}
pub proof fn before_callback(w:nat,c:nat,g:nat)
    requires w<1024,c<1024,
    ensures release(w,c,g)==(w+1<g,c+1026<g),
        g!=w+1 && g!=c+1026 ==> release(w,c,g)==proposal(w,c,g),
{}
pub proof fn policy_history(w:nat,c:nat,d:Seq<u8>,early:bool)
    requires w<1024,c<1024,d.len()>0,
    ensures ({
        let offset=if early {0nat} else {1nat};
        let phase=|g:nat| p::phase(w+1,c+1026,(g-offset) as nat);
        let first=p::result(d,0,phase(512),p::Cmd::Count);
        if first==p::Reply::Count(0) {
            let second=p::result(d,0,phase(768),p::Cmd::Count);
            if second==p::Reply::Count(0) {history(w,c,early)==History::EmptyTwice}
            else {second==p::Reply::Count(d.len()) && history(w,c,early)==History::EmptyThenData}
        } else {
            let second=p::result(d,0,phase(1538),p::Cmd::Ready);
            first==p::Reply::Count(d.len()) && match second {
                p::Reply::Ready(true,true)=>history(w,c,early)==History::DataThenClosed,
                p::Reply::Ready(true,false)=>history(w,c,early)==History::DataThenOpen,_=>false,
            }
        }
    }),
{}
pub open spec fn take(n:nat,cap:nat)->nat {if n<cap {n} else {cap}}
pub open spec fn votes(n:nat,enabled:bool)->nat {n*(if enabled {1nat} else {0nat})}

proof fn count_row(w:nat,n:nat,early:bool,test:spec_fn(History)->bool)
    ensures ({
        let first=if early {512nat} else {511nat};let split=if early {513nat} else {512nat};
        let cap=take(n,split);
        j::line(0,n,|c:nat| test(history(w,c,early)))==
            (if w<first {votes(cap,test(History::DataThenClosed))+votes((n-cap) as nat,test(History::DataThenOpen))}
             else if w<first+256 {votes(n,test(History::EmptyThenData))}
             else {votes(n,test(History::EmptyTwice))})
    }), decreases n,
{ if n>0 {count_row(w,(n-1) as nat,early,test);} }

pub open spec fn acceptance(early:bool,test:spec_fn(History)->bool)->j::Test {
    |w:nat,c:nat| test(history(w,c,early))
}
pub open spec fn row(w:nat,early:bool,test:spec_fn(History)->bool)->nat {
    j::line(0,1024,|c:nat| test(history(w,c,early)))
}
proof fn constant_rows(start:nat,n:nat,early:bool,test:spec_fn(History)->bool,per:nat)
    requires forall|w:nat| start<=w<start+n ==>
        (#[trigger] row(w,early,test))==per,
    ensures j::grid(start,n,slots::domain().close,acceptance(early,test))==n*per,
    decreases n,
{
    if n>0 {
        let prev=(n-1) as nat;
        let w=start+prev;
        let f=acceptance(early,test);
        constant_rows(start,prev,early,test,per);
        assert((|c:nat| f((start+n-1) as nat,c)) =~= (|c:nat| test(history(w,c,early))));
        assert(row(w,early,test)==per);
        assert(j::grid(start,n,slots::domain().close,f)==j::grid(start,prev,slots::domain().close,f)+
            j::line(0,1024,|c:nat| test(history(w,c,early))));
        assert(n*per==prev*per+per) by(nonlinear_arith) requires n==prev+1;
    } else {assert(n*per==0) by(nonlinear_arith) requires n==0;}
}
proof fn count_all(early:bool,test:spec_fn(History)->bool)
    ensures ({
        let first=if early {512nat} else {511nat};let split=if early {513nat} else {512nat};
        j::count(slots::domain(),acceptance(early,test))==
            first*(votes(split,test(History::DataThenClosed))+votes((1024-split) as nat,test(History::DataThenOpen)))+
            256*votes(1024,test(History::EmptyThenData))+(768-first)*votes(1024,test(History::EmptyTwice))
    }),
{
    let first=if early {512nat} else {511nat};let split=if early {513nat} else {512nat};
    let a=votes(split,test(History::DataThenClosed))+votes((1024-split) as nat,test(History::DataThenOpen));
    let b=votes(1024,test(History::EmptyThenData));let e=votes(1024,test(History::EmptyTwice));
    assert forall|w:nat| (#[trigger] row(w,early,test))==
        (if w<first {a} else if w<first+256 {b} else {e}) by {count_row(w,1024,early,test);}
    constant_rows(0,first,early,test,a);constant_rows(first,256,early,test,b);
    constant_rows(first+256,(768-first) as nat,early,test,e);
    let y=slots::domain().close;let f=acceptance(early,test);
    j::grid_split(0,first+256,(768-first) as nat,y,f);j::grid_split(0,first,256,y,f);
}
pub proof fn exact_test(test:spec_fn(History)->bool)
    ensures ({
        let actual=j::count(slots::domain(),acceptance(false,test));
        let sim=j::count(slots::domain(),acceptance(true,test));
        actual as int-sim as int ==
            votes(1024,test(History::EmptyTwice)) as int-votes(1024,test(History::DataThenClosed)) as int
    }),
{
    count_all(false,test);count_all(true,test);
}
}

verus! {
// A recipient sampled before the callback of its current wake sees
// exactly the conservative phase, including both boundary indices.
pub proof fn hook_phase(returns:Seq<nat>,w:nat,c:nat,write:nat,close:nat,g:nat,t:nat)
    requires w<1024,c<1024,o::cut(returns,g,t),
        o::bracket(returns,w+1,write),o::bracket(returns,c+1026,close),
        g==w+1 ==> t<write,g==c+1026 ==> t<close,
    ensures p::phase(w+1,c+1026,completed(g))==p::phase(write,close,t),
{
    assert((returns[w as int]<=t)==(w<g));
    assert((returns[w as int+1]<=t)==(w+1<g));
    assert((returns[c as int+1025]<=t)==(c+1025<g));
    assert((returns[c as int+1026]<=t)==(c+1026<g));
}

// Charge only an observable disagreement at a reached boundary. An
// off-convention phase can still give the same actual reply.
pub open spec fn boundary<L,S>(ls:o::Source<L,S>,t:L,d:Seq<u8>,used:nat,w:nat,c:nat,n:nat)->bool
    decreases n,
{
    n>0 && match (ls.next)(t) {
        None=>false,Some((g,cmd))=>{
            let got=(ls.reply)(t);
            ((g==w+1 || g==c+1026) && got!=p::result(d,used,p::phase(w+1,c+1026,completed(g)),cmd))
                || boundary(ls,(ls.advance)(t),d,used+p::consumed(got),w,c,(n-1) as nat)
        }
    }
}
pub proof fn lockstep<L,S>(ls:o::Source<L,S>,t:L,driver:a::Driver<S>,sim:Private<S>,d:Seq<u8>,
    last:nat,n:nat)
    requires sim.w<1024,sim.c<1024,sim.state==(ls.project)(t),
        !o::deviation(ls,driver,t,d,sim.used,last,sim.w+1,sim.c+1026,n),
        !boundary(ls,t,d,sim.used,sim.w,sim.c,n),
    ensures (ls.project)(o::finish(ls,t,n))==o::finish(source(driver,d),sim,n).state,
    decreases n,
{
    if n>0 {
        if let Some((g,cmd))=(ls.next)(t) {
            before_callback(sim.w,sim.c,g);
            let r=(ls.reply)(t);let src=source(driver,d);
            assert(r==protected_reply(driver,sim,d));
            lockstep(ls,(ls.advance)(t),driver,(src.advance)(sim),d,g,(n-1) as nat);
        }
    }
}
}
