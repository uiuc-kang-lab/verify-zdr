//! Count differences between both failed-experiment tests on each full shared entropy tape.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{addressed::Address, advantage, eager, forward::PublicPort, joint as g,
    joint_law as l, network_ideal as net, noise, order, population as pop,
    queue_game as e, schedule as s, traffic, two, workers as w};
use roster::{probability::Population, product::rows};
use g::shared_bit as b;

verus! {
pub type Words=Seq<nat>;
pub type Tape=Seq<(Words,Words)>;
pub type Score=spec_fn(bool,Tape)->nat;
pub open spec fn pass(p:Population,x:Words,y:Words)->bool {
    l::first(l::bound(p),x).is_some() && l::first(rows::width(p),y).is_some()
}
pub open spec fn key_score(p:Population,f:Score,ok:bool,t:Tape,x:Words)->spec_fn(Words)->nat {
    |y:Words|f(ok && pass(p,x,y),t.push((x,y)))
}
pub open spec fn context_score(p:Population,q:l::Plan,f:Score,ok:bool,t:Tape)->spec_fn(Words)->nat {
    |x:Words|l::enumerate(l::space(q.key),q.key.attempts,key_score(p,f,ok,t,x))
}
pub open spec fn step(p:Population,q:l::Plan,f:Score)->Score {
    |ok:bool,t:Tape|l::enumerate(l::space(q.context),q.context.attempts,context_score(p,q,f,ok,t))
}
pub open spec fn tally(ws:w::Workers,plan:l::Plans,f:Score)->nat decreases ws.len(){
    if ws.len()==0 {f(true,seq![])} else {
        tally(ws.drop_last(),plan,step(ws.last().law,plan((ws.len()-1) as nat),f))
    }
}
proof fn add_bound(s:nat,k:nat,n:nat,f:spec_fn(Words)->nat,g0:spec_fn(Words)->nat,h:spec_fn(Words)->nat)
    requires forall|t:Words|#[trigger] f(t)<=g0(t)+h(t),
    ensures l::branches(s,k,n,f)<=l::branches(s,k,n,g0)+l::branches(s,k,n,h),decreases k,n,
{
    if k>0 && n>0 {
        let i=(n-1) as nat;
        add_bound(s,k,i,f,g0,h);
        add_bound(s,(k-1) as nat,s,l::prepend(f,i),l::prepend(g0,i),l::prepend(h,i));
    }
}
proof fn linear(ws:w::Workers,plan:l::Plans,f:Score,g0:Score,h:Score)
    requires forall|ok:bool,t:Tape|#[trigger] f(ok,t)<=g0(ok,t)+h(ok,t),
    ensures tally(ws,plan,f)<=tally(ws,plan,g0)+tally(ws,plan,h), decreases ws.len(),
{
    if ws.len()>0 {
        let p=ws.last().law;let q=plan((ws.len()-1) as nat);
        let a=step(p,q,f);let b=step(p,q,g0);let c=step(p,q,h);
        assert forall|ok:bool,t:Tape|#[trigger] a(ok,t)<=b(ok,t)+c(ok,t) by {
            let i=context_score(p,q,f,ok,t);let j=context_score(p,q,g0,ok,t);let z=context_score(p,q,h,ok,t);
            assert forall|x:Words|#[trigger] i(x)<=j(x)+z(x) by {
                add_bound(l::space(q.key),q.key.attempts,l::space(q.key),
                    key_score(p,f,ok,t,x),key_score(p,g0,ok,t,x),key_score(p,h,ok,t,x));
            }
            add_bound(l::space(q.context),q.context.attempts,l::space(q.context),i,j,z);
            assert(a(ok,t)==l::enumerate(l::space(q.context),q.context.attempts,i));
            assert(b(ok,t)==l::enumerate(l::space(q.context),q.context.attempts,j));
            assert(c(ok,t)==l::enumerate(l::space(q.context),q.context.attempts,z));
        }
        linear(ws.drop_last(),plan,a,b,c);
    }
}
// A closed expression for a single attempted coordinate with a constant successful and failed score.
proof fn coordinate(d:l::Draw,bound:nat,f:spec_fn(Words)->nat,yes:nat,no:nat)
    requires bound<=l::space(d), forall|t:Words|#[trigger] f(t)==if l::first(bound,t).is_some(){yes}else{no},
    ensures l::enumerate(l::space(d),d.attempts,f)==l::succeeds(d,bound)*yes+l::fails(d,bound)*no,
{
    let s=l::space(d);let n=d.attempts;let c=|_:nat|yes;
    assert(f =~= l::ballot(bound,c,no)) by {
        assert forall|t:Words|#[trigger] f(t)==l::ballot(bound,c,no)(t) by {match l::first(bound,t) {Some(_)=>{},None=>{}}}
    }
    roster::split_law::constant(bound,yes);l::retry_law(s,bound,n,c,no);l::fibers(d,bound,0);
    assert(l::copies(s,bound,n)*(bound*yes)==(bound*l::copies(s,bound,n))*yes) by(nonlinear_arith);
}
proof fn pair(p:Population,q:l::Plan,f:Score,t:Tape,ok:bool,yes:nat,no:nat)
    requires l::ok(p,q),forall|valid:bool,tape:Tape|#[trigger] f(valid,tape)==if valid{yes}else{no},
    ensures step(p,q,f)(ok,t)==if ok {
        (l::volume(q)-l::worker_fail(p,q)) as nat*yes+l::worker_fail(p,q)*no
    } else {l::volume(q)*no}, l::worker_fail(p,q)<=l::volume(q),
{
    let b=l::bound(p);let w=rows::width(p);let d=q.context;let k=q.key;
    let outer=context_score(p,q,f,ok,t);
    let a=l::succeeds(d,b);let xfail=l::fails(d,b);let c=l::succeeds(k,w);let yfail=l::fails(k,w);
    let vx=l::total(d);let vy=l::total(k);
    l::fibers(d,b,0);l::fibers(k,w,0);
    let choice=if ok {yes}else{no};
    let success=c*choice+yfail*no;let reject=vy*no;
    assert forall|x:Words|#[trigger] outer(x)==if l::first(b,x).is_some(){success}else{reject} by {
        let pass_value=if ok && l::first(b,x).is_some(){yes}else{no};
        let inner=key_score(p,f,ok,t,x);
        assert forall|y:Words|#[trigger] inner(y)==if l::first(w,y).is_some(){pass_value}else{no} by {}
        coordinate(k,w,inner,pass_value,no);
        assert(c*no+yfail*no==vy*no) by(nonlinear_arith) requires vy==c+yfail;
    }
    coordinate(d,b,outer,success,reject);
    assert(step(p,q,f)(ok,t)==l::enumerate(l::space(d),d.attempts,outer));
    assert(a*c+(xfail*vy+a*yfail)==vx*vy) by(nonlinear_arith) requires vx==a+xfail,vy==c+yfail;
    assert(a*success+xfail*reject==(a*c)*choice+(xfail*vy+a*yfail)*no) by(nonlinear_arith)
        requires success==c*choice+yfail*no,reject==vy*no;
    if !ok {assert((a*c)*no+(xfail*vy+a*yfail)*no==(vx*vy)*no) by(nonlinear_arith)
        requires a*c+xfail*vy+a*yfail==vx*vy;}
}
proof fn population(ws:w::Workers,plan:l::Plans,f:Score,yes:nat,no:nat)
    requires l::admissible(ws,plan),forall|valid:bool,t:Tape|#[trigger] f(valid,t)==if valid{yes}else{no},
    ensures tally(ws,plan,f)==l::product(ws,plan,|_:w::Rows|1nat)*yes+l::failed(ws,plan)*no,
    decreases ws.len(),
{
    l::denominator(ws,plan);
    if ws.len()>0 {
        let n=(ws.len()-1) as nat;let q=plan(n);let p=ws.last().law;let prev=ws.drop_last();
        assert(ws[n as int]==ws.last());assert(l::ok(p,q));
        assert forall|j:int|0<=j<prev.len() implies l::ok(prev[j].law,#[trigger] plan(j as nat)) by {assert(prev[j]==ws[j]);}
        let v=l::volume(q);let loss=l::worker_fail(p,q);let good=(v-loss) as nat;let g0=step(p,q,f);
        assert forall|ok:bool,t:Tape|#[trigger] g0(ok,t)==if ok{good*yes+loss*no}else{v*no} by {pair(p,q,f,t,ok,yes,no);}
        pair(p,q,f,seq![],true,yes,no);l::denominator(prev,plan);
        population(prev,plan,g0,good*yes+loss*no,v*no);
        let old=l::product(prev,plan,|_:w::Rows|1nat);let bad=l::failed(prev,plan);
        let new=l::product(ws,plan,|_:w::Rows|1nat);let all=l::all(prev,plan);
        assert(tally(ws,plan,f)==tally(prev,plan,g0));
        assert(tally(prev,plan,g0)==old*(good*yes+loss*no)+bad*(v*no));
        assert(l::failed(ws,plan)==bad*v+old*loss);
        assert(new==old*good) by(nonlinear_arith)
            requires all==old+bad,all*v==new+bad*v+old*loss,good+loss==v;
        assert(old*(good*yes+loss*no)+bad*(v*no)==new*yes+(bad*v+old*loss)*no) by(nonlinear_arith) requires new==old*good;
        assert(tally(ws,plan,f)==new*yes+l::failed(ws,plan)*no);
    } else {
        assert(f(true,seq![])==yes);assert(l::product(ws,plan,|_:w::Rows|1nat)==1);assert(l::failed(ws,plan)==0);
        assert(tally(ws,plan,f)==yes);
        assert(tally(ws,plan,f)==l::product(ws,plan,|_:w::Rows|1nat)*yes+l::failed(ws,plan)*no);
    }
}
// Each side supplies its own failed trial, with access to the same complete tape in the coupling.
pub open spec fn stops(f:spec_fn(Tape)->bool)->Score {
    |ok:bool,t:Tape|if !ok && f(t){1nat}else{0nat}
}
pub open spec fn disagree(f:spec_fn(Tape)->bool,g0:spec_fn(Tape)->bool)->spec_fn(Tape)->bool {
    |t:Tape|f(t)!=g0(t)
}
pub proof fn failure_bound(ws:w::Workers,plan:l::Plans,f:spec_fn(Tape)->bool,g0:spec_fn(Tape)->bool)
    requires l::admissible(ws,plan),
    ensures ({
        let a=tally(ws,plan,stops(f));let b=tally(ws,plan,stops(g0));let d=tally(ws,plan,stops(disagree(f,g0)));
        &&& a<=b+d && b<=a+d && d<=l::failed(ws,plan)
    }),
{
    let a=stops(f);let b=stops(g0);let d=stops(disagree(f,g0));
    linear(ws,plan,a,b,d);linear(ws,plan,b,a,d);
    let all=stops(|_:Tape|true);let zero=|_:bool,_:Tape|0nat;
    linear(ws,plan,d,all,zero);population(ws,plan,all,0,1);population(ws,plan,zero,0,0);
}
pub open spec fn ballot<S,C>(world:g::World<S,C,s::Public,g::Bytes,s::Action>)->spec_fn(pop::Outside<S,C>)->bool {
    |t:pop::Outside<S,C>|(t.test)(g::run(world,t.env,t.host,t.state,seq![],t.tape))
}
pub open spec fn failure_vote<S,C>(world:g::World<S,C,s::Public,g::Bytes,s::Action>,stop:spec_fn(Tape)->pop::Outside<S,C>)->spec_fn(Tape)->bool {
    |u:Tape|ballot(world)(stop(u))
}
pub open spec fn accepted<S,C>(world:g::World<S,C,s::Public,g::Bytes,s::Action>,ws:w::Workers,plan:l::Plans,
    z:s::Schedule,n:nat,x:pop::External<S,C>,stop:spec_fn(Tape)->pop::Outside<S,C>)->nat {
    l::product(ws,plan,|u:w::Rows|w::value(ballot(world)(pop::external(ws,z,n,x)(u))))+
        tally(ws,plan,stops(failure_vote(world,stop)))
}
proof fn split<S,C>(world:g::World<S,C,s::Public,g::Bytes,s::Action>,ws:w::Workers,plan:l::Plans,
    z:s::Schedule,n:nat,x:pop::External<S,C>,stop:spec_fn(Tape)->pop::Outside<S,C>)
    requires l::admissible(ws,plan),
    ensures accepted(world,ws,plan,z,n,x,stop)==l::scale(ws,plan)*b::accepts(world,pop::source(ws,z,n,x))+
        tally(ws,plan,stops(failure_vote(world,stop))),
{
    let vote=ballot(world);let make=pop::external(ws,z,n,x);l::roster(ws,plan,make,vote);
    assert((|t:pop::Outside<S,C>|if vote(t){1nat}else{0nat}) =~= (|t:pop::Outside<S,C>|g::bit(world,t)));
}
proof fn combine(k:nat,c:nat,a:nat,b:nat,x:nat,y:nat,delta:nat,limit:nat)
    requires x<=y+delta,y<=x+delta,traffic::dist(k*a,k*b)<=limit,
    ensures traffic::dist(k*(c*a+x),k*(c*b+y))<=c*limit+k*delta,
{
    assert(k*a<=k*b+limit && k*b<=k*a+limit);
    assert(k*(c*a+x)<=k*(c*b+y)+c*limit+k*delta) by(nonlinear_arith) requires k*a<=k*b+limit,x<=y+delta;
    assert(k*(c*b+y)<=k*(c*a+x)+c*limit+k*delta) by(nonlinear_arith) requires k*b<=k*a+limit,y<=x+delta;
}
pub proof fn application<N:noise::Primitives,P:PublicPort,D:Hash,S,C>(
    deployed:g::World<S,C,s::Public,g::Bytes,s::Action>,x:pop::External<S,C>,y:advantage::Setup<P>,
    gen:net::Generator<P>,ws:w::Workers,idx:Seq<Address>,q:e::State<()>,z:s::Schedule,n:nat,plan:l::Plans,
    real_stop:spec_fn(Tape)->pop::Outside<S,C>,ideal_stop:spec_fn(Tape)->pop::Outside<net::State<P>,net::Coin>)
    requires l::admissible(ws,plan),w::good::<N>(ws),roster::support::mass(ws)>0,
    ensures ({
        let target=eager::world::<P,D>(idx,gen);let k=two::scale();
        let one=accepted(deployed,ws,plan,z,n,x,real_stop);
        let two=accepted(target,ws,plan,z,n,advantage::exterior(q,y),ideal_stop);
        let loss=b::loss(deployed,order::world::<D>(),pop::pairs::<N,S,C>(ws,idx,q,z,n,true,x));
        let read=b::passes(pop::rows(ws),advantage::missed::<N,P,D>(ws,idx,q,z,n,y,gen));
        let disagreement=tally(ws,plan,stops(disagree(failure_vote(deployed,real_stop),failure_vote(target,ideal_stop))));
        &&& traffic::dist(k*one,k*two)<=l::scale(ws,plan)*
            (w::cost::<N>(ws,advantage::tester::<D>(idx,q,z,n))+k*(loss+read))+k*disagreement
        &&& disagreement<=l::failed(ws,plan)
        &&& l::all(ws,plan)==l::scale(ws,plan)*roster::support::mass(ws)+l::failed(ws,plan)
    }),
{
    hide(w::cost);hide(b::loss);hide(b::passes);hide(b::accepts);hide(traffic::dist);
    hide(pop::source);hide(pop::rows);hide(order::world);hide(eager::world);hide(advantage::tester);
    let k=two::scale();let target=eager::world::<P,D>(idx,gen);let other=advantage::exterior(q,y);
    let l0=pop::source(ws,z,n,x);let r0=pop::source(ws,z,n,other);
    advantage::application::<N,P,D,S,C>(deployed,l0,r0,x,y,gen,ws,idx,q,z,n);
    split(deployed,ws,plan,z,n,x,real_stop);split(target,ws,plan,z,n,other,ideal_stop);
    let a=failure_vote(deployed,real_stop);let b=failure_vote(target,ideal_stop);
    failure_bound(ws,plan,a,b);
    let loss=b::loss(deployed,order::world::<D>(),pop::pairs::<N,S,C>(ws,idx,q,z,n,true,x));
    let read=b::passes(pop::rows(ws),advantage::missed::<N,P,D>(ws,idx,q,z,n,y,gen));
    combine(k,l::scale(ws,plan),b::accepts(deployed,l0),b::accepts(target,r0),
        tally(ws,plan,stops(a)),tally(ws,plan,stops(b)),tally(ws,plan,stops(disagree(a,b))),
        w::cost::<N>(ws,advantage::tester::<D>(idx,q,z,n))+k*(loss+read));
    l::denominator(ws,plan);l::roster(ws,plan,|u:w::Rows|u,|_:w::Rows|true);
}
}
