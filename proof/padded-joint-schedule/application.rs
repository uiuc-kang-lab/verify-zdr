//! Interpret each returned schedule activation as one original V2 application round.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{addressed::Address,joint as g,noise,queue_game as queue,schedule as s,traffic,two,workers as w};
use g::shared_bit as b;
verus! {
pub type Law<X>=Seq<(X,nat)>;
pub type State=(w::Views,Seq<Address>,s::State);
pub type Trial=g::Trial<State,(),s::Public,g::Bytes,s::Action>;
pub type Pair<S,C>=g::Pair<S,State,C,(),s::Public,g::Bytes,s::Action>;
pub open spec fn launches(h:s::Trace)->nat decreases h.len() {
    if h.len()==0 {0} else {launches(h.drop_last())+if h.last().public is Launched {1nat}else{0nat}}
}
// Only the public roster length is used to implement a pending launch as a tape stop.
pub open spec fn env(z:s::Schedule,quota:nat)->g::Env<s::Public,g::Bytes> {
    |h:s::Trace|match (z.env)(h) {
        None=>None, Some((_,signal))=>{
            let act=(z.host)(g::host_history(h),signal);
            if act is NextLaunch && launches(h)>=quota {None}else{Some((signal,signal))}
        },
    }
}
pub proof fn barrier(z:s::Schedule,h:s::Trace,signal:g::Bytes)
    requires (z.env)(h)==Some(((),signal)),(z.host)(g::host_history(h),signal) is NextLaunch,
    ensures env(z,launches(h))(h).is_none(),
{}
pub open spec fn output(row:g::Round<s::Public>)->(s::Public,Seq<g::PrivateReply>) {(row.public,row.private)}
pub proof fn preserve_reply(a:s::Public,b:g::Bytes,private:Seq<g::PrivateReply>)
    ensures output(g::Round{signal:b,public:a,private})==(a,private),
{}
pub open spec fn world<D:Hash>()->g::World<State,(),s::Public,g::Bytes,s::Action> {
    |st:State,signal:g::Bytes,act:s::Action,_:()|{
        let next=s::advance::<D>(st.0,st.1,st.2,signal,act);let row=next.h.last();
        ((st.0,st.1,next),output(row).0,output(row).1)
    }
}
pub open spec fn trial(v:w::Views,idx:Seq<Address>,q:queue::State<()>,z:s::Schedule,fuel:nat)->Trial {
    g::Trial{state:(v,idx,s::initial(q)),tape:Seq::new(fuel,|_:int|()),
        env:env(z,v.len()),host:z.host,test:z.test}
}
pub proof fn replay<D:Hash>(v:w::Views,idx:Seq<Address>,st:s::State,z:s::Schedule,tape:Seq<()>)
    requires launches(st.h)==st.c.len(),st.c.len()<=v.len(),st.c.len()==st.seen.len(),
        crate::routing::valid(v.take(st.c.len() as int),st.c),crate::delivery::consistent(st.queue),
    ensures g::run(world::<D>(),env(z,v.len()),z.host,(v,idx,st),st.h,tape)==s::walk::<D>(v,idx,st,z,tape.len()).state.h,
    decreases tape.len(),
{
    if tape.len()>0 {
        if let Some((_,signal))=(z.env)(st.h) {
            let act=(z.host)(g::host_history(st.h),signal);
            if !(act is NextLaunch) || st.c.len()<v.len() {
                let next=s::advance::<D>(v,idx,st,signal,act);let row=next.h.last();
                s::access::<D>(v,idx,st,signal,act);
                assert((row.public is Launched)==(act is NextLaunch)) by {match act {
                    s::Action::NextLaunch=>{},s::Action::Read(_)=>{},s::Action::Poll(_)=>{},
                    s::Action::Receive(..)=>{},s::Action::Confirm(..)=>{},
                }}
                assert(next.h =~= st.h.push(g::Round{signal,public:row.public,private:row.private}));
                assert(next.c.len()<=v.len());
                assert(next.h.drop_last() =~= st.h);
                assert(launches(next.h)==next.c.len());
                replay::<D>(v,idx,next,z,tape.skip(1));
            }
        }
    }
}
pub proof fn online<P:noise::Primitives,D:Hash>(sources:s::Sources,u:w::Rows,idx:Seq<Address>,q:queue::State<()>,z:s::Schedule,n:nat,arm:bool)
    ensures ({
        let views=w::views::<P>(s::roster::<D>(sources,idx,q,z,n),u,arm);
        let t=trial(views,idx,q,z,n);let generated=s::online::<P,D>(sources,u,idx,q,z,n,arm);
        &&& g::run(world::<D>(),t.env,t.host,t.state,seq![],t.tape)==generated.cut.state.h
        &&& g::bit(world::<D>(),t)==w::value((z.test)(generated.cut.state.h))
    }),
{
    let v=w::views::<P>(s::roster::<D>(sources,idx,q,z,n),u,arm);let t=trial(v,idx,q,z,n);
    let empty:w::Views=seq![];assert(v.take(0) =~= empty);crate::routing::initialized(empty);
    replay::<D>(v,idx,s::initial(q),z,t.tape);s::agrees::<P,D>(sources,u,idx,q,z,n,arm);
}
pub open spec fn selection<P:noise::Primitives>(workers:w::Workers,idx:Seq<Address>,q:queue::State<()>,
    z:s::Schedule,n:nat,arm:bool,f:spec_fn(Trial)->bool)->nat {
    w::integrate(workers,|rows:w::Rows|w::value(f(trial(w::views::<P>(workers,rows,arm),idx,q,z,n))))
}
pub open spec fn marginal<P:noise::Primitives>(ts:Law<Trial>,workers:w::Workers,idx:Seq<Address>,
    q:queue::State<()>,z:s::Schedule,n:nat,arm:bool)->bool {
    forall|f:spec_fn(Trial)->bool|#[trigger] b::passes(ts,f)==selection::<P>(workers,idx,q,z,n,arm,f)
}
pub open spec fn vote<D:Hash>(t:Trial)->bool {(t.test)(g::run(world::<D>(),t.env,t.host,t.state,seq![],t.tape))}
pub proof fn count<P:noise::Primitives,D:Hash>(workers:w::Workers,idx:Seq<Address>,q:queue::State<()>,z:s::Schedule,n:nat,arm:bool)
    ensures selection::<P>(workers,idx,q,z,n,arm,|t:Trial|vote::<D>(t))==w::endpoint::<P>(workers,s::tester::<D>(idx,q,z,n),arm),
        selection::<P>(workers,idx,q,z,n,arm,|_:Trial|true)==roster::support::mass(workers),
{
    let a=|rows:w::Rows|w::value(vote::<D>(trial(w::views::<P>(workers,rows,arm),idx,q,z,n)));
    let f=s::tester::<D>(idx,q,z,n);
    let b=|rows:w::Rows|w::value(f(w::views::<P>(workers,rows,arm)));
    let test=|t:Trial|vote::<D>(t);
    let get=|rows:w::Rows|w::value(test(trial(w::views::<P>(workers,rows,arm),idx,q,z,n)));
    assert(get =~= a);
    assert(w::integrate(workers,get)==selection::<P>(workers,idx,q,z,n,arm,test));
    assert(w::integrate(workers,b)==w::endpoint::<P>(workers,f,arm));
    assert(a =~= b) by {
        assert forall|rows:w::Rows|#[trigger] a(rows)==b(rows) by {
            let v=w::views::<P>(workers,rows,arm);let t=trial(v,idx,q,z,n);
            let empty:w::Views=seq![];
            assert(v.take(0) =~= empty);crate::routing::initialized(empty);
            replay::<D>(v,idx,s::initial(q),z,t.tape);
        }
    }
    let yes=|_:Trial|true;
    assert((|rows:w::Rows|w::value(yes(trial(w::views::<P>(workers,rows,arm),idx,q,z,n)))) =~= (|_:w::Rows|1nat));
    roster::support::normalization(workers);
}
// A private completion may affect the very next explicit signal and addressed host action.
pub open spec fn feedback(owner:Address,other:Address,record:Seq<u8>)->s::Schedule {
    s::Schedule{
        env:|h:s::Trace|Some(((),if h.len()>0 && h.last().private==seq![crate::addressed::reply(owner,record)]{
            seq![1u8]}else{seq![0u8]})),
        host:|_:g::HostHistory<s::Public>,signal:g::Bytes|s::Action::Poll(if signal==seq![1u8]{owner}else{other}),
        test:|h:s::Trace|h.len()>0 && h.last().signal==seq![1u8],
    }
}
pub proof fn after_receipt<D:Hash>(v:w::Views,idx:Seq<Address>,st:s::State,b:g::Bytes,owner:Address,
    other:Address,p:crate::joint_view::Policy,input:crate::service::Input)
    requires s::eligible(st,idx,owner),!st.queue.1.contains_key(crate::addressed::key(owner)),
        st.queue.0.0.awaiting_receipt.contains_key(crate::addressed::key(owner)),owner!=other,
    ensures ({
        let key=crate::addressed::key(owner);let record=st.queue.0.0.awaiting_receipt[key].record;
        let f=feedback(owner,other,record);
        let next=s::advance::<D>(v,idx,st,b,s::Action::Receive(owner,p,input));
        let (q,r)=crate::delivery::packets(s::published(st)[owner.socket as int],s::through(p));
        let ok=crate::service::observe::<D>(s::through(p),input,q,r).1;
        let signal=if ok {seq![1u8]}else{seq![0u8]};
        &&& next.h.last().private==if ok {seq![crate::addressed::reply(owner,record)]}else{seq![]}
        &&& env(f,v.len())(next.h)==Some((signal,signal))
        &&& (f.host)(g::host_history(next.h),signal)==s::Action::Poll(if ok{owner}else{other})
    }),
{
    let views=s::published(st);let pol=s::through(p);
    let k=crate::addressed::key(owner);let record=st.queue.0.0.awaiting_receipt[k].record;
    let (req,r)=crate::delivery::packets(views[owner.socket as int],pol);
    let done=crate::service::observe::<D>(pol,input,req,r).1;
    let out=crate::delivery::step::<D>(views,idx,st.queue,crate::delivery::Action::Receive(owner,pol,input));
    let next=s::advance::<D>(v,idx,st,b,s::Action::Receive(owner,p,input));
    crate::delivery::delivery::<D>(views,idx,st.queue,owner,pol,input);
    assert(next.h =~= st.h.push(g::Round{signal:b,public:s::Public::Delivery(out.1),private:out.2}));
    assert(next.h.last().private==out.2);
    let f=feedback(owner,other,record);let signal=if done {seq![1u8]} else {seq![0u8]};
    assert(seq![0u8]!=seq![1u8]) by {assert(seq![0u8][0]!=seq![1u8][0]);}
    if done {assert(out.2==seq![crate::addressed::reply(owner,record)]);}else{
        assert(out.2.len()==0);assert(out.2!=seq![crate::addressed::reply(owner,record)]);
    }
    assert((f.env)(next.h)==Some(((),signal)));
    assert((f.host)(g::host_history(next.h),signal)==s::Action::Poll(if done{owner}else{other}));
}
pub proof fn mass<S,C>(p:Law<Pair<S,C>>)
    ensures b::passes(g::pushforward(p,|x|g::ltrial(x)),|_|true)==b::passes(g::pushforward(p,|x|g::rtrial(x)),|_|true),
    decreases p.len(),
{
    if p.len()>0 {
        let pr=p.drop_last();mass(pr);
        assert(g::pushforward(p,|x|g::ltrial(x)).drop_last() =~= g::pushforward(pr,|x|g::ltrial(x)));
        assert(g::pushforward(p,|x|g::rtrial(x)).drop_last() =~= g::pushforward(pr,|x|g::rtrial(x)));
    }
}
pub proof fn exterior<P:noise::Primitives,D:Hash,S,C>(outside:g::World<S,C,s::Public,g::Bytes,s::Action>,
    pop:Law<g::Trial<S,C,s::Public,g::Bytes,s::Action>>,p:Law<Pair<S,C>>,ws:w::Workers,idx:Seq<Address>,q:queue::State<()>,
    z:s::Schedule,n:nat,arm:bool)
    requires b::identical_law(pop,g::pushforward(p,|x|g::ltrial(x))),
        marginal::<P>(g::pushforward(p,|x|g::rtrial(x)),ws,idx,q,z,n,arm),
    ensures ({
        let a=b::accepts(outside,pop);let b=w::endpoint::<P>(ws,s::tester::<D>(idx,q,z,n),arm);
        let e=b::loss(outside,world::<D>(),p);
        &&& a<=b+e && b<=a+e
        &&& b::passes(pop,|_|true)==roster::support::mass(ws)
    }),
{
    let l=g::pushforward(p,|x|g::ltrial(x));let r=g::pushforward(p,|x|g::rtrial(x));
    let f=|t:g::Trial<S,C,s::Public,g::Bytes,s::Action>|(t.test)(g::run(outside,t.env,t.host,t.state,seq![],t.tape));
    let test=|t:Trial|vote::<D>(t);
    assert(b::passes(pop,f)==b::passes(l,f));
    assert((|t|if f(t){1nat}else{0nat}) =~= (|t|g::bit(outside,t)));
    assert((|t|if test(t){1nat}else{0nat}) =~= (|t|g::bit(world::<D>(),t)));
    assert(b::passes(r,test)==selection::<P>(ws,idx,q,z,n,arm,test));
    assert(b::passes(r,|_|true)==selection::<P>(ws,idx,q,z,n,arm,|_|true));
    mass(p);assert(b::passes(pop,|_|true)==b::passes(l,|_|true));
    count::<P,D>(ws,idx,q,z,n,arm);g::joint_bound(outside,world::<D>(),p);
}
pub proof fn application<P:noise::Primitives,D:Hash,S,C,F,M,K,T,Directive,Release>(
    deployed:g::World<S,C,s::Public,g::Bytes,s::Action>,propose:g::Propose<M,s::Action,T,Directive>,
    functionality:g::Functionality<F,g::Bytes,s::Action,Directive,K,Release>,publish:g::Publish<M,s::Action,Directive,Release,T,s::Public>,
    real_trials:Law<g::Trial<S,C,s::Public,g::Bytes,s::Action>>,ideal:Law<g::Trial<(F,M),(K,T),s::Public,g::Bytes,s::Action>>,
    left:Law<Pair<S,C>>,right:Law<Pair<(F,M),(K,T)>>,sources:s::Sources,idx:Seq<Address>,q:queue::State<()>,z:s::Schedule,n:nat)
    requires w::good::<P>(s::roster::<D>(sources,idx,q,z,n)),roster::support::mass(s::roster::<D>(sources,idx,q,z,n))>0,
        b::identical_law(real_trials,g::pushforward(left,|x|g::ltrial(x))),
        b::identical_law(ideal,g::pushforward(right,|x|g::ltrial(x))),
        marginal::<P>(g::pushforward(left,|x|g::rtrial(x)),s::roster::<D>(sources,idx,q,z,n),idx,q,z,n,true),
        marginal::<P>(g::pushforward(right,|x|g::rtrial(x)),s::roster::<D>(sources,idx,q,z,n),idx,q,z,n,false),
    ensures ({
        let ws=s::roster::<D>(sources,idx,q,z,n);let target=g::ideal(propose,functionality,publish);let k=two::scale();
        let exterior=b::loss(deployed,world::<D>(),left)+b::loss(target,world::<D>(),right);
        &&& traffic::dist(k*b::accepts(deployed,real_trials),k*b::accepts(target,ideal))<=
            w::cost::<P>(ws,s::tester::<D>(idx,q,z,n))+k*exterior
        &&& b::passes(real_trials,|_|true)==roster::support::mass(ws) && b::passes(ideal,|_|true)==roster::support::mass(ws)
    }),
{
    let ws=s::roster::<D>(sources,idx,q,z,n);let target=g::ideal(propose,functionality,publish);let k=two::scale();let f=s::tester::<D>(idx,q,z,n);
    exterior::<P,D,S,C>(deployed,real_trials,left,ws,idx,q,z,n,true);
    exterior::<P,D,(F,M),(K,T)>(target,ideal,right,ws,idx,q,z,n,false);
    let a=b::accepts(deployed,real_trials);let b=b::accepts(target,ideal);
    let x=w::endpoint::<P>(ws,f,true);let y=w::endpoint::<P>(ws,f,false);
    let l=b::loss(deployed,world::<D>(),left);let r=b::loss(target,world::<D>(),right);
    w::comparison::<P>(ws,f);
    assert(k*a<=k*x+k*l && k*x<=k*a+k*l && k*y<=k*b+k*r && k*b<=k*y+k*r)
        by(nonlinear_arith) requires a<=x+l,x<=a+l,y<=b+r,b<=y+r;
    assert(k*(l+r)==k*l+k*r) by(nonlinear_arith);
}
}
