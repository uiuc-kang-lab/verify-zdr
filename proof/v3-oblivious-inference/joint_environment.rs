// Finite application experiment with separate private and public interfaces.
#[path = "../../tee/boundary/src/finite_oracle.rs"]
mod finite_oracle;
use finite_oracle::{expectation, weight, Law};
use vstd::prelude::*;

verus! {

pub type Bytes = Seq<u8>;
pub type Address = (usize, usize); // registered attempt and context
pub enum Reply { Connected, Record(Bytes), Closed }
pub struct PrivateReply { pub address: Address, pub reply: Reply }
pub struct Round<P> {
    pub signal: Bytes, // an explicit message from the environment to the host
    pub public: P,
    pub private: Seq<PrivateReply>,
}
pub type History<P> = Seq<Round<P>>;
pub type HostHistory<P> = Seq<(Bytes, P)>;
pub open spec fn host_history<P>(h: History<P>) -> HostHistory<P> {
    h.map(|_: int, row: Round<P>| (row.signal, row.public))
}

pub proof fn host_prefix_equal<P>(h: History<P>, k: History<P>)
    requires h.len()==k.len(),
        forall|i:int| 0<=i<h.len() ==> #[trigger] h[i].signal==k[i].signal
            && h[i].public==k[i].public,
    ensures host_history(h)==host_history(k),
{
    assert(host_history(h) =~= host_history(k));
}

pub type Env<P,U> = spec_fn(History<P>) -> Option<(U, Bytes)>;
pub type Host<P,A> = spec_fn(HostHistory<P>, Bytes) -> A;
pub type Test<P> = spec_fn(History<P>) -> bool;
pub type World<S,C,P,U,A> = spec_fn(S,U,A,C) -> (S,P,Seq<PrivateReply>);

// The real and ideal states and randomness may have different types. The
// simulator first schedules a functionality operation, then sees its release.
pub type Propose<M,A,T,D> = spec_fn(M,A,T) -> D;
pub type Functionality<F,U,A,D,K,L> = spec_fn(F,U,A,D,K) -> (F,L,Seq<PrivateReply>);
pub type Publish<M,A,D,L,T,P> = spec_fn(M,A,D,L,T) -> (M,P);
pub open spec fn ideal<F,M,K,T,P,U,A,D,L>(
    propose: Propose<M,A,T,D>, functionality: Functionality<F,U,A,D,K,L>,
    publish: Publish<M,A,D,L,T,P>,
) -> World<(F,M),(K,T),P,U,A> {
    |state: (F,M), request: U, action: A, coin: (K,T)| {
        let directive = propose(state.1, action, coin.1);
        let (f, release, delivered) = functionality(state.0, request, action, directive, coin.0);
        let (m, visible) = publish(state.1, action, directive, release, coin.1);
        ((f,m), visible, delivered)
    }
}

pub proof fn simulator_inputs<F,M,K,T,P,U,A,D,L>(
    propose: Propose<M,A,T,D>, functionality: Functionality<F,U,A,D,K,L>,
    publish: Publish<M,A,D,L,T,P>, f1: F, f2: F, m: M,
    u1: U, u2: U, a: A, k1: K, k2: K, t: T,
)
    requires functionality(f1,u1,a,propose(m,a,t),k1).1
        == functionality(f2,u2,a,propose(m,a,t),k2).1,
    ensures ({
        let w = ideal(propose,functionality,publish);
        let x = w((f1,m),u1,a,(k1,t)); let y = w((f2,m),u2,a,(k2,t));
        &&& x.0.1 == y.0.1 && x.1 == y.1
        &&& x.2 == functionality(f1,u1,a,propose(m,a,t),k1).2
        &&& y.2 == functionality(f2,u2,a,propose(m,a,t),k2).2
    }),
{}

pub open spec fn advance<S,C,P,U,A>(world: World<S,C,P,U,A>, host: Host<P,A>,
    state: S, h: History<P>, cmd: (U,Bytes), coin: C) -> (S,Round<P>) {
    let (next, visible, delivered) = world(state, cmd.0, host(host_history(h),cmd.1), coin);
    (next, Round { signal: cmd.1, public: visible, private: delivered })
}

pub open spec fn run<S,C,P,U,A>(world: World<S,C,P,U,A>, env: Env<P,U>,
    host: Host<P,A>, state: S, h: History<P>, tape: Seq<C>) -> History<P>
    decreases tape.len(),
{
    if tape.len()==0 { h } else {
        match env(h) {
            None => h,
            Some(cmd) => {
                let (next, row) = advance(world,host,state,h,cmd,tape[0]);
                run(world,env,host,next,h.push(row),tape.skip(1))
            },
        }
    }
}

pub enum Difference { Public, Private }
pub open spec fn first<S,R,C,T,P,U,A>(left: World<S,C,P,U,A>, right: World<R,T,P,U,A>,
    env: Env<P,U>, host: Host<P,A>, s: S, r: R, h: History<P>,
    lc: Seq<C>, rc: Seq<T>) -> Option<Difference>
    decreases lc.len(),
{
    if lc.len()==0 || rc.len()==0 { None } else {
        match env(h) {
            None => None,
            Some(cmd) => {
                let (next_l, x) = advance(left,host,s,h,cmd,lc[0]);
                let (next_r, y) = advance(right,host,r,h,cmd,rc[0]);
                if x.public!=y.public { Some(Difference::Public) }
                else if x.private!=y.private { Some(Difference::Private) }
                else { first(left,right,env,host,next_l,next_r,h.push(x),lc.skip(1),rc.skip(1)) }
            },
        }
    }
}

pub proof fn retains<S,C,P,U,A>(world: World<S,C,P,U,A>, env: Env<P,U>, host: Host<P,A>,
    s: S, h: History<P>, tape: Seq<C>)
    ensures h.is_prefix_of(run(world,env,host,s,h,tape)),
    decreases tape.len(),
{
    if tape.len()>0 {
        if let Some(cmd)=env(h) {
            let (next,row)=advance(world,host,s,h,cmd,tape[0]);
            let more=h.push(row);
            retains(world,env,host,next,more,tape.skip(1));
            let end=run(world,env,host,s,h,tape);
            assert forall|i:int| 0<=i<h.len() implies #[trigger] end[i]==h[i] by {
                assert(more[i]==h[i]);
            }
        }
    }
}

// Once a differing observation is appended, later adaptive actions cannot
// erase it. Until that point both arms use the very same private and host choices.
pub proof fn exact_first<S,R,C,T,P,U,A>(left: World<S,C,P,U,A>, right: World<R,T,P,U,A>,
    env: Env<P,U>, host: Host<P,A>, s: S, r: R, h: History<P>, lc: Seq<C>, rc: Seq<T>)
    requires lc.len()==rc.len(),
    ensures first(left,right,env,host,s,r,h,lc,rc).is_none()
        == (run(left,env,host,s,h,lc)==run(right,env,host,r,h,rc)),
    decreases lc.len(),
{
    if lc.len()>0 {
        if let Some(cmd)=env(h) {
            let (next_l,x)=advance(left,host,s,h,cmd,lc[0]);
            let (next_r,y)=advance(right,host,r,h,cmd,rc[0]);
            if x.public==y.public && x.private==y.private {
                assert(x==y);
                exact_first(left,right,env,host,next_l,next_r,h.push(x),lc.skip(1),rc.skip(1));
            } else {
                retains(left,env,host,next_l,h.push(x),lc.skip(1));
                retains(right,env,host,next_r,h.push(y),rc.skip(1));
                assert(h.push(x)[h.len() as int]==x && h.push(y)[h.len() as int]==y);
                assert(h.push(x).is_prefix_of(run(left,env,host,s,h,lc)));
                assert(h.push(y).is_prefix_of(run(right,env,host,r,h,rc)));
                assert(run(left,env,host,s,h,lc)[h.len() as int]==x);
                assert(run(right,env,host,r,h,rc)[h.len() as int]==y);
            }
        }
    }
}

// Sample joint test/strategy coins once per trial. Projecting either column
// keeps that arm's own protected state and coins for all subsequent choices.
#[verifier::reject_recursive_types(P)]
pub struct Trial<S,C,P,U,A> {
    pub env: Env<P,U>, pub host: Host<P,A>, pub test: Test<P>,
    pub state: S, pub tape: Seq<C>,
}
#[verifier::reject_recursive_types(P)]
pub struct Pair<S,R,C,T,P,U,A> {
    pub env: Env<P,U>, pub host: Host<P,A>, pub test: Test<P>,
    pub left: S, pub right: R, pub tape: Seq<(C,T)>,
}
pub open spec fn ltrial<S,R,C,T,P,U,A>(p: Pair<S,R,C,T,P,U,A>) -> Trial<S,C,P,U,A> {
    Trial { env:p.env, host:p.host, test:p.test, state:p.left, tape:p.tape.map(|_:int,c:(C,T)| c.0) }
}
pub open spec fn rtrial<S,R,C,T,P,U,A>(p: Pair<S,R,C,T,P,U,A>) -> Trial<R,T,P,U,A> {
    Trial { env:p.env, host:p.host, test:p.test, state:p.right, tape:p.tape.map(|_:int,c:(C,T)| c.1) }
}
pub open spec fn bit<S,C,P,U,A>(world: World<S,C,P,U,A>, trial: Trial<S,C,P,U,A>) -> nat {
    if (trial.test)(run(world,trial.env,trial.host,trial.state,Seq::empty(),trial.tape)) {1} else {0}
}
pub open spec fn cause<S,R,C,T,P,U,A>(left: World<S,C,P,U,A>, right: World<R,T,P,U,A>,
    p: Pair<S,R,C,T,P,U,A>) -> Option<Difference> {
    first(left,right,p.env,p.host,p.left,p.right,Seq::empty(),ltrial(p).tape,rtrial(p).tape)
}
pub open spec fn pushforward<X,Y>(rows: Law<X>, project: spec_fn(X)->Y) -> Law<Y>
    decreases rows.len(),
{
    if rows.len()==0 { Seq::empty() } else {
        pushforward(rows.drop_last(),project).push((project(rows.last().0),rows.last().1))
    }
}
proof fn weighted_push<X,Y>(rows: Law<X>, project: spec_fn(X)->Y, test: spec_fn(Y)->nat)
    ensures expectation(pushforward(rows,project),test)==expectation(rows,|x:X| test(project(x))),
        weight(pushforward(rows,project))==weight(rows),
    decreases rows.len(),
{
    if rows.len()>0 {
        weighted_push(rows.drop_last(),project,test);
        assert(pushforward(rows,project).drop_last() =~= pushforward(rows.drop_last(),project));
    }
}

proof fn aggregate<X>(rows: Law<X>, a: spec_fn(X)->nat, b: spec_fn(X)->nat,
    net: spec_fn(X)->nat, client: spec_fn(X)->nat)
    requires forall|x:X| #[trigger] a(x) <= b(x)+net(x)+client(x)
        && b(x)<=a(x)+net(x)+client(x) && net(x)+client(x)<=1,
    ensures expectation(rows,a)<=expectation(rows,b)+expectation(rows,net)+expectation(rows,client),
        expectation(rows,b)<=expectation(rows,a)+expectation(rows,net)+expectation(rows,client),
        expectation(rows,net)+expectation(rows,client)<=weight(rows),
    decreases rows.len(),
{
    if rows.len()>0 {
        aggregate(rows.drop_last(),a,b,net,client);
        let (x,w)=rows.last();
        assert(w*a(x)<=w*b(x)+w*net(x)+w*client(x)
            && w*b(x)<=w*a(x)+w*net(x)+w*client(x) && w*net(x)+w*client(x)<=w)
            by(nonlinear_arith) requires a(x)<=b(x)+net(x)+client(x),
                b(x)<=a(x)+net(x)+client(x),net(x)+client(x)<=1;
    }
}

// Both inequalities use probability numerators over the same denominator.
// A round with differences on both interfaces is charged only to Public.
pub proof fn joint_bound<S,R,C,T,P,U,A>(left: World<S,C,P,U,A>, right: World<R,T,P,U,A>,
    rows: Law<Pair<S,R,C,T,P,U,A>>)
    ensures ({
        let ls=pushforward(rows,|p| ltrial(p)); let rs=pushforward(rows,|p| rtrial(p));
        let x=expectation(ls,|t| bit(left,t)); let y=expectation(rs,|t| bit(right,t));
        let net=expectation(rows,|p| if cause(left,right,p)==Some(Difference::Public) {1nat} else {0});
        let client=expectation(rows,|p| if cause(left,right,p)==Some(Difference::Private) {1nat} else {0});
        &&& weight(ls)==weight(rows) && weight(rs)==weight(rows)
        &&& x<=y+net+client && y<=x+net+client
        &&& net+client<=weight(rows)
    }),
{
    let a=|p| bit(left,ltrial(p));
    let b=|p| bit(right,rtrial(p));
    let net=|p| if cause(left,right,p)==Some(Difference::Public) {1nat} else {0};
    let client=|p| if cause(left,right,p)==Some(Difference::Private) {1nat} else {0};
    assert forall|p:Pair<S,R,C,T,P,U,A>| #[trigger] a(p)<=b(p)+net(p)+client(p)
        && b(p)<=a(p)+net(p)+client(p) && net(p)+client(p)<=1 by {
        exact_first(left,right,p.env,p.host,p.left,p.right,Seq::empty(),ltrial(p).tape,rtrial(p).tape);
        assert(a(p)<=1 && b(p)<=1);
        match cause(left,right,p) {
            None => { assert(a(p)==b(p)); assert(net(p)==0 && client(p)==0); },
            Some(Difference::Public) => { assert(net(p)==1 && client(p)==0); },
            Some(Difference::Private) => { assert(net(p)==0 && client(p)==1); },
        }
    }
    aggregate(rows,a,b,net,client);
    let lp=|p:Pair<S,R,C,T,P,U,A>| ltrial(p);
    let rp=|p:Pair<S,R,C,T,P,U,A>| rtrial(p);
    let lt=|t:Trial<S,C,P,U,A>| bit(left,t);
    let rt=|t:Trial<R,T,P,U,A>| bit(right,t);
    weighted_push(rows,lp,lt);
    weighted_push(rows,rp,rt);
    assert(a =~= (|p| lt(lp(p))));
    assert(b =~= (|p| rt(rp(p))));
    assert(expectation(pushforward(rows,lp),lt)==expectation(rows,a));
    assert(expectation(pushforward(rows,rp),rt)==expectation(rows,b));
}

pub proof fn same_wire_swapped_client(id: Bytes, record: Bytes, public: Bytes,
    a: Address, b: Address)
    requires a!=b, id.len()==8,
    ensures ({
        let x=Round { signal:Seq::empty(), public,
            private:seq![PrivateReply { address:a, reply:Reply::Record(seq![2u8]+id+seq![0u8]+record) }] };
        let y=Round { signal:Seq::empty(), public,
            private:seq![PrivateReply { address:b, reply:Reply::Record(seq![2u8]+id+seq![0u8]+record) }] };
        let z: Test<Bytes> = |h: History<Bytes>| h.len()==1 && h[0].private==x.private;
        &&& host_history(seq![x])==host_history(seq![y])
        &&& z(seq![x]) && !z(seq![y])
    }),
{
    let x=Round { signal:Seq::empty(), public,
        private:seq![PrivateReply { address:a, reply:Reply::Record(seq![2u8]+id+seq![0u8]+record) }] };
    let y=Round { signal:Seq::empty(), public,
        private:seq![PrivateReply { address:b, reply:Reply::Record(seq![2u8]+id+seq![0u8]+record) }] };
    assert(x.private[0]!=y.private[0]);
    assert(host_history(seq![x]) =~= host_history(seq![y]));
}

// The next environment submission depends on who received the first result.
// It voluntarily discloses that decision to the network on the second round.
pub open spec fn feedback(h: History<Bytes>) -> Option<(u8,Bytes)> {
    if h.len()==0 { Some((0,Seq::empty())) }
    else if h.len()==1 {
        let accepted=h[0].private.len()==1 && h[0].private[0].address==(0usize,0usize);
        let next=if accepted {1u8} else {2u8};
        Some((next,seq![next]))
    } else {None}
}
pub open spec fn feedback_world(destination:Address,record:Bytes) -> World<bool,(),Bytes,u8,Bytes> {
    |sent:bool,_cmd:u8,signal:Bytes,_:()| if sent {
        (true,signal,Seq::empty())
    } else {
        (true,Seq::empty(),seq![PrivateReply { address:destination,reply:Reply::Record(record) }])
    }
}
pub proof fn later_public_disclosure(record:Bytes)
    ensures ({
        let l=feedback_world((0,0),record); let r=feedback_world((1,1),record);
        let host:Host<Bytes,Bytes>=|_:HostHistory<Bytes>,signal:Bytes| signal;
        let start=Seq::empty(); let tape=seq![(),()]; let env=|h| feedback(h);
        let x=run(l,env,host,false,start,tape); let y=run(r,env,host,false,start,tape);
        &&& x.len()==2 && y.len()==2
        &&& x[0].public==y[0].public && x[1].public==seq![1u8] && y[1].public==seq![2u8]
        &&& first(l,r,env,host,false,false,start,tape,tape)==Some(Difference::Private)
    }),
{
    let tape=seq![(),()];
    assert(tape.skip(1) =~= seq![()]);
    assert(tape.skip(1).skip(1).len()==0);
    reveal_with_fuel(run,3);
}

}

#[path = "../ideal-attestation/joint_routing.rs"]
pub mod joint_routing;
