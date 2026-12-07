// A shared game bit may give statistically different public outputs. Charge
// its computational advantage once, between two within-arm joint couplings.
include!("joint_environment.rs");

pub mod shared_bit {
use super::*;
use confined_boundary::receipt_channel_hybrid::guess;
verus! {

pub type Prepare<M,U,A,D,B,Q> = spec_fn(M,U,A,D)->(B,Q);
pub type Finish<B,O,M,P> = spec_fn(B,O)->(M,P,Seq<PrivateReply>);
pub type Oracle<G,Q,K,O> = spec_fn(G,Q,K)->(G,O);

// The reduction runs its own environment and honest private functionality.
// Only the oracle receives the secret game state and oracle coins. A single
// choice of oracle is retained for the entire adaptive run.
pub open spec fn driver<M,U,A,D,B,Q,G,K,O,P>(
    prepare:Prepare<M,U,A,D,B,Q>, finish:Finish<B,O,M,P>, oracle:Oracle<G,Q,K,O>,
) -> World<(M,G),(D,K),P,U,A> {
    |s:(M,G),u:U,a:A,c:(D,K)| {
        let (local,query)=prepare(s.0,u,a,c.0);
        let (g,reply)=oracle(s.1,query,c.1);
        let (m,visible,private)=finish(local,reply);
        ((m,g),visible,private)
    }
}

pub proof fn public_oracle_interface<M,U,A,D,B,Q,G,K,O,P>(
    prepare:Prepare<M,U,A,D,B,Q>, finish:Finish<B,O,M,P>, l:Oracle<G,Q,K,O>,r:Oracle<G,Q,K,O>,
    m:M,g:G,h:G,u:U,a:A,d:D,k:K,t:K,
)
    requires l(g,prepare(m,u,a,d).1,k).1==r(h,prepare(m,u,a,d).1,t).1,
    ensures ({
        let x=driver(prepare,finish,l)((m,g),u,a,(d,k));
        let y=driver(prepare,finish,r)((m,h),u,a,(d,t));
        &&& x.0.0==y.0.0 && x.1==y.1 && x.2==y.2
    }),
{}

pub open spec fn queries<M,U,A,D,B,Q,G,K,O,P>(
    prepare:Prepare<M,U,A,D,B,Q>, finish:Finish<B,O,M,P>, oracle:Oracle<G,Q,K,O>,
    env:Env<P,U>, host:Host<P,A>, m:M, g:G, h:History<P>, tape:Seq<(D,K)>,
) -> Seq<(Q,O)>
    decreases tape.len(),
{
    if tape.len()==0 {Seq::empty()} else {
        match env(h) {
            None => Seq::empty(),
            Some(cmd) => {
                let action=host(host_history(h),cmd.1);
                let (local,q)=prepare(m,cmd.0,action,tape[0].0);
                let (next_g,reply)=oracle(g,q,tape[0].1);
                let (next_m,public,private)=finish(local,reply);
                let row=Round { signal:cmd.1, public, private };
                seq![(q,reply)]+queries(prepare,finish,oracle,env,host,next_m,next_g,h.push(row),tape.skip(1))
            },
        }
    }
}

pub proof fn oracle_budget<M,U,A,D,B,Q,G,K,O,P>(
    prepare:Prepare<M,U,A,D,B,Q>, finish:Finish<B,O,M,P>, oracle:Oracle<G,Q,K,O>,
    env:Env<P,U>, host:Host<P,A>, m:M, g:G, h:History<P>, tape:Seq<(D,K)>,
)
    ensures ({
        let log=queries(prepare,finish,oracle,env,host,m,g,h,tape);
        let final_h=run(driver(prepare,finish,oracle),env,host,(m,g),h,tape);
        &&& log.len()<=tape.len() && log.len()+h.len()==final_h.len()
        &&& (env(h).is_none() || tape.len()==0) ==> log.len()==0
        &&& env(h).is_some() && tape.len()>0 ==> {
            let cmd=env(h).unwrap();
            let q=prepare(m,cmd.0,host(host_history(h),cmd.1),tape[0].0).1;
            log.len()>0 && log[0]==(q,oracle(g,q,tape[0].1).1)
        }
    }),
    decreases tape.len(),
{
    if tape.len()>0 {
        if let Some(cmd)=env(h) {
            let a=host(host_history(h),cmd.1);
            let (local,q)=prepare(m,cmd.0,a,tape[0].0);
            let (next_g,reply)=oracle(g,q,tape[0].1);
            let (next_m,public,private)=finish(local,reply);
            oracle_budget(prepare,finish,oracle,env,host,next_m,next_g,h.push(Round {
                signal:cmd.1, public, private }),tape.skip(1));
        }
    }
}

pub open spec fn identical_law<X>(x:Law<X>, y:Law<X>) -> bool {
    forall|test:spec_fn(X)->bool| #[trigger] passes(x,test)==passes(y,test)
}
pub open spec fn passes<X>(rows:Law<X>,test:spec_fn(X)->bool) -> nat {
    expectation(rows,|x:X| if test(x) {1nat} else {0})
}
pub proof fn equal_mass<X>(x:Law<X>,y:Law<X>)
    requires identical_law(x,y),
    ensures weight(x)==weight(y),
{
    let yes=|_:X| true;
    let count=|x:X| if yes(x) {1nat} else {0};
    finite_oracle::constant(x,count,1);
    finite_oracle::constant(y,count,1);
    assert(passes(x,yes)==passes(y,yes));
}

pub open spec fn accepts<S,C,P,U,A>(w:World<S,C,P,U,A>,rows:Law<Trial<S,C,P,U,A>>) -> nat {
    expectation(rows,|t| bit(w,t))
}
proof fn transfer<S,C,P,U,A>(w:World<S,C,P,U,A>,x:Law<Trial<S,C,P,U,A>>,y:Law<Trial<S,C,P,U,A>>)
    requires identical_law(x,y),
    ensures accepts(w,x)==accepts(w,y),
{
    let test=|t:Trial<S,C,P,U,A>| (t.test)(run(w,t.env,t.host,t.state,Seq::empty(),t.tape));
    let indicator=|t| if test(t) {1nat} else {0};
    assert(indicator =~= (|t| bit(w,t)));
    assert(passes(x,test)==passes(y,test));
}
pub open spec fn loss<S,R,C,T,P,U,A>(left:World<S,C,P,U,A>,right:World<R,T,P,U,A>,
    rows:Law<Pair<S,R,C,T,P,U,A>>) -> nat {
    expectation(rows,|p| if cause(left,right,p)==Some(Difference::Public) {1nat} else {0})
        +expectation(rows,|p| if cause(left,right,p)==Some(Difference::Private) {1nat} else {0})
}

proof fn acceptance_bound<S,C,P,U,A>(w:World<S,C,P,U,A>,rows:Law<Trial<S,C,P,U,A>>)
    ensures accepts(w,rows)<=weight(rows),
    decreases rows.len(),
{
    if rows.len()>0 {
        acceptance_bound(w,rows.drop_last());
        let (t,n)=rows.last();
        assert(n*bit(w,t)<=n) by(nonlinear_arith) requires bit(w,t)<=1;
    }
}

// Marginals include the retained local state, host and environment strategies,
// output test and coin tapes. Agreement of public output laws alone is insufficient.
pub proof fn computational_environment_bound<S,R,C,T,M,U,A,D,B,Q,G,K,O,P>(
    deployed:World<S,C,P,U,A>,ideal:World<R,T,P,U,A>,
    prepare:Prepare<M,U,A,D,B,Q>,finish:Finish<B,O,M,P>,
    oracle_real:Oracle<G,Q,K,O>,oracle_ideal:Oracle<G,Q,K,O>,
    left:Law<Pair<S,(M,G),C,(D,K),P,U,A>>,right:Law<Pair<R,(M,G),T,(D,K),P,U,A>>,
    common:Law<Trial<(M,G),(D,K),P,U,A>>,eps:nat,
)
    requires weight(common)>0,
        identical_law(pushforward(left,|p| rtrial(p)),common),
        identical_law(pushforward(right,|p| rtrial(p)),common),
        ({
            let x=accepts(driver(prepare,finish,oracle_real),common);
            let y=accepts(driver(prepare,finish,oracle_ideal),common);
            let mass=weight(common);
            &&& guess(x,y,mass)<=guess(y,x,mass)+2*eps
            &&& guess(y,x,mass)<=guess(x,y,mass)+2*eps
        }),
    ensures ({
        let l=driver(prepare,finish,oracle_real); let r=driver(prepare,finish,oracle_ideal);
        let a=pushforward(left,|p| ltrial(p)); let b=pushforward(right,|p| ltrial(p));
        let x=accepts(deployed,a); let y=accepts(ideal,b);
        let cost=loss(deployed,l,left)+eps+loss(ideal,r,right);
        &&& weight(a)==weight(common) && weight(b)==weight(common)
        &&& x<=y+cost && y<=x+cost
    }),
{
    let l=driver(prepare,finish,oracle_real); let r=driver(prepare,finish,oracle_ideal);
    let a=pushforward(left,|p| rtrial(p)); let b=pushforward(right,|p| rtrial(p));
    equal_mass(a,common); equal_mass(b,common);
    transfer(l,a,common); transfer(r,b,common);
    acceptance_bound(l,common); acceptance_bound(r,common);
    assert(accepts(l,common)<=accepts(r,common)+eps && accepts(r,common)<=accepts(l,common)+eps);
    joint_bound(deployed,l,left);
    joint_bound(ideal,r,right);
}

}
}
