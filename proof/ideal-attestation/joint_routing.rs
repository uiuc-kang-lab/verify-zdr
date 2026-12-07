// Local proof obligations for charging a private discrepancy to a specific
// source/ideal routing, authorization or suppressed-delivery failure.
use super::*;

verus! {

pub type Rel<S,R,P> = spec_fn(S,R,History<P>)->bool;
pub type Risk<S,R,C,T,P,U,A> = spec_fn(S,R,History<P>,U,A,C,T)->bool;
pub type Coins<C,T> = spec_fn(C,T)->bool;

// The source and ideal states may differ. A local obligation applies only to
// related states, admitted paired coins, and rows whose public response agrees.
pub open spec fn step_ok<S,R,C,T,P,U,A>(left: World<S,C,P,U,A>, right: World<R,T,P,U,A>,
    rel: Rel<S,R,P>, coins: Coins<C,T>, bad: Risk<S,R,C,T,P,U,A>,
    s:S,r:R,h:History<P>,cmd:U,signal:Bytes,a:A,c:C,t:T) -> bool {
    rel(s,r,h) && coins(c,t) && !bad(s,r,h,cmd,a,c,t) ==> {
        let x=left(s,cmd,a,c); let y=right(r,cmd,a,t);
        x.1==y.1 ==> x.2==y.2 &&
            rel(x.0,y.0,h.push(Round { signal, public:x.1, private:x.2 }))
    }
}
pub open spec fn refines<S,R,C,T,P,U,A>(left: World<S,C,P,U,A>, right: World<R,T,P,U,A>,
    rel: Rel<S,R,P>, coins: Coins<C,T>, bad: Risk<S,R,C,T,P,U,A>) -> bool {
    forall|s:S,r:R,h:History<P>,cmd:U,signal:Bytes,a:A,c:C,t:T|
        #[trigger] step_ok(left,right,rel,coins,bad,s,r,h,cmd,signal,a,c,t)
}

pub open spec fn encountered<S,R,C,T,P,U,A>(left: World<S,C,P,U,A>, right: World<R,T,P,U,A>,
    env: Env<P,U>, host: Host<P,A>, bad: Risk<S,R,C,T,P,U,A>,
    s:S, r:R, h:History<P>, lc:Seq<C>, rc:Seq<T>) -> bool
    decreases lc.len(),
{
    if lc.len()==0 || rc.len()==0 { false } else {
        match env(h) {
            None => false,
            Some(cmd) => {
                let a=host(host_history(h),cmd.1);
                let (sn,x)=advance(left,host,s,h,cmd,lc[0]);
                let (rn,y)=advance(right,host,r,h,cmd,rc[0]);
                if x.public!=y.public { false }
                else if bad(s,r,h,cmd.0,a,lc[0],rc[0]) { true }
                else { x.private==y.private &&
                    encountered(left,right,env,host,bad,sn,rn,h.push(x),lc.skip(1),rc.skip(1)) }
            },
        }
    }
}

pub proof fn private_requires_local_failure<S,R,C,T,P,U,A>(
    left: World<S,C,P,U,A>, right: World<R,T,P,U,A>, env: Env<P,U>, host: Host<P,A>,
    rel: Rel<S,R,P>, coins: Coins<C,T>, bad: Risk<S,R,C,T,P,U,A>,
    s:S, r:R, h:History<P>, lc:Seq<C>, rc:Seq<T>)
    requires refines(left,right,rel,coins,bad), rel(s,r,h), lc.len()==rc.len(),
        forall|i:int| 0<=i<lc.len() ==> #[trigger] coins(lc[i],rc[i]),
    ensures first(left,right,env,host,s,r,h,lc,rc)==Some(Difference::Private)
        ==> encountered(left,right,env,host,bad,s,r,h,lc,rc),
    decreases lc.len(),
{
    if lc.len()>0 {
        if let Some(cmd)=env(h) {
            let a=host(host_history(h),cmd.1);
            let (sn,x)=advance(left,host,s,h,cmd,lc[0]);
            let (rn,y)=advance(right,host,r,h,cmd,rc[0]);
            if x.public==y.public && !bad(s,r,h,cmd.0,a,lc[0],rc[0]) {
                assert(step_ok(left,right,rel,coins,bad,s,r,h,cmd.0,cmd.1,a,lc[0],rc[0]));
                assert(x.private==y.private && rel(sn,rn,h.push(x)));
                assert forall|i:int| 0<=i<lc.skip(1).len() implies
                    #[trigger] coins(lc.skip(1)[i],rc.skip(1)[i]) by {
                    assert(lc.skip(1)[i]==lc[i+1] && rc.skip(1)[i]==rc[i+1]);
                }
                private_requires_local_failure(left,right,env,host,rel,coins,bad,
                    sn,rn,h.push(x),lc.skip(1),rc.skip(1));
            }
        }
    }
}

pub open spec fn valid_pair<S,R,C,T,P,U,A>(p: Pair<S,R,C,T,P,U,A>,rel: Rel<S,R,P>,
    coins: Coins<C,T>) -> bool {
    rel(p.left,p.right,Seq::empty())
        && forall|i:int| 0<=i<p.tape.len() ==> #[trigger] coins(p.tape[i].0,p.tape[i].1)
}
pub open spec fn cost<S,R,C,T,P,U,A>(left: World<S,C,P,U,A>,right: World<R,T,P,U,A>,
    p: Pair<S,R,C,T,P,U,A>, bad: Risk<S,R,C,T,P,U,A>) -> nat {
    if encountered(left,right,p.env,p.host,bad,p.left,p.right,Seq::empty(),
        ltrial(p).tape,rtrial(p).tape) {1} else {0}
}

// Includes weights only for trials in the supplied law. Unreachable inputs
// do not impose conditions on how initial states or coin tapes are paired.
pub proof fn failure_mass<S,R,C,T,P,U,A>(left: World<S,C,P,U,A>,right: World<R,T,P,U,A>,
    rows: Law<Pair<S,R,C,T,P,U,A>>, rel:Rel<S,R,P>, coins:Coins<C,T>, bad:Risk<S,R,C,T,P,U,A>)
    requires refines(left,right,rel,coins,bad),
        forall|i:int| 0<=i<rows.len() && rows[i].1>0 ==> #[trigger] valid_pair(rows[i].0,rel,coins),
    ensures expectation(rows,|p| if cause(left,right,p)==Some(Difference::Private) {1nat} else {0})
        <= expectation(rows,|p| cost(left,right,p,bad)),
    decreases rows.len(),
{
    if rows.len()>0 {
        let prior=rows.drop_last();
        let (p,w)=rows.last();
        assert forall|i:int| 0<=i<prior.len() && prior[i].1>0 implies
            #[trigger] valid_pair(prior[i].0,rel,coins) by { assert(prior[i]==rows[i]); }
        failure_mass(left,right,prior,rel,coins,bad);
        if w>0 {
            assert(rows[rows.len()-1]==(p,w));
            assert(valid_pair(p,rel,coins));
            let lc=ltrial(p).tape; let rc=rtrial(p).tape;
            assert forall|i:int| 0<=i<lc.len() implies #[trigger] coins(lc[i],rc[i]) by {
                assert(lc[i]==p.tape[i].0 && rc[i]==p.tape[i].1);
            }
            private_requires_local_failure(left,right,p.env,p.host,rel,coins,bad,
                p.left,p.right,Seq::empty(),lc,rc);
        }
    }
}

pub proof fn routed_environment_bound<S,R,C,T,P,U,A>(left: World<S,C,P,U,A>,right: World<R,T,P,U,A>,
    rows: Law<Pair<S,R,C,T,P,U,A>>, rel:Rel<S,R,P>, coins:Coins<C,T>, bad:Risk<S,R,C,T,P,U,A>)
    requires refines(left,right,rel,coins,bad),
        forall|i:int| 0<=i<rows.len() && rows[i].1>0 ==> #[trigger] valid_pair(rows[i].0,rel,coins),
    ensures ({
        let ls=pushforward(rows,|p| ltrial(p)); let rs=pushforward(rows,|p| rtrial(p));
        let x=expectation(ls,|t| bit(left,t)); let y=expectation(rs,|t| bit(right,t));
        let net=expectation(rows,|p| if cause(left,right,p)==Some(Difference::Public) {1nat} else {0});
        let lost=expectation(rows,|p| cost(left,right,p,bad));
        &&& x<=y+net+lost && y<=x+net+lost
    }),
{
    joint_bound(left,right,rows);
    failure_mass(left,right,rows,rel,coins,bad);
}

}
