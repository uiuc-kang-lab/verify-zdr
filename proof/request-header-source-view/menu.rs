use vstd::prelude::*;
use joint_environment as joint;
use crate::cuts::pass;
use crate::law::{self,Replies,Guess,hits,low_hits,private_body};

verus! {
pub open spec fn cap(k:int)->nat {if k<=2{8192}else if k==3{256}else{1}}
pub open spec fn constant(g:Guess)->Replies {|_:u8,_:u8| g}
pub proof fn uniform_cap(k:int,g:Guess)
    requires 0<=k<=4,ensures hits(32,k,constant(g))<=cap(k),
{
    law::all_groups(32,k,constant(g),g);
    assert(hits(32,k,constant(g))==if law::common(k,g){law::groups(32,k,g)*law::lows(256,k,g)}else{0nat});
    if law::common(k,g) {
        let a=law::groups(32,k,g);let b=law::lows(256,k,g);
        if k>=3 {assert(a==0 || a==1);}
        if k<=2 {assert(law::groups(32,k,g)==32 && law::lows(256,k,g)==256);}
        else if k==3 {assert(law::groups(32,k,g)<=1 && law::lows(256,k,g)==256);}
        else {assert(law::groups(32,k,g)<=1 && law::lows(256,k,g)==1);}
        if a==0 {assert(a*b==0);} else if a==1 {assert(a*b==b);} else {assert(k<=2 && a==32 && b==256);}
        assert(a*b<=cap(k));
    }
}
pub open spec fn remove(f:Replies,g:Guess)->Replies {
    |x:u8,y:u8| if f(x,y)==g {None} else {f(x,y)}
}
pub proof fn split_row(f:Replies,g:Guess,k:int,x:u8,n:nat)
    requires n<=256,
    ensures low_hits(x,n,k,f)<=low_hits(x,n,k,remove(f,g))+low_hits(x,n,k,constant(g)),
    decreases n,
{
    if n>0 {
        let y=(n-1) as u8;
        split_row(f,g,k,x,(n-1) as nat);
        if pass(x,y,k,f(x,y)) {
            assert(pass(x,y,k,remove(f,g)(x,y)) || pass(x,y,k,constant(g)(x,y)));
        }
    }
}
pub proof fn split(f:Replies,g:Guess,k:int,n:nat)
    requires n<=32,
    ensures hits(n,k,f)<=hits(n,k,remove(f,g))+hits(n,k,constant(g)),
    decreases n,
{
    if n>0 {split(f,g,k,(n-1) as nat);split_row(f,g,k,(n-1) as u8,256);}
}
pub proof fn choices(f:Replies,offered:Seq<Guess>,k:int)
    requires 0<=k<=4,forall|x:u8,y:u8| x<32 && #[trigger] f(x,y) is Some ==> offered.contains(f(x,y)),
    ensures hits(32,k,f)<=offered.len()*cap(k),
    decreases offered.len(),
{
    if offered.len()==0 {
        assert forall|x:u8,y:u8| x<32 implies #[trigger] f(x,y)==None by {};
        law::all_groups(32,k,f,None);
    } else {
        let old=offered.drop_last();
        let g=offered.last();
        assert(offered =~= old.push(g));
        let rest=remove(f,g);
        assert forall|x:u8,y:u8| x<32 && #[trigger] rest(x,y) is Some implies old.contains(rest(x,y)) by {
            assert(f(x,y)!=g && offered.contains(f(x,y)));
            let i=choose|i:int| 0<=i<offered.len() && offered[i]==rest(x,y);
            assert(i<old.len());assert(old[i]==rest(x,y));
        }
        choices(rest,old,k);uniform_cap(k,g);split(f,g,k,32);
        assert(offered.len()*cap(k)==old.len()*cap(k)+cap(k)) by(nonlinear_arith)
            requires offered.len()==old.len()+1;
    }
}

// The possible release values may depend arbitrarily on the private input;
// only their finite range is bounded here. Private deliveries are unrestricted.
pub proof fn actual<F,M,K,T,P,A,D,L>(
    propose:joint::Propose<M,A,T,D>,fun:joint::Functionality<F,Seq<u8>,A,D,K,L>,
    publish:joint::Publish<M,A,D,L,T,P>,host:joint::Host<P,A>,
    past:spec_fn(u8,u8)->joint::History<P>,signal:Seq<u8>,states:spec_fn(u8,u8)->F,coins:spec_fn(u8,u8)->K,
    sim:M,t:T,k:int,view:spec_fn(P)->Guess,releases:Seq<L>,
)
    requires 0<=k<=4,
        forall|x:u8,y:u8| x<32 ==> #[trigger] joint::host_history(past(x,y))==joint::host_history(past(0,0)),
        forall|x:u8,y:u8| #![trigger private_body(x,y)] x<32 ==> {
        let a=host(joint::host_history(past(0,0)),signal);
        releases.contains(fun(states(x,y),private_body(x,y),a,propose(sim,a,t),coins(x,y)).1)
    },
    ensures ({
        let w=joint::ideal(propose,fun,publish);
        let replies=|x:u8,y:u8| view(joint::advance(w,host,(states(x,y),sim),past(x,y),
            (private_body(x,y),signal),(coins(x,y),t)).1.public);
        hits(32,k,replies)<=releases.len()*cap(k)
    }),
{
    let a=host(joint::host_history(past(0,0)),signal);let d=propose(sim,a,t);
    let w=joint::ideal(propose,fun,publish);
    let replies=|x:u8,y:u8| view(joint::advance(w,host,(states(x,y),sim),past(x,y),
        (private_body(x,y),signal),(coins(x,y),t)).1.public);
    let guesses=releases.map(|_:int,l:L| view(publish(sim,a,d,l,t).1));
    assert forall|x:u8,y:u8| x<32 && #[trigger] replies(x,y) is Some implies guesses.contains(replies(x,y)) by {
        let l=fun(states(x,y),private_body(x,y),a,d,coins(x,y)).1;
        assert(releases.contains(l));
        let i=choose|i:int| 0<=i<releases.len() && releases[i]==l;
        assert(joint::host_history(past(x,y))==joint::host_history(past(0,0)));
        assert(guesses[i]==replies(x,y));
    }
    choices(replies,guesses,k);
}
}
