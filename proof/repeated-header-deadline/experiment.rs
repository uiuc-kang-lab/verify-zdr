use vstd::prelude::*;
use crate::{online::*,tail};

verus! {
pub type Plan<K,T,P,U>=spec_fn(nat,nat)->Trial<K,T,P,U>;
pub open spec fn arm<K,T,P,U>(v:Trial<K,T,P,U>,bit:bool)->Arm<K,T,P,U>{
    if bit{v.right}else{v.left}
}
/// At a nonroot node both the state and the entire joint history come from
/// the actual preceding arm. There is no per-session reset of the simulator.
pub open spec fn start<F,M,K,T,P,U,A,D,L>(m:Machine<F,M,K,T,P,U,A,D,L>,s:Point<F,M,P>,plan:Plan<K,T,P,U>,
    level:nat,i:nat)->Point<F,M,P> decreases level{
    if level==0{s}else{
        let d=(level-1) as nat;let parent=i/2;
        finish(m,start(m,s,plan,d,parent),arm(plan(d,parent),i%2==1))
    }
}
pub proof fn next<F,M,K,T,P,U,A,D,L>(m:Machine<F,M,K,T,P,U,A,D,L>,s:Point<F,M,P>,
    plan:Plan<K,T,P,U>,d:nat,i:nat,b:bool)
    ensures start(m,s,plan,d+1,tail::child(i,b))==finish(m,start(m,s,plan,d,i),arm(plan(d,i),b)),
{
    assert(tail::child(i,b)/2==i && (tail::child(i,b)%2==1)==b);
}
pub open spec fn policy<F,M,K,T,P,U,A,D,L>(m:Machine<F,M,K,T,P,U,A,D,L>,s:Point<F,M,P>,
    plan:Plan<K,T,P,U>)->tail::Policy{
    tail::Policy{
        vote:|d:nat,i:nat,b:bool|{let v=plan(d,i);ballot(m,start(m,s,plan,d,i),v.address,v.k,arm(v,b))},
        safe:|d:nat,i:nat|clean(m,start(m,s,plan,d,i),plan(d,i)),
        stop:|d:nat,i:nat|plan(d,i).stop,
    }
}
pub proof fn applies<F,M,K,T,P,U,A,D,L>(machine:Machine<F,M,K,T,P,U,A,D,L>,s:Point<F,M,P>,plan:Plan<K,T,P,U>,
    d:nat,i:nat,q:nat,m:nat)
    ensures tail::applicable(policy(machine,s,plan),d,i,q,m),decreases q,
{
    let p=policy(machine,s,plan);
    if tail::live(p,d,i,q,m) && (p.safe)(d,i){
        exclusive(machine,start(machine,s,plan,d,i),plan(d,i));
        applies(machine,s,plan,d+1,tail::child(i,false),(q-1) as nat,tail::need(m,(p.vote)(d,i,false)));
        applies(machine,s,plan,d+1,tail::child(i,true),(q-1) as nat,tail::need(m,(p.vote)(d,i,true)));
    }
}
#[verifier::reject_recursive_types(F)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(U)]
pub struct Part<F,M,K,T,P,U>{pub weight:nat,pub initial:Point<F,M,P>,pub plan:Plan<K,T,P,U>}
pub struct Counts{pub weight:nat,pub yes:nat,pub first_escape:nat}
pub open spec fn counts<F,M,K,T,P,U,A,D,L>(m:Machine<F,M,K,T,P,U,A,D,L>,parts:Seq<Part<F,M,K,T,P,U>>,q:nat,threshold:nat)
    ->Counts decreases parts.len(){
    if parts.len()==0{Counts{weight:0,yes:0,first_escape:0}}else{
        let r=counts(m,parts.drop_last(),q,threshold);let x=parts.last();let p=policy(m,x.initial,x.plan);
        Counts{weight:r.weight+x.weight,yes:r.yes+x.weight*tail::wins(p,0,0,q,threshold),
            first_escape:r.first_escape+x.weight*tail::escapes(p,0,0,q,threshold)}
    }
}
/// Mixing exogenous setup and policy tapes *before* the fresh private draws
/// preserves the full mass 2^q for each stratum, including stopped suffixes.
pub proof fn weighted<F,M,K,T,P,U,A,D,L>(machine:Machine<F,M,K,T,P,U,A,D,L>,parts:Seq<Part<F,M,K,T,P,U>>,q:nat,m:nat)
    ensures ({
        let r=counts(machine,parts,q,m);
        &&& r.yes<=r.weight*tail::half_tail(q,m)+r.first_escape
        &&& r.yes<=r.weight*tail::power_two(q)
    }),decreases parts.len(),
{
    if parts.len()>0{
        weighted(machine,parts.drop_last(),q,m);
        let x=parts.last();let p=policy(machine,x.initial,x.plan);applies(machine,x.initial,x.plan,0,0,q,m);
        tail::threshold(p,0,0,q,m);
        let a=tail::wins(p,0,0,q,m);let b=tail::escapes(p,0,0,q,m);let c=tail::half_tail(q,m);
        let w=x.weight;let n=tail::power_two(q);
        assert(w*a<=w*c+w*b && w*a<=w*n) by(nonlinear_arith) requires a<=c+b,a<=n;
        let z=counts(machine,parts.drop_last(),q,m).weight;
        assert((z+w)*n==z*n+w*n && (z+w)*c==z*c+w*c) by(nonlinear_arith);
    }
}
}
