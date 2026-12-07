pub mod prefix_budget {
use super::*;
use application_prefix::{Word,Edge,Tree,valid,credited,parts,sum};
use stopped_public_observer::{Rule,Cut,cut};
verus! {
pub open spec fn single<K,E>(tree:Tree<E>,s:K,rule:Rule<K,E>,h:Word<E>,m:nat,n:nat)->nat{
    (m-credited(tree,s,rule,h,m,n,|_:Cut<E>|true)) as nat
}
pub open spec fn charges<K,E>(tree:Tree<E>,s:K,rule:Rule<K,E>,h:Word<E>,k:nat)->spec_fn(Edge<E>)->nat{
    |e:Edge<E>| {let q=(tree.reserve)(h,e);
        match e {None=>0nat,Some(t)=>single(tree,s,rule,h.push(t),q,k)}}
}
proof fn subtract<T>(ks:Seq<T>,pay:spec_fn(T)->nat,rest:spec_fn(T)->nat,alloc:spec_fn(T)->nat)
    requires forall|i:int|0<=i<ks.len() ==> #[trigger]alloc(ks[i])==pay(ks[i])+rest(ks[i]),
    ensures sum(ks,alloc)==sum(ks,pay)+sum(ks,rest),decreases ks.len(),
{
    if ks.len()>0 {let p=ks.drop_last();
        assert forall|i:int|0<=i<p.len() implies #[trigger]alloc(p[i])==pay(p[i])+rest(p[i]) by {assert(p[i]==ks[i]);}
        subtract(p,pay,rest,alloc);assert(ks.last()==ks[ks.len()-1]);}
}
// Every nonreserved ticket stops at this prefix. Continued children account for only their reserved tickets.
pub proof fn budget<K,E>(tree:Tree<E>,l:Law<Word<E>>,r:Law<Word<E>>,s:K,rule:Rule<K,E>,h:Word<E>,m:nat,n:nat)
    requires valid(tree,l,r,s,rule,h,m,n),
    ensures credited(tree,s,rule,h,m,n,|_:Cut<E>|true)<=m,
        m>0 && n>0 && !cut(s,rule,h).done() ==> ({
            let ks=(tree.children)(h);let allocated=sum(ks,|e:Edge<E>|(tree.reserve)(h,e));
            single(tree,s,rule,h,m,n)==(m-allocated) as nat + sum(ks,charges(tree,s,rule,h,(n-1) as nat))
        }), decreases n,
{
    if m>0 && n>0 && !cut(s,rule,h).done(){
        let ks=(tree.children)(h);let k=(n-1) as nat;let alloc=|e:Edge<E>|(tree.reserve)(h,e);
        let pay=parts(tree,s,rule,h,k,|_:Cut<E>|true);let rest=charges(tree,s,rule,h,k);
        assert forall|i:int|0<=i<ks.len() implies #[trigger]alloc(ks[i])==pay(ks[i])+rest(ks[i]) by {
            let e=ks[i];if let Some(t)=e{budget(tree,l,r,s,rule,h.push(t),alloc(e),k);}
        }
        subtract(ks,pay,rest,alloc);
    }
}
}
}
