// An adaptive transcript only reveals the points it actually queried.
use vstd::prelude::*;
use crate::{expose::*,permutation::{self,Perm},support::b};
verus! {
pub struct Query {pub k:nat,pub x:nat,pub y:nat}
pub enum Action {Stop, Ask(nat,nat)}
pub type World=spec_fn(nat,nat)->nat;
pub type Plan=spec_fn(Seq<Query>)->Action;
pub open spec fn replay(log:Seq<Query>,n:nat,p:Plan,f:World)->Seq<Query> decreases n {
    if n==0 {log} else {match p(log) {Action::Stop=>log,Action::Ask(k,x)=>replay(log.push(Query{k,x,y:f(k,x)}),(n-1) as nat,p,f)}}
}
pub open spec fn agrees(log:Seq<Query>,f:World)->bool {
    forall|i:int| 0<=i<log.len() ==> (#[trigger] log[i]).y==f(log[i].k,log[i].x)
}
pub proof fn prefix(log:Seq<Query>,n:nat,p:Plan,f:World)
    ensures log.is_prefix_of(replay(log,n,p,f)),decreases n
{
    if n>0 {
        if let Action::Ask(k,x)=p(log) {let next=log.push(Query{k,x,y:f(k,x)});prefix(next,(n-1) as nat,p,f);
            assert forall|i:int| 0<=i<log.len() implies log[i]==replay(log,n,p,f)[i] by {assert(next[i]==log[i]);}
        }
    }
}
pub proof fn adaptive(log:Seq<Query>,n:nat,p:Plan,f:World,g:World)
    requires agrees(replay(log,n,p,f),g),
    ensures replay(log,n,p,g)==replay(log,n,p,f),decreases n
{
    if n>0 {if let Action::Ask(k,x)=p(log) {
        let next=log.push(Query{k,x,y:f(k,x)});let rest=replay(next,(n-1) as nat,p,f);prefix(next,(n-1) as nat,p,f);
        assert(rest[log.len() as int]==next[log.len() as int]);assert(g(k,x)==f(k,x));adaptive(next,(n-1) as nat,p,f,g);
    }}
}
pub open spec fn blank()->Partial {Partial{input:permutation::id(),output:permutation::id(),h:0}}
pub open spec fn summary(log:Seq<Query>,label:nat)->Partial decreases log.len() {
    if log.len()==0 {blank()} else {let q=log.last();let s=summary(log.drop_last(),label);
        if q.k!=label || known(s,q.x) {s} else {advance(s,q.x,index(s,q.y))}}
}
pub open spec fn seen(log:Seq<Query>,k:nat,x:nat)->bool {
    exists|i:int| 0<=i<log.len() && (#[trigger] log[i]).k==k && log[i].x==x
}
pub open spec fn legal(log:Seq<Query>)->bool {
    forall|i:int| 0<=i<log.len() ==> (#[trigger] log[i]).k<b()*b() && log[i].x<b() && log[i].y<b()
}
pub open spec fn agrees_at(log:Seq<Query>,k:nat,f:Perm)->bool {
    forall|i:int| 0<=i<log.len() && (#[trigger] log[i]).k==k ==> (f.f)(log[i].x)==log[i].y
}
proof fn increment_seen(log:Seq<Query>,q:Query,k:nat,x:nat)
    ensures seen(log.push(q),k,x) <==> seen(log,k,x) || (q.k==k && q.x==x)
{
    let p=log.push(q);
    if seen(p,k,x) {let i=choose|i:int| 0<=i<p.len() && p[i].k==k && p[i].x==x;
        if i<log.len(){assert(p[i]==log[i]);}}
    if seen(log,k,x) {let i=choose|i:int| 0<=i<log.len() && log[i].k==k && log[i].x==x;assert(p[i]==log[i]);}
    if q.k==k && q.x==x {assert(p[log.len() as int]==q);}
}
// Complete tables agreeing with the observed transcript extend exactly this view.
// In particular, as-yet unqueried keys may be chosen *by* the transcript.
pub proof fn recover(log:Seq<Query>,label:nat,f:Perm)
    requires legal(log),permutation::valid(f),agrees_at(log,label,f),
    ensures ({let s=summary(log,label);good(s) && extends(s,f) &&
        forall|x:nat| x<b() ==> known(s,x)==seen(log,label,x)}),decreases log.len()
{
    if log.len()>0 {
        let q=log.last();let p=log.drop_last();assert(p.push(q)==log);
        assert forall|i:int| 0<=i<p.len() implies p[i]==log[i] by {}
        recover(p,label,f);let s=summary(p,label);let a=summary(log,label);
        if q.k==label && !known(s,q.x) {
            assert((s.input.inv)(q.x)<b());new_query(s,q.x,f,0);
            let i=index(s,q.y);assert(i<d(s));exposure(s,q.x,i);new_query(s,q.x,f,i);
        }
        assert forall|x:nat| x<b() implies known(a,x)==seen(log,label,x) by {
            increment_seen(p,q,label,x);assert(known(s,x)==seen(p,label,x));
            if q.k==label && !known(s,q.x) {
                if (s.input.inv)(x)==(s.input.inv)(q.x) {assert((s.input.f)((s.input.inv)(x))==x && (s.input.f)((s.input.inv)(q.x))==q.x);}
            }
        }
    }
}
} // verus!
