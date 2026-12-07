// Join the concrete pre-expansion block transcript to the exact active-table view
// and to the following native-consumer score. All block numerals are big endian.
use vstd::prelude::*;
use crate::{deck,expose::*,fibers::{self,Masks},joint::{self,Experiment},past::{self,Query},permutation::{self,Perm},
            support::{self,b},coupling::{self,Entry},sampling};
verus! {
pub struct Native {
    pub before:Seq<Query>,pub old_key:nat,pub df_key:nat,pub old_v:nat,pub m:Masks,
    pub seed_hi:u128,pub seed_lo:u128,pub bcc:Seq<u128>,
}
pub struct Draw {
    pub labels:Seq<nat>,pub prior:Map<nat,Entry>,pub n:nat,pub rs:Seq<nat>,
    pub tails:spec_fn(nat)->Perm,pub event:sampling::Event,
}
pub open spec fn block(c:Native,j:int)->u128 {
    if j==0 {(0x2000000030u128<<64)|(c.seed_hi>>64)}
    else if j==1 {(c.seed_hi<<64)|(c.seed_lo>>64)}
    else {(c.seed_lo<<64)|0x8000000000000000u128}
}
pub open spec fn routed(c:Native)->Seq<Query> {
    c.before+Seq::new(15,|i:int| if i<3 {
        Query{k:c.old_key,x:support::ctr(c.old_v,(i+1) as nat),y:(if i==0 {c.m.a}else if i==1{c.m.b}else{c.m.c}) as nat}
    } else {let j=i-3;let lane=j%3;let round=j/3;
        let inblock=if round==0 {((lane as u128)<<96)}else{c.bcc[j-3]^block(c,round-1)};
        Query{k:c.df_key,x:inblock as nat,y:c.bcc[j] as nat}
    })
}
pub open spec fn label(c:Native)->nat {(c.bcc[9] as nat)*b()+c.bcc[10] as nat}
pub open spec fn model(c:Native,q:Draw)->Experiment {
    Experiment{s:past::summary(routed(c),label(c)),x:c.bcc[11] as nat,m:c.m,expansion_key:label(c),
      labels:q.labels,prior:q.prior,n:q.n,rs:q.rs,future:q.tails,event:q.event}
}
// Re-state the measured big-endian input words independently of the row
// generator. The header encodes byte lengths, followed by the full parent seed.
pub proof fn measured_inputs(c:Native,lane:nat)
    requires c.bcc.len()==12,lane<3,
    ensures ({let k=lane as int;let base=c.before.len() as int;let log=routed(c);
        let h=((32u128<<96)|(48u128<<64)|(c.seed_hi>>64));
        let mid=(c.seed_hi<<64)|(c.seed_lo>>64);
        let last=(c.seed_lo<<64)|(1u128<<63);
        let query=log[base+k];query.k==c.old_key && query.x==support::ctr(c.old_v,lane+1) &&
        query.y==(if lane==0{c.m.a}else if lane==1{c.m.b}else{c.m.c}) as nat &&
        log[base+3+k]==(Query{k:c.df_key,x:((lane as u128)<<96) as nat,y:c.bcc[k] as nat}) &&
        log[base+6+k]==(Query{k:c.df_key,x:(c.bcc[k]^h) as nat,y:c.bcc[3+k] as nat}) &&
        log[base+9+k]==(Query{k:c.df_key,x:(c.bcc[3+k]^mid) as nat,y:c.bcc[6+k] as nat}) &&
        log[base+12+k]==(Query{k:c.df_key,x:(c.bcc[6+k]^last) as nat,y:c.bcc[9+k] as nat}) &&
        label(c)==c.bcc[9] as nat*b()+c.bcc[10] as nat})
{
    assert((32u128<<96)|(48u128<<64)==0x2000000030u128<<64) by(bit_vector);
    assert(1u128<<63==0x8000000000000000u128) by(bit_vector);
}
pub open spec fn stated(c:Native,q:Draw,f:Perm)->bool {
    let log=routed(c);let l=label(c);
    c.bcc.len()==12 && past::legal(log) && permutation::valid(f) && past::agrees_at(log,l,f) &&
    (forall|i:int| 0<=i<log.len() ==> q.labels.contains((#[trigger] log[i]).k)) &&
    (forall|i:int| 0<=i<log.len() && (#[trigger] log[i]).k!=l ==>
        q.prior.contains_key(log[i].k) &&
        (q.prior[log[i].k].p.f)(permutation::relative(q.prior[log[i].k].origin,log[i].x))==log[i].y)
}
pub proof fn recorded(c:Native,q:Draw,f:Perm,t:nat,r:nat,g:Perm)
    requires stated(c,q,f),joint::valid(model(c,q)),t<fibers::span(model(c,q).s),r<d(model(c,q).s)-2,
        extends(joint::three(model(c,q),t,r).table,g),
    ensures ({let e=model(c,q);let a=joint::three(e,t,r);let db=joint::install(e,t,r,g);
        past::agrees_at(routed(c),label(c),g) &&
        a.y==(g.f)(c.bcc[11] as nat) && a.z==(g.f)(a.y) && a.w==(g.f)(a.z) &&
        db.k==fibers::key(c.m,a.y,a.z) && db.v==fibers::iv(c.m,a.w)})
{
    let log=routed(c);let l=label(c);let e=model(c,q);past::recover(log,l,f);joint::physical(e,t,r,g);
    assert forall|i:int| 0<=i<log.len() && (#[trigger] log[i]).k==l implies (g.f)(log[i].x)==log[i].y by {
        let x=log[i].x;assert(past::seen(log,l,x));assert(known(e.s,x));
        old_query(e.s,x,f);old_query(e.s,x,g);
    }
}
// The observed prefix still occurs for EVERY compatible completion at the
// derived key. All other physical tables and the causal program are fixed.
pub proof fn unchanged_prefix(c:Native,q:Draw,f:Perm,t:nat,r:nat,g:Perm,
                              p:past::Plan,steps:nat,old:past::World)
    requires stated(c,q,f),joint::valid(model(c,q)),t<fibers::span(model(c,q).s),r<d(model(c,q).s)-2,
        extends(joint::three(model(c,q),t,r).table,g),
        past::replay(Seq::empty(),steps,p,old)==routed(c),past::agrees(routed(c),old),
    ensures past::replay(Seq::empty(),steps,p,|k:nat,x:nat| if k==label(c){(g.f)(x)}else{old(k,x)})==routed(c)
{
    recorded(c,q,f,t,r,g);let l=label(c);let log=routed(c);
    let alt:past::World=|k:nat,x:nat| if k==l{(g.f)(x)}else{old(k,x)};
    assert forall|i:int| 0<=i<log.len() implies (#[trigger] log[i]).y==alt(log[i].k,log[i].x) by {}
    past::adaptive(Seq::empty(),steps,p,old,alt);
}
// Include the old-key and BCC calls even when their labels equal the expansion
// key. A different prior transcript can produce a different exact risk.
pub proof fn score(c:Native,q:Draw,f:Perm,r:nat,world:spec_fn(nat)->Perm)
    requires stated(c,q,f),joint::valid(model(c,q)),r<d(model(c,q).s)-2,
        forall|t:nat| t<fibers::span(model(c,q).s) ==> extends(joint::three(model(c,q),t,r).table,#[trigger] world(t)),
    ensures ({let e=model(c,q);let k=fibers::span(e.s);let h=permutation::choices();
        joint::sum(e,k,r,world)*h<=k*joint::target(e)*h+joint::budget(e,k) &&
        k*joint::target(e)*h<=joint::sum(e,k,r,world)*h+joint::budget(e,k) &&
        forall|x:nat| x<b() ==> known(e.s,x)==past::seen(routed(c),e.expansion_key,x)})
{
    let e=model(c,q);past::recover(routed(c),label(c),f);joint::post_reseed(e,fibers::span(e.s),r,world);
}
pub open spec fn ticket(e:Experiment,t:nat,r:nat)->deck::Tickets {
    let j=fibers::jcount(e.s);deck::Tickets{i:t/j,j:t%j,r}
}
pub open spec fn complete(e:Experiment,t:nat,r:nat,p:Perm)->Perm {
    fill(deck::padded(e.s,e.x,ticket(e,t,r)),p)
}
// A single residual type (permutations fixing slots 0..h+3) indexes every row.
// The third ticket can be fixed here, so averaging over it preserves the bound.
pub proof fn uniform_score(c:Native,q:Draw,f:Perm,r:nat,tails:spec_fn(nat)->Perm)
    requires stated(c,q,f),joint::valid(model(c,q)),r<d(model(c,q).s)-2,
        forall|t:nat| t<fibers::span(model(c,q).s) ==> permutation::valid(#[trigger] tails(t)),
        forall|t:nat,k:nat| t<fibers::span(model(c,q).s) && k<model(c,q).s.h+3 ==> #[trigger] ((tails(t)).f)(k)==k,
    ensures ({let e=model(c,q);let n=fibers::span(e.s);let h=permutation::choices();
        let w:spec_fn(nat)->Perm=|t:nat| complete(e,t,r,tails(t));
        joint::sum(e,n,r,w)*h<=n*joint::target(e)*h+joint::budget(e,n) &&
        n*joint::target(e)*h<=joint::sum(e,n,r,w)*h+joint::budget(e,n)})
{
    let e=model(c,q);let n=fibers::span(e.s);let j=fibers::jcount(e.s);
    let w:spec_fn(nat)->Perm=|t:nat| complete(e,t,r,tails(t));
    assert forall|t:nat| t<n implies extends(joint::three(e,t,r).table,#[trigger] w(t)) by {
        assert(t/j<d(e.s) && t%j<j) by(nonlinear_arith) requires 0<j,t<d(e.s)*j;
        let a=ticket(e,t,r);let p=tails(t);
        assert forall|k:nat| k<e.s.h+3 implies #[trigger] (p.f)(k)==k by {}
        deck::unpack(e.s,e.x,a,p);let end=deck::padded(e.s,e.x,a);
        deck::partition(e.s,e.x,a,w(t));deck::matches(e.s,e.x,a,w(t));
    }
    score(c,q,f,r,w);
}
// Every positive row really admits a full original table; existence is certified
// even when the underlying input deck is almost exhausted.
pub proof fn possible(c:Native,q:Draw,t:nat,r:nat)
    requires joint::valid(model(c,q)),t<fibers::span(model(c,q).s),r<d(model(c,q).s)-2,
    ensures exists|f:Perm| extends(joint::three(model(c,q),t,r).table,f)
{
    let e=model(c,q);let l=fibers::jcount(e.s);
    assert(t/l<d(e.s) && t%l<l) by(nonlinear_arith) requires 0<l,t<d(e.s)*l;
    real_chain(e.s,e.x,t/l,t%l,r,permutation::id());let s=joint::three(e,t,r).table;
    let p=permutation::id();assert(fixes(s,p));filled(s,p);let f=fill(s,p);assert(extends(s,f));
}
} // verus!
