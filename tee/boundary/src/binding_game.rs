//! Couple the first extracted source query to the game transcript at submission time.
use vstd::prelude::*;
use crate::{binding_experiment::{self as ex,Trial},binding_monitor::{self as mon,Archive,Query,Reason},
    composition::Transport,effects::Hash,nitro_client::{Authority,Initiator},transcript::{History,Schedule}};
verus! {
pub enum Call {Leaf(Seq<u8>),Sign(Seq<u8>,Seq<u8>),Submit(Query)}
pub struct Tables {pub keys:Set<Seq<u8>>,pub signed:Set<(Seq<u8>,Seq<u8>)>}
pub open spec fn tables(c:Seq<Call>)->Tables decreases c.len() {
    if c.len()==0 {Tables {keys:Set::empty(),signed:Set::empty()}}
    else {let t=tables(c.drop_last());
        match c.last() {Call::Leaf(k)=>Tables {keys:t.keys.insert(k),signed:t.signed},
            Call::Sign(k,b)=>Tables {keys:t.keys,signed:if t.keys.contains(k) {t.signed.insert((k,b))} else {t.signed}},
            Call::Submit(_)=>t}
    }
}
pub open spec fn before(c:Seq<Call>,i:int)->Tables {tables(c.take(i))}
pub type Verify = spec_fn(Seq<u8>,Seq<u8>,Seq<u8>)->bool;
pub type Hash256 = spec_fn(Seq<u8>)->[u8;32];
pub open spec fn alarm(t:Tables,q:Query,verify:Verify,hash:Hash256)->bool {
    match q {
        Query::Verify(r)=>t.keys.contains(r.leaf) && !t.signed.contains((r.leaf,r.input))
            && verify(r.leaf,r.input,r.signature),
        Query::Compare(x,y)=>x!=y && hash(x)@==hash(y)@,
    }
}
pub open spec fn lost(c:Seq<Call>,verify:Verify,hash:Hash256)->bool {
    exists|i:int,q:Query| 0<=i<c.len() && c[i]==Call::Submit(q) && #[trigger] alarm(before(c,i),q,verify,hash)
}
/// The linking predicate tests only the queried key, signed input and primitive
/// values against the prefix at the instant of submission.
pub open spec fn same<A:Authority,N:Initiator>(a:Archive,t:Tables,q:Query,verify:Verify,hash:Hash256)->bool {
    match q {
        Query::Verify(r)=>a.leaves.contains(r.leaf)==t.keys.contains(r.leaf)
            && mon::prior(a,r)==t.signed.contains((r.leaf,r.input))
            && (forall|auth:A| #[trigger] auth.signature_valid(r.leaf,A::sha384(r.input),r.signature)
                ==> verify(r.leaf,r.input,r.signature)),
        Query::Compare(x,y)=>hash(x)@==N::digest(x)@ && hash(y)@==N::digest(y)@,
    }
}
pub open spec fn submitted<A:Authority,N:Initiator>(a:Archive,c:Seq<Call>,q:Query,verify:Verify,hash:Hash256)->bool {
    exists|i:int| 0<=i<c.len() && c[i]==Call::Submit(q)
        && same::<A,N>(a,#[trigger] before(c,i),q,verify,hash)
}
pub proof fn transfer<A:Authority,N:Initiator>(a:Archive,c:Seq<Call>,q:Query,verify:Verify,hash:Hash256)
    requires submitted::<A,N>(a,c,q,verify,hash),mon::wins::<A,N>(a,q),
    ensures lost(c,verify,hash),
{
    let i=choose|i:int| 0<=i<c.len() && c[i]==Call::Submit(q)
        && same::<A,N>(a,#[trigger] before(c,i),q,verify,hash);
    if let Query::Verify(r)=q {
        let a=choose|auth:A| auth.signature_valid(r.leaf,A::sha384(r.input),r.signature);
        assert(verify(r.leaf,r.input,r.signature));
    }
    assert(alarm(before(c,i),q,verify,hash));
}
pub struct Replay {pub calls:Seq<Call>,pub verify:Verify,pub hash:Hash256}
pub struct Loss {pub game:nat,pub unmatched:nat}
pub open spec fn query_at<T:Transport,A:Authority,N:Initiator,B>(t:Trial<T,B>,f:Schedule,n:nat)->Option<(Archive,Query)> {
    let z=t.tape;
    match ex::first::<T,A,N>(z.source,t.audits,z.public,f,Seq::empty(),n) {
        Some(hit)=>match hit.kind {ex::Kind::Signed(Reason::Game(q))=>
            Some((ex::audit(t.audits,hit.at,hit.poll.lane).unwrap().archive,q)),_=>None},
        None=>None,
    }
}
pub open spec fn profile<T:Transport,A:Authority,N:Initiator,B>(ts:Seq<Trial<T,B>>,rs:Seq<Replay>,f:spec_fn(B)->Schedule,n:nat)->Loss
    decreases ts.len(),
{
    if ts.len()==0 {Loss {game:0,unmatched:0}} else {
        let prev=profile::<T,A,N,B>(ts.drop_last(),rs.drop_last(),f,n);
        let t=ts.last();let r=rs.last();let w=t.tape.weight;
        let missed=match query_at::<T,A,N,B>(t,f(t.tape.aux),n) {
            Some((a,q))=>!submitted::<A,N>(a,r.calls,q,r.verify,r.hash),None=>false};
        Loss {game:prev.game+if lost(r.calls,r.verify,r.hash) {w} else {0nat},
            unmatched:prev.unmatched+if missed {w} else {0nat}}
    }
}
/// For coupled weighted tapes, the global game failure is charged once, even
/// when a transcript contains many losing checks. A missing or mismatched
/// submission stays visible as a separate mass.
pub proof fn coupled<T:Transport,A:Authority,N:Initiator,D:Hash,B>(ts:Seq<Trial<T,B>>,rs:Seq<Replay>,
    f:spec_fn(B)->Schedule,o:spec_fn(B,History)->bool,n:nat)
    requires ts.len()==rs.len(),forall|i:int| 0<=i<ts.len() ==> #[trigger] ex::ready::<T,A,N,D>(
        ts[i].tape.source,ts[i].audits,f(ts[i].tape.aux),Seq::empty(),n),
    ensures ({let m=ex::score::<T,A,N,D,B>(ts,f,o,n);let loss=profile::<T,A,N,B>(ts,rs,f,n);
        &&& m.game<=loss.game+loss.unmatched
        &&& loss.game<=m.total && loss.unmatched<=m.game
        &&& m.real<=m.ideal+m.exceptional && m.ideal<=m.real+m.exceptional
        &&& m.exceptional<=m.packet+m.uncovered+m.hardware+m.reused+loss.game+loss.unmatched
    }),
    decreases ts.len(),
{
    ex::reduction::<T,A,N,D,B>(ts,f,o,n);
    if ts.len()>0 {
        let prior=ts.drop_last();
        assert forall|i:int| 0<=i<prior.len() implies #[trigger] ex::ready::<T,A,N,D>(
            prior[i].tape.source,prior[i].audits,f(prior[i].tape.aux),Seq::empty(),n) by {assert(prior[i]==ts[i]);}
        coupled::<T,A,N,D,B>(prior,rs.drop_last(),f,o,n);
        let t=ts.last();let z=t.tape;let r=rs.last();let sched=f(z.aux);let h=Seq::empty();
        ex::detect::<T,A,N,D>(z.source,t.audits,z.public,sched,h,n);
        if let Some((a,q))=query_at::<T,A,N,B>(t,sched,n) {
            if submitted::<A,N>(a,r.calls,q,r.verify,r.hash) {
                let k=ex::first::<T,A,N>(z.source,t.audits,z.public,sched,h,n).unwrap();
                assert(ex::witnessed::<T,A,N>(z.source,t.audits,z.public,sched,k));
                transfer::<A,N>(a,r.calls,q,r.verify,r.hash);
            }
        }
    }
}

/// A signature check loses before its input is signed. A later signing call
/// cannot erase the earlier loss from the trace.
pub proof fn late_signing(leaf:Seq<u8>,msg:Seq<u8>,sig:Seq<u8>,verify:Verify,hash:Hash256)
    requires verify(leaf,msg,sig),
    ensures ({
        let q=Query::Verify(mon::Raw {leaf,input:msg,signature:sig});
        let c=seq![Call::Leaf(leaf),Call::Submit(q),Call::Sign(leaf,msg),Call::Submit(q)];
        alarm(tables(c.take(1)),q,verify,hash) && !alarm(tables(c.take(3)),q,verify,hash) && lost(c,verify,hash)
    }),
{
    let q=Query::Verify(mon::Raw {leaf,input:msg,signature:sig});
    let c=seq![Call::Leaf(leaf),Call::Submit(q),Call::Sign(leaf,msg),Call::Submit(q)];
    let a=c.take(1);let b=c.take(2);let d=c.take(3);
    assert(a.last()==Call::Leaf(leaf));assert(b.last()==Call::Submit(q));assert(d.last()==Call::Sign(leaf,msg));
    assert(a.drop_last() =~= Seq::empty());assert(b.drop_last() =~= a);assert(d.drop_last() =~= b);
    reveal_with_fuel(tables,5);
    let zero=tables(Seq::empty());
    assert(zero.keys==Set::empty() && zero.signed==Set::empty());
    assert(a.len()==1 && b.len()==2 && d.len()==3);
    assert(tables(a).keys==zero.keys.insert(leaf) && tables(a).signed==zero.signed);
    assert(tables(b)==tables(a));
    assert(tables(d).signed==tables(b).signed.insert((leaf,msg)));
    assert(alarm(before(c,1),q,verify,hash));
    assert(c[1]==Call::Submit(q));assert(lost(c,verify,hash));
}
}
