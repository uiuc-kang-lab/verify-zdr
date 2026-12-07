use vstd::prelude::*;
use crate::{receipt_registry_law as registry, receipt_registry_law::Observation};

verus! {

pub enum Operation {
    Enroll(int),
    Sign(int,int,nat),
    Verify(int,int,nat,nat,bool),
}
pub open spec fn signer<K>(row:Observation<K>)->K {
    match row {Observation::Enroll(k)=>k,Observation::Sign(k,_)=>k,Observation::Verify(k,_,_,_)=>k}
}
pub open spec fn input<K>(row:Observation<K>)->Option<Seq<u8>> {
    match row {Observation::Enroll(_)=>None,Observation::Sign(_,m)=>Some(m),Observation::Verify(_,m,_,_)=>Some(m)}
}
pub open spec fn keys<K>(ts:Seq<Observation<K>>)->Seq<K> { ts.map(|_:int,r:Observation<K>| signer(r)) }
pub open spec fn inputs<K>(ts:Seq<Observation<K>>)->Seq<Option<Seq<u8>>> { ts.map(|_:int,r:Observation<K>| input(r)) }
pub open spec fn label<X>(xs:Seq<X>,i:int)->int {xs.index_of_first(xs[i]).unwrap()}
pub open spec fn encode<K>(ts:Seq<Observation<K>>,i:int)->Operation {
    let k=label(keys(ts),i);
    let m=label(inputs(ts),i);
    match ts[i] {
        Observation::Enroll(_)=>Operation::Enroll(k),
        Observation::Sign(_,raw)=>Operation::Sign(k,m,raw.len()),
        Observation::Verify(_,raw,sig,answer)=>Operation::Verify(k,m,raw.len(),sig.len(),answer),
    }
}
pub open spec fn pattern<K>(ts:Seq<Observation<K>>)->Seq<Operation> {
    Seq::new(ts.len(),|i:int| encode(ts,i))
}

proof fn at<X>(xs:Seq<X>,i:int)
    requires 0<=i<xs.len(),
    ensures 0<=label(xs,i)<=i, xs[label(xs,i)]==xs[i],
        forall|j:int| 0<=j<label(xs,i) ==> #[trigger] xs[j]!=xs[i],
{
    assert(xs.contains(xs[i]));
    xs.index_of_first_ensures(xs[i]);
}
proof fn same_label<X>(xs:Seq<X>,i:int,j:int)
    requires 0<=i<xs.len(),0<=j<xs.len(),
    ensures (label(xs,i)==label(xs,j))==(xs[i]==xs[j]),
{
    at(xs,i);at(xs,j);
}
proof fn keep_label<X>(xs:Seq<X>,i:int,n:int)
    requires 0<=i<n<=xs.len(),
    ensures label(xs.take(n),i)==label(xs,i),
{
    let p=xs.take(n);
    at(xs,i);at(p,i);
    let a=label(xs,i);let b=label(p,i);
    assert(p[a]==xs[a] && p[b]==xs[b]);
    if a<b {assert(p[a]!=p[i]);} else if b<a {assert(xs[b]!=xs[i]);}
}
pub proof fn prefix<K>(ts:Seq<Observation<K>>,n:int)
    requires 0<=n<=ts.len(),
    ensures pattern(ts.take(n))==pattern(ts).take(n),
{
    assert(keys(ts.take(n)) =~= keys(ts).take(n));
    assert(inputs(ts.take(n)) =~= inputs(ts).take(n));
    assert forall|i:int| 0<=i<n implies #[trigger] pattern(ts.take(n))[i]==pattern(ts)[i] by {
        keep_label(keys(ts),i,n);keep_label(inputs(ts),i,n);
        assert(ts.take(n)[i]==ts[i]);
    }
    assert(pattern(ts.take(n)) =~= pattern(ts).take(n));
}

pub struct Tables {pub enrolled:Set<int>,pub history:Set<(int,int)>,pub missing:bool}
pub open spec fn replay(ts:Seq<Operation>)->Tables decreases ts.len(),
{
    if ts.len()==0 {Tables{enrolled:Set::empty(),history:Set::empty(),missing:false}}
    else {
        let t=replay(ts.drop_last());
        match ts.last() {
            Operation::Enroll(k)=>Tables{enrolled:t.enrolled.insert(k),..t},
            Operation::Sign(k,m,_)=>Tables{history:t.history.insert((k,m)),..t},
            Operation::Verify(k,m,_,_,ok)=>Tables{missing:t.missing || (ok && t.enrolled.contains(k)
                && !t.history.contains((k,m))),..t},
        }
    }
}
pub open spec fn enrolled_at<K>(ts:Seq<Observation<K>>,n:int,i:int)->bool {
    registry::monitored(ts.take(n)).monitored.contains(signer(ts[i]))
    ==replay(pattern(ts).take(n)).enrolled.contains(label(keys(ts),i))
}
pub open spec fn signed_at<K>(ts:Seq<Observation<K>>,n:int,i:int)->bool {
    registry::monitored(ts.take(n)).history.contains((signer(ts[i]),input(ts[i]).unwrap()))
    ==replay(pattern(ts).take(n)).history.contains((label(keys(ts),i),label(inputs(ts),i)))
}

// Queries at any position, including positions after this cut, see exactly the
// same table membership. No future query is needed to compute the actual flag.
pub proof fn tables<K>(ts:Seq<Observation<K>>,n:int)
    requires 0<=n<=ts.len(),
    ensures
        registry::monitored(ts.take(n)).missing==replay(pattern(ts).take(n)).missing,
        forall|i:int| 0<=i<ts.len() ==> #[trigger] enrolled_at(ts,n,i),
        forall|i:int| 0<=i<ts.len() && input(ts[i]) is Some ==> #[trigger] signed_at(ts,n,i),
    decreases n,
{
    if n>0 {
        let j=n-1;
        tables(ts,j);
        assert(ts.take(n).drop_last() =~= ts.take(j));
        assert(pattern(ts).take(n).drop_last() =~= pattern(ts).take(j));
        assert(ts.take(n).last()==ts[j] && pattern(ts).take(n).last()==encode(ts,j));
        assert(enrolled_at(ts,j,j));
        if input(ts[j]) is Some {assert(signed_at(ts,j,j));}
        assert forall|i:int| 0<=i<ts.len() implies #[trigger] enrolled_at(ts,n,i) by {
            same_label(keys(ts),i,j); assert(enrolled_at(ts,j,i));
            match ts[j] {Observation::Enroll(_)=>{},Observation::Sign(_,_)=>{},Observation::Verify(_,_,_,_)=>{}}
        }
        assert forall|i:int| 0<=i<ts.len() && input(ts[i]) is Some implies #[trigger] signed_at(ts,n,i) by {
            same_label(keys(ts),i,j);same_label(inputs(ts),i,j);assert(signed_at(ts,j,i));
            match ts[j] {Observation::Enroll(_)=>{},Observation::Sign(_,_)=>{},Observation::Verify(_,_,_,_)=>{}}
        }
        match ts[j] {Observation::Enroll(_)=>{},Observation::Sign(_,_)=>{},Observation::Verify(_,_,_,_)=>{}}
    }
}
pub proof fn preserves_missing<K>(ts:Seq<Observation<K>>)
    ensures replay(pattern(ts)).missing==registry::monitored(ts).missing,
{
    tables(ts,ts.len() as int);
    assert(ts.take(ts.len() as int) =~= ts);
    assert(pattern(ts).take(ts.len() as int) =~= pattern(ts));
}
}
