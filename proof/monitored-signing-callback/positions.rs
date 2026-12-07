use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::{monitored_signing_callback::{event,events,verifications,Observation,Port},
            offer_verifier_queries::Query,online_signing_adapter as online};

verus! {
pub open spec fn rank(t:Seq<Observation>,i:int)->int{verifications(t.take(i)).len() as int}

// Select by the number of prior occurrences, including byte-identical replay.
pub open spec fn position(t:Seq<Observation>,j:int)->int decreases t.len(){
    if t.len()==0 {-1}
    else {
        let p=t.drop_last();
        if t.last() is Verify && j==verifications(p).len() {t.len()-1}
        else {position(p,j)}
    }
}

pub proof fn monotone(t:Seq<Observation>,i:int)
    requires 0<=i<=t.len(),
    ensures verifications(t.take(i)).len()<=verifications(t).len(),
        verifications(t.take(i))==verifications(t).take(verifications(t.take(i)).len() as int),
    decreases t.len(),
{
    if i==t.len(){assert(t.take(i) =~= t);assert(verifications(t).take(verifications(t).len() as int) =~= verifications(t));}
    else{
        let p=t.drop_last();monotone(p,i);assert(p.take(i) =~= t.take(i));
        if t.last() is Verify {
            assert(verifications(t).take(verifications(t.take(i)).len() as int) =~= verifications(t.take(i)));
        }
    }
}

pub proof fn reached(t:Seq<Observation>,j:int)
    requires 0<=j<verifications(t).len(),
    ensures ({let i=position(t,j);
        &&& 0<=i<t.len() && rank(t,i)==j && rank(t,i+1)==j+1
        &&& t[i]==event(verifications(t)[j])
    }),
    decreases t.len(),
{
    let p=t.drop_last();let n=verifications(p).len() as int;
    if t.last() is Verify && j==n {
        assert(t.take(t.len()-1) =~= p);
        assert(t.take(t.len() as int) =~= t);
        assert(t[t.len()-1]==t.last());
    }else{
        reached(p,j);
        let i=position(p,j);
        assert(t.take(i) =~= p.take(i));assert(t.take(i+1) =~= p.take(i+1));
        assert(t[i]==p[i]);
    }
}

pub proof fn increasing(t:Seq<Observation>,a:int,b:int)
    requires 0<=a<b<verifications(t).len(),
    ensures position(t,a)<position(t,b),
{
    reached(t,a);reached(t,b);
    let x=position(t,a);let y=position(t,b);
    if x<=y {}else{
        assert(t.take(x).take(y+1) =~= t.take(y+1));
        monotone(t.take(x),y+1);
    }
}

pub proof fn unique(t:Seq<Observation>,j:int,i:int)
    requires 0<=j<verifications(t).len(),0<=i<t.len(), t[i] is Verify, rank(t,i)==j,
    ensures i==position(t,j),
{
    reached(t,j);let k=position(t,j);
    let p=t.take(i+1);
    assert(p.drop_last() =~= t.take(i));assert(p.last()==t[i]);
    assert(rank(t,i+1)==j+1);
    if i<k {assert(t.take(k).take(i+1) =~= p);monotone(t.take(k),i+1);}
    if k<i {assert(t.take(i).take(k+1) =~= t.take(k+1));monotone(t.take(i),k+1);}
}

pub proof fn suffix<K:online::Normalizer>(a:Seq<Observation>,q:Seq<Query>)
    ensures verifications(a+events::<K>(q))==verifications(a)+online::projected::<K>(q),
    decreases q.len(),
{
    if q.len()==0{assert(a+events::<K>(q) =~= a);assert(verifications(a)+online::projected::<K>(q) =~= verifications(a));}
    else{
        let p=q.drop_last();suffix::<K>(a,p);
        assert((a+events::<K>(q)).drop_last() =~= a+events::<K>(p));
        assert((a+events::<K>(q)).last()==event(online::project::<K>(q.last())));
        assert((verifications(a)+online::projected::<K>(p)).push(online::project::<K>(q.last()))
                =~= verifications(a)+online::projected::<K>(q));
    }
}

pub proof fn client_position<K:online::Normalizer,O:online::RawOracle>(p:&Port<K,O>,q:Seq<Query>,j:int)
    requires p.joined(q),0<=j<q.len(),
    ensures ({let i=p.anchor@.len()+j;let n=verifications(p.anchor@).len()+j;
        &&& position(p.trace(),n)==i && rank(p.trace(),i)==n
        &&& p.trace()[i]==event(online::project::<K>(q[j]))
        &&& p.oracle.history()[p.base@.len()+j]==online::project::<K>(q[j])
    }),
{
    let a=p.anchor@;let t=p.trace();
    suffix::<K>(a,q);suffix::<K>(a,q.take(j));
    let i=a.len()+j;let n=verifications(a).len()+j;
    assert(t.take(i) =~= a+events::<K>(q.take(j)));
    assert(t[i]==event(online::project::<K>(q[j])));
    unique(t,n,i);
}
}
