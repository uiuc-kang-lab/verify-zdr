use vstd::prelude::*;
use certificate_base::checked_packet_expression::reported;

verus! {
pub type Bytes = Seq<u8>;
pub struct Query<N> { pub message:Bytes, pub ad:Bytes, pub nonce:N }
pub enum View<N,O> { NoQuery, Answer(Query<N>,O), RepeatedNonce }
pub type Seal<K,N,O> = spec_fn(K,Bytes,Bytes,N)->O;
pub type Choose<T,N> = spec_fn(T)->Option<Query<N>>;

pub open spec fn zero(x:Bytes)->Bytes { Seq::new(x.len(),|_:int|0u8) }
pub open spec fn clash<N>(past:Seq<Query<N>>,q:Query<N>)->bool {
    exists|i:int| 0<=i<past.len() && #[trigger] past[i].nonce==q.nonce &&
        (past[i].message!=q.message || past[i].ad!=q.ad)
}
// The replaced encryption is an alias of the original keyed function. The
// abort checks only prior answered calls within this local-key experiment.
pub open spec fn answer<K,N,O>(seal:Seal<K,N,O>,k:K,q:Query<N>,past:Seq<Query<N>>,masked:bool)->View<N,O>{
    if masked && clash(past,q) {View::RepeatedNonce}
    else{View::Answer(q,seal(k, if masked{zero(q.message)}else{q.message},q.ad,q.nonce))}
}
pub open spec fn one<K,T,N,O>(seal:Seal<K,N,O>,k:K,t:T,ask:Choose<T,N>,masked:bool)->View<N,O>{
    match ask(t) { None=>View::NoQuery, Some(q)=>answer(seal,k,q,Seq::empty(),masked) }
}
pub open spec fn fits<N>(q:Option<Query<N>>)->bool {
    match q{None=>true,Some(q)=>q.message.len()==0}
}
pub proof fn same<K,T,N,O>(seal:Seal<K,N,O>,k:K,t:T,ask:Choose<T,N>)
    requires fits(ask(t)),
    ensures one(seal,k,t,ask,false)==one(seal,k,t,ask,true),
{
    if let Some(q)=ask(t) {
        assert(!clash(Seq::empty(),q));
        assert(zero(q.message) =~= q.message);
    }
}

pub type Tickets<K,T> = Seq<(K,T,nat)>;
pub type Test<T,N,O> = spec_fn(T,View<N,O>)->bool;
pub open spec fn admits<K,T,N>(d:Tickets<K,T>,ask:Choose<T,N>)->bool {
    forall|i:int|0<=i<d.len() && d[i].2>0 ==> #[trigger] fits(ask(d[i].1))
}
pub open spec fn votes<K,T,N,O>(d:Tickets<K,T>,ask:Choose<T,N>,seal:Seal<K,N,O>,test:Test<T,N,O>,masked:bool)->nat
    decreases d.len() {
    if d.len()==0 {0} else {
        let (k,t,w)=d.last();
        votes(d.drop_last(),ask,seal,test,masked)+(if test(t,one(seal,k,t,ask,masked)){w}else{0nat})
    }
}
pub proof fn uniform_over_observers<K,T,N,O>(d:Tickets<K,T>,ask:Choose<T,N>,seal:Seal<K,N,O>,test:Test<T,N,O>)
    requires admits(d,ask),
    ensures votes(d,ask,seal,test,true)==votes(d,ask,seal,test,false),
    decreases d.len() {
    if d.len()>0{
        let prior=d.drop_last();
        assert forall|j:int|0<=j<prior.len() && prior[j].2>0 implies #[trigger] fits(ask(prior[j].1)) by {
            assert(prior[j]==d[j]);
        }
        uniform_over_observers(prior,ask,seal,test);
        let i=d.len()-1;
        assert(d.last()==d[i]);
        if d[i].2>0{same(seal,d[i].0,d[i].1,ask);}
    }
}
pub open spec fn gap(a:nat,b:nat)->nat{if a>b{(a-b) as nat}else{(b-a) as nat}}
pub open spec fn difference<K,T,N,O>(d:Tickets<K,T>,ask:Choose<T,N>,seal:Seal<K,N,O>,test:Test<T,N,O>)->nat{
    gap(votes(d,ask,seal,test,true),votes(d,ask,seal,test,false))
}

pub open spec fn price(v:Seq<nat>)->Seq<nat>{v.update(36,0).update(37,0)}
pub proof fn signed_effect(q:Seq<nat>,v:Seq<nat>)
    requires q.len()==10,v.len()==38,
    ensures reported(q,v)==reported(q,price(v))+(2*q[5])*v[36]+(2*q[4])*v[37],
{
    let w=price(v);
    assert(w[36]==0 && w[37]==0);
    assert forall|i:int|0<=i<36 implies #[trigger] w[i]==v[i] by {}
    assert((2*q[5])*w[36]==0 && (2*q[4])*w[37]==0);
    reveal(reported);
}

// The two local keys, query programs, tests and population weights can differ.
pub proof fn applied<K,T,N,O>(q:Seq<nat>,v:Seq<nat>,
    left:Tickets<K,T>,first:Choose<T,N>,seal1:Seal<K,N,O>,obs1:Test<T,N,O>,
    right:Tickets<K,T>,second:Choose<T,N>,seal2:Seal<K,N,O>,obs2:Test<T,N,O>)
    requires q.len()==10,v.len()==38,admits(left,first),admits(right,second),
    ensures reported(q,v.update(36,difference(left,first,seal1,obs1))
                          .update(37,difference(right,second,seal2,obs2)))==reported(q,price(v)),
            reported(q,v)==reported(q,price(v))+(2*q[5])*v[36]+(2*q[4])*v[37],
{
    uniform_over_observers(left,first,seal1,obs1);
    uniform_over_observers(right,second,seal2,obs2);
    signed_effect(q,v);
}
}
