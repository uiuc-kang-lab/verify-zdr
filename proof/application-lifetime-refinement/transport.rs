// Instantiate the application's host projection with typed completed stream reads.
pub mod lifetime_transport {
use super::*;
use lifetime_observer::{item, project, Public, Record};
use stopped_public_observer::{follows, Item, Rule};
use stopped_public_law::{active, covered, host_stream, stopped, tagged, Transcript};
verus! {

pub enum Annotation<V,E> { Prelude(V), Round(Bytes,E) }
pub type Event<V,E> = Public<Annotation<V,E>>;

pub open spec fn public_round<V,E>(signal:Bytes,event:Public<E>) -> Event<V,E> {
    match event {
        Public::Other(e) => Public::Other(Annotation::Round(signal,e)),
        Public::Read {connection,requested,result,annotation} => Public::Read {
            connection,requested,result,annotation:Annotation::Round(signal,annotation)
        },
    }
}

pub proof fn complete_round<V,E>(s:Bytes,t:Bytes,a:Public<E>,b:Public<E>)
    requires public_round::<V,E>(s,a)==public_round::<V,E>(t,b),
    ensures s==t && a==b,
{
    match a { Public::Other(_) => {}, Public::Read { .. } => {} }
    match b { Public::Other(_) => {}, Public::Read { .. } => {} }
}

pub open spec fn baseline<V,E>(cookie:u64, t:Transcript<V,Public<E>>) -> Seq<Item<Event<V,E>>> {
    host_stream(t,
        |_,v:V| seq![item(cookie,Public::Other(Annotation::Prelude(v)))],
        |_,_,r:(Bytes,Public<E>)| seq![item(cookie,public_round(r.0,r.1))])
}

// All correlated environment inputs may remain present in the source. Only the
// prelude, the signal actually sent to the host, and public feedback reach baseline.
pub proof fn private_independence<V,E>(
    cookie:u64,a:Transcript<V,Public<E>>,b:Transcript<V,Public<E>>)
    requires a.0==b.0,host_history(a.1)==host_history(b.1),
    ensures baseline(cookie,a)==baseline(cookie,b),
{}

pub open spec fn reported<T,V,E>(cookie:u64,raw:spec_fn(T)->Seq<Record<Annotation<V,E>>>)
    -> spec_fn(T)->Seq<Item<Event<V,E>>> {
    |x:T|project(cookie,raw(x))
}

pub open spec fn host<T,V,E>(cookie:u64,t:spec_fn(T)->Transcript<V,Public<E>>)
    -> spec_fn(T)->Seq<Item<Event<V,E>>> {
    |x:T|baseline(cookie,t(x))
}

pub open spec fn realizes<T,K,V,E>(xs:Law<T>,key:spec_fn(T)->K,rule:Rule<K,Event<V,E>>,
    t:spec_fn(T)->Transcript<V,Public<E>>,raw:spec_fn(T)->Seq<Record<Annotation<V,E>>>,
    cookie:u64) -> bool {
    forall|i:int| 0<=i<xs.len() && (#[trigger] xs[i]).1>0 ==>
        follows(key(xs[i].0),rule,baseline(cookie,t(xs[i].0)),project(cookie,raw(xs[i].0)))
}

// Joint finite-ticket cost transfers unchanged. Each actual reporter needs to
// realize the next public item or its absence only until its own stopping decision.
pub proof fn shutdown_bound<L,R,K,V,E>(cookie:u64,l:Law<L>,r:Law<R>,
    kl:spec_fn(L)->K,kr:spec_fn(R)->K,rule:Rule<K,Event<V,E>>,
    tl:spec_fn(L)->Transcript<V,Public<E>>,tr:spec_fn(R)->Transcript<V,Public<E>>,
    al:spec_fn(L)->Seq<Record<Annotation<V,E>>>,ar:spec_fn(R)->Seq<Record<Annotation<V,E>>>,
    w:nat,c:nat)
    requires covered(pushforward(l,tagged(kl,host(cookie,tl))),
                     pushforward(r,tagged(kr,host(cookie,tr))),w,c),
             realizes(l,kl,rule,tl,al,cookie),realizes(r,kr,rule,tr,ar,cookie),
    ensures covered(pushforward(l,stopped(kl,reported(cookie,al),rule)),
                    pushforward(r,stopped(kr,reported(cookie,ar),rule)),w,c),
{
    active(l,r,kl,kr,rule,host(cookie,tl),host(cookie,tr),
           reported(cookie,al),reported(cookie,ar),w,c);
}
}
}
