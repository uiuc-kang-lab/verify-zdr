//! Disjoint weighted accounting for the reached first differing read.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{addressed::Address,application as a,bound,forward::PublicPort,joint as g,
    network_ideal as net,noise,population as pop,queue_game as e,routing as r,schedule as s,workers as w};
use g::shared_bit as b;
verus! {
pub type Key=(nat,Option<nat>); // Queried worker ordinal and its pre-read phase. None means not launched.
pub struct Hit {pub read:net::Witness,pub cursor:Option<r::Cursor>}
pub open spec fn key(h:Hit)->Key {
    (h.read.query.address,match h.cursor {Some(c)=>Some(c.phase),None=>None})
}
pub open spec fn locate<P:PublicPort,D:Hash>(l:a::State,x:net::State<P>,gen:net::Generator<P>,z:s::Schedule,
    t:Seq<()>,u:Seq<net::Coin>)->Option<Hit> decreases t.len(),
{
    if t.len()==0 || u.len()==0 {None} else {match a::env(z,l.0.len())(l.2.h) {
        None=>None,Some(cmd)=>{
            let(n,left)=g::advance(a::world::<D>(),z.host,l,l.2.h,cmd,t[0]);
            let(m,right)=g::advance(net::world::<P,D>(l.1,gen),z.host,x,l.2.h,cmd,u[0]);
            match (left.public,right.public) {
                (s::Public::Read(q,p),s::Public::Read(_,r)) if p!=r=>{
                    let cursor=if q.address<l.2.c.len(){Some(l.2.c[q.address as int])}else{None};
                    Some(Hit{read:net::Witness{position:l.2.h.len(),query:q,source:p,simulated:r},cursor})
                },
                _=>locate::<P,D>(n,m,gen,z,t.skip(1),u.skip(1)),
            }
        }
    }}
}
pub proof fn correspondence<P:PublicPort,D:Hash>(l:a::State,x:net::State<P>,gen:net::Generator<P>,z:s::Schedule,
    t:Seq<()>,u:Seq<net::Coin>)
    ensures (match locate::<P,D>(l,x,gen,z,t,u) {Some(h)=>Some(h.read),None=>None})
        ==net::mismatch::<P,D>(l,x,gen,z,t,u),
    decreases t.len(),
{
    if t.len()>0 && u.len()>0 {if let Some(cmd)=a::env(z,l.0.len())(l.2.h) {
        let(n,left)=g::advance(a::world::<D>(),z.host,l,l.2.h,cmd,t[0]);
        let(m,right)=g::advance(net::world::<P,D>(l.1,gen),z.host,x,l.2.h,cmd,u[0]);
        match (left.public,right.public){
            (s::Public::Read(_,p),s::Public::Read(_,r)) if p!=r=>{},
            _=>correspondence::<P,D>(n,m,gen,z,t.skip(1),u.skip(1)),
        }
    }}
}
// Replay only the source to the row index. No simulator result is used to select the cursor.
pub open spec fn before<D:Hash>(l:a::State,z:s::Schedule,t:Seq<()>,position:nat)->a::State decreases t.len() {
    if t.len()==0 || l.2.h.len()>=position {l} else {match a::env(z,l.0.len())(l.2.h) {
        None=>l,Some(cmd)=>before::<D>(g::advance(a::world::<D>(),z.host,l,l.2.h,cmd,()).0,z,t.skip(1),position)
    }}
}
pub open spec fn exact<D:Hash>(l:a::State,z:s::Schedule,t:Seq<()>,h:Hit)->bool {
    let st=before::<D>(l,z,t,h.read.position);let q=h.read.query;
    &&& l.2.h.len()<=h.read.position && st.2.h.len()==h.read.position
    &&& h.cursor==(if q.address<st.2.c.len(){Some(st.2.c[q.address as int])}else{None})
    &&& h.read.source==r::answer(st.0.take(st.2.c.len() as int),st.2.c,q)
}
pub proof fn source_cursor<P:PublicPort,D:Hash>(l:a::State,x:net::State<P>,gen:net::Generator<P>,z:s::Schedule,
    t:Seq<()>,u:Seq<net::Coin>)
    requires net::related::<P>(l,x),a::launches(l.2.h)==l.2.c.len(),
    ensures match locate::<P,D>(l,x,gen,z,t,u) {Some(h)=>exact::<D>(l,z,t,h),None=>true},
    decreases t.len(),
{
    if t.len()>0 && u.len()>0 {if let Some(cmd)=a::env(z,l.0.len())(l.2.h) {
        let act=(z.host)(g::host_history(l.2.h),cmd.1);
        net::transition::<P,D>(l,x,gen,act,cmd.0,u[0]);
        let(n,left)=g::advance(a::world::<D>(),z.host,l,l.2.h,cmd,t[0]);
        let(m,right)=g::advance(net::world::<P,D>(l.1,gen),z.host,x,l.2.h,cmd,u[0]);
        match (left.public,right.public){
            (s::Public::Read(q,p),s::Public::Read(_,r)) if p!=r=>{
                match act {s::Action::Read(k)=>{assert(q==k);},_=>{}}
            },
            _=>{
                assert(left.public==right.public) by {match act {s::Action::Read(_)=>{},_=>{}}}
                assert(n.2.h.drop_last() =~= l.2.h);
                source_cursor::<P,D>(n,m,gen,z,t.skip(1),u.skip(1));
                if let Some(h)=locate::<P,D>(n,m,gen,z,t.skip(1),u.skip(1)) {
                    assert(h.read.position>=n.2.h.len());
                    assert(before::<D>(l,z,t,h.read.position)==before::<D>(n,z,t.skip(1),h.read.position));
                }
            },
        }
    }}
}
pub open spec fn blame<N:noise::Primitives,P:PublicPort,D:Hash>(ws:w::Workers,idx:Seq<Address>,q:e::State<()>,
    z:s::Schedule,n:nat,y:bound::Setup<P>,gen:net::Generator<P>,u:w::Rows)->Option<Hit> {
    let t=a::trial(w::views::<N>(ws,u,false),idx,q,z,n);
    locate::<P,D>(t.state,net::initial::<P>(q,(y.port)(u)),gen,z,t.tape,Seq::new(n,|j:int|(y.coins)(u,j as nat)))
}
pub open spec fn buckets<U>(hit:spec_fn(U)->Option<Key>,bins:Seq<Key>)->spec_fn(U)->bool {
    |u:U|match hit(u){Some(k)=>bins.contains(k),None=>false}
}
pub open spec fn tally<U>(law:a::Law<U>,hit:spec_fn(U)->Option<Key>,bins:Seq<Key>)->nat decreases bins.len() {
    if bins.len()==0 {0} else {tally(law,hit,bins.drop_last())+b::passes(law,|u:U|hit(u)==Some(bins.last()))}
}
pub proof fn partition<U>(law:a::Law<U>,hit:spec_fn(U)->Option<Key>,bins:Seq<Key>)
    requires bins.no_duplicates(),
    ensures tally(law,hit,bins)==b::passes(law,buckets(hit,bins)),
    decreases bins.len(),
{
    if bins.len()>0 {
        let prior=bins.drop_last();let k=bins.last();
        assert(!prior.contains(k)) by {if prior.contains(k){let i=choose|i:int|0<=i<prior.len() && prior[i]==k;
            assert(bins[i]==bins[bins.len()-1]);}}
        partition(law,hit,prior);
        assert forall|u:U| #[trigger] buckets(hit,bins)(u)==(buckets(hit,prior)(u)||hit(u)==Some(k)) by {
            if let Some(v)=hit(u){
                if bins.contains(v){let i=choose|i:int|0<=i<bins.len() && bins[i]==v;
                    if i<prior.len(){assert(prior[i]==v);}}
                if prior.contains(v){let i=choose|i:int|0<=i<prior.len() && prior[i]==v;assert(bins[i]==v);}
            }
        }
        join(law,buckets(hit,prior),|u:U|hit(u)==Some(k),buckets(hit,bins));
    }else{empty(law,hit,bins);}
}
proof fn empty<U>(law:a::Law<U>,hit:spec_fn(U)->Option<Key>,bins:Seq<Key>)
    requires bins.len()==0, ensures b::passes(law,buckets(hit,bins))==0,decreases law.len(),
{if law.len()>0{empty(law.drop_last(),hit,bins);}}
proof fn join<U>(law:a::Law<U>,f:spec_fn(U)->bool,h:spec_fn(U)->bool,all:spec_fn(U)->bool)
    requires forall|u:U|#[trigger] all(u)==(f(u)||h(u)), forall|u:U|!(#[trigger] f(u) && #[trigger] h(u)),
    ensures b::passes(law,all)==b::passes(law,f)+b::passes(law,h),decreases law.len(),
{ if law.len()>0 {join(law.drop_last(),f,h,all);let u=law.last().0;assert(all(u)==(f(u)||h(u)));} }
pub open spec fn assigned<N:noise::Primitives,P:PublicPort,D:Hash>(ws:w::Workers,idx:Seq<Address>,q:e::State<()>,
    z:s::Schedule,n:nat,y:bound::Setup<P>,gen:net::Generator<P>)->spec_fn(w::Rows)->Option<Key> {
    |u:w::Rows|match blame::<N,P,D>(ws,idx,q,z,n,y,gen,u){Some(h)=>Some(key(h)),None=>None}
}
pub proof fn account<N:noise::Primitives,P:PublicPort,D:Hash>(ws:w::Workers,idx:Seq<Address>,q:e::State<()>,
    z:s::Schedule,n:nat,y:bound::Setup<P>,gen:net::Generator<P>,bins:Seq<Key>,scale:nat,limit:nat)
    requires bins.no_duplicates(),
    ensures ({
        let law=pop::rows(ws);let f=assigned::<N,P,D>(ws,idx,q,z,n,y,gen);
        let cost=tally(law,f,bins);let rest=b::passes(law,|u:w::Rows|f(u).is_some() && !buckets(f,bins)(u));
        let actual=b::passes(law,bound::missed::<N,P,D>(ws,idx,q,z,n,y,gen));
        &&& actual==cost+rest
        &&& (actual*scale<=limit*b::passes(law,|_|true))==
            (cost*scale<=limit*b::passes(law,|_|true) && rest*scale<=(limit*b::passes(law,|_|true)-cost*scale) as nat)
        &&& forall|u:w::Rows| match #[trigger] blame::<N,P,D>(ws,idx,q,z,n,y,gen,u) {
            Some(h)=>bound::witness::<N,P,D>(ws,idx,q,z,n,y,gen,u)==Some(h.read) && h.read.position<n &&
                exact::<D>(a::trial(w::views::<N>(ws,u,false),idx,q,z,n).state,z,Seq::new(n,|_:int|()),h),
            None=>bound::witness::<N,P,D>(ws,idx,q,z,n,y,gen,u).is_none(),
        }
    }),
{
    let law=pop::rows(ws);let f=assigned::<N,P,D>(ws,idx,q,z,n,y,gen);
    let missed=bound::missed::<N,P,D>(ws,idx,q,z,n,y,gen);
    assert forall|u:w::Rows| match #[trigger] blame::<N,P,D>(ws,idx,q,z,n,y,gen,u) {
        Some(h)=>bound::witness::<N,P,D>(ws,idx,q,z,n,y,gen,u)==Some(h.read) && h.read.position<n &&
                exact::<D>(a::trial(w::views::<N>(ws,u,false),idx,q,z,n).state,z,Seq::new(n,|_:int|()),h),
        None=>bound::witness::<N,P,D>(ws,idx,q,z,n,y,gen,u).is_none(),
    } by {
        let t=a::trial(w::views::<N>(ws,u,false),idx,q,z,n);
        net::common_start::<P>(w::views::<N>(ws,u,false),idx,q,(y.port)(u));
        source_cursor::<P,D>(t.state,net::initial::<P>(q,(y.port)(u)),gen,z,t.tape,Seq::new(n,|j:int|(y.coins)(u,j as nat)));
        correspondence::<P,D>(t.state,net::initial::<P>(q,(y.port)(u)),gen,z,t.tape,Seq::new(n,|j:int|(y.coins)(u,j as nat)));
        bound::cause::<N,P,D>(ws,idx,q,z,n,y,gen,u);
    }
    assert forall|u:w::Rows| #[trigger] missed(u)==f(u).is_some() by {let h=blame::<N,P,D>(ws,idx,q,z,n,y,gen,u);match h{Some(_)=>{},None=>{}}}
    partition(law,f,bins);
    join(law,buckets(f,bins),|u:w::Rows|f(u).is_some() && !buckets(f,bins)(u),missed);
    let cost=tally(law,f,bins);let rest=b::passes(law,|u:w::Rows|f(u).is_some() && !buckets(f,bins)(u));
    assert((cost+rest)*scale==cost*scale+rest*scale) by(nonlinear_arith);
}
}
