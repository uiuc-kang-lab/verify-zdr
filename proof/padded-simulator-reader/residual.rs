//! Charge only a delegated read on the actual source prefix of an enumerated row.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use roster::{noise,support,workers as w};
use crate::{addressed::Address,application as a,bound,forward::PublicPort,ideal,joint as g,loss,network_ideal as net,
    population as pop,public_frames as f,queue_game as e,reader,rows,schedule as s};
use g::shared_bit as b;
verus! {
pub proof fn first<P:PublicPort,D:Hash>(l:a::State,x:net::State<P>,fallback:net::Generator<P>,z:s::Schedule,
    t:Seq<()>,u:Seq<net::Coin>)
    requires net::related::<P>(l,x),a::launches(l.2.h)==l.2.c.len(),f::faithful(l.0,l.2),reader::well_formed(l.0),
    ensures match net::mismatch::<P,D>(l,x,reader::generator(fallback),z,t,u) {
        Some(h)=>reader::known(ideal::project(loss::before::<D>(l,z,t,h.position).2),h.query).is_none(),None=>true,
    },decreases t.len(),
{
    if t.len()>0 && u.len()>0 {if let Some(cmd)=a::env(z,l.0.len())(l.2.h) {
        let act=(z.host)(g::host_history(l.2.h),cmd.1);let gen=reader::generator(fallback);
        let(n,left)=g::advance(a::world::<D>(),z.host,l,l.2.h,cmd,t[0]);
        let(m,right)=g::advance(net::world::<P,D>(l.1,gen),z.host,x,l.2.h,cmd,u[0]);
        let world=a::world::<D>();net::transition::<P,D>(l,x,gen,act,cmd.0,u[0]);
        if left.public!=right.public {
            match act {s::Action::Read(q)=>{
                if reader::known(x.1.0,q).is_some(){reader::matched::<P,D>(l,x,fallback,q,cmd.0,u[0]);}
            },_=>{}}
        } else {
            assert(n.2.h.drop_last() =~= l.2.h);
            f::preserved::<D>(l.0,l.1,l.2,cmd.0,act);
            first::<P,D>(n,m,fallback,z,t.skip(1),u.skip(1));
            if let Some(h)=net::mismatch::<P,D>(n,m,gen,z,t.skip(1),u.skip(1)) {
                loss::correspondence::<P,D>(n,m,gen,z,t.skip(1),u.skip(1));
                loss::source_cursor::<P,D>(n,m,gen,z,t.skip(1),u.skip(1));
                assert(h.position>=n.2.h.len());
                assert(loss::before::<D>(l,z,t,h.position)==loss::before::<D>(n,z,t.skip(1),h.position));
            }
        }
    }}
}
pub open spec fn unresolved<N:noise::Primitives,P:PublicPort,D:Hash>(ws:w::Workers,idx:Seq<Address>,
    q:e::State<()>,z:s::Schedule,n:nat,y:bound::Setup<P>,base:net::Generator<P>)->spec_fn(w::Rows)->bool {
    |u:w::Rows|match bound::witness::<N,P,D>(ws,idx,q,z,n,y,reader::generator(base),u){
        Some(h)=>{let t=a::trial(w::views::<N>(ws,u,false),idx,q,z,n);
            reader::known(ideal::project(loss::before::<D>(t.state,z,t.tape,h.position).2),h.query).is_none()},
        None=>false,
    }
}
pub proof fn row<N:noise::Primitives,P:PublicPort,D:Hash>(ws:w::Workers,idx:Seq<Address>,q:e::State<()>,z:s::Schedule,
    n:nat,y:bound::Setup<P>,base:net::Generator<P>,u:w::Rows)
    requires rows::in_range(ws,u),forall|i:int|0<=i<ws.len() ==> support::supported::<N>(#[trigger] ws[i]),
    ensures unresolved::<N,P,D>(ws,idx,q,z,n,y,base)(u)==
        bound::missed::<N,P,D>(ws,idx,q,z,n,y,reader::generator(base))(u),
{
    let v=w::views::<N>(ws,u,false);let t=a::trial(v,idx,q,z,n);
    let init=net::initial::<P>(q,(y.port)(u));let coins=Seq::new(n,|i:int|(y.coins)(u,i as nat));
    rows::views::<N>(ws,u,false);f::empty(v,q);net::common_start::<P>(v,idx,q,(y.port)(u));
    first::<P,D>(t.state,init,base,z,t.tape,coins);
}
proof fn equal(l:a::Law<w::Rows>,one:spec_fn(w::Rows)->bool,two:spec_fn(w::Rows)->bool)
    requires forall|i:int|0<=i<l.len() ==> one(#[trigger] l[i].0)==two(l[i].0),
    ensures b::passes(l,one)==b::passes(l,two),decreases l.len(),
{
    if l.len()>0 {
        let pr=l.drop_last();
        assert forall|i:int|0<=i<pr.len() implies one(#[trigger] pr[i].0)==two(pr[i].0) by {assert(pr[i]==l[i]);}
        equal(pr,one,two);assert(l.last()==l[l.len()-1]);
    }
}
pub proof fn weight<N:noise::Primitives,P:PublicPort,D:Hash>(ws:w::Workers,idx:Seq<Address>,q:e::State<()>,z:s::Schedule,
    n:nat,y:bound::Setup<P>,base:net::Generator<P>)
    requires forall|i:int|0<=i<ws.len() ==> support::supported::<N>(#[trigger] ws[i]),
    ensures b::passes(pop::rows(ws),bound::missed::<N,P,D>(ws,idx,q,z,n,y,reader::generator(base)))==
        b::passes(pop::rows(ws),unresolved::<N,P,D>(ws,idx,q,z,n,y,base)),
{
    let l=pop::rows(ws);let a=unresolved::<N,P,D>(ws,idx,q,z,n,y,base);
    let b=bound::missed::<N,P,D>(ws,idx,q,z,n,y,reader::generator(base));
    assert forall|i:int|0<=i<l.len() implies a(#[trigger] l[i].0)==b(l[i].0) by {
        rows::enumerated(ws,i);row::<N,P,D>(ws,idx,q,z,n,y,base,l[i].0);
    }
    equal(l,a,b);
}
}
