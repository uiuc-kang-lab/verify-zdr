//! The caller observes only available bytes and may stop before each later flight.
use vstd::prelude::*;
use confined_boundary::effects;
use crate::{continuation,finite,probability::Population,product,traffic,duplex as d,experiment as e,first,noise,odh_traffic as o,read,
    reduction as hk,second_mix as m,split_law as s,traffic_keys as k};
verus! {
pub type Bytes=Seq<u8>;
pub struct History {pub offer:Option<Bytes>,pub first:Option<Bytes>,pub second:Option<Bytes>}
pub struct Policy {
    pub offer:spec_fn(e::Point)->Option<Bytes>,
    pub offer_read:read::Rule,
    pub approve:spec_fn(Bytes)->bool,
    pub first_read:spec_fn(Bytes)->read::Rule,
    pub second_read:spec_fn(Bytes,Bytes)->read::Rule,
    pub stop_vote:spec_fn(History)->bool,
    pub application:spec_fn(History)->d::Context,
}
pub open spec fn cut(frame:Bytes,rule:read::Rule)->Bytes {frame.take(read::cut(rule,frame,frame.len()) as int)}
pub open spec fn offered(policy:Policy,static_key:e::Point)->History {
    History{offer:match (policy.offer)(static_key) {Some(raw)=>Some(cut(effects::frame(raw),policy.offer_read)),None=>None},
            first:None,second:None}
}
pub open spec fn accept(policy:Policy,static_key:e::Point,h:History)->bool {
    match (policy.offer)(static_key) {Some(raw)=>h.offer==Some(effects::frame(raw)) && (policy.approve)(effects::frame(raw)),None=>false}
}
pub open spec fn first_read(p:Policy,h:History,payload:Bytes)->History {
    History{first:Some(cut(effects::frame(payload),(p.first_read)(h.offer.unwrap()))),..h}
}
pub open spec fn second_read(p:Policy,h:History,payload:Bytes)->History {
    History{second:Some(cut(effects::frame(payload),(p.second_read)(h.offer.unwrap(),h.first.unwrap()))),..h}
}
pub open spec fn halt(p:Policy,h:History)->d::Context {
    (None,|_:d::Frame|None,|_:d::Frame,_:d::Frame|(p.stop_vote)(h))
}
pub open spec fn resume(p:Policy,n:first::Powers,one:Bytes,two:Bytes)->d::Context {
    let h=offered(p,n.1);
    if !accept(p,n.1,h) {
        halt(p,h)
    } else {
        let h=first_read(p,h,one);
        if h.first!=Some(effects::frame(one)) {
            halt(p,h)
        } else {
            let h=second_read(p,h,two);
            if h.second!=Some(effects::frame(two)) {halt(p,h)} else {(p.application)(h)}
        }
    }
}
pub open spec fn caller(base:o::Caller,p:Policy)->o::Caller {
    o::Caller{resume:|n:first::Powers,a:Bytes,b:Bytes|resume(p,n,a,b),..base}
}
// This experiment has explicit early returns. Later packets and traffic keys
// appear only in the branches that reach them.
pub open spec fn run<P:noise::Primitives>(g:e::Group,x:o::Caller,p:Policy,n:first::Powers,v:hk::Pair,bit:bool)->bool {
    let h=offered(p,n.1);
    if !accept(p,n.1,h) {
        (p.stop_vote)(h)
    } else {
        let one=o::packet::<P>(x,n,v.1);
        let h=first_read(p,h,one);
        if h.first!=Some(effects::frame(one)) {
            (p.stop_vote)(h)
        } else {
            let z=o::flight::<P>(g,x,n,v.1);
            let pair=m::derive(m::mac::<P>(),v.0,z.input);
            let two=m::flight::<P>(z.public,z.prior,pair);
            let h=second_read(p,h,two);
            if h.second!=Some(effects::frame(two)) {
                (p.stop_vote)(h)
            } else {
                k::trial((p.application)(h),bit,s::derive(m::mac::<P>(),pair.0))
            }
        }
    }
}
pub proof fn exact<P:noise::Primitives>(g:e::Group,x:o::Caller,p:Policy,n:first::Powers,v:hk::Pair,bit:bool)
    ensures run::<P>(g,x,p,n,v,bit)==o::vote::<P>(g,caller(x,p),n,bit)(v),
{
    let y=caller(x,p);
    let z=o::flight::<P>(g,y,n,v.1);let pair=m::derive(m::mac::<P>(),v.0,z.input);
    let one=o::packet::<P>(y,n,v.1);let two=m::flight::<P>(z.public,z.prior,pair);
    assert(o::packet::<P>(x,n,v.1)==one);
    assert(o::flight::<P>(g,x,n,v.1).input==z.input);
    assert(o::flight::<P>(g,x,n,v.1).prior==z.prior);
    let h=offered(p,n.1);
    if accept(p,n.1,h) {
        let first=first_read(p,h,one);
        if first.first==Some(effects::frame(one)) {
            let second=second_read(p,first,two);
            if second.second==Some(effects::frame(two)) {}
        }
    }
}
pub proof fn causal_first(p:Policy,h:History,a:Bytes,b:Bytes)
    requires h.offer.is_some(),a.len()==b.len(),
        effects::frame(a).take(read::cut((p.first_read)(h.offer.unwrap()),effects::frame(a),effects::frame(a).len()) as int)==
        effects::frame(b).take(read::cut((p.first_read)(h.offer.unwrap()),effects::frame(a),effects::frame(a).len()) as int),
    ensures first_read(p,h,a)==first_read(p,h,b),
{
    let rule=(p.first_read)(h.offer.unwrap());let x=effects::frame(a);let y=effects::frame(b);
    read::unchanged_suffix(rule,x,y,x.len());
}

pub proof fn lawful<P:noise::Primitives>(g:e::Group,x:o::Caller,p:Policy,n:first::Powers)
    requires (g.encode)((g.dh)(x.ephemeral,n.0)).len()==32,
        forall|h:History|d::legal(#[trigger] (p.application)(h)),
    ensures o::lawful::<P>(g,caller(x,p),n),
{
    let y=caller(x,p);
    assert forall|j:nat|j<s::width() implies continuation::valid(#[trigger] o::flight::<P>(g,y,n,s::word(j))) by {
        let z=o::flight::<P>(g,y,n,s::word(j));
        assert forall|two:Bytes|d::legal(#[trigger] (z.resume)(two)) by {
            let h=offered(p,n.1);let one=o::packet::<P>(y,n,s::word(j));
            let first=first_read(p,h,one);let second=second_read(p,first,two);
            assert(d::legal((p.application)(second)));
            assert(d::legal(halt(p,h)) && d::legal(halt(p,first)) && d::legal(halt(p,second)));
        }
    }
}
pub type Policies=spec_fn(nat)->Policy;
pub open spec fn callers(x:o::Callers,p:Policies)->o::Callers {
    |i:nat|caller(x(i),p(i))
}
pub open spec fn tester<P:noise::Primitives>(g:e::Group,x:o::Callers,p:Policies,b:bool)->first::Vote {
    |i:nat,n:first::Powers,v:hk::Pair|run::<P>(g,x(i),p(i),n,v,b)
}
pub open spec fn count<P:noise::Primitives>(base:Population,x:o::Callers,p:Policies,b:bool)->nat {
    let v=tester::<P>(base.group,x,p,b);
    product::direct(first::experiment(base,v),v,true)
}
pub proof fn comparison<P:noise::Primitives>(base:Population,x:o::Callers,p:Policies)
    requires crate::direct::represented(base),o::legal::<P>(base,callers(x,p)),base.h==m::mac::<P>(),
    ensures ({
        let y=callers(x,p);let k=continuation::real_scale();let deck=hk::space(1);
        traffic::dist(k*(deck*count::<P>(base,x,p,false)),k*(deck*count::<P>(base,x,p,true)))<=
            k*(o::charge::<P>(base,y,false)+o::charge::<P>(base,y,true))+
            product::unused()*finite::sum(base.contexts,|i:nat|o::subtotal::<P>(base,y,i))
    }),
{
    let y=callers(x,p);
    assert forall|b:bool|#[trigger] count::<P>(base,x,p,b)==o::operand::<P>(base,y,b,true) by {
        let a=tester::<P>(base.group,x,p,b);let z=o::test::<P>(base.group,y,b);
        assert(a =~= z) by {
            assert forall|i:nat,n:first::Powers,v:hk::Pair|#[trigger] a(i,n,v)==z(i,n,v)
                by {exact::<P>(base.group,x(i),p(i),n,v,b);}
        }
    }
    o::comparison::<P>(base,y);
}
}
