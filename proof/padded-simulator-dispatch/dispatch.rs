//! Concrete joint rounds through offer and publicly determined return processing.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{application as a,forward::PublicPort,ideal,joint as g,network_ideal as net,offer_buffer as o,
    public_frames as f,reader,routing as r,schedule as s,workers as w};
verus! {
pub open spec fn generator<P:PublicPort<Command=o::Command,Reply=o::Reply>>(rules:o::Rules)->net::Generator<P> {
    reader::generator(o::generator::<P>(rules))
}
pub open spec fn visible(l:a::State)->w::Views { l.0.take(l.2.c.len() as int) }
pub open spec fn related<P:PublicPort>(l:a::State,x:net::State<P>)->bool {
    net::related::<P>(l,x) && o::aligned(x.1,visible(l)) && f::faithful(l.0,l.2)
    && reader::well_formed(l.0) && a::launches(l.2.h)==l.2.c.len()
}
pub open spec fn pending(l:a::State,act:s::Action)->bool {
    match act {s::Action::Read(q)=>reader::known(ideal::project(l.2),q).is_none()
        && q.address<l.2.c.len() && l.2.c[q.address as int].phase!=0,_=>false}
}
pub open spec fn launch_match<P:PublicPort<Command=o::Command,Reply=o::Reply>>(l:a::State,x:net::State<P>,rules:o::Rules,c:net::Coin)->bool {
    let i=l.2.c.len();
    i<usize::MAX && i<l.0.len() && exists|k:[u8;32]|k@==c.1 &&
        l.0[i as int].history.offer==o::accepted(Some((i as usize,k)),Some(#[trigger] P::transition(x.0.1,(i as usize,k)).1),rules(i))
}
pub proof fn initial<P:PublicPort>(v:w::Views,idx:Seq<crate::addressed::Address>,q:crate::queue_game::State<()>,port:P::State)
    requires reader::well_formed(v),
    ensures related::<P>((v,idx,s::initial(q)),net::initial::<P>(q,port)),
{
    o::initial();f::empty(v,q);net::common_start::<P>(v,idx,q,port);
    assert(v.take(0) =~= seq![]);
}
pub proof fn advance<P:PublicPort<Command=o::Command,Reply=o::Reply>,D:Hash>(l:a::State,x:net::State<P>,rules:o::Rules,
    act:s::Action,signal:g::Bytes,c:net::Coin)
    requires related::<P>(l,x),!pending(l,act),!(act is NextLaunch) || launch_match::<P>(l,x,rules,c),
    ensures ({
        let(n,left,private)=a::world::<D>()(l,signal,act,());
        let(m,right,returned)=net::world::<P,D>(l.1,generator::<P>(rules))(x,signal,act,c);
        &&& left==right && private==returned && related::<P>(n,m)
        &&& n.2.h==l.2.h.push(g::Round{signal,public:left,private})
        &&& !(act is NextLaunch) ==> m.0.1==x.0.1 && m.1.1==x.1.1
    }),
{
    let base=o::generator::<P>(rules);let gen=generator::<P>(rules);let i=l.2.c.len();
    let n=a::world::<D>()(l,signal,act,()).0;
    let m=net::world::<P,D>(l.1,gen)(x,signal,act,c).0;
    net::transition::<P,D>(l,x,gen,act,signal,c);
    f::preserved::<D>(l.0,l.1,l.2,signal,act);
    match act {
        s::Action::NextLaunch=>{
            let k=choose|k:[u8;32]|k@==c.1 && l.0[i as int].history.offer==
                o::accepted(Some((i as usize,k)),Some(#[trigger] P::transition(x.0.1,(i as usize,k)).1),rules(i));
            assert(visible(n) =~= visible(l).push(l.0[i as int]));
            o::enroll::<P,D>(x,l.1,rules,k,signal,visible(l),l.0[i as int]);
            reader::delegated(base,x.1,net::Net::Launch,c.1,Some(P::transition(x.0.1,(i as usize,k)).1));
            assert(net::world::<P,D>(l.1,gen)(x,signal,act,c)==net::world::<P,D>(l.1,base)(x,signal,act,c));
        },
        s::Action::Read(q)=>{
            if reader::known(x.1.0,q).is_some(){reader::matched::<P,D>(l,x,base,q,signal,c);}
            else {
                reader::delegated(base,x.1,net::Net::Read(q),c.1,None);
                o::fragment::<P,D>(x,l.1,rules,c.1,signal,visible(l),q);
                assert(net::world::<P,D>(l.1,gen)(x,signal,act,c)==net::world::<P,D>(l.1,base)(x,signal,act,c));
            }
        },
        _=>{},
    }
    assert(n.2.h.drop_last() =~= l.2.h);
}
pub open spec fn span<D:Hash>(l:a::State,z:s::Schedule,t:Seq<()>)->nat decreases t.len() {
    if t.len()==0 {0} else {match a::env(z,l.0.len())(l.2.h){
        None=>0,Some((signal,b))=>{
            let act=(z.host)(g::host_history(l.2.h),b);
            if pending(l,act){0}else{1+span::<D>(a::world::<D>()(l,signal,act,()).0,z,t.skip(1))}
        }
    }}
}
pub open spec fn supplied<P:PublicPort<Command=o::Command,Reply=o::Reply>,D:Hash>(l:a::State,x:net::State<P>,rules:o::Rules,
    z:s::Schedule,t:Seq<()>,u:Seq<net::Coin>)->bool decreases t.len() {
    if t.len()==0 || u.len()==0 {true} else {match a::env(z,l.0.len())(l.2.h){
        None=>true,Some((signal,b))=>{
            let act=(z.host)(g::host_history(l.2.h),b);
            pending(l,act) || ((!(act is NextLaunch) || launch_match::<P>(l,x,rules,u[0])) &&
                supplied::<P,D>(a::world::<D>()(l,signal,act,()).0,net::world::<P,D>(l.1,generator::<P>(rules))(x,signal,act,u[0]).0,
                                 rules,z,t.skip(1),u.skip(1)))
        }
    }}
}
pub proof fn prefix<P:PublicPort<Command=o::Command,Reply=o::Reply>,D:Hash>(l:a::State,x:net::State<P>,rules:o::Rules,
    z:s::Schedule,t:Seq<()>,u:Seq<net::Coin>)
    requires related::<P>(l,x),t.len()==u.len(),supplied::<P,D>(l,x,rules,z,t,u),
    ensures ({
        let k=span::<D>(l,z,t);let env=a::env(z,l.0.len());
        &&& k<=t.len()
        &&& g::run(a::world::<D>(),env,z.host,l,l.2.h,t.take(k as int))==
            g::run(net::world::<P,D>(l.1,generator::<P>(rules)),env,z.host,x,l.2.h,u.take(k as int))
    }),decreases t.len(),
{
    let k=span::<D>(l,z,t);
    if t.len()>0 {if let Some((signal,b))=a::env(z,l.0.len())(l.2.h) {
        let act=(z.host)(g::host_history(l.2.h),b);
        if !pending(l,act) {
            advance::<P,D>(l,x,rules,act,signal,u[0]);
            let n=a::world::<D>()(l,signal,act,()).0;
            let m=net::world::<P,D>(l.1,generator::<P>(rules))(x,signal,act,u[0]).0;
            prefix::<P,D>(n,m,rules,z,t.skip(1),u.skip(1));
            assert(t.take(k as int).skip(1) =~= t.skip(1).take(k as int-1));
            assert(u.take(k as int).skip(1) =~= u.skip(1).take(k as int-1));
            assert(signal==b);
        }
    }}
}

pub enum Frontier {TapeEnd,EnvironmentStop,NeedRead(nat,r::Read,nat)}
pub open spec fn frontier<D:Hash>(l:a::State,z:s::Schedule,t:Seq<()>)->Frontier decreases t.len() {
    if t.len()==0 {Frontier::TapeEnd} else {match a::env(z,l.0.len())(l.2.h) {
        None=>Frontier::EnvironmentStop,Some((signal,b))=>{
            let act=(z.host)(g::host_history(l.2.h),b);
            if pending(l,act) {match act {s::Action::Read(q)=>Frontier::NeedRead(l.2.h.len(),q,l.2.c[q.address as int].phase),_=>Frontier::EnvironmentStop}}
            else {frontier::<D>(a::world::<D>()(l,signal,act,()).0,z,t.skip(1))}
        }
    }}
}
pub proof fn boundary<D:Hash>(l:a::State,z:s::Schedule,t:Seq<()>)
    requires a::launches(l.2.h)==l.2.c.len(),
    ensures match frontier::<D>(l,z,t) {
        Frontier::TapeEnd=>span::<D>(l,z,t)==t.len(),
        Frontier::EnvironmentStop=>span::<D>(l,z,t)<t.len(),
        Frontier::NeedRead(position,q,phase)=>position==l.2.h.len()+span::<D>(l,z,t) &&
            span::<D>(l,z,t)<t.len() && q.budget>0 && 1<=phase<5,
    },decreases t.len(),
{
    if t.len()>0 {if let Some((signal,b))=a::env(z,l.0.len())(l.2.h) {
        let act=(z.host)(g::host_history(l.2.h),b);
        if !pending(l,act) {
            let n=a::world::<D>()(l,signal,act,()).0;
            match act {s::Action::NextLaunch=>{},s::Action::Read(_)=>{},s::Action::Poll(_)=>{},
                s::Action::Receive(..)=>{},s::Action::Confirm(..)=>{}}
            assert(n.2.h.drop_last() =~= l.2.h);
            boundary::<D>(n,z,t.skip(1));
        }
    }}
}
}
