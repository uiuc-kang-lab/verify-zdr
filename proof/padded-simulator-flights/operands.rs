//! Conditional identification of the bytes, including cuts of either flight.
use vstd::prelude::*;
use confined_boundary::{effects,noise_nk as noise};
use roster::{first,odh_traffic as o,second_mix as m,stopped,workers,two,product::rows};
use crate::flights::{First,Second,Flight};
verus! {
pub struct Trace {
    pub a:Seq<u8>,pub e:Seq<u8>,pub ck1:Seq<u8>,pub h1:Seq<u8>,pub ck2:Seq<u8>,pub h2:Seq<u8>,
}
pub open spec fn aligned<P:noise::Primitives>(w:workers::Worker,h:workers::Views,j:nat,a:Seq<u8>,b:Seq<u8>,t:Trace)->bool {
    let f=(w.choose)(h);let x=(f.callers)(rows::context(w.law,j));let pop=w.law;
    let rng=pop.setup(rows::key(pop,j));let n=rng.public().names;let g=pop.group;
    &&& pop.h==m::mac::<P>()
    &&& P::public_model(t.a)==n.0@ && P::public_model(t.e)==(g.public)(x.ephemeral)@
    &&& P::dh_model(t.a,n.1@)==Some((g.encode)(g.shared(rng.keys)))
    &&& P::dh_model(t.e,n.0@)==Some((g.encode)((g.dh)(x.ephemeral,n.0)))
    &&& noise::write_relation::<P>(noise::protocol_model(),o::initial::<P>(x,n),t.a,n.1@,a,t.ck1,t.h1)
    &&& noise::write_relation::<P>(t.ck1,t.h1,t.e,n.0@,b,t.ck2,t.h2)
}
pub open spec fn projected(p:stopped::Policy,key:roster::experiment::Point,a:Seq<u8>,b:Seq<u8>)->stopped::History {
    let h=stopped::offered(p,key);
    if !stopped::accept(p,key,h){h}else{
        let h=stopped::first_read(p,h,a);
        if h.first!=Some(effects::frame(a)){h}else{stopped::second_read(p,h,b)}
    }
}
pub proof fn packets<P:noise::Primitives>(w:workers::Worker,h:workers::Views,j:nat,a:Seq<u8>,b:Seq<u8>,t:Trace)
    requires aligned::<P>(w,h,j,a,b,t),
    ensures ({
        let f=(w.choose)(h);let p=(f.policies)(rows::context(w.law,j));let key=w.law.setup(rows::key(w.law,j)).public().names.1;
        &&& workers::view::<P>(w,h,j,false).history==projected(p,key,a,b)
    }),
{
    let f=(w.choose)(h);let i=rows::context(w.law,j);let u=rows::key(w.law,j);let x=(f.callers)(i);
    o::reached::<P>(w.law,u,x,t.a,t.e,a,t.ck1,t.h1,b,t.ck2,t.h2);
    let p=(f.policies)(i);let key=w.law.setup(u).public().names.1;
    let initial=stopped::offered(p,key);
    if stopped::accept(p,key,initial){let one=stopped::first_read(p,initial,a);
        if one.first==Some(effects::frame(a)){let two=stopped::second_read(p,one,b);
            if two.second==Some(effects::frame(b)){} }}
}
// First-flight correspondence does not require a later responder draw or successful write.
pub proof fn first_slot<P:noise::Primitives>(w:workers::Worker,h:workers::Views,j:nat,f:First<P>,
    secret:Seq<u8>,ck:Seq<u8>,end:Seq<u8>)
    requires ({
        let x=(w.choose)(h);let i=rows::context(w.law,j);let u=rows::key(w.law,j);
        let k=w.law.setup(u);let n=k.public().names;let pol=(x.policies)(i);let seen=stopped::offered(pol,n.1);
        &&& stopped::accept(pol,n.1,seen) && f.authorized()
        &&& f.flight().phase()==1 && f.flight().bytes()==stopped::cut(effects::frame(f.packet()),(pol.first_read)(seen.offer.unwrap()))
        &&& w.law.h==m::mac::<P>() && P::public_model(secret)==n.0@
        &&& P::dh_model(secret,n.1@)==Some((w.law.group.encode)(w.law.group.shared(k.keys)))
        &&& noise::write_relation::<P>(noise::protocol_model(),o::initial::<P>((x.callers)(i),n),secret,n.1@,f.packet(),ck,end)
    }),
    ensures workers::view::<P>(w,h,j,false).history.first==Some(f.flight().bytes()),
{
    let x=(w.choose)(h);let i=rows::context(w.law,j);let u=rows::key(w.law,j);let k=w.law.setup(u);
    let n=k.public().names;let pol=(x.policies)(i);let z=(w.law.group.encode)(w.law.group.shared(k.keys));
    first::protocol();first::noise::<P>(w.law,u);roster::reduction::source::<P>(noise::protocol_model(),z);
    m::reached::<P>(noise::protocol_model(),o::initial::<P>((x.callers)(i),n),secret,n.1@,f.packet(),ck,end,z);
    let a=f.packet();assert(a==o::packet::<P>((x.callers)(i),n,first::honest(w.law,u).1));
    let prior=stopped::first_read(pol,stopped::offered(pol,n.1),a);
    if prior.first==Some(effects::frame(a)){
        let onward=o::flight::<P>(w.law.group,(x.callers)(i),n,first::honest(w.law,u).1);
        let second=m::flight::<P>(onward.public,onward.prior,m::derive(m::mac::<P>(),first::honest(w.law,u).0,onward.input));
        if stopped::second_read(pol,prior,second).second==Some(effects::frame(second)){}
    }
}
pub proof fn second_slot<P:noise::Primitives>(w:workers::Worker,h:workers::Views,j:nat,s:Second<P>,t:Trace)
    requires ({
        let x=(w.choose)(h);let i=rows::context(w.law,j);let n=w.law.setup(rows::key(w.law,j)).public().names;
        let p=(x.policies)(i);let a=s.approved().first();let b=s.packet();
        let begin=stopped::offered(p,n.1);let first=stopped::first_read(p,begin,a);
        &&& stopped::accept(p,n.1,begin) && first.first==Some(effects::frame(a))
        &&& aligned::<P>(w,h,j,a,b,t) && s.flight().phase()==2
        &&& s.flight().bytes()==stopped::cut(effects::frame(b),(p.second_read)(first.offer.unwrap(),first.first.unwrap()))
    }),
    ensures workers::view::<P>(w,h,j,false).history.second==Some(s.flight().bytes()),
{packets::<P>(w,h,j,s.approved().first(),s.packet(),t);}

pub fn query(f:&Flight,socket:usize,phase:u8,offset:usize,budget:usize,
    Ghost(views):Ghost<workers::Views>,Ghost(cursors):Ghost<Seq<roster::routing::Cursor>>)
    ->(out:Option<(&[u8],bool)>)
    requires socket==f.socket(),phase==f.phase(),phase==1 || phase==2,budget>0,offset<=f.bytes().len(),
        socket<views.len(),socket<cursors.len(),cursors[socket as int].phase==phase,cursors[socket as int].offset==offset,
        (if phase==1{views[socket as int].history.first}else{views[socket as int].history.second})==Some(f.bytes()),
    ensures out.is_some() && roster::routing::answer(views,cursors,
        roster::routing::Read{address:socket as nat,budget:budget as nat})==roster::routing::Answer::Bytes(out.unwrap().0@,out.unwrap().1),
{f.fragment(socket,phase,offset,budget)}

}
