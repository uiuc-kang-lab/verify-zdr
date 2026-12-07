//! A returned fragment of the approved first/issued second flight supplies one host step.
use vstd::prelude::*;
use confined_boundary::{effects,noise_nk as noise};
use roster::{odh_traffic as o,product::rows,routing as r,second_mix as sm,stopped as st};
use crate::{cursors as c,flights::{Flight,First,Second},hybrid,operands as origin};
verus! {
pub proof fn first<P:noise::Primitives>(src:c::Input,f:First<P>,secret:Seq<u8>,ck:Seq<u8>,end:Seq<u8>)
    requires ({
        let (w,j)=src;let i=rows::context(w.start.law,j);let k=w.start.law.setup(rows::key(w.start.law,j));let n=k.public().names;
        let p=(w.policy)(i);let h=st::offered(p,n.1);
        &&& st::accept(p,n.1,h) && f.authorized() && f.flight().phase()==1
        &&& f.flight().bytes()==st::cut(effects::frame(f.packet()),(p.first_read)(h.offer.unwrap()))
        &&& w.start.law.h==sm::mac::<P>() && P::public_model(secret)==n.0@
        &&& P::dh_model(secret,n.1@)==Some((w.start.law.group.encode)(w.start.law.group.shared(k.keys)))
        &&& noise::write_relation::<P>(noise::protocol_model(),o::initial::<P>((w.start.callers)(i),n),secret,n.1@,f.packet(),ck,end)
    }),
    ensures c::generated::<P>(src,1)==Some(f.flight().bytes()),
{
    origin::first_slot::<P>(hybrid::carrier(src.0),seq![],src.1,f,secret,ck,end);c::slots::<P>(src,1,false);
}
pub proof fn second<P:noise::Primitives>(src:c::Input,f:Second<P>,trace:origin::Trace)
    requires ({
        let (w,j)=src;let i=rows::context(w.start.law,j);let n=w.start.law.setup(rows::key(w.start.law,j)).public().names;
        let p=(w.policy)(i);let h=st::offered(p,n.1);let one=f.approved().first();let seen=st::first_read(p,h,one);
        &&& st::accept(p,n.1,h) && seen.first==Some(effects::frame(one)) && f.flight().phase()==2
        &&& origin::aligned::<P>(hybrid::carrier(w),seq![],j,one,f.packet(),trace)
        &&& f.flight().bytes()==st::cut(effects::frame(f.packet()),(p.second_read)(seen.offer.unwrap(),seen.first.unwrap()))
    }),
    ensures c::generated::<P>(src,2)==Some(f.flight().bytes()),
{
    origin::second_slot::<P>(hybrid::carrier(src.0),seq![],src.1,f,trace);c::slots::<P>(src,2,false);
}
pub fn fragment<P:noise::Primitives>(f:&Flight,socket:usize,phase:u8,offset:usize,budget:usize,
    Ghost(ss):Ghost<Seq<c::Input>>,Ghost(bit):Ghost<bool>,Ghost(u):Ghost<c::Public>)->(out:Option<(&[u8],bool)>)
    requires socket<ss.len(),u.cursors.contains_key(socket as nat),f.socket()==socket,f.phase()==phase,phase==1 || phase==2,
        u.cursors[socket as nat]==(r::Cursor{phase:phase as nat,offset:offset as nat}),offset<=f.bytes().len(),budget>0,
        c::generated::<P>(ss[socket as int],phase as nat)==Some(f.bytes()),
    ensures out.is_some(),({let q=r::Read{address:socket as nat,budget:budget as nat};let v=out.unwrap();
        c::direct::<P>(ss,bit,u,c::Action::Read(q))==c::Reply::Read(r::Answer::Bytes(v.0@,v.1))}),
{
    f.fragment(socket,phase,offset,budget)
}
}
