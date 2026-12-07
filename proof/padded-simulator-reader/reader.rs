//! Resolve addressed reads whose complete answer follows from the observed state.
use vstd::prelude::*;
use confined_boundary::{effects::Hash,offer,packet_game};
use roster::{duplex as d,noise,selected,traffic_keys as k,wire_source,workers as w};
use crate::{application as app,forward::PublicPort,ideal,joint,network_ideal as net,
    public_frames as frames,routing as r,schedule as s};
verus! {
pub open spec fn framed(frame:d::Frame)->bool {
    match frame {Some(b)=>b.len()>=4 && b.len()==4+offer::word(b,0),None=>true}
}
pub open spec fn well_formed(v:w::Views)->bool{
    forall|i:int|0<=i<v.len() ==> match #[trigger] v[i].traffic {
        Some((q,r))=>framed(q) && framed(r),None=>true,
    }
}
proof fn decode(n:u32) ensures offer::word(offer::word_bytes(n),0)==n as int {
    assert(((n>>24) as u8) as u32*16777216+((n>>16) as u8) as u32*65536+
        ((n>>8) as u8) as u32*256+(n as u8) as u32==n) by(bit_vector);
}
pub proof fn wire(msg:Option<selected::Send>,b:bool,key:Seq<u8>)
    requires d::valid(msg),ensures framed(k::wire(msg,b,key)),
{
    if let Some(m)=msg {
        let plain=m.operand(b);let body=wire_source::stream(key,plain);
        wire_source::tag_bytes(key,body);wire_source::size_of_digits(roster::wire::offset(key,body)+roster::wire::pad(key),16);
        let cipher=wire_source::seal(key,plain);let head=offer::word_bytes(cipher.len() as u32);
        let packet=packet_game::packet_frame(cipher);decode(cipher.len() as u32);
        assert(packet.take(4) =~= head);assert(offer::word(packet,0)==offer::word(head,0));
    }
}
pub open spec fn known(m:ideal::Memory,q:r::Read)->Option<r::Answer> {
    if q.budget==0 {Some(r::Answer::ZeroBudget)}
    else if q.address>=m.cursors.len(){Some(r::Answer::MissingWorker)}
    else{
        let i=q.address as int;let c=m.cursors[i];
        if c.phase>=5 {Some(r::Answer::Finished)}
        else if (c.phase==3 || c.phase==4) && i<m.seen.len() {
            let f=if c.phase==3 {m.seen[i].0}else{m.seen[i].1};
            match f {Some(prefix) if prefix.len()>=4 && prefix.len()==c.offset &&
                c.offset==4+offer::word(prefix,0)=>Some(r::Answer::Bytes(seq![],true)),_=>None}
        } else {None}
    }
}
pub open spec fn shortcut(m:ideal::Memory,action:net::Net)->Option<r::Answer> {
    match action {net::Net::Read(q)=>known(m,q),_=>None}
}
pub open spec fn generator<P:PublicPort>(fallback:net::Generator<P>)->net::Generator<P> {
    net::Generator{
        ask:|m:net::Sim,a:net::Net,coin:Seq<u8>|if shortcut(m.0,a).is_some(){None}else{(fallback.ask)(m,a,coin)},
        finish:|m:net::Sim,a:net::Net,coin:Seq<u8>,reply:Option<P::Reply>|match shortcut(m.0,a){
            Some(answer)=>(m.1,answer),None=>(fallback.finish)(m,a,coin,reply),
        },
    }
}
pub proof fn exact(v:w::Views,st:s::State,q:r::Read)
    requires frames::faithful(v,st),well_formed(v),known(ideal::project(st),q).is_some(),
    ensures known(ideal::project(st),q)==Some(r::answer(v.take(st.c.len() as int),st.c,q)),
{
    let i=q.address as int;let m=ideal::project(st);let visible=v.take(st.c.len() as int);
    if q.budget>0 && i<st.c.len() {
        let c=st.c[i];assert(visible[i]==v[i]);
        if c.phase==3 || c.phase==4{
            assert(st.seen[i]==frames::pair(v[i],c));
            let prefix=if c.phase==3 {m.seen[i].0}else{m.seen[i].1};
            let slot=r::slot(v[i],c.phase);
            if let r::Slot::Present(full)=slot{
                assert(v[i].traffic.is_some());
                assert(framed(Some(full)));
                assert(c.offset<=full.len());
                assert(prefix==Some(full.take(c.offset as int)));
                let head=prefix.unwrap();
                assert(head.take(4) =~= full.take(4));
                assert(offer::word(head,0)==offer::word(full,0));
                assert(full.skip(c.offset as int) =~= Seq::<u8>::empty());
            }
        }
    }
}
pub proof fn matched<P:PublicPort,D:Hash>(v:app::State,x:net::State<P>,fallback:net::Generator<P>,q:r::Read,
    b:joint::Bytes,c:net::Coin)
    requires net::related::<P>(v,x),frames::faithful(v.0,v.2),well_formed(v.0),known(x.1.0,q).is_some(),
    ensures ({
        let g=generator(fallback);let a=s::Action::Read(q);
        let (next,p,d)=app::world::<D>()(v,b,a,());let (other,pubval,privval)=net::world::<P,D>(v.1,g)(x,b,a,c);
        &&& p==pubval && d==privval && net::related::<P>(next,other)
        &&& other.0.1==x.0.1 && other.1.1==x.1.1 && (g.ask)(x.1,net::Net::Read(q),c.1).is_none()
    }),
{
    exact(v.0,v.2,q);net::transition::<P,D>(v,x,generator(fallback),s::Action::Read(q),b,c);
}
pub proof fn delegated<P:PublicPort>(f:net::Generator<P>,m:net::Sim,a:net::Net,c:Seq<u8>,reply:Option<P::Reply>)
    requires shortcut(m.0,a).is_none(),
    ensures (generator(f).ask)(m,a,c)==(f.ask)(m,a,c),
            (generator(f).finish)(m,a,c,reply)==(f.finish)(m,a,c,reply),
{}
}
