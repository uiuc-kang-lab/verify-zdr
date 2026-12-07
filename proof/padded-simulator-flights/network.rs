//! Route reached handshake reads through the original restricted public port.
use vstd::prelude::*;
use crate::{application,forward::PublicPort,ideal,joint,network_ideal as net,routing as r,schedule};
use crate::flights::Flight;
use confined_boundary::effects::Hash;
verus! {
pub type Command=(nat,nat,nat,nat); // worker, phase, offset, budget
pub type Reply=(Command,Option<(Seq<u8>,bool)>);
pub open spec fn request(m:ideal::Memory,action:net::Net)->Option<Command>{
    match action {net::Net::Read(q) if q.budget>0 && q.address<m.cursors.len()=>{
        let cur=m.cursors[q.address as int];
        if cur.phase==1 || cur.phase==2 {Some((q.address,cur.phase,cur.offset,q.budget))}else{None}
    },_=>None}
}
pub open spec fn answer(c:Command,reply:Option<Reply>)->r::Answer {
    match reply {Some((tag,Some((b,short)))) if tag==c && b.len()<=c.3 && short==(b.len()<c.3)=>r::Answer::Bytes(b,short),
        _=>r::Answer::Absent}
}
pub struct Codec<P:PublicPort>{pub encode:spec_fn(Command)->P::Command,pub decode:spec_fn(P::Reply)->Option<Reply>}
pub open spec fn generator<P:PublicPort>(io:Codec<P>,fallback:net::Generator<P>)->net::Generator<P>{
    net::Generator{ask:|m:net::Sim,n,c|match request(m.0,n) {Some(q)=>Some((io.encode)(q)),None=>(fallback.ask)(m,n,c)},
        finish:|m:net::Sim,n,c,out:Option<P::Reply>|match request(m.0,n) {None=>(fallback.finish)(m,n,c,out),
            Some(q)=>(m.1,answer(q,match out{Some(r)=>(io.decode)(r),None=>None}))}}
}
pub open spec fn returned(f:&Flight,c:Command)->Reply {
    let b=f.bytes().skip(c.2 as int);let short=b.len()<c.3;
    (c,if c.0!=f.socket() || c.1!=f.phase() || c.2>f.bytes().len() {None}else{Some((if short{b}else{b.take(c.3 as int)},short))})
}
// This executable accessor is implemented solely on the stored public Flight, never on a channel or tape.
pub fn dispatch(f:&Flight,q:(usize,u8,usize,usize))->(ret:((usize,u8,usize,usize),Option<(&[u8],bool)>))
    ensures ret.0==q && returned(f,(q.0 as nat,q.1 as nat,q.2 as nat,q.3 as nat)).1==
        (match ret.1 {Some((s,b))=>Some((s@,b)),None=>None}),
{(q,f.fragment(q.0,q.1,q.2,q.3))}
pub proof fn matched<P:PublicPort,D:Hash>(l:application::State,x:net::State<P>,io:Codec<P>,fallback:net::Generator<P>,
    q:r::Read,c:net::Coin,signal:joint::Bytes,f:&Flight)
    requires net::related::<P>(l,x),q.budget>0,q.address<l.2.c.len()<=l.0.len(),q.address==f.socket(),({
        let cursor=l.2.c[q.address as int];let history=l.0[q.address as int].history;
        let cmd=(q.address,cursor.phase,cursor.offset,q.budget);
        &&& (cursor.phase==1 || cursor.phase==2) && cursor.phase==f.phase() && cursor.offset<=f.bytes().len()
        &&& (if cursor.phase==1{history.first}else{history.second})==Some(f.bytes())
        &&& (io.decode)(P::transition(x.0.1,(io.encode)(cmd)).1)==Some(returned(f,cmd))
    }),
    ensures ({
        let gen=generator(io,fallback);let act=schedule::Action::Read(q);
        let (n,p,a)=application::world::<D>()(l,signal,act,());
        let (m,v,b)=net::world::<P,D>(l.1,gen)(x,signal,act,c);
        &&& p==v && a==b && net::related::<P>(n,m)
        &&& m.1.1==x.1.1
    }),
{
    let cur=l.2.c[q.address as int];let cmd=(q.address,cur.phase,cur.offset,q.budget);
    let v=l.0.take(l.2.c.len() as int);
    assert(v[q.address as int]==l.0[q.address as int]);
    assert(answer(cmd,Some(returned(f,cmd)))==r::answer(v,l.2.c,q));
    net::transition::<P,D>(l,x,generator(io,fallback),schedule::Action::Read(q),signal,c);
}
}
