// Ordered, ghost-only frame journal around the existing application effects.
use super::{self as effects,Io,Report,Emission,Error,PublicKind,Hash,ClientTransport,frame,framed,trace_of};
use crate::{client,composition::{Transport,Failure},offer,policy};
use vstd::prelude::*;
extern crate alloc;
use self::alloc::vec::Vec;
verus! {
pub const REQUEST_ID:[u8;8]=[0,0,0,0,0,0,0,0];
pub enum Frame{Send(Seq<u8>),Receive(Seq<u8>)}
impl Frame{pub open spec fn data(self)->Seq<u8>{match self{Self::Send(b)|Self::Receive(b)=>b}}}
pub struct Journal<I:Io>{pub inner:I,log:Ghost<Seq<Frame>>}
impl<I:Io> Journal<I>{
    pub closed spec fn port(&self)->I{self.inner}
    pub closed spec fn frames(&self)->Seq<Frame>{self.log@}
    pub closed spec fn observed(&self)->Seq<u8>{self.inner.observed()}
    pub closed spec fn received(&self)->Seq<u8>{self.inner.received()}
    pub fn new(inner:I)->(j:Self) ensures j.frames().len()==0,j.port()==inner,{Journal{inner,log:Ghost(Seq::empty())}}
}
fn read_frame<I:Io>(io:&mut Journal<I>,bytes:&mut[u8],maximum:usize)->(r:Result<usize,Error>)
    ensures final(io).observed()==old(io).observed(),final(bytes).len()==old(bytes).len(),
        match r{Ok(n)=> final(io).received()==old(io).received()+frame(final(bytes)@.take(n as int)) && 0<n<=maximum && n<=final(bytes).len()
            && final(io).frames()==old(io).frames().push(Frame::Receive(final(bytes)@.take(n as int))),Err(_)=>true},
{
    let ghost prior=io.inner.received();
    let r=effects::read_frame(&mut io.inner,bytes,maximum);
    if let Ok(n)=r{proof{
        let wire=choose|wire:Seq<u8>|io.inner.received()==prior+wire && effects::frame_read(r,wire,bytes@,maximum);
        assert(wire==frame(bytes@.take(n as int)));io.log=Ghost(io.log@.push(Frame::Receive(bytes@.take(n as int))));
    }} r
}
fn emit<I:Io,T:Transport>(io:&mut Journal<I>,bytes:&[u8],maximum:usize,
    event:Ghost<Emission<T>>,prior:Ghost<Seq<Emission<T>>>,base:Ghost<Seq<u8>>)->(r:Report<Result<(),Error>,T>)
    requires event@.bytes()==bytes@,event@.permitted(),effects::permitted_trace(prior@),old(io).observed()==base@+framed(prior@),
    ensures r.events@==prior@.push(event@),effects::permitted_trace(r.events@),final(io).received()==old(io).received(),
        r.result is Ok ==> final(io).observed()==base@+framed(r.events@) && final(io).observed()==old(io).observed()+frame(bytes@)
            && final(io).frames()==old(io).frames().push(Frame::Send(bytes@)),
{
    let r=effects::emit(&mut io.inner,bytes,maximum,event,prior,base);
    if r.result.is_ok(){proof{io.log=Ghost(io.log@.push(Frame::Send(bytes@)));}} r
}
pub open spec fn connected<P:client::Primitives>(d:Seq<Frame>,expected:policy::Policy,nonce:&[u8;32],c:client::Established<ClientTransport<P>>)->bool{
    &&& c.valid() && d.len()==4 && d[0]==Frame::Send(nonce@) && d[1] is Receive
    &&& client::approval_matches::<P>(expected,d[1].data(),nonce,c.approval())
    &&& 177<=d[1].data().len()<=16560 && c.transport().transcript().len()==2
    &&& d[2]==Frame::Send(c.transport().transcript()[0]) && d[3]==Frame::Receive(c.transport().transcript()[1])
    &&& d[2].data().len()==48 && d[3].data().len()==48
}
pub open spec fn requested<T:Transport,D:Hash>(d:Seq<Frame>,c:client::Established<T>,id:&[u8;8],body:Seq<u8>,plain:Seq<u8>,code:u8,n:usize)->bool{
    &&& d.len()==3 && d[0] is Send && d[1] is Receive && d[2]==Frame::Send(D::digest(d[1].data())@)
    &&& d[0].data().len()==body.len()+25 && d[1].data().len()==16+n && 10<=n<=plain.len()
    &&& exists|req:Seq<u8>|#[trigger] c.transport().outgoing(d[0].data(),req) && req.skip(9)==body && req.subrange(1,9)==id@
    &&& exists|state:T|state.session()==c.transport().session() && state.transcript()==c.transport().transcript()
        && #[trigger]state.incoming(d[1].data())==Some(plain.take(n as int))
    &&& crate::records::response_valid(plain.take(n as int),id@,c.approval().max_response as usize) && code==plain[9]
}
// SOURCE_CONNECT
// SOURCE_REQUEST
pub open spec fn direction(i:int)->bool{i==0 || i==2 || i==4 || i==6}
pub open spec fn lens(h:Seq<Frame>,p:nat,r:nat)->bool{
    &&& h.len()==7 && h[0].data().len()==32 && 177<=h[1].data().len()<=16560
    &&& h[2].data().len()==48 && h[3].data().len()==48 && h[4].data().len()==33+p
    &&& h[5].data().len()==26+r && h[6].data().len()==32 && p<=16384 && r<=61440
    &&& forall|i:int|0<=i<7 ==> ((#[trigger]h[i]) is Send)==direction(i)
}
pub open spec fn wrapped<P:client::Primitives,D:Hash>(h:Seq<Frame>,expected:policy::Policy,nonce:&[u8;32],
    prompt:Seq<u8>,tokens:u32,plain:Seq<u8>,code:u8,n:usize)->bool{
    let body=b"ZNR1"@+offer::word_bytes(tokens)+prompt;
    &&& 10<=n<=plain.len() && lens(h,prompt.len(),(n-10) as nat)
    &&& exists|c:client::Established<ClientTransport<P>>|connected::<P>(h.take(4),expected,nonce,c)
        && #[trigger]requested::<ClientTransport<P>,D>(h.skip(4),c,&REQUEST_ID,body,plain,code,n)
}
pub proof fn first_u32(n:u32,p:Seq<u8>) ensures offer::word(offer::word_bytes(n)+p,0)==n,{
    assert(((n>>24) as u8) as u32*16777216u32+((n>>16) as u8) as u32*65536u32+
        ((n>>8) as u8) as u32*256u32+(n as u8) as u32==n) by(bit_vector);
}
pub proof fn offer_projection<P:client::Primitives>(d:Seq<Frame>,expected:policy::Policy,nonce:&[u8;32],c:client::Established<ClientTransport<P>>)
    requires connected::<P>(d,expected,nonce,c),
    ensures ({
        let h=frame(d[0].data());let of=frame(d[1].data());let a=c.approval();
        &&& h.len()==36 && offer::word(h,0)==32 && h.skip(4)==nonce@
        &&& 181<=of.len()<=16564 && offer::word(of,0)==of.len()-4 && of.subrange(4,8)==seq![90u8,84u8,79u8,49u8]
        &&& of.subrange(8,40)==a.key@ && of.subrange(40,72)==a.deployment[0]@ && of.subrange(72,104)==a.deployment[1]@
        &&& of.subrange(104,136)==a.deployment[2]@ && of.subrange(136,168)==a.deployment[3]@
        &&& offer::word(of,168)==a.max_request && offer::word(of,172)==a.max_response && offer::word(of,176)==of.len()-180
        &&& P::authenticated(of.skip(180),a.claims)
    }),
{
    let b=d[1].data();let o=frame(b);let a=c.approval();
    first_u32(b.len() as u32,b);first_u32(32,nonce@);
    assert(frame(nonce@).skip(4) =~= nonce@);
    assert(o[4]==90 && o[5]==84 && o[6]==79 && o[7]==49);
    assert(o.subrange(4,8) =~= seq![90u8,84u8,79u8,49u8]) by{
        assert forall|i:int|0<=i<4 implies #[trigger]o.subrange(4,8)[i]==seq![90u8,84u8,79u8,49u8][i] by{if i==0{}else if i==1{}else if i==2{}else{}}
    }
    assert(o.subrange(8,40) =~= b.subrange(4,36));assert(o.subrange(40,72) =~= b.subrange(36,68));
    assert(o.subrange(72,104) =~= b.subrange(68,100));assert(o.subrange(104,136) =~= b.subrange(100,132));
    assert(o.subrange(136,168) =~= b.subrange(132,164));assert(o.skip(180) =~= b.subrange(176,b.len() as int));
}
pub proof fn nitro_evidence<A:crate::nitro_client::Authority,N:crate::nitro_client::Initiator>(
    d:Seq<Frame>,expected:policy::Policy,nonce:&[u8;32],c:client::Established<ClientTransport<crate::nitro_client::Attested<A,N>>>)
    requires connected::<crate::nitro_client::Attested<A,N>>(d,expected,nonce,c),
    ensures crate::nitro_client::authenticated::<A>(frame(d[1].data()).skip(180),c.approval().claims),
{
    offer_projection::<crate::nitro_client::Attested<A,N>>(d,expected,nonce,c);
}
pub open spec fn on_stream(h:Seq<Frame>,out0:Seq<u8>,out1:Seq<u8>,in0:Seq<u8>,in1:Seq<u8>)->bool{
    &&& out1==(((out0+frame(h[0].data()))+frame(h[2].data()))+frame(h[4].data()))+frame(h[6].data())
    &&& in1==((in0+frame(h[1].data()))+frame(h[3].data()))+frame(h[5].data())
}
pub proof fn positions(h:Seq<Frame>,p:nat,r:nat,tx0:Seq<u8>,tx:Seq<u8>,rx0:Seq<u8>,rx:Seq<u8>)
    requires lens(h,p,r),on_stream(h,tx0,tx,rx0,rx),
    ensures ({
        let x=tx0.len() as int;let y=rx0.len() as int;let o=h[1].data().len() as int;
        &&& tx.len()==x+161+p && rx.len()==y+86+o+r
        &&& tx.subrange(x,x+36)==frame(h[0].data())
        &&& rx.subrange(y,y+4+o)==frame(h[1].data())
        &&& tx.subrange(x+36,x+88)==frame(h[2].data())
        &&& rx.subrange(y+4+o,y+56+o)==frame(h[3].data())
        &&& tx.subrange(x+88,x+125+p)==frame(h[4].data())
        &&& rx.subrange(y+56+o,y+86+o+r)==frame(h[5].data())
        &&& tx.subrange(x+125+p,x+161+p)==frame(h[6].data())
    }),
{
    let x=tx0.len() as int;let y=rx0.len() as int;let o=h[1].data().len() as int;
    assert(tx.subrange(x,x+36) =~= frame(h[0].data()));
    assert(rx.subrange(y,y+4+o) =~= frame(h[1].data()));
    assert(tx.subrange(x+36,x+88) =~= frame(h[2].data()));
    assert(rx.subrange(y+4+o,y+56+o) =~= frame(h[3].data()));
    assert(tx.subrange(x+88,x+125+p) =~= frame(h[4].data()));
    assert(rx.subrange(y+56+o,y+86+o+r) =~= frame(h[5].data()));
    assert(tx.subrange(x+125+p,x+161+p) =~= frame(h[6].data()));
}
pub fn exchange<I:Io,P:client::Primitives,D:Hash>(io:&mut Journal<I>,primitives:&mut P,expected:policy::Policy,
    nonce:&[u8;32],offer_buffer:&mut[u8],prompt:&[u8],tokens:u32,record:&mut[u8],encrypted:&mut[u8],incoming:&mut[u8],plaintext:&mut[u8])
    ->(out:Result<(u8,usize),Error>)
    requires prompt.len()<=16384,0<tokens<=256,
    ensures match out{Ok((code,n))=>{let h=final(io).frames().skip(old(io).frames().len() as int);
        wrapped::<P,D>(h,expected,nonce,prompt@,tokens,final(plaintext)@,code,n) && on_stream(h,old(io).observed(),final(io).observed(),old(io).received(),final(io).received())},Err(_)=>true},
{
    let ghost out0=io.observed();let ghost in0=io.received();let ghost prior=io.frames();let c=match connect(io,primitives,expected,nonce,offer_buffer).result{Ok(c)=>c,Err(e)=>return Err(e)};
    let ghost outmid=io.observed();let ghost inmid=io.received();let ghost mid=io.frames();let ghost a=mid.skip(prior.len() as int);let ghost session=c;
    let mut body:Vec<u8>=Vec::new();body.extend_from_slice(b"ZNR1");let mut header=[0u8;4];offer::write_word(&mut header,0,tokens);
    assert(header@.subrange(0,4) =~= header@);body.extend_from_slice(&header);body.extend_from_slice(prompt);
    let r=request::<I,ClientTransport<P>,D>(io,c,&REQUEST_ID,&body,record,encrypted,incoming,plaintext).result;
    if let Ok((code,n))=r{proof{
        let b=io.frames().skip(mid.len() as int);let h=io.frames().skip(prior.len() as int);
        assert(h =~= a+b);assert(h.take(4) =~= a);assert(h.skip(4) =~= b);
        assert(lens(h,prompt@.len(),(n-10) as nat)) by{
          assert forall|i:int|0<=i<7 implies ((#[trigger]h[i]) is Send)==direction(i) by{
            if i==0{}else if i==1{}else if i==2{}else if i==3{}else if i==4{}else if i==5{}else{}
          }
        }
        assert(body@ =~= b"ZNR1"@+offer::word_bytes(tokens)+prompt@);
        assert(connected::<P>(h.take(4),expected,nonce,session));
        assert(requested::<ClientTransport<P>,D>(h.skip(4),session,&REQUEST_ID,body@,plaintext@,code,n));
        assert(wrapped::<P,D>(h,expected,nonce,prompt@,tokens,plaintext@,code,n));
        assert(on_stream(h,out0,io.observed(),in0,io.received()));
    }}
    r
}
}
