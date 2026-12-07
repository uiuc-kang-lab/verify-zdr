//! A response-ready ordinary initiator and its enrolled local callback.
use vstd::prelude::*;
use confined_boundary::{noise_nk::{Primitives,Channel},records};
#[cfg(verus_keep_ghost)]
use confined_boundary::{composition::Transport,handshake::Endpoint};
use crate::{actors as a,mixed as m,operations};
verus! {
pub enum Profile {Legacy,Padded}
pub open spec fn payload(profile:Profile,p:m::Bytes,id:m::Bytes,cap:u32)->Option<m::Bytes>{
    let n=256*(p[2] as int)+p[3] as int;
    let r=if profile is Legacy{p}else{p.subrange(4,4+n)};
    let shape=profile is Legacy || (1<=cap<=61440 && p.len()==14+cap && p[0]==0 && p[1]==0 &&
        4+n<=p.len() && forall|j:int|4+n<=j<p.len() ==> #[trigger] p[j]==0);
    if shape && records::response_valid(r,id,cap as usize){Some(r)}else{None}
}
pub open spec fn decode<P:Primitives>(profile:Profile,key:m::Bytes,id:m::Bytes,cap:u32,ct:m::Bytes)->Option<m::Bytes>{
    match P::open_model(key,0,seq![],ct){Some(raw)=>payload(profile,raw,id,cap),None=>None}
}
// The plaintext never enters the public history. This encoding selects the current public command.
pub open spec fn history(_seen:Seq<a::Event>,cmd:a::Command)->m::History{
    seq![m::Public::Corrupt(cmd.id,cmd.data)]
}
pub open spec fn ordinary<P:Primitives>(profile:Profile,who:nat,id:m::Bytes,cap:u32,
    step:spec_fn(m::Bytes,m::Bytes,Option<m::Bytes>,m::History)->m::Move)->m::Party {
    m::Party{input:id,step:|own:m::Bytes,input:m::Bytes,result:Option<m::Bytes>,h:m::History|
            step(own.skip(32),input,result,h),
        authorize:|own:m::Bytes,expected:m::Bytes,h:m::History|
        (if h.len()==0{None}else{match h.last(){
            m::Public::Corrupt(i,ct) if i==who=>decode::<P>(profile,own.take(32),expected,cap,ct),_=>None}},
         seq![m::Op::Local])}
}
pub struct Seat<P:Primitives>{who:usize,ch:Channel<P>}
impl<P:Primitives> Seat<P>{
    pub closed spec fn owner(&self)->nat{self.who as nat}
    pub closed spec fn channel(&self)->Channel<P>{self.ch}
}
pub fn enroll<P:Primitives>(who:usize,ch:Channel<P>)->(s:Seat<P>)
    requires ch.endpoint()==Endpoint::Client,!ch.failed(),!ch.receive_used(),
    ensures s.owner()==who && s.channel()==ch,
{Seat{who,ch}}
// Install the peer's own receive state at the explicit response-ready handoff.
pub open spec fn installed<P:Primitives>(s:Seat<P>,previous:a::Local)->a::Local{
    a::Local{saved:previous.saved.insert(s.owner(),s.channel().receive_key()+previous.saved[s.owner()]),..previous}
}
pub fn legacy<P:Primitives>(s:Seat<P>,ct:&[u8],id:&[u8;8],cap:u32,plain:&mut[u8])->(out:Option<usize>)
    ensures out matches Some(n) ==> n<=final(plain).len() &&
        decode::<P>(Profile::Legacy,s.channel().receive_key(),id@,cap,ct@)==Some(final(plain)@.take(n as int)),
{
    let mut ch=s.ch;
    proof{ch.packet_operations(ct@,seq![]);}
    let n=match ch.open_once(ct,plain){Ok(n)=>n,Err(_)=>return None};
    if records::validate_response(&plain[..n],id,cap as usize).is_some(){Some(n)}else{None}
}
pub fn padded<P:Primitives>(s:Seat<P>,frame:&[u8],id:&[u8;8],cap:u32,scratch:&mut[u8],outbuf:&mut[u8])->(out:Option<usize>)
    ensures out matches Some(n) ==> n<=final(outbuf).len() &&
        decode::<P>(Profile::Padded,s.channel().receive_key(),id@,cap,frame@.skip(4))==Some(final(outbuf)@.take(n as int)),
{
    let mut ch=s.ch;
    operations::open(&mut ch,&operations::Kind::Response(*id),cap,frame,scratch,outbuf)
}
pub proof fn activation<P:Primitives>(s:Seat<P>,c:a::Config,previous:a::Local,profile:Profile,id:m::Bytes,
    cap:u32,ct:m::Bytes,step:spec_fn(m::Bytes,m::Bytes,Option<m::Bytes>,m::History)->m::Move)
    requires s.channel().receive_key().len()==32,c.parties.corrupt.contains_key(s.owner()),previous.saved.contains_key(s.owner()),
        c.parties.corrupt[s.owner()]==ordinary::<P>(profile,s.owner(),id,cap,step),
        c.encode==(|seen:Seq<a::Event>,cmd:a::Command|history(seen,cmd)),a::mail(previous,s.owner()).len()==0,
    ensures {
        let cmd=a::Command{id:s.owner(),data:ct};let local=installed(s,previous);
        let key=s.channel().receive_key();let h=history(previous.seen,cmd);
        let r=decode::<P>(profile,key,id,cap,ct);let act=step(previous.saved[s.owner()],id,r,h);let result=a::invoke(c,local,cmd);
        &&& result.1==a::Output::Ran(cmd,act.out)
        &&& result.0.saved==previous.saved.insert(s.owner(),act.next) && result.0.inbox==previous.inbox
        &&& result.0.work==previous.work+(c.preparation)(previous.seen,cmd)+seq![m::Op::Local]+act.work
    },
{
    let cmd=a::Command{id:s.owner(),data:ct};
    let state=installed(s,previous).saved[s.owner()];
    assert(state.take(32) =~= s.channel().receive_key());
    assert(state.skip(32) =~= previous.saved[s.owner()]);
    assert(history(previous.seen,cmd).last()==m::Public::Corrupt(s.owner(),ct));
}

// A single call consumes the physical seat. The caller supplies no candidate response.
pub fn returned<P:Primitives>(s:Seat<P>,profile:Profile,frame:&[u8],id:&[u8;8],cap:u32,scratch:&mut[u8],dest:&mut[u8],
    Ghost(c):Ghost<a::Config>,Ghost(previous):Ghost<a::Local>,
    Ghost(step):Ghost<spec_fn(m::Bytes,m::Bytes,Option<m::Bytes>,m::History)->m::Move>)->(out:Option<usize>)
    requires s.channel().receive_key().len()==32,c.parties.corrupt.contains_key(s.owner()),previous.saved.contains_key(s.owner()),
        c.parties.corrupt[s.owner()]==ordinary::<P>(profile,s.owner(),id@,cap,step),
        c.encode==(|seen:Seq<a::Event>,cmd:a::Command|history(seen,cmd)),a::mail(previous,s.owner()).len()==0,
    ensures out matches Some(n) ==> {
        let cmd=a::Command{id:s.owner(),data:frame@.skip(4)};
        let act=step(previous.saved[s.owner()],id@,Some(final(dest)@.take(n as int)),history(previous.seen,cmd));
        let result=a::invoke(c,installed(s,previous),cmd);
        &&& n<=final(dest).len() && records::response_valid(final(dest)@.take(n as int),id@,cap as usize)
        &&& result.1==a::Output::Ran(cmd,act.out) && result.0.saved==previous.saved.insert(s.owner(),act.next)
        &&& result.0.inbox==previous.inbox
    },
{
    if frame.len()<4{return None;}
    proof{activation::<P>(s,c,previous,profile,id@,cap,frame@.skip(4),step);}
    match profile{
        Profile::Padded=>padded(s,frame,id,cap,scratch,dest),
        Profile::Legacy=>{
            if confined_boundary::offer::read_word(frame,0) as usize != frame.len()-4{return None;}
            legacy(s,&frame[4..],id,cap,dest)
        },
    }
}
}
