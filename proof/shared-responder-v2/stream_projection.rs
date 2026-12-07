//! Correspondence from a completed source frame call to the resumable client.
//! At a pending call the action can stop at any transferred prefix.
use crate::{client,offer,policy};
use crate::effects::{self,Call,Calls,ClientCut,Error};
use crate::client_stream_io::{accepted,next,query,valid,Action,E,Phase,Q,StreamView};
use vstd::prelude::*;

verus! {
pub open spec fn request(c:Call)->Q {
    match c {Call::Read(n,_,_)=>Q::Read(n as usize),Call::Write(b,_,_)=>Q::Write(b),Call::Flush(_)=>Q::Flush}
}
pub open spec fn ok(c:Call)->bool {
    match c {Call::Read(_,_,ok)|Call::Write(_,_,ok)|Call::Flush(ok)=>ok}
}
pub open spec fn can_return(v:StreamView,c:Call)->bool {
    &&& valid(v) && !v.active && query(v)==Some(request(c))
    &&& match c {
        Call::Read(n,b,ok)=>n<=usize::MAX && b.len()<=n && (ok==(b.len()==n)),
        Call::Write(req,b,ok)=>b.len()<=req.len() && b==req.take(b.len() as int) && (ok ==> b==req),
        Call::Flush(_)=>true,
    }
}
// v is the state before the call. A cut may be before entry, after entry
// but before any transfer, after any byte, or after all bytes before return.
pub open spec fn exposed(v:StreamView,c:Call,n:nat)->StreamView {
    match c {
        Call::Read(_,b,_)=>StreamView{active:true,input:b.take(n as int),..v},
        Call::Write(_,_,_)=>StreamView{active:true,cursor:n as usize,..v},
        Call::Flush(_)=>StreamView{active:true,..v},
    }
}
pub open spec fn count(c:Call)->nat {
    match c {Call::Read(_,b,_)|Call::Write(_,b,_)=>b.len(),Call::Flush(_)=>0}
}
pub proof fn entry(v:StreamView,c:Call)
    requires can_return(v,c),ensures accepted(v,Action::Enter)==Some(E::Enter(request(c))),
        next(v,Some(E::Enter(request(c))))==exposed(v,c,0),
{
    match c {
        Call::Read(_,b,_)=>{assert(b.take(0) =~= v.input);},
        _=>{},
    }
}
pub proof fn fragment(v:StreamView,c:Call,n:nat,a:Action)
    requires can_return(v,c),n<=count(c),
    ensures ({
        let mid=exposed(v,c,n);
        &&& valid(mid)
        &&& (c matches Call::Read(_,b,_) ==> (a matches Action::Read(chunk) ==> (
            0<chunk.len() && n+chunk.len()<=b.len() && chunk@==b.subrange(n as int,n+chunk.len()) ==> {
                &&& accepted(mid,a)==Some(E::Read(chunk@))
                &&& next(mid,accepted(mid,a))==exposed(v,c,(n+chunk.len()) as nat)
            })))
        &&& (c matches Call::Write(_,b,_) ==> (a matches Action::Write(k) ==> (0<k && n+k<=b.len() ==> {
            &&& accepted(mid,a)==Some(E::Write(b.subrange(n as int,n+k)))
            &&& next(mid,accepted(mid,a))==exposed(v,c,(n+k) as nat)
        })))
    }),
{
    match (c,a) {
        (Call::Read(_,b,_),Action::Read(chunk)) if n+chunk.len()<=b.len() && chunk@==b.subrange(n as int,n+chunk.len())=>{
            assert(b.take(n as int)+chunk@ =~= b.take(n+chunk.len()));
        },
        (Call::Write(req,b,_),Action::Write(k)) if n+k<=b.len()=>{
            assert(req.subrange(n as int,n+k) =~= b.subrange(n as int,n+k));
        },_=>{},
    }
}
pub open spec fn returned(v:StreamView,c:Call)->StreamView {
    next(exposed(v,c,count(c)),Some(E::Return(ok(c))))
}
pub proof fn complete(v:StreamView,c:Call)
    requires can_return(v,c),
    ensures ({let mid=exposed(v,c,count(c));
        &&& accepted(mid,Action::Return(ok(c)))==Some(E::Return(ok(c)))
        &&& next(mid,accepted(mid,Action::Return(ok(c))))==returned(v,c)
    }),
{
    if let Call::Read(_,b,_)=c { assert(b.take(b.len() as int) =~= b); }
}

pub open spec fn run(v:StreamView,ops:Calls)->Option<StreamView>
    decreases ops.len(),
{
    if ops.len()==0 {Some(v)} else {
        let before=run(v,ops.drop_last());
        if before.is_some() && can_return(before.unwrap(),ops.last()) {Some(returned(before.unwrap(),ops.last()))}else{None}
    }
}
proof fn append(v:StreamView,ops:Calls,c:Call)
    ensures run(v,ops.push(c))==match run(v,ops) {
        Some(s) if can_return(s,c)=>Some(returned(s,c)),_=>None,
    },
{
    assert(ops.push(c).drop_last() =~= ops);
}
proof fn encoded(n:u32)
    ensures offer::word(offer::word_bytes(n),0)==n,
{
    let h=offer::word_bytes(n);
    assert(n==((n>>24) as u8 as u32)*16777216u32+((n>>16) as u8 as u32)*65536u32+
                ((n>>8) as u8 as u32)*256u32+(n as u8 as u32)) by(bit_vector);
}
pub open spec fn write_start(v:StreamView,b:Seq<u8>)->bool {
    valid(v) && !v.active && ((v.phase==Phase::ChallengeHeader && b==v.nonce@) || (v.phase==Phase::FirstHeader && b==v.first@))
}
pub proof fn write(v:StreamView,b:Seq<u8>,w:Seq<u8>,r:Result<(),Error>,ops:Calls)
    requires write_start(v,b),effects::writes(b,w,b.len(),r,ops),
    ensures run(v,ops).is_some(),({
        let s=run(v,ops).unwrap();
        &&& valid(s) && !s.active && s.nonce==v.nonce && s.first==v.first && s.capacity==v.capacity
        &&& s.failed_io==(r==Err(Error::Io))
        &&& s.phase==if r.is_err(){Phase::Closed}else if v.phase==Phase::ChallengeHeader{Phase::OfferHeader}else{Phase::SecondHeader}
    }),
{
    let h=offer::word_bytes(b.len() as u32);
    let a=Call::Write(h,h,true);let body=Call::Write(b,b,true);let f=Call::Flush(r.is_ok());
    let empty=Seq::<Call>::empty();
    assert(h.take(4) =~= h);
    assert(b.take(b.len() as int) =~= b);
    if ops.len()==1 {
        append(v,empty,ops[0]); assert(ops =~= empty.push(ops[0]));
    }else{
        append(v,empty,a);
        assert(seq![a] =~= empty.push(a));
        if ops.len()==2 {
            append(v,seq![a],ops[1]);assert(ops =~= seq![a].push(ops[1]));
            assert(w.skip(4) =~= b.take(w.len() as int-4));
        }else{
            append(v,seq![a],body);assert(seq![a,body] =~= seq![a].push(body));
            append(v,seq![a,body],f);assert(ops =~= seq![a,body].push(f));
        }
    }
}
pub open spec fn read_start(v:StreamView,cap:nat,max:nat)->bool {
    valid(v) && !v.active && ((v.phase==Phase::OfferHeader && cap==v.capacity && max==16560) ||
                              (v.phase==Phase::SecondHeader && cap==48 && max==48))
}
pub proof fn read(v:StreamView,w:Seq<u8>,cap:nat,max:nat,r:Result<usize,Error>,ops:Calls)
    requires read_start(v,cap,max),r==effects::read_outcome(w,cap,max),ops==effects::reads(w,cap,max,r),
        w.len()>=4 && 0<offer::word(w,0)<=cap && offer::word(w,0)<=max ==> w.len()<=4+offer::word(w,0),
    ensures run(v,ops).is_some(),({
        let s=run(v,ops).unwrap();
        &&& valid(s) && !s.active && s.nonce==v.nonce && s.first==v.first && s.capacity==v.capacity
        &&& s.failed_io==(r==Err(Error::Io))
        &&& s.phase==if r.is_err(){Phase::Closed}else if v.phase==Phase::OfferHeader{Phase::Approve}
                     else if r==Ok(48usize){Phase::Finish}else{Phase::Closed}
        &&& (s.phase!=Phase::Closed ==> s.input==w.skip(4))
    }),
{
    let a=ops[0];let empty=Seq::<Call>::empty();
    append(v,empty,a); assert(seq![a] =~= empty.push(a));
    if w.len()>=4 {
        let h=w.take(4);
        assert(h.take(4) =~= h);
        assert(offer::word(h,0)==offer::word(w,0));
        if ops.len()==2 {
            let b=w.skip(4);assert(b.take(b.len() as int) =~= b);
            append(v,seq![a],ops[1]);assert(ops =~= seq![a].push(ops[1]));
        }else{assert(ops =~= seq![a]);}
    }else{
        assert(ops =~= seq![a]);assert(w.take(w.len() as int) =~= w);
    }
}
pub proof fn positive_read(v:StreamView,b:Seq<u8>,cap:nat,max:nat)
    requires read_start(v,cap,max),0<b.len()<=cap,b.len()<=max,
    ensures run(v,effects::complete_read(b)).is_some(),({
        let s=run(v,effects::complete_read(b)).unwrap();
        &&& valid(s) && !s.active && !s.failed_io && s.nonce==v.nonce && s.first==v.first && s.capacity==v.capacity
        &&& s.phase==if v.phase==Phase::OfferHeader{Phase::Approve}else if b.len()==48{Phase::Finish}else{Phase::Closed}
        &&& (s.phase!=Phase::Closed ==> s.input==b)
    }),
{
    let w=effects::frame(b);
    encoded(b.len() as u32);
    assert(w.take(4) =~= offer::word_bytes(b.len() as u32));
    assert(w.skip(4) =~= b);
    assert(offer::word(w,0)==offer::word(w.take(4),0));
    assert(effects::reads(w,cap,max,Ok(b.len() as usize)) =~= effects::complete_read(b));
    read(v,w,cap,max,Ok(b.len() as usize),effects::complete_read(b));
}

// Concatenation lets the frame lemmas apply at any socket-local call boundary.
proof fn concatenate(v:StreamView,a:Calls,b:Calls)
    ensures run(v,a+b)==match run(v,a) {Some(s)=>run(s,b),None=>None},
    decreases b.len(),
{
    if b.len()==0 {assert(a+b =~= a);}
    else {
        concatenate(v,a,b.drop_last());
        assert((a+b).drop_last() =~= a+b.drop_last());
        assert((a+b).last()==b.last());
    }
}
pub open spec fn authorize(v:StreamView,first:Option<[u8;48]>)->StreamView {
    if v.phase!=Phase::Approve {v}
    else {
        let approved=StreamView{phase:if first.is_some(){Phase::First}else{Phase::Closed},input:Seq::empty(),..v};
        match first {Some(f)=>StreamView{phase:Phase::FirstHeader,first:f,..approved},None=>approved}
    }
}
pub open spec fn replay(v:StreamView,ops:Calls,first:Option<[u8;48]>,finish_ok:bool)->Option<(Phase,bool)> {
    let k=if ops.len()<5 {ops.len() as int}else{5int};
    match run(v,ops.take(k)) {
        None=>None,
        Some(s)=>match run(authorize(s,first),ops.skip(k)) {
            None=>None,Some(t)=>Some((if t.phase==Phase::Finish {
                if finish_ok {Phase::Connected}else{Phase::Closed}
            }else{t.phase},t.failed_io)),
        },
    }
}
proof fn sent(v:StreamView,b:Seq<u8>)
    requires write_start(v,b),
    ensures run(v,effects::committed(b)).is_some(),({
        let s=run(v,effects::committed(b)).unwrap();
        &&& valid(s) && !s.active && s.nonce==v.nonce && s.first==v.first && s.capacity==v.capacity
        &&& s.phase==if v.phase==Phase::ChallengeHeader{Phase::OfferHeader}else{Phase::SecondHeader}
    }),
{
    write(v,b,effects::frame(b),Ok(()),effects::committed(b));
}
proof fn read_offer(v:StreamView,b:Seq<u8>)
    requires valid(v),v.phase==Phase::ChallengeHeader,!v.active,0<b.len()<=v.capacity,b.len()<=16560,
    ensures ({
        let s=run(v,effects::committed(v.nonce@)+effects::complete_read(b));
        &&& s.is_some() && valid(s.unwrap()) && !s.unwrap().active && s.unwrap().phase==Phase::Approve
        &&& s.unwrap().input==b && s.unwrap().nonce==v.nonce && s.unwrap().capacity==v.capacity
    }),
{
    let ch=effects::committed(v.nonce@);
    sent(v,v.nonce@);
    positive_read(run(v,ch).unwrap(),b,v.capacity as nat,16560);
    concatenate(v,ch,effects::complete_read(b));
}
proof fn short_trace(v:StreamView,ops:Calls,first:Option<[u8;48]>,ok:bool)
    requires ops.len()<=5,run(v,ops).is_some(),authorize(run(v,ops).unwrap(),first).phase==Phase::Closed,
    ensures replay(v,ops,first,ok)==Some((Phase::Closed,authorize(run(v,ops).unwrap(),first).failed_io)),
{
    assert(ops.take(ops.len() as int) =~= ops);
    assert(ops.skip(ops.len() as int) =~= Seq::<Call>::empty());
}

proof fn packet_suffix(prefix:Calls,packet:Calls,ops:Calls)
    requires prefix.len()==5,packet.len()==3,ops.len()>=8,ops.take(8)==prefix+packet,
    ensures ops.take(5)==prefix,ops.skip(5)==packet+ops.skip(8),
{
    let tail=ops.skip(8);
    assert(ops =~= (prefix+packet)+tail);
    assert(((prefix+packet)+tail).take(5) =~= prefix);
    assert(((prefix+packet)+tail).skip(5) =~= packet+tail);
}
pub open spec fn socket_result(end:Option<Error>)->Option<(Phase,bool)> {
    Some((if end.is_none(){Phase::Connected}else{Phase::Closed},end==Some(Error::Io)))
}

// The calls originate in effects::connect. Supply the matching first-flight
// bytes (or refusal) and terminal Noise decision at the two internal cuts.
pub proof fn source_replay<P:client::Primitives>(p:policy::Policy,nonce:&[u8;32],v:StreamView,
    first:Option<[u8;48]>,end:Option<Error>,ops:Calls,cut:ClientCut)
    requires valid(v),v.phase==Phase::ChallengeHeader,!v.active,v.nonce==*nonce,
        effects::client_cut::<P>(p,nonce,v.capacity as nat,match first{Some(f)=>Some(f@),None=>None},end,ops,cut),
    ensures replay(v,ops,first,end.is_none())==socket_result(end),
{
    hide(effects::approved_flight);hide(can_return);hide(returned);
    let expected=socket_result(end);
    let cap=v.capacity as nat;
    let ch=effects::committed(nonce@);
    match cut {
        ClientCut::Challenge(w)=>{
            write(v,nonce@,w,Err(Error::Io),ops);
            short_trace(v,ops,first,false);
            assert(replay(v,ops,first,end.is_none())==expected);
        },
        ClientCut::Offer(w)=>{
            sent(v,nonce@);
            let s=run(v,ch).unwrap();let left=ops.skip(3);
            read(s,w,cap,16560,effects::read_outcome(w,cap,16560),left);
            assert(ops =~= ch+left);concatenate(v,ch,left);
            short_trace(v,ops,first,false);
            assert(replay(v,ops,first,end.is_none())==expected);
        },
        ClientCut::Approval(b)=>{
            read_offer(v,b);
            short_trace(v,ops,first,false);
            assert(replay(v,ops,first,end.is_none())==expected);
        },
        ClientCut::First(b,w)|ClientCut::Second(b,w)|ClientCut::Finish(b,w)=>{
            read_offer(v,b);
            let prefix=ch+effects::complete_read(b);
            let f=first.unwrap();
            let s=authorize(run(v,prefix).unwrap(),first);
            let packet=effects::committed(f@);
            match cut {
                ClientCut::First(_,_)=>{
                    let partial=ops.skip(5);
                    write(s,f@,w,Err(Error::Io),partial);
                    assert(replay(v,ops,first,end.is_none())==expected);
                },
                ClientCut::Second(_,_)=>{
                    let partial=ops.skip(8);
                    sent(s,f@);let t=run(s,packet).unwrap();
                    read(t,w,48,48,effects::read_outcome(w,48,48),partial);
                    packet_suffix(prefix,packet,ops);
                    concatenate(s,packet,partial);
                    assert(replay(v,ops,first,end.is_none())==expected);
                },
                _=>{
                    sent(s,f@);let t=run(s,packet).unwrap();
                    positive_read(t,w,48,48);
                    assert(ops.take(5) =~= prefix);assert(ops.skip(5) =~= packet+effects::complete_read(w));
                    concatenate(s,packet,effects::complete_read(w));
                    assert(replay(v,ops,first,end.is_none())==expected);
                },
            }
        },
    }
}
}
