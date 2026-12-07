//! Actual application-network effects. The primitive writes only the supplied
//! bytes (possibly a prefix on failure); protocol decisions stay in checked code.
use vstd::prelude::*;
use crate::{composition::{self,Failure,Handler,Transport},offer,server,client,policy,Gate};
#[cfg(verus_keep_ghost)]
use crate::handshake;
use crate::handshake::Crypto;

verus! {
#[derive(Debug,PartialEq,Eq)]
pub enum Error { Io, Protocol, Channel(Failure) }

/// Application-byte I/O. Read/flush have no application write side effect.
/// Write failures may expose a prefix, so no atomic-write assumption is made.
pub trait Io {
    spec fn observed(&self)->Seq<u8>;
    spec fn received(&self)->Seq<u8>;
    fn read_exact(&mut self,bytes:&mut[u8])->(ok:bool)
        ensures final(bytes)@.len()==old(bytes)@.len(),final(self).observed()==old(self).observed(),
            exists|n:int| 0<=n<=final(bytes)@.len() && (ok <==> n==final(bytes)@.len())
                && final(self).received()==old(self).received()+final(bytes)@.take(n),
    ;
    fn write_all(&mut self,bytes:&[u8])->(ok:bool)
        ensures final(self).received()==old(self).received(),
            exists|n:int| 0<=n<=bytes@.len() && final(self).observed()==old(self).observed()+bytes@.take(n),
            ok ==> final(self).observed()==old(self).observed()+bytes@,
    ;
    fn flush(&mut self)->(ok:bool)
        ensures final(self).observed()==old(self).observed(),final(self).received()==old(self).received(),
    ;
}

#[derive(Clone,Copy,PartialEq,Eq)]
pub enum PublicKind { Challenge, Offer, Handshake, Receipt }

/// These are proof descriptors of the actual arguments to network writes.
/// Encrypted records carry the real pre-encryption primitive state, not a flag.
pub enum Emission<T:Transport> {
    Public {kind:PublicKind,bytes:Seq<u8>},
    Encrypted {before:T,ciphertext:Seq<u8>,plaintext:Seq<u8>},
}
impl<T:Transport> Emission<T> {
    pub open spec fn bytes(self)->Seq<u8> {
        match self { Self::Public{kind,bytes}=>bytes,Self::Encrypted{before,ciphertext,plaintext}=>ciphertext }
    }
    pub open spec fn permitted(self)->bool {
        match self {
            Self::Public{kind,bytes}=>match kind {
                PublicKind::Challenge|PublicKind::Receipt=>bytes.len()==32,
                PublicKind::Offer=>offer::valid(bytes),PublicKind::Handshake=>bytes.len()==48,
            },
            Self::Encrypted{before,ciphertext,plaintext}=>before.outgoing(ciphertext,plaintext),
        }
    }
}

pub open spec fn prefix(left:Seq<u8>,right:Seq<u8>)->bool {
    left.len()<=right.len() && right.take(left.len() as int)==left
}
pub open spec fn frame(bytes:Seq<u8>)->Seq<u8> { offer::word_bytes(bytes.len() as u32)+bytes }
pub open spec fn framed<T:Transport>(events:Seq<Emission<T>>)->Seq<u8>
    decreases events.len(),
{
    if events.len()==0 { Seq::empty() }
    else { framed(events.drop_last())+frame(events.last().bytes()) }
}
pub open spec fn permitted_trace<T:Transport>(events:Seq<Emission<T>>)->bool {
    forall|i:int| 0<=i<events.len() ==> #[trigger] events[i].permitted()
}
pub open spec fn extension(before:Seq<u8>,after:Seq<u8>,bytes:Seq<u8>)->bool {
    exists|n:int| 0<=n<=bytes.len() && after==before+bytes.take(n)
}
pub open spec fn trace_of<T:Transport>(before:Seq<u8>,after:Seq<u8>,events:Seq<Emission<T>>)->bool {
    extension(before,after,framed(events))
}

pub struct Report<R,T:Transport> { pub result:R,pub events:Ghost<Seq<Emission<T>>> }

/// Exact bytes consumed by this frame read. A complete rejected header consumes
/// no payload. A short body consumes precisely the prefix left in the caller's slice.
pub open spec fn frame_read(result:Result<usize,Error>,wire:Seq<u8>,buffer:Seq<u8>,maximum:usize)->bool {
    match result {
        Ok(n)=>0<n<=maximum && n<=buffer.len() && wire==frame(buffer.take(n as int)),
        Err(Error::Protocol)=>wire.len()==4 && {
            let n=offer::word(wire,0); n==0 || n>maximum || n>buffer.len()
        },
        Err(Error::Io)=>wire.len()<4 || {
            let n=offer::word(wire,0);
            &&& 4<=wire.len()<4+n && 0<n<=maximum && n<=buffer.len()
            &&& wire.skip(4)==buffer.take(wire.len() as int-4)
        },
        _=>false,
    }
}

pub fn read_frame<I:Io>(io:&mut I,bytes:&mut[u8],maximum:usize)->(result:Result<usize,Error>)
    ensures final(io).observed()==old(io).observed(),final(bytes)@.len()==old(bytes)@.len(),
        match result { Ok(n)=>0<n<=maximum && n<=final(bytes)@.len(),Err(_)=>true },
        exists|wire:Seq<u8>| final(io).received()==old(io).received()+wire
            && frame_read(result,wire,final(bytes)@,maximum),
{
    let ghost start=io.received();
    let mut header=[0u8;4];
    if !io.read_exact(&mut header) {
        proof {
            let k=choose|k:int| 0<=k<4 && io.received()==start+header@.take(k);
            assert(frame_read(Err(Error::Io),header@.take(k),bytes@,maximum));
        }
        return Err(Error::Io);
    }
    proof { assert(header@.take(4) =~= header@); }
    let n=offer::read_word(&header,0) as usize;
    if n==0 || n>maximum || n>bytes.len() { return Err(Error::Protocol); }
    let ok=io.read_exact(&mut bytes[..n]);
    proof {
        let k=choose|k:int| 0<=k<=n && (ok <==> k==n)
            && io.received()==(start+header@)+bytes@.take(n as int).take(k);
        let wire=header@+bytes@.take(k);
        assert(bytes@.take(n as int).take(k) =~= bytes@.take(k));
        assert(io.received() =~= start+wire);
        assert(wire.skip(4) =~= bytes@.take(k));
        assert(offer::word(wire,0)==n);
        offer::canonical_word(header@,n as u32);
        if ok { assert(frame_read(Ok(n),wire,bytes@,maximum)); }
        else { assert(frame_read(Err(Error::Io),wire,bytes@,maximum)); }
    }
    if !ok { return Err(Error::Io); }
    Ok(n)
}

pub fn write_frame<I:Io>(io:&mut I,bytes:&[u8],maximum:usize)->(result:Result<(),Error>)
    ensures final(io).received()==old(io).received(),
        extension(old(io).observed(),final(io).observed(),frame(bytes@)),
        result is Ok ==> final(io).observed()==old(io).observed()+frame(bytes@),
{
    let ghost before=io.observed();
    let ghost full=frame(bytes@);
    proof { assert(full.take(0) =~= Seq::<u8>::empty()); }
    if bytes.len()==0 || bytes.len()>maximum || bytes.len()>u32::MAX as usize { return Err(Error::Protocol); }
    let mut header=[0u8;4];
    offer::write_word(&mut header,0,bytes.len() as u32);
    proof { assert(header@.subrange(0,4) =~= header@); }
    if !io.write_all(&header) {
        proof {
            let n=choose|n:int| 0<=n<=header@.len() && io.observed()==before+header@.take(n);
            assert(full.take(n) =~= header@.take(n));
            assert(io.observed()==before+full.take(n));
        }
        return Err(Error::Io);
    }
    let ghost before_body=io.observed();
    let body_ok=io.write_all(bytes);
    proof {
        let n=choose|n:int| 0<=n<=bytes@.len() && io.observed()==before_body+bytes@.take(n);
        assert(full.take(4+n) =~= header@+bytes@.take(n));
        assert(before_body+bytes@.take(n) =~= before+(header@+bytes@.take(n)));
        assert(extension(before,io.observed(),full));
    }
    if !body_ok { return Err(Error::Io); }
    if !io.flush() { return Err(Error::Io); }
    Ok(())
}

/// Append one approved attempted write. The partial-write result is retained in
/// the observed trace even when I/O fails midway through its frame.
fn emit<I:Io,T:Transport>(io:&mut I,bytes:&[u8],maximum:usize,
    Ghost(event):Ghost<Emission<T>>,Ghost(prior):Ghost<Seq<Emission<T>>>,Ghost(base):Ghost<Seq<u8>>) -> (report:Report<Result<(),Error>,T>)
    requires event.bytes()==bytes@,event.permitted(),permitted_trace(prior),
        old(io).observed()==base+framed(prior),
    ensures report.events@==prior.push(event),permitted_trace(report.events@),final(io).received()==old(io).received(),
        trace_of(base,final(io).observed(),report.events@),
        report.result is Ok ==> final(io).observed()==base+framed(report.events@),
        extension(old(io).observed(),final(io).observed(),frame(event.bytes())),
        report.result is Ok ==> final(io).observed()==old(io).observed()+frame(event.bytes()),
{
    let ghost middle=io.observed();
    let result=write_frame(io,bytes,maximum);
    proof { append_trace(base,middle,io.observed(),prior,event); }
    Report {result,events:Ghost(prior.push(event))}
}

pub proof fn append_trace<T:Transport>(base:Seq<u8>,middle:Seq<u8>,after:Seq<u8>,
    prior:Seq<Emission<T>>,event:Emission<T>)
    requires middle==base+framed(prior),extension(middle,after,frame(event.bytes())),
    ensures trace_of(base,after,prior.push(event)),
        after==middle+frame(event.bytes()) ==> after==base+framed(prior.push(event)),
{
    assert(prior.push(event).drop_last() =~= prior);
    assert(prior.push(event).last()==event);
    let n=choose|n:int| 0<=n<=frame(event.bytes()).len() && after==middle+frame(event.bytes()).take(n);
    assert(framed(prior.push(event)).take(framed(prior).len() as int+n) =~= framed(prior)+frame(event.bytes()).take(n));
    assert(middle+frame(event.bytes()).take(n) =~= base+(framed(prior)+frame(event.bytes()).take(n)));
    assert(after==base+framed(prior.push(event)).take(framed(prior).len() as int+n));
}

pub type ServerTransport<P> = <<P as server::Primitives>::Handshake as Crypto>::Transport;

pub open spec fn server_offer_origin<P:server::Primitives>(bytes:Seq<u8>,deployment:&[[u8;32];4],
    request:u32,response:u32)->bool {
    exists|challenge:[u8;32],started:server::Started<P::Handshake>|
        server::bound::<P>(started,&challenge,deployment,request,response) && started.encoded(bytes)
}

/// The same production server sequence performs every stream write. Only the
/// checked public offer, the actual Noise second message, and the actual output
/// of `composition::serve` can reach the writer. Errors retain partial writes.
pub open spec fn server_handshake_origin<P:server::Primitives>(offer_bytes:Seq<u8>,second:Seq<u8>,
    transport:ServerTransport<P>,deployment:&[[u8;32];4],request:u32,response:u32)->bool {
    exists|challenge:[u8;32],started:server::Started<P::Handshake>|
        server::bound::<P>(started,&challenge,deployment,request,response) && started.encoded(offer_bytes)
        && transport.session()==started.session() && transport.endpoint()==handshake::Endpoint::Server
        && transport.transcript().len()==2 && transport.transcript()[1]==second
}

pub open spec fn final_input_path(start:Seq<u8>,challenge:Seq<u8>,first:Seq<u8>,request:Seq<u8>,receipt:Seq<u8>)->Seq<u8> {
    (((start+frame(challenge))+frame(first))+frame(request))+frame(receipt)
}

pub fn serve<I:Io,P:server::Primitives,H:Handler>(io:&mut I,primitives:&mut P,handler:&mut H,
    deployment:&[[u8;32];4],maximum_request:u32,maximum_response:u32,
    offer_buffer:&mut[u8],incoming:&mut[u8],request:&mut[u8],response:&mut[u8],encrypted:&mut[u8])
    ->(report:Report<Result<(),Error>,ServerTransport<P>>)
    requires old(handler).ready(),
    ensures final(handler).ready(),permitted_trace(report.events@),
        old(handler).calls().len()<=final(handler).calls().len()<=old(handler).calls().len()+1,
        report.result is Ok ==> report.events@.len()==3 && report.events@[2] is Encrypted
            && exists|challenge:[u8;32],started:server::Started<P::Handshake>,n:int| ({
                let t=report.events@[2]->Encrypted_before;
                &&& 25<=n<=final(incoming)@.len()
                &&& #[trigger] server::bound::<P>(started,&challenge,deployment,maximum_request,maximum_response)
                &&& started.encoded(report.events@[0].bytes()) && started.session()==t.session()
                &&& t.transcript().len()==2 && t.transcript()[1]==report.events@[1].bytes()
                &&& final(io).received()==final_input_path(old(io).received(),challenge@,t.transcript()[0],
                    #[trigger] final(incoming)@.take(n),P::digest(report.events@[2].bytes())@)
                &&& exists|accepted:Seq<u8>,produced:Seq<u8>,completion:crate::Completion|
                    t.incoming(final(incoming)@.take(n))==Some(accepted)
                    && crate::records::request_valid(accepted,maximum_request as usize)
                    && final(handler).calls()==old(handler).calls().push((accepted.skip(9),produced,completion))
                    && old(handler).allowed(accepted.skip(9),produced,completion)
                    && composition::response_for(accepted,produced,completion,report.events@[2]->Encrypted_plaintext,
                        maximum_response as usize)
            }),
        trace_of(old(io).observed(),final(io).observed(),report.events@),report.events@.len()<=3,
        report.events@.len()>0 ==> report.events@[0] is Public && report.events@[0]->Public_kind==PublicKind::Offer,
        report.events@.len()>1 ==> report.events@[1] is Public && report.events@[1]->Public_kind==PublicKind::Handshake,
        report.events@.len()>0 ==> server_offer_origin::<P>(report.events@[0].bytes(),deployment,maximum_request,maximum_response),
        report.events@.len()>1 ==> exists|transport:ServerTransport<P>|
            server_handshake_origin::<P>(report.events@[0].bytes(),report.events@[1].bytes(),transport,
                deployment,maximum_request,maximum_response),
        report.events@.len()>2 ==> report.events@[2] is Encrypted &&
            server_handshake_origin::<P>(report.events@[0].bytes(),report.events@[1].bytes(),
                report.events@[2]->Encrypted_before,deployment,maximum_request,maximum_response),
        forall|i:int| 0<=i<report.events@.len() && report.events@[i] is Encrypted ==>
            exists|n:int,accepted:Seq<u8>,produced:Seq<u8>,completion:crate::Completion|
                25<=n<=final(incoming)@.len()
                && report.events@[i]->Encrypted_before.incoming(final(incoming)@.take(n))==Some(accepted)
                && crate::records::request_valid(accepted,maximum_request as usize)
                && final(handler).calls()==old(handler).calls().push((accepted.subrange(9,accepted.len() as int),produced,completion))
                && old(handler).allowed(accepted.subrange(9,accepted.len() as int),produced,completion)
                && composition::response_for(accepted,produced,completion,report.events@[i]->Encrypted_plaintext,
                    maximum_response as usize),
{
    let ghost base=io.observed();
    let ghost events=Seq::<Emission<ServerTransport<P>>>::empty();
    proof { assert(framed(events)==Seq::<u8>::empty()); assert(framed(events).take(0) =~= Seq::<u8>::empty()); assert(base==base+framed(events).take(0)); assert(trace_of(base,base,events)); }
    if maximum_request>61440 || maximum_response>61440 || offer_buffer.len()<176+16384
        || incoming.len()<61440+26 || request.len()<maximum_request as usize+9
        || response.len()!=maximum_response as usize+10 || encrypted.len()!=maximum_response as usize+26 {
        return Report {result:Err(Error::Protocol),events:Ghost(events)};
    }
    let mut challenge=[0u8;32];
    match read_frame(io,&mut challenge,32) { Ok(32)=>{},Ok(_)=>return Report {result:Err(Error::Protocol),events:Ghost(events)},
        Err(e)=>return Report {result:Err(e),events:Ghost(events)} }
    let started=match server::start(primitives,&challenge,deployment,maximum_request,maximum_response) {
        Some(s)=>s,None=>return Report {result:Err(Error::Protocol),events:Ghost(events)},
    };
    let ghost offered=started;
    let offer_length=started.offer_length();
    let _encoded=started.encode(&mut offer_buffer[..offer_length]);
    assert(_encoded);
    let ghost offer_bytes=offer_buffer@.take(offer_length as int);
    proof { assert(server_offer_origin::<P>(offer_bytes,deployment,maximum_request,maximum_response)); }
    let emitted=emit::<I,ServerTransport<P>>(io,&offer_buffer[..offer_length],176+16384,
        Ghost(Emission::Public {kind:PublicKind::Offer,bytes:offer_bytes}),Ghost(events),Ghost(base));
    let ghost events=emitted.events@;
    if let Err(e)=emitted.result { return Report {result:Err(e),events:Ghost(events)}; }
    let mut first=[0u8;48];
    let first_len=match read_frame(io,&mut first,48) { Ok(n)=>n,Err(e)=>return Report {result:Err(e),events:Ghost(events)} };
    let mut second=[0u8;48];
    let (mut transport,request_limit,response_limit)=match started.finish(&first[..first_len],&mut second) {
        Some(v)=>v,None=>return Report {result:Err(Error::Protocol),events:Ghost(events)},
    };
    proof { assert(server_handshake_origin::<P>(offer_bytes,second@,transport,deployment,maximum_request,maximum_response)); }
    let emitted=emit::<I,ServerTransport<P>>(io,&second,48,Ghost(Emission::Public {kind:PublicKind::Handshake,bytes:second@}),Ghost(events),Ghost(base));
    let ghost events=emitted.events@;
    proof {
        assert(server_handshake_origin::<P>(events[0].bytes(),events[1].bytes(),transport,deployment,maximum_request,maximum_response));
        assert(exists|t:ServerTransport<P>| server_handshake_origin::<P>(events[0].bytes(),events[1].bytes(),t,deployment,maximum_request,maximum_response));
    }
    if let Err(e)=emitted.result { return Report {result:Err(e),events:Ghost(events)}; }
    let count=match read_frame(io,incoming,61440+26) { Ok(n)=>n,Err(e)=>return Report {result:Err(e),events:Ghost(events)} };
    if count<25 || count>maximum_request as usize+25 { return Report {result:Err(Error::Protocol),events:Ghost(events)}; }
    let ghost before=transport;
    let mut gate=Gate::new();
    let n=match composition::serve(&mut gate,&mut transport,handler,&incoming[..count],&mut request[..count-16],
        response,encrypted,request_limit as usize,response_limit as usize) {
        Ok(n)=>n,Err(e)=>return Report {result:Err(Error::Channel(e)),events:Ghost(events)},
    };
    let ghost ciphertext=encrypted@.take(n as int);
    let ghost plaintext=response@.take(n as int-16);
    proof {
        let (accepted,produced,completion)=choose|accepted:Seq<u8>,produced:Seq<u8>,completion:crate::Completion|
            before.incoming(incoming@.take(count as int))==Some(accepted)
            && crate::records::request_valid(accepted,maximum_request as usize)
            && handler.calls()==old(handler).calls().push((accepted.subrange(9,accepted.len() as int),produced,completion))
            && old(handler).allowed(accepted.subrange(9,accepted.len() as int),produced,completion)
            && transport.sent()==before.sent().push(plaintext)
            && composition::response_for(accepted,produced,completion,plaintext,maximum_response as usize);
        assert(25<=count<=incoming@.len());
    }
    let emitted=emit::<I,ServerTransport<P>>(io,&encrypted[..n],61440+26,
        Ghost(Emission::Encrypted {before,ciphertext,plaintext}),Ghost(events),Ghost(base));
    let ghost events=emitted.events@;
    proof {
        assert(server_handshake_origin::<P>(events[0].bytes(),events[1].bytes(),before,deployment,maximum_request,maximum_response));
        assert(exists|t:ServerTransport<P>| server_handshake_origin::<P>(events[0].bytes(),events[1].bytes(),t,deployment,maximum_request,maximum_response));
    }
    if let Err(e)=emitted.result { return Report {result:Err(e),events:Ghost(events)}; }
    let mut receipt=[0u8;32];
    let received=match read_frame(io,&mut receipt,32) { Ok(n)=>n,Err(e)=>return Report {result:Err(e),events:Ghost(events)} };
    let digest=P::sha256(&encrypted[..n]);
    if received!=32 || !crate::same_digest(&receipt,&digest) { return Report {result:Err(Error::Protocol),events:Ghost(events)}; }
    proof {
        assert(receipt@.take(32) =~= receipt@);
        assert(first@.take(first_len as int) =~= before.transcript()[0]);
        assert(server::bound::<P>(offered,&challenge,deployment,maximum_request,maximum_response));
        assert(final_input_path(old(io).received(),challenge@,before.transcript()[0],
            incoming@.take(count as int),digest@)==io.received());
    }
    Report {result:Ok(()),events:Ghost(events)}
}


pub type ClientTransport<P> = <<P as client::Primitives>::Handshake as Crypto>::Transport;

/// Public handshake writes are exactly this generated challenge and the first
/// Noise message returned by actual policy approval. No application plaintext
/// is an input to this phase.
pub fn connect<I:Io,P:client::Primitives>(io:&mut I,primitives:&mut P,expected:policy::Policy,
    nonce:&[u8;32],offer_buffer:&mut[u8])
    ->(report:Report<Result<client::Established<ClientTransport<P>>,Error>,ClientTransport<P>>)
    ensures permitted_trace(report.events@),trace_of(old(io).observed(),final(io).observed(),report.events@),
        1<=report.events@.len()<=2,report.events@[0].bytes()==nonce@,
        report.events@[0] is Public,report.events@[0]->Public_kind==PublicKind::Challenge,
        report.events@.len()==2 ==> report.events@[1] is Public && report.events@[1]->Public_kind==PublicKind::Handshake,
        report.events@.len()==2 ==> exists|encoded:Seq<u8>,accepted:client::Accepted<P::Handshake>|
            client::accepted::<P>(expected,encoded,nonce,accepted,report.events@[1].bytes()),
        match report.result { Ok(c)=>c.valid() && exists|encoded:Seq<u8>|
            client::approval_matches::<P>(expected,encoded,nonce,c.approval()),Err(_)=>true },
        match report.result { Ok(c)=>exists|n:int| 176<=n<=final(offer_buffer)@.len()
            && client::approval_matches::<P>(expected,#[trigger] final(offer_buffer)@.take(n),nonce,c.approval())
            && c.transport().transcript().len()==2
            && final(io).received()==(old(io).received()+frame(final(offer_buffer)@.take(n)))+frame(c.transport().transcript()[1]),
            Err(_)=>true },
{
    let ghost base=io.observed();
    let ghost events=Seq::<Emission<ClientTransport<P>>>::empty();
    let emitted=emit::<I,ClientTransport<P>>(io,nonce,32,Ghost(Emission::Public {kind:PublicKind::Challenge,bytes:nonce@}),Ghost(events),Ghost(base));
    let ghost events=emitted.events@;
    if let Err(e)=emitted.result { return Report {result:Err(e),events:Ghost(events)}; }
    let length=match read_frame(io,offer_buffer,176+16384) { Ok(n)=>n,Err(e)=>return Report {result:Err(e),events:Ghost(events)} };
    let ghost encoded=offer_buffer@.take(length as int);
    let mut first=[0u8;48];
    let accepted=match client::approve(primitives,expected,nonce,&offer_buffer[..length],&mut first) {
        Some(a)=>a,None=>return Report {result:Err(Error::Protocol),events:Ghost(events)},
    };
    proof { client::accepted_binding::<P>(expected,encoded,nonce,accepted,first@); }
    let emitted=emit::<I,ClientTransport<P>>(io,&first,48,Ghost(Emission::Public {kind:PublicKind::Handshake,bytes:first@}),Ghost(events),Ghost(base));
    let ghost events=emitted.events@;
    if let Err(e)=emitted.result { return Report {result:Err(e),events:Ghost(events)}; }
    let mut second=[0u8;48];
    let length=match read_frame(io,&mut second,48) { Ok(n)=>n,Err(e)=>return Report {result:Err(e),events:Ghost(events)} };
    match accepted.finish(&second[..length]) {
        Some(c)=>Report {result:Ok(c),events:Ghost(events)},
        None=>Report {result:Err(Error::Protocol),events:Ghost(events)},
    }
}

pub trait Hash {
    spec fn digest(bytes:Seq<u8>)->[u8;32];
    fn sha256(bytes:&[u8])->(digest:[u8;32])
        ensures digest==Self::digest(bytes@),
    ;
}

/// Encrypt before the first application write; after an authenticated response,
/// send only its ciphertext digest as the public delivery receipt. No plaintext
/// response buffer or caller request body is ever passed to the network writer.
pub fn request<I:Io,T:Transport,D:Hash>(io:&mut I,session:client::Established<T>,id:&[u8;8],body:&[u8],
    record:&mut[u8],encrypted:&mut[u8],incoming:&mut[u8],plaintext:&mut[u8])
    ->(report:Report<Result<(u8,usize),Error>,T>)
    requires session.valid(),
    ensures permitted_trace(report.events@),trace_of(old(io).observed(),final(io).observed(),report.events@),
        report.events@.len()<=2,
        report.events@.len()>0 ==> report.events@[0] is Encrypted
            && report.events@[0]->Encrypted_before==session.transport()
            && crate::records::request_valid(report.events@[0]->Encrypted_plaintext,session.approval().max_request as usize)
            && report.events@[0]->Encrypted_plaintext.subrange(1,9)==id@
            && report.events@[0]->Encrypted_plaintext.subrange(9,report.events@[0]->Encrypted_plaintext.len() as int)==body@,
        report.events@.len()==2 ==> report.events@[1] is Public
            && report.events@[1]->Public_kind==PublicKind::Receipt
            && final(io).observed().len() >= old(io).observed().len()+frame(report.events@[0].bytes()).len()
            && exists|n:int,before:T| 26<=n<=final(incoming)@.len()
                && final(io).received()==old(io).received()+frame(final(incoming)@.take(n))
                && before.session()==session.transport().session()
                && before.transcript()==session.transport().transcript()
                && before.incoming(final(incoming)@.take(n))==Some(final(plaintext)@.take(n-16))
                && crate::records::response_valid(final(plaintext)@.take(n-16),id@,session.approval().max_response as usize)
                && report.events@[1].bytes()==D::digest(final(incoming)@.take(n))@,
        match report.result { Ok((code,n))=>10<=n<=final(plaintext).len()
            && crate::records::response_valid(final(plaintext)@.take(n as int),id@,session.approval().max_response as usize)
            && code==final(plaintext)@[9],Err(_)=>true },
{
    let ghost base=io.observed();
    let ghost events=Seq::<Emission<T>>::empty();
    proof { assert(framed(events)==Seq::<u8>::empty()); assert(framed(events).take(0) =~= Seq::<u8>::empty());
        assert(base==base+framed(events).take(0)); assert(trace_of(base,base,events)); }
    let (_maximum_request,maximum_response)=session.limits();
    if body.len()>61440 || record.len()!=body.len()+9 || encrypted.len()!=body.len()+25
        || incoming.len()<61440+26 || plaintext.len()<maximum_response as usize+10 {
        return Report {result:Err(Error::Protocol),events:Ghost(events)};
    }
    let ghost before=session.transport();
    let (awaiting,n)=match session.request(id,body,record,encrypted) {
        Ok(v)=>v,Err(e)=>return Report {result:Err(Error::Channel(e)),events:Ghost(events)},
    };
    let emitted=emit::<I,T>(io,&encrypted[..n],61440+26,
        Ghost(Emission::Encrypted {before,ciphertext:encrypted@.take(n as int),plaintext:record@}),Ghost(events),Ghost(base));
    let ghost events=emitted.events@;
    if let Err(e)=emitted.result { return Report {result:Err(e),events:Ghost(events)}; }
    let n=match read_frame(io,incoming,61440+26) { Ok(n)=>n,Err(e)=>return Report {result:Err(e),events:Ghost(events)} };
    if n<26 || n>maximum_response as usize+26 { return Report {result:Err(Error::Protocol),events:Ghost(events)}; }
    let ghost response_state=awaiting.transport();
    let code=match awaiting.finish(&incoming[..n],&mut plaintext[..n-16]) {
        Ok(c)=>c,Err(e)=>return Report {result:Err(Error::Channel(e)),events:Ghost(events)},
    };
    let digest=D::sha256(&incoming[..n]);
    let emitted=emit::<I,T>(io,&digest,32,Ghost(Emission::Public {kind:PublicKind::Receipt,bytes:digest@}),Ghost(events),Ghost(base));
    let ghost events=emitted.events@;
    if let Err(e)=emitted.result { return Report {result:Err(e),events:Ghost(events)}; }
    Report {result:Ok((code,n-16)),events:Ghost(events)}
}

}
