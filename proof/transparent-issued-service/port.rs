// This module is staged below bridge to operate on the previously issued private server.

use crate::{composition::{self,Handler},effects::{self,Io},Gate};

verus! {
pub struct Local<S,I:Io,H:Handler> {id:usize,state:S,io:I,handler:H}
pub struct Grant<S,I:Io,H:Handler> {local:Local<S,I,H>}
pub struct Closed<I:Io,H:Handler> {id:usize,io:I,handler:H}
impl<S,I:Io,H:Handler> Local<S,I,H> {
    pub closed spec fn owner(&self)->usize {self.id}
    pub fn locator(&self)->(id:usize) ensures id==self.owner(),{self.id}
    pub closed spec fn state(&self)->S {self.state}
    pub closed spec fn input(&self)->Seq<u8> {self.io.received()}
    pub closed spec fn output(&self)->Seq<u8> {self.io.observed()}
    pub closed spec fn handler(&self)->H {self.handler}
}
impl<S,I:Io,H:Handler> Grant<S,I,H> {
    pub closed spec fn source(&self)->Local<S,I,H> {self.local}
}
impl<I:Io,H:Handler> Closed<I,H> {
    pub closed spec fn owner(&self)->usize {self.id}
    pub closed spec fn input(&self)->Seq<u8> {self.io.received()}
    pub closed spec fn output(&self)->Seq<u8> {self.io.observed()}
    pub closed spec fn handler(&self)->H {self.handler}
}

pub enum Poll<S,I:Io,H:Handler> {Other(Local<S,I,H>),Stopped(Closed<I,H>),Ready(Grant<S,I,H>)}
// The one public scheduling decision is identical for every provider and every stage.
// A foreign command returns the very same endpoint; stopping consumes all capabilities.
pub fn poll<S,I:Io,H:Handler>(s:Local<S,I,H>,address:usize,stop:bool)->(r:Poll<S,I,H>)
    ensures match r {
        Poll::Other(p)=>address!=s.owner() && p==s,
        Poll::Stopped(p)=>address==s.owner() && stop && p.owner()==s.owner() && p.input()==s.input()
            && p.output()==s.output() && p.handler()==s.handler(),
        Poll::Ready(g)=>address==s.owner() && !stop && g.source()==s,
    },
{
    if address!=s.id {return Poll::Other(s);}
    if stop {return Poll::Stopped(Closed{id:s.id,io:s.io,handler:s.handler});}
    Poll::Ready(Grant{local:s})
}

pub struct Seed<P:Primitives,J:Issuer,A:Authority,N:Initiator> {provider:Issuing<P,J,A,N>}
impl<P:Primitives,J:Issuer,A:Authority,N:Initiator> Seed<P,J,A,N>{
    pub closed spec fn provider(&self)->Issuing<P,J,A,N>{self.provider}
}
pub fn enroll<P:Primitives,J:Issuer,A:Authority,N:Initiator,I:Io,H:Handler>(
    provider:Issuing<P,J,A,N>,io:I,handler:H)->(p:Local<Seed<P,J,A,N>,I,H>)
    ensures p.owner()==provider.configuration.context,p.state().provider()==provider,p.handler()==handler,
        p.input()==io.received(),p.output()==io.observed(),
{
    Local{id:provider.configuration.context,state:Seed{provider},io,handler}
}

pub struct Offered<P:Primitives,J:Issuer,A:Authority,N:Initiator> {
    opened:Opened<P>, marker:PhantomData<(J,A,N)>,
}
impl<P:Primitives,J:Issuer,A:Authority,N:Initiator> Offered<P,J,A,N>{
    pub closed spec fn opened(&self)->Opened<P>{self.opened}
}

pub fn offer<P:Primitives,J:Issuer,A:Authority,N:Initiator,I:Io,H:Handler>(g:Grant<Seed<P,J,A,N>,I,H>)
    ->(r:Result<Local<Offered<P,J,A,N>,I,H>,Closed<I,H>>)
    requires g.source().state().provider().pending.is_none(),g.source().state().provider().returned@.is_none(),
    ensures match r {
        Ok(p)=>{let o=p.state().opened();
            &&& p.owner()==g.source().owner() && o.id()==p.owner() && o.valid::<J,A,N>()
            &&& o.returned().before==g.source().state().provider().issuer.activity()
            &&& p.input()==g.source().input()+effects::frame(o.draw()@)
            &&& p.output()==g.source().output()+effects::frame(o.bytes()) && p.handler()==g.source().handler()
        },
        Err(c)=>c.handler()==g.source().handler() && c.owner()==g.source().owner(),
    },
{
    let Local{id,state,mut io,handler}=g.local;
    let mut nonce=[0u8;32];
    match effects::read_frame(&mut io,&mut nonce,32) {Ok(32)=>{},_=>return Err(Closed{id,io,handler})};
    proof {assert(nonce@.take(32) =~= nonce@);}
    let opened=match issue::<P,J,A,N>(state.provider,Route{id,to_service:false},&nonce){
        Some(o)=>o,None=>return Err(Closed{id,io,handler})};
    if effects::write_frame(&mut io,opened.public_offer(),176+16384).is_err(){return Err(Closed{id,io,handler});}
    Ok(Local{id,state:Offered{opened,marker:PhantomData},io,handler})
}

pub struct Live<P:Primitives,N:Initiator>{
    channel:nk::Channel<P>,request:u32,response:u32,origin:Ghost<Return>,marker:PhantomData<N>,
}
impl<P:Primitives,N:Initiator> Live<P,N>{
    pub closed spec fn channel(&self)->nk::Channel<P>{self.channel}
    pub closed spec fn limits(&self)->(u32,u32){(self.request,self.response)}
    pub closed spec fn returned(&self)->Return{self.origin@}
    pub open spec fn tied(&self,id:usize)->bool {
        let c=self.returned().issue.offered.claim;let t=self.channel();
        &&& c.context==id && self.limits()==(c.request,c.response)
        &&& t.session()==(Session{key:c.key,binding:c.binding}) && t.endpoint()==Endpoint::Server
        &&& t.transcript().len()==2 && t.transcript()[0].len()==48 && t.transcript()[1].len()==48
        &&& t.sent().len()==0 && t.received().len()==0 && 0<c.request<=61440 && 0<c.response<=61440
    }
}

// The first flight is read only now, from the same connection retained when the offer
// was written. The outside caller never supplies a replacement array or a client token.
pub fn first<P:Primitives,J:Issuer,A:Authority,N:Initiator,I:Io,H:Handler>(g:Grant<Offered<P,J,A,N>,I,H>)
    ->(r:Result<Local<Live<P,N>,I,H>,Closed<I,H>>)
    requires g.source().state().opened().valid::<J,A,N>(),g.source().state().opened().id()==g.source().owner(),
    ensures match r {
        Ok(p)=>{let s=p.state();let t=s.channel();let old=g.source();
            &&& p.owner()==old.owner() && p.handler()==old.handler() && s.returned()==old.state().opened().returned()
            &&& s.tied(p.owner()) && p.input()==old.input()+effects::frame(t.transcript()[0])
            &&& p.output()==old.output()+effects::frame(t.transcript()[1])
        },
        Err(c)=>{let old=g.source();
            &&& c.owner()==old.owner() && c.handler()==old.handler()
            &&& c.output()!=old.output() ==> exists|first:Seq<u8>,second:Seq<u8>,t:nk::Channel<P>|
                first.len()==48 && second.len()==48 && t.transcript()==seq![first,second]
                && t.session()==(Session{key:old.state().opened().returned().issue.offered.claim.key,
                                      binding:old.state().opened().returned().issue.offered.claim.binding})
                && c.input()==old.input()+effects::frame(first)
                && effects::extension(old.output(),c.output(),effects::frame(second))
        },
    },
{
    let Local{id,state,mut io,handler}=g.local;
    let o=state.opened;let ghost old=o;
    proof {let c=o.returned().issue.offered.claim;assert(o.returned().issue.offered.valid::<J>());
        assert(0<c.request<=61440 && 0<c.response<=61440);
        server::issued_limits::<Issuing<P,J,A,N>>(o.server,&o.nonce,&o.deployment,c.request,c.response);}

    let mut first=[0u8;48];
    match effects::read_frame(&mut io,&mut first,48){Ok(48)=>{},_=>return Err(Closed{id,io,handler})};
    proof {assert(first@.take(48) =~= first@);}
    let mut second=[0u8;48];
    let (channel,request,response)=match o.server.finish(&first,&mut second){
        Some(v)=>v,None=>return Err(Closed{id,io,handler})};
    if effects::write_frame(&mut io,&second,48).is_err(){
        proof { assert(channel.transcript()==seq![first@,second@]); }
        return Err(Closed{id,io,handler});
    }
    Ok(Local{id,state:Live{channel,request,response,origin:o.report,marker:PhantomData},io,handler})
}

pub struct Call<P:Primitives,N:Initiator,H:Handler>{
    pub live:Live<P,N>,pub before:H,pub after:H,pub request:Seq<u8>,
    pub response:Seq<u8>,pub record:Seq<u8>,
}
impl<P:Primitives,N:Initiator,H:Handler> Call<P,N,H>{
    pub open spec fn authentic(&self)->bool {
        let t=self.live.channel();
        &&& t.outgoing(self.response,self.record)
        &&& exists|a:Seq<u8>,b:Seq<u8>,c:crate::Completion|
               #[trigger] t.incoming(self.request)==Some(a) && crate::records::request_valid(a,self.live.limits().0 as usize)
               && self.after.calls()==self.before.calls().push((a.skip(9),b,c)) && self.before.allowed(a.skip(9),b,c)
               && composition::response_for(a,b,c,self.record,self.live.limits().1 as usize)
    }
}
pub struct Awaiting<P:Primitives,N:Initiator,H:Handler>{cipher:Vec<u8>,call:Ghost<Call<P,N,H>>}
impl<P:Primitives,N:Initiator,H:Handler> Awaiting<P,N,H>{
    pub closed spec fn call(&self)->Call<P,N,H>{self.call@}
    pub closed spec fn intact(&self)->bool{self.cipher@==self.call@.response}
}

// A successful seal carries the real handler invocation on the issued transport.
// Neither plaintext buffers, true length decisions, nor handler return codes cross the public API.
pub fn application<P:Primitives,N:Initiator,I:Io,H:Handler>(g:Grant<Live<P,N>,I,H>)
    ->(r:Result<Local<Awaiting<P,N,H>,I,H>,Closed<I,H>>)
    requires g.source().state().tied(g.source().owner()),g.source().handler().ready(),
    ensures match r {
        Ok(p)=>{let c=p.state().call();let old=g.source();
            &&& p.owner()==old.owner() && c.live==old.state() && c.before==old.handler() && c.after==p.handler()
            &&& p.state().intact() && c.authentic() && c.after.calls().len()==c.before.calls().len()+1
            &&& p.input()==old.input()+effects::frame(c.request) && p.output()==old.output()+effects::frame(c.response)
        },
        Err(c)=>c.owner()==g.source().owner() && c.handler().ready()
            && g.source().handler().calls().len()<=c.handler().calls().len()<=g.source().handler().calls().len()+1
            && (c.handler().calls().len()>g.source().handler().calls().len() ==> exists|req:Seq<u8>,a:Seq<u8>,b:Seq<u8>,k:crate::Completion|
                c.input()==g.source().input()+effects::frame(req) && g.source().state().channel().incoming(req)==Some(a)
                && crate::records::request_valid(a,g.source().state().limits().0 as usize)
                && c.handler().calls()==g.source().handler().calls().push((a.skip(9),b,k))
                && g.source().handler().allowed(a.skip(9),b,k))
            && (c.output()!=g.source().output() ==> exists|call:Call<P,N,H>|
                #[trigger] call.authentic() && call.live==g.source().state()
                && call.before==g.source().handler() && call.after==c.handler()
                && c.input()==g.source().input()+effects::frame(call.request)
                && effects::extension(g.source().output(),c.output(),effects::frame(call.response))),
    },
{
    let Local{id,state,mut io,mut handler}=g.local;
    let ghost live=state;
    let mut incoming=vec![0u8;61466];
    let n=match effects::read_frame(&mut io,&mut incoming,61466){Ok(n)=>n,Err(_)=>return Err(Closed{id,io,handler})};
    if n<25 || n>state.request as usize+25 {return Err(Closed{id,io,handler});}
    let req=&incoming[..n];proof {assert(req@ =~= incoming@.take(n as int));}
    let ghost before=handler;
    let mut decoded=vec![0u8;n-16];let mut response=vec![0u8;state.response as usize+10];
    let mut cipher=vec![0u8;state.response as usize+26];let mut t=state.channel;
    let mut gate=Gate::new();
    let answer=composition::serve(&mut gate,&mut t,&mut handler,req,decoded.as_mut_slice(),
                      response.as_mut_slice(),cipher.as_mut_slice(),state.request as usize,state.response as usize);
    proof {
        if handler.calls().len()>before.calls().len() {
            let (a,b,k)=choose|a:Seq<u8>,b:Seq<u8>,k:crate::Completion|
                live.channel().incoming(req@)==Some(a) && crate::records::request_valid(a,live.limits().0 as usize)
                && handler.calls()==before.calls().push((a.subrange(9,a.len() as int),b,k))
                && before.allowed(a.subrange(9,a.len() as int),b,k);
            assert(a.skip(9) =~= a.subrange(9,a.len() as int));
        }
    }
    let m=match answer {Ok(n)=>n,Err(_)=>return Err(Closed{id,io,handler})};
    let ct=&cipher[..m];
    proof {
        assert(ct@ =~= cipher@.subrange(0,m as int));
        assert(response@.take(m as int-16) =~= response@.subrange(0,m as int-16));
        assert(live.channel().outgoing(ct@,response@.take(m as int-16)));
    }
    let ghost call=Call{live,before,after:handler,request:req@,response:ct@,record:response@.take(m as int-16)};
    proof {
        let (a,b,k)=choose|a:Seq<u8>,b:Seq<u8>,k:crate::Completion|
            live.channel().incoming(req@)==Some(a) && crate::records::request_valid(a,live.limits().0 as usize)
            && handler.calls()==before.calls().push((a.subrange(9,a.len() as int),b,k))
            && before.allowed(a.subrange(9,a.len() as int),b,k)
            && composition::response_for(a,b,k,call.record,live.limits().1 as usize);
        assert(a.skip(9) =~= a.subrange(9,a.len() as int));
        assert(handler.calls().len()==before.calls().len()+1);
        assert(call.live.channel().outgoing(call.response,call.record));
        assert(call.live.channel().incoming(call.request)==Some(a));
        assert(call.after.calls()==call.before.calls().push((a.skip(9),b,k)));
        assert(call.before.allowed(a.skip(9),b,k));
        assert(composition::response_for(a,b,k,call.record,call.live.limits().1 as usize));
        assert(call.authentic());
    }
    if effects::write_frame(&mut io,ct,61466).is_err() {return Err(Closed{id,io,handler});}
    let mut keep=Vec::new();keep.extend_from_slice(ct);
    proof {
        assert(keep@ =~= ct@);assert(call.after.calls().len()==call.before.calls().len()+1);
        assert(call.live==g.source().state());assert(call.before==g.source().handler());
        assert(call.after==handler);assert(id==g.source().owner());
        assert(io.received()==g.source().input()+effects::frame(call.request));
        assert(io.observed()==g.source().output()+effects::frame(call.response));
    }
    Ok(Local{id,state:Awaiting{cipher:keep,call:Ghost(call)},io,handler})
}

// Match and refusal return the same opaque closed endpoint. The public result is
// the ordinary matched-receipt outcome. The protected handler cannot run here.
pub fn receipt<P:Primitives,N:Initiator,I:Io,H:Handler>(g:Grant<Awaiting<P,N,H>,I,H>)
    ->(r:(bool,Closed<I,H>))
    requires g.source().state().intact(),
    ensures r.1.owner()==g.source().owner() && r.1.output()==g.source().output()
        && r.1.handler()==g.source().handler()
        && (r.0 == (r.1.input()==g.source().input()+effects::frame(N::digest(g.source().state().call().response)@))),
{
    let Local{id,state,mut io,handler}=g.local;
    let mut received=[0u8;32];
    let ghost start=io.received();
    let read=effects::read_frame(&mut io,&mut received,32);
    proof {
        let target=effects::frame(N::digest(state.cipher@)@);
        if io.received()==start+target {
            let packet=choose|packet:Seq<u8>| io.received()==start+packet && effects::frame_read(read,packet,received@,32);
            assert((start+packet).skip(start.len() as int) =~= packet);
            assert((start+target).skip(start.len() as int) =~= target);
            assert(packet==target && packet.len()==36);
            assert(crate::offer::word_bytes(32)==seq![0u8,0u8,0u8,32u8]) by(compute);
            assert(crate::offer::word(packet,0)==32);
            if let Ok(n)=read {
                assert(n==32);assert(received@ =~= packet.skip(4));
                assert(packet.skip(4) =~= N::digest(state.cipher@)@);
            }
        }
    }
    let n=match read {Ok(n)=>n,Err(_)=>return(false,Closed{id,io,handler})};
    let digest=N::sha256(state.cipher.as_slice());
    let ok=n==32 && crate::same_digest(&received,&digest);
    proof {if n==32 {assert(received@.take(32) =~= received@);}}
    (ok,Closed{id,io,handler})
}
}

// Compare a separately returned ordinary client approval with the protected service.
// No client value enters the executable service, and no equality of provider sessions
// or secret Noise keys is postulated.
verus! {
pub proof fn independent_approval<P:Primitives,J:Issuer,A:Authority,N:Initiator>(
    o:Opened<P>,live:Live<P,N>,expected:policy::Policy,accepted:client::Accepted<N::Handshake>)
    requires o.valid::<J,A,N>(),live.tied(o.id()),live.returned()==o.returned(),
        client::accepted::<Peer<A,N>>(expected,o.bytes(),&o.draw(),accepted,live.channel().transcript()[0]),
    ensures accepted.session()==live.channel().session() && accepted.first()==live.channel().transcript()[0]
        && accepted.session().key==o.returned().issue.offered.claim.key
        && accepted.session().binding==o.returned().issue.offered.claim.binding,
{
    let first=live.channel().transcript()[0];
    client::accepted_binding::<Peer<A,N>>(expected,o.bytes(),&o.nonce,accepted,first);
    client::accepted_first::<Peer<A,N>>(expected,o.bytes(),&o.nonce,accepted,first);
    let c=o.returned().issue.offered.claim;
    server::offered_binding::<Issuing<P,J,A,N>>(o.server,&o.nonce,&o.deployment,c.request,c.response,o.bytes());
    server::opened_fields::<Issuing<P,J,A,N>>(o.server,&o.nonce,&o.deployment,c.request,c.response,o.bytes());
    let d=accepted.approval().deployment;
    assert(d@[0] =~= o.deployment@[0]);assert(d@[1] =~= o.deployment@[1]);
    assert(d@[2] =~= o.deployment@[2]);assert(d@[3] =~= o.deployment@[3]);
    assert(d@ =~= o.deployment@);assert(expected.deployment@ =~= d@);
    assert(crate::preimage::deployment_input(expected.deployment)==crate::preimage::deployment_input(&o.deployment));
    assert(accepted.session().key =~= o.server.session().key);
    assert(accepted.session().binding =~= o.server.session().binding);
}
}
