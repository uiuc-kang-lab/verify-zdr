//! Protected handshake operations reached through the joined adapter's raw input cases.
use confined_boundary::{composition::Handler,effects::measured_prelude::owned,noise_nk as nk,server};
use issued_inputs::{Cursor,Event,Fields,Submission,Value};
use query_driver::{Address,Input};
use vstd::prelude::*;

verus! {

pub open spec fn fits_replica(i:u128)->bool { 1 <= i <= (usize::MAX as int) + 1 }
fn local(i:u128)->(out:Option<usize>)
    ensures out.is_some()==fits_replica(i),out matches Some(ctx) ==> i==ctx as int+1,
{
    if i==0 || i-1>usize::MAX as u128 {None} else {Some((i-1) as usize)}
}

pub open spec fn previous(ctx:usize)->Cursor {
    if ctx==0 {Cursor::Genesis} else {Cursor::NextResponder(ctx as u128)}
}
pub open spec fn context_shape(e:Event)->bool {
    match (e.port,e.address,e.value) {
        (Input::Context,Address::Context(i),Value::Issue(cursor,nonce))=>
            fits_replica(i) && cursor==previous((i-1) as usize) && nonce.len()==32,
        _=>false,
    }
}
pub open spec fn responder_shape(e:Event)->bool {
    match (e.port,e.address,e.value) {
        (Input::ResponderFlight,Address::Session(i,1),Value::Peer(point,tag))=>
            fits_replica(i) && point.len()==32 && tag.len()==16,
        _=>false,
    }
}

pub struct ContextCall { ctx:usize,nonce:[u8;32],event:Ghost<Event> }
impl ContextCall {
    pub closed spec fn id(&self)->usize{self.ctx}
    pub closed spec fn nonce(&self)->[u8;32]{self.nonce}
    pub closed spec fn event(&self)->Event{self.event@}
    pub open spec fn valid(&self)->bool{
        let e=self.event();let ctx=self.id();
        &&& e.port==Input::Context && e.address==Address::Context((ctx as int+1) as u128)
        &&& e.value==Value::Issue(previous(ctx),self.nonce()@)
        &&& issued_inputs::faithful(e) ==> e.origin.0.context==ctx && e.origin.0.channel==Input::Context
            && e.origin.1==wire_origin::Payload::Issue(if ctx==0 {None} else {Some((ctx-1) as usize)},self.nonce())
    }
    /// The public context and challenge for the admitted raw callback.
    pub fn parts(&self)->(out:(usize,[u8;32]))
        ensures out==(self.id(),self.nonce()),
    { (self.ctx,self.nonce) }

    pub fn issue<'run,S:server::Primitives,H:Handler>(
        self, queued:owned::SourceQueued<'run,S,H>
    )->(out:Option<(Vec<u8>,owned::SourceSeat<'run>,owned::SourceWriting<'run,S,H>)>)
        requires self.valid(),
        ensures out matches Some((body,seat,w)) ==> ({
            let o=w.prepared();let e=queued.enrolled();
            &&& self.nonce()==queued.challenge() && seat.address()==(self.id(),e.who()) && w.address()==seat.address()
            &&& self.event().address==Address::Context((seat.address().0 as int+1) as u128)
            &&& self.event().value==Value::Issue(previous(self.id()),queued.challenge()@)
            &&& o.valid() && body@==o.encoded() && o.producer()==e.producer() && o.who()==e.who()
            &&& o.origin()==(self.nonce(),e.configured().release(),e.configured().limits().0,e.configured().limits().1)
        }),
    {
        queued.context(self.ctx,&self.nonce)
    }
}

pub fn admit_context(input:&Submission<'_>)->(out:Option<ContextCall>)
    ensures out.is_some()==context_shape(input.event()),
        out matches Some(c) ==> c.valid() && c.event()==input.event(),
{
    proof{input.describes();}
    let (Input::Context,Address::Context(i),Fields::Issue(cursor,nonce))=(input.port,input.address,input.fields)
        else{return None;};
    let ctx=local(i)?;
    assert((i-1) as usize==ctx);
    match cursor {
        Cursor::Genesis=>if ctx!=0{return None;},
        Cursor::NextResponder(prior)=>if ctx==0 || prior!=ctx as u128{return None;},
    }
    proof{
        assert(cursor==previous(ctx));
        let e=input.event();
        if issued_inputs::faithful(e) {
            assert(e.origin.1 is Issue);
            assert(e.origin.1->Issue_1@ =~= nonce@);
            assert(e.origin.1->Issue_1 =~= *nonce);
            match e.origin.1->Issue_0 {
                Some(prior)=>{assert(ctx>0 && prior+1==ctx);},
                None=>{assert(ctx==0);},
            }
        }
    }
    Some(ContextCall{ctx,nonce:*nonce,event:Ghost(input.event())})
}

pub struct ResponderCall {ctx:usize,first:[u8;48],event:Ghost<Event>}
impl ResponderCall {
    pub closed spec fn id(&self)->usize{self.ctx}
    pub closed spec fn first(&self)->[u8;48]{self.first}
    pub closed spec fn event(&self)->Event{self.event@}
    pub open spec fn valid(&self)->bool{
        let e=self.event();
        &&& e.port==Input::ResponderFlight && e.address==Address::Session((self.id() as int+1) as u128,1)
        &&& e.value==Value::Peer(self.first()@.take(32),self.first()@.skip(32))
        &&& issued_inputs::faithful(e) ==> e.origin.0.context==self.id() && e.origin.0.session==0
            && e.origin.0.channel==Input::ResponderFlight && e.origin.1==wire_origin::Payload::Peer(self.first())
    }
    /// The public context and exact first Noise flight for the admitted raw callback.
    pub fn parts(&self)->(out:(usize,[u8;48]))
        ensures out==(self.id(),self.first()),
    { (self.ctx,self.first) }

    pub fn respond<'run,S:server::Primitives<Handshake=nk::Handshake<K>>,K:nk::Primitives,H:Handler>(
        self,offered:owned::SourceOffered<'run,S,H>
    )->(out:Option<([u8;48],owned::SourceSecond<'run,S,K,H>)>)
        requires self.valid(),offered.prepared().valid(),
        ensures out matches Some((wire,w)) ==> self.id()==offered.address().0 && w.address()==offered.address()
            && self.event().address==Address::Session((w.address().0 as int+1) as u128,1)
            && self.event().value==Value::Peer(w.first()@.take(32),w.first()@.skip(32))
            && w.original()==offered.prepared() && w.first()==self.first() && w.flight()==wire@
            && owned::source_record::<S,K,H>(w.original(),w.worker(),w.first(),w.flight()),
    {
        owned::row_respond(offered,self.ctx,&self.first)
    }
}

pub fn admit_responder(input:&Submission<'_>)->(out:Option<ResponderCall>)
    ensures out.is_some()==responder_shape(input.event()),
        out matches Some(c) ==> c.valid() && c.event()==input.event(),
{
    proof{input.describes();}
    let (Input::ResponderFlight,Address::Session(i,1),Fields::Peer(point,tag))=(input.port,input.address,input.fields)
        else{return None;};
    let ctx=local(i)?;
    if point.len()!=32 || tag.len()!=16{return None;}
    let mut first=[0;48];
    first[..32].copy_from_slice(point);first[32..].copy_from_slice(tag);
    proof{
        assert(first@.take(32) =~= point@);
        assert(first@.skip(32) =~= tag@);
        let e=input.event();
        if issued_inputs::faithful(e) {
            assert(e.origin.1 is Peer);
            let f=e.origin.1->Peer_0;
            assert(f@ =~= f@.take(32)+f@.skip(32));
            assert(first@ =~= point@+tag@);
            assert(f =~= first);
        }
    }
    Some(ResponderCall{ctx,first,event:Ghost(input.event())})
}
}
