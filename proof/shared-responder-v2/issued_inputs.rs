//! Input side of the V2 packet-game adapter. The lower port receives borrowed
//! public tuples and the game's addressed replica. The origin stamp is erased.
use query_driver::{Address, Call, Input};
use wire_origin::{Answer, IssuedOracle, Payload};
use vstd::prelude::*;

verus! {
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum Cursor { Genesis, NextResponder(u128) }

#[derive(Clone,Copy)]
pub enum Fields<'a> {
    Unit,
    Issue(Cursor, &'a [u8;32]),
    Peer(&'a [u8], &'a [u8]),
    Send(&'a [u8], bool, u64),
    Receive(u64, &'a [u8]),
}
pub enum Value {
    Unit, Issue(Cursor,Seq<u8>), Peer(Seq<u8>,Seq<u8>), Send(Seq<u8>,bool,u64), Receive(u64,Seq<u8>),
}
impl Fields<'_> {
    pub open spec fn value(&self)->Value {
        match self {
            Self::Unit=>Value::Unit,
            Self::Issue(cursor,ch)=>Value::Issue(*cursor,ch@),
            Self::Peer(point,tag)=>Value::Peer(point@,tag@),
            Self::Send(msg,original,counter)=>Value::Send(msg@,*original,*counter),
            Self::Receive(counter,ct)=>Value::Receive(*counter,ct@),
        }
    }
}

pub open spec fn tuple(arg:Payload)->Value {
    match arg {
        Payload::Start|Payload::First=>Value::Unit,
        Payload::Issue(prior,ch)=>Value::Issue(match prior {
            None=>Cursor::Genesis,Some(index)=>Cursor::NextResponder((index+1) as u128),
        },ch@),
        Payload::Peer(f)|Payload::Finish(f)=>Value::Peer(f@.take(32),f@.skip(32)),
        Payload::Request(msg,original)|Payload::Response(msg,original)=>Value::Send(msg@,original,0),
        Payload::Receive(ct)|Payload::Deliver(ct)=>Value::Receive(0,ct@),
    }
}

pub open spec fn replica(at:Call)->Address {
    let epoch=(at.context+1) as u128;
    let attempt=(at.session+1) as u128;
    match at.channel {
        Input::Start=>Address::Root,
        Input::Context|Input::Prologue=>Address::Context(epoch),
        Input::ResponderFlight|Input::InitiatorFirst|Input::InitiatorFinish=>Address::Session(epoch,attempt),
        _=>Address::Message(epoch,attempt,1),
    }
}

pub struct Submission<'a> {
    pub port:Input, pub address:Address, pub fields:Fields<'a>,
    pub origin:Ghost<(Call,Payload)>,
}

pub struct Event {
    pub port:Input, pub address:Address, pub value:Value, pub origin:(Call,Payload),
}
impl Submission<'_> {
    pub proof fn describes(&self)
        ensures self.port==self.event().port,self.address==self.event().address,self.fields.value()==self.event().value,
    {}
    pub closed spec fn event(&self)->Event {
        Event{port:self.port,address:self.address,value:self.fields.value(),origin:self.origin@}
    }
}

pub open spec fn faithful(event:Event)->bool {
    let (at,arg)=event.origin;
    &&& event.port==arg.port() && at.channel==event.port && event.port!=Input::Prologue
    &&& event.address==replica(at)
    &&& event.value==tuple(arg)
}

fn encode<'a>(at:Call,arg:&'a Payload)->(out:Submission<'a>)
    requires at.channel==arg.port(),
    ensures out.event().origin==(at,*arg),faithful(out.event()),
{
    let fields=match arg {
        Payload::Start|Payload::First=>Fields::Unit,
        Payload::Issue(prior,ch)=>{
            let cursor=match prior {None=>Cursor::Genesis,Some(id)=>Cursor::NextResponder(*id as u128+1)};
            Fields::Issue(cursor,ch)
        },
        Payload::Peer(f)|Payload::Finish(f)=>Fields::Peer(&f[..32],&f[32..]),
        Payload::Request(m,b)|Payload::Response(m,b)=>Fields::Send(m.as_slice(),*b,0),
        Payload::Receive(ct)|Payload::Deliver(ct)=>Fields::Receive(0,ct.as_slice()),
    };
    Submission{port:at.channel,address:at.address(),fields,origin:Ghost((at,*arg))}
}

// Replies are the normalized answers of the issuer and packet game. The
// separate output interpretation must account for auxiliary fields and keys.
pub trait Port {
    open spec fn consistent(&self)->bool {true}
    spec fn events(&self)->Seq<(Event,Answer)>;
    fn submit(&mut self,input:Submission<'_>)->(out:Answer)
        requires old(self).consistent(),faithful(input.event()),
        ensures final(self).consistent(),final(self).events()==old(self).events().push((input.event(),out));
}

pub struct Adapter<G:Port> { game:G }
impl<G:Port> Adapter<G> {
    pub fn new(game:G)->(adapter:Self)
        requires game.events().len()==0,game.consistent(), ensures adapter.log().len()==0,adapter.consistent(),
    {Adapter{game}}
    pub closed spec fn lower(&self)->G {self.game}
    pub open spec fn events(&self)->Seq<(Event,Answer)> {self.lower().events()}
}
impl<G:Port> IssuedOracle for Adapter<G> {
    open spec fn consistent(&self)->bool {
        self.lower().consistent() && forall|i:int| 0<=i<self.events().len() ==> faithful((#[trigger] self.events()[i]).0)
    }
    open spec fn log(&self)->wire_origin::Log {
        self.events().map(|_:int,row:(Event,Answer)| (row.0.origin.0,row.0.origin.1,row.1))
    }
    fn call(&mut self,at:Call,arg:&Payload)->(out:Answer) {
        let input=encode(at,arg);
        let out=self.game.submit(input);
        assert(self.log() =~= old(self).log().push((at,*arg,out)));
        assert forall|i:int| 0<=i<self.events().len() implies faithful((#[trigger] self.events()[i]).0) by {
            if i<old(self).events().len() {assert(self.events()[i]==old(self).events()[i]);}
        }
        out
    }
}

pub open spec fn query_counts(xs:Seq<Call>,e:nat,c:nat)->Seq<nat> {
    seq![query_driver::calls(xs,Input::InitiatorReceive), query_driver::calls(xs,Input::InitiatorSend),
        query_driver::calls(xs,Input::ResponderReceive), query_driver::calls(xs,Input::ResponderSend),
        query_driver::calls(xs,Input::InitiatorFirst), query_driver::calls(xs,Input::ResponderFlight),
        query_driver::calls(xs,Input::InitiatorFinish), query_driver::positive(e),1nat,
        query_driver::positive(query_driver::client_cap(e,c))]
}
pub open spec fn ceilings(e:nat,c:nat)->Seq<nat> {
    let k=query_driver::client_cap(e,c);
    seq![k,k,e,e,k,e,k,query_driver::positive(e),1nat,query_driver::positive(k)]
}
pub open spec fn within(address:Address,counts:Seq<nat>)->bool {
    match address {
        Address::Root=>true,
        Address::Context(i)=>1<=i<=counts[7],
        Address::Session(i,j)=>1<=i<=counts[7] && 1<=j<=counts[9],
        Address::Message(i,j,k)=>1<=i<=counts[7] && 1<=j<=counts[9] && k==1 && k<=counts[8],
    }
}

pub open spec fn represents(row:(Event,Answer),entry:(Call,Payload,Answer),counts:Seq<nat>)->bool {
    let (raw,reply)=row;
    let (at,arg,out)=entry;
    &&& raw.port==at.channel && raw.port==arg.port() && raw.port!=Input::Prologue
    &&& raw.address==replica(at) && within(raw.address,counts)
    &&& raw.value==tuple(arg) && reply==out
}

pub proof fn resources<G:Port>(relay:&wire_origin::Relay<Adapter<G>>)
    requires relay.valid(),
    ensures ({
        let xs=wire_origin::charged(relay.log());let (e,c)=relay.limits();
        let actual=query_counts(xs,e,c);let cap=ceilings(e,c);
        &&& actual.len()==10 && cap.len()==10
        &&& forall|j:int| 0<=j<10 ==> #[trigger] actual[j]<=cap[j]
        &&& relay.oracle().events().len()==xs.len()
        &&& forall|i:int| 0<=i<xs.len() ==> represents(#[trigger] relay.oracle().events()[i],relay.log()[i],actual)
    }),
{
    relay.resources();
    let xs=wire_origin::charged(relay.log());let (e,c)=relay.limits();
    let actual=query_counts(xs,e,c);let cap=ceilings(e,c);
    assert forall|i:int| 0<=i<xs.len() implies within(replica(#[trigger] xs[i]),actual) by {
        assert(query_driver::fits(xs[i],e,c));
    }
    assert forall|i:int| 0<=i<xs.len() implies represents(#[trigger] relay.oracle().events()[i],relay.log()[i],actual) by {
        assert(xs[i]==relay.log()[i].0);
        assert(faithful(relay.oracle().events()[i].0));
    }
    assert forall|j:int| 0<=j<10 implies #[trigger] actual[j]<=cap[j] by {
        assert(j==0 || j==1 || j==2 || j==3 || j==4 || j==5 || j==6 || j==7 || j==8 || j==9);
    }
}
}
