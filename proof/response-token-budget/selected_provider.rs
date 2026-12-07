//! One registered Noise session selected at the raw issued-game boundary.
use crate::{source_cipher,source_publication as raw};
use confined_boundary::{offer,policy::same_bytes};
use ideal_port_boundary::{noise_nk::{Primitives,Secret},source_transport_handoff::{Opening,Pair,Phase}};
#[cfg(verus_keep_ghost)]
use ideal_port_boundary::{source_transport_handoff::primitive_laws,composition::Transport};
use issued_inputs::{Fields,Submission};
#[cfg(verus_keep_ghost)]
use issued_inputs::{Event,Value};
use issued_outputs::{Packet,RawPort,Reply,Status};
use query_driver::{Address,Input};
use std::rc::Rc;
use vstd::prelude::*;

verus! {

type Row=run_custody::Exchange;
#[derive(Copy,Clone)]
enum Stage {First,Second,Finish,Request,RequestOnWire,Response,ResponseOnWire,Done}
enum Mark<P:Primitives> {Inactive,Request(Seq<u8>),Ready,Sealed(Pair<P>)}

spec fn key()->Address {Address::Message(1,1,1)}
spec fn relation<P:Primitives>(origin:Option<Pair<P>>,before:Mark<P>,e:Event,r:Option<Reply>,after:Mark<P>)->bool {
    &&& r matches Some(Reply::First(p)) ==> origin.is_some() && issued_outputs::authentic_frame(p)
        && origin.unwrap().client().transcript()[0]==issued_outputs::flight(p)
    &&& r matches Some(Reply::Second(p,_)) ==> origin.is_some() && issued_outputs::authentic_frame(p)
        && origin.unwrap().client().transcript()[1]==issued_outputs::flight(p)
    &&& r matches Some(Reply::Finish(Status::Ok)) ==> ({
        let b=origin.unwrap().client().transcript()[1];
        &&& origin.is_some() && e.port==Input::InitiatorFinish && e.address==Address::Session(1,1)
        &&& e.value==Value::Peer(b.take(32),b.skip(32))
    })
    &&& r matches Some(Reply::Request(_,ct,_)) ==> e.port==Input::InitiatorSend && e.address==key() && after==Mark::Request(ct@)
    &&& (before matches Mark::Request(ct) && e.port==Input::ResponderReceive && e.address==key() && e.value==Value::Receive(0,ct))
        ==> after==Mark::Ready && r.is_none()
    &&& r matches Some(Reply::Response(_,ct,_)) ==> (after matches Mark::Sealed(pair)
        && origin.is_some() && pair.valid() && pair.stable_keys(&origin.unwrap()) && pair.stage()==Phase::ResponseOnWire
        && pair.on_wire()==Some((e.value->Send_0,ct@)))
    &&& (before matches Mark::Sealed(pair) && e.port==Input::InitiatorReceive && e.address==key()
        && e.value==Value::Receive(0,pair.on_wire().unwrap().1)) ==> ({
        let pair=before->Sealed_0;let (plain,ct)=pair.on_wire().unwrap();
        &&& r matches Some(Reply::Receipt(w)) && issued_outputs::wraps(w@,P::sha(ct))
        &&& P::open_model(pair.server().send_key(),0,Seq::empty(),ct)==Some(plain)
    })
    &&& (before is Ready && (e.value matches Value::Send(m,false,0) && raw::addressed((e,r),0,m) && m.len()<=65519))
        ==> raw::published_length(Some((e,r)),0,e.value->Send_0)==Some(e.value->Send_0.len()+16)
}

fn frame(v:&[u8])->(w:Vec<u8>)
    requires v.len()<=65535, ensures issued_outputs::wraps(w@,v@),
{
    let mut w=vec![0u8;4];
    offer::write_word(&mut w,0,v.len() as u32);
    let ghost h=w@;w.extend_from_slice(v);
    assert(w@.take(4) =~= h);assert(w@.skip(4) =~= v@);
    w
}

fn packet(bytes:&[u8;48])->(p:Packet)
    ensures issued_outputs::authentic_frame(p),issued_outputs::flight(p)==bytes@,
{
    let mut point=[0u8;32];point.copy_from_slice(&bytes[..32]);
    let mut tag=Vec::new();tag.extend_from_slice(&bytes[32..]);
    assert(point@+tag@ =~= bytes@);
    let body=&bytes[..];assert(body@ =~= bytes@);
    assert(tag.len()==16);
    Packet{point,tag,frame:frame(body)}
}

fn matches_flight(point:&[u8],tag:&[u8],flight:&[u8;48])->(yes:bool)
    ensures yes==(point@==flight@.take(32) && tag@==flight@.skip(32)),
{
    same_bytes(point,&flight[..32]) && same_bytes(tag,&flight[32..])
}

struct Engine<P:Primitives,G:RawPort> {
    setup:G,pair:Pair<P>,origin:Ghost<Pair<P>>,digest:P,first:[u8;48],second:[u8;48],stage:Stage,wire:Rc<Vec<u8>>,
}
impl<P:Primitives,G:RawPort> Engine<P,G> {
    spec fn mark(&self)->Mark<P> {
        match self.stage {Stage::RequestOnWire=>Mark::Request(self.wire@),Stage::Response=>Mark::Ready,Stage::ResponseOnWire=>Mark::Sealed(self.pair),_=>Mark::Inactive}
    }
    spec fn valid(&self)->bool {
        &&& primitive_laws::<P>() && self.pair.valid() && self.pair.stable_keys(&self.origin@)
        &&& self.pair.client().transcript()==seq![self.first@,self.second@]
        &&& self.pair.stage()==match self.stage {
            Stage::First|Stage::Second|Stage::Finish|Stage::Request=>Phase::Request,
            Stage::RequestOnWire=>Phase::RequestOnWire,Stage::Response=>Phase::Response,
            Stage::ResponseOnWire=>Phase::ResponseOnWire,Stage::Done=>Phase::Done,
        }
        &&& (self.stage is RequestOnWire || self.stage is ResponseOnWire) ==> (self.pair.on_wire() matches Some((_,ct)) && ct==self.wire@)
    }
    fn select(&mut self,input:&Submission<'_>)->(r:Option<Reply>)
        requires old(self).valid(),issued_inputs::faithful(input.event()),
        ensures final(self).valid(),final(self).origin@==old(self).origin@,relation(Some(old(self).origin@),old(self).mark(),input.event(),r,final(self).mark()),
    {
        proof {input.describes();}
        match (input.port,input.address,input.fields) {
            (Input::Start,Address::Root,Fields::Unit)=>match self.setup.exchange(input) {
                Some(r @ Reply::Start(..))=>Some(r),_=>None,
            },
            (Input::Context,Address::Context(1),Fields::Issue(..))=>match self.setup.exchange(input) {
                Some(r @ Reply::Context(..))=>Some(r),_=>None,
            },
            (Input::InitiatorFirst,Address::Session(1,1),Fields::Unit) if matches!(self.stage,Stage::First)=>{
                self.stage=Stage::Second;Some(Reply::First(packet(&self.first)))
            },
            (Input::ResponderFlight,Address::Session(1,1),Fields::Peer(p,t)) if matches!(self.stage,Stage::Second)=>{
                if !matches_flight(p,t,&self.first){return None;}
                self.stage=Stage::Finish;Some(Reply::Second(packet(&self.second),Status::Ok))
            },
            (Input::InitiatorFinish,Address::Session(1,1),Fields::Peer(p,t)) if matches!(self.stage,Stage::Finish)=>{
                if !matches_flight(p,t,&self.second){return None;}
                self.stage=Stage::Request;Some(Reply::Finish(Status::Ok))
            },
            (Input::InitiatorSend,Address::Message(1,1,1),Fields::Send(m,false,0)) if matches!(self.stage,Stage::Request)=>{
                let ct=self.pair.send(m)?;let w=frame(ct.as_slice());let wire=Rc::new(ct);
                self.wire=Rc::clone(&wire);self.stage=Stage::RequestOnWire;
                Some(Reply::Request(0,wire,w))
            },
            (Input::ResponderReceive,Address::Message(1,1,1),Fields::Receive(0,ct)) if matches!(self.stage,Stage::RequestOnWire)=>{
                if same_bytes(ct,self.wire.as_slice()) {let _received=self.pair.open(ct).unwrap();self.stage=Stage::Response;}
                None
            },
            (Input::ResponderSend,Address::Message(1,1,1),Fields::Send(_,false,0)) if matches!(self.stage,Stage::Response)=>{
                let r=source_cipher::respond(&mut self.pair,0,input)?;
                let Reply::Response(_,ct,_)=&r else{unreachable!()};
                self.wire=Rc::clone(ct);self.stage=Stage::ResponseOnWire;
                Some(r)
            },
            (Input::InitiatorReceive,Address::Message(1,1,1),Fields::Receive(0,ct)) if matches!(self.stage,Stage::ResponseOnWire)=>{
                if !same_bytes(ct,self.wire.as_slice()){return None;}
                let _opened=self.pair.open(ct).unwrap();self.stage=Stage::Done;
                let digest=self.digest.hash(&[],ct);
                assert(Seq::<u8>::empty()+ct@ =~= ct@);
                let d=digest.bytes();let payload=&d[..];assert(payload@ =~= d@);
                Some(Reply::Receipt(frame(payload)))
            },
            _=>None,
        }
    }
}

pub struct Port<P:Primitives,G:RawPort> { engine:Option<Engine<P,G>>,rows:Ghost<Seq<Row>>,marks:Ghost<Seq<Mark<P>>> }
impl<P:Primitives,G:RawPort> Port<P,G> {
    closed spec fn mark(&self)->Mark<P> {match self.engine {Some(e)=>e.mark(),None=>Mark::Inactive}}
    pub closed spec fn enrolled(&self)->Option<Pair<P>> {match self.engine {Some(e)=>Some(e.origin@),None=>None}}
    #[verifier::type_invariant]
    closed spec fn valid(&self)->bool {
        &&& self.engine matches Some(e) ==> e.valid()
        &&& self.marks@.len()==self.rows@.len()+1 && self.marks@.last()==self.mark()
        &&& forall|i:int| 0<=i<self.rows@.len() ==> relation(self.enrolled(),self.marks@[i],(#[trigger] self.rows@[i]).0,self.rows@[i].1,self.marks@[i+1])
    }
    fn empty()->(p:Self) ensures p.sent().len()==0,
    {Self{engine:None,rows:Ghost(Seq::empty()),marks:Ghost(Seq::empty().push(Mark::Inactive))}}

    /// Save the two actual flights and their paired transport. Only startup
    /// and offer issuance are delegated to the supplied setup port.
    pub fn enroll(setup:G,opening:Opening<P>,digest:P)->(p:Option<Self>)
        requires opening.valid(),primitive_laws::<P>(),
        ensures p matches Some(x) ==> ({
            let pair=x.enrolled().unwrap();
            &&& x.sent().len()==0 && x.enrolled().is_some() && pair.valid() && pair.stage()==Phase::Request
            &&& pair.session()==opening.initiator_session() && pair.client().transcript()[0]==opening.flight()
        }),
    {
        let first=opening.packet();
        let answer=opening.respond()?;
        let second=answer.packet();
        let pair=answer.complete();
        let ghost origin=pair;
        let engine=Engine{setup,pair,origin:Ghost(origin),digest,first,second,stage:Stage::First,wire:Rc::new(Vec::new())};
        Some(Self{engine:Some(engine),rows:Ghost(Seq::empty()),marks:Ghost(Seq::empty().push(Mark::Inactive))})
    }

    pub proof fn flights(&self,first:int,second:int)
        requires 0<=first<second<self.sent().len(),self.sent()[first].1 matches Some(Reply::First(_)),
            self.sent()[second].1 matches Some(Reply::Second(_,_)),
        ensures self.enrolled().is_some(),({
            let a=self.sent()[first].1.unwrap()->First_0;let b=self.sent()[second].1.unwrap()->Second_0;
            &&& issued_outputs::authentic_frame(a) && issued_outputs::authentic_frame(b)
            &&& self.enrolled().unwrap().client().transcript()==seq![issued_outputs::flight(a),issued_outputs::flight(b)]
        }),
    {
        assert(self.enrolled().unwrap().client().transcript().len()==2);
        assert(self.enrolled().unwrap().client().transcript() =~= seq![
            issued_outputs::flight(self.sent()[first].1.unwrap()->First_0),
            issued_outputs::flight(self.sent()[second].1.unwrap()->Second_0)]);
    }
    pub proof fn first_finish(&self,first:int,finish:int)
        requires 0<=first<finish<self.sent().len(),self.sent()[first].1 matches Some(Reply::First(_)),
            self.sent()[finish].1 matches Some(Reply::Finish(Status::Ok)),
        ensures self.enrolled().is_some(),({
            let a=self.sent()[first].1.unwrap()->First_0;let v=self.sent()[finish].0.value;
            &&& issued_outputs::authentic_frame(a) && v is Peer
            &&& self.enrolled().unwrap().client().transcript()==seq![issued_outputs::flight(a),v->Peer_0+v->Peer_1]
        }),
    {
        let t=self.enrolled().unwrap().client().transcript();
        assert(t.len()==2);
        assert(t[1].take(32)+t[1].skip(32) =~= t[1]);
        let e=self.sent()[finish].0;
        assert(e.value==Value::Peer(t[1].take(32),t[1].skip(32)));
        assert(t =~= seq![issued_outputs::flight(self.sent()[first].1.unwrap()->First_0),e.value->Peer_0+e.value->Peer_1]);
    }
    pub proof fn request_address(&self,i:int)
        requires 0<=i<self.sent().len(),self.sent()[i].1 matches Some(Reply::Request(..)),
        ensures self.sent()[i].0.port==Input::InitiatorSend,self.sent()[i].0.address==Address::Message(1,1,1),
    {}
    pub proof fn opened_receipt(&self,i:int,ctx:usize,m:Seq<u8>,ct:Seq<u8>)
        requires 0<=i,i+1<self.sent().len(),raw::addressed(self.sent()[i],ctx,m),
            self.sent()[i].1 matches Some(Reply::Response(_,wire,_)) && wire@==ct,
            self.sent()[i+1].0.port==Input::InitiatorReceive,self.sent()[i+1].0.address==Address::Message(1,1,1),
            self.sent()[i+1].0.value==Value::Receive(0,ct),
        ensures self.enrolled().is_some(),P::open_model(self.enrolled().unwrap().server().send_key(),0,Seq::empty(),ct)==Some(m),
            self.sent()[i+1].1 matches Some(Reply::Receipt(w)) && issued_outputs::wraps(w@,P::sha(ct)),
    {
        assert(self.marks@[i+1] is Sealed);
        let pair=self.marks@[i+1]->Sealed_0;
        assert(pair.on_wire()==Some((m,ct)));
    }
    pub proof fn first_response(&self,i:int,ctx:usize,ct:Seq<u8>,m:Seq<u8>)
        requires 0<=i,i+2<self.sent().len(),
            self.sent()[i].1 matches Some(Reply::Request(_,c,_)) && c@==ct,

            self.sent()[i+1].0.port==Input::ResponderReceive,self.sent()[i+1].0.address==issued_inputs::replica(query_driver::Call{channel:Input::ResponderReceive,context:ctx,session:0}),
            self.sent()[i].0.address==self.sent()[i+1].0.address,
            self.sent()[i+1].0.value==Value::Receive(0,ct),
            raw::addressed(self.sent()[i+2],ctx,m),m.len()<=65519,
        ensures self.sent()[i+1].1.is_none(),raw::published_length(Some(self.sent()[i+2]),ctx,m)==Some(m.len()+16),
            self.enrolled().is_some(),exists|p:Pair<P>| p.valid() && p.stable_keys(&self.enrolled().unwrap())
                && p.stage()==Phase::ResponseOnWire && #[trigger] p.on_wire()==Some((m,self.sent()[i+2].1.unwrap()->Response_1@)),
    {
        self.request_address(i);
        assert(ctx==0);
        let witness=self.marks@[i+3]->Sealed_0;
        assert(witness.on_wire()==Some((m,self.sent()[i+2].1.unwrap()->Response_1@)));
    }
}
impl<P:Primitives,G:RawPort> RawPort for Port<P,G> {
    closed spec fn sent(&self)->Seq<Row>{if self.valid(){self.rows@}else{Seq::empty()}}
    fn exchange(&mut self,input:&Submission<'_>)->(r:Option<Reply>){
        let mut previous=Self::empty();std::mem::swap(self,&mut previous);
        proof {use_type_invariant(&previous);}
        let ghost before=previous.mark();
        let ghost origin=previous.enrolled();
        let Port{mut engine,rows:Ghost(rows),marks:Ghost(marks)}=previous;
        let out=match &mut engine {Some(e)=>e.select(input),None=>None};
        let ghost next=match &engine {Some(e)=>e.mark(),None=>Mark::Inactive};
        let ghost extended=rows.push((input.event(),out));
        let ghost states=marks.push(next);
        assert forall|i:int| 0<=i<extended.len() implies relation(origin,states[i],(#[trigger] extended[i]).0,extended[i].1,states[i+1]) by {
            if i<rows.len(){assert(extended[i]==rows[i]);}else{assert(before==marks.last());}
        }
        *self=Self{engine,rows:Ghost(extended),marks:Ghost(states)};
        out
    }
}

}
