//! An addressed operation stays outstanding until its own physical call returns.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{addressed::Address,eager,forward::PublicPort,ideal,joint as g,network_ideal as net,
    offer_buffer as o,routing as r,schedule as s,wire_port as w};

verus! {
pub enum Returned {Data(Vec<u8>,bool),Absent,NoApplication}
impl Returned {
    pub open spec fn part(self)->w::Part {
        match self {Self::Data(b,e)=>w::Part::Bytes(b,e),Self::Absent=>w::Part::Absent,Self::NoApplication=>w::Part::NoApplication}
    }
    pub open spec fn answer(self)->r::Answer {w::part(self.part()).unwrap()}
    pub open spec fn fits(self,k:w::Read)->bool {w::result(k,Some(w::Reply::Fragment(k,self.part())))==Some(self.answer())}
}
pub enum Status {Waiting,Returned(Returned),Fault}

// The backend owns an affine call handle. Waiting is a poll of that handle.
// A backend may report a returned transport fault separately from a framed reply.
pub trait Backend:Sized {
    type Ticket;
    spec fn submitted(&self)->nat;
    spec fn finished(&self)->nat;
    spec fn active(&self)->Option<w::Read>;
    spec fn owns(&self,t:&Self::Ticket)->bool;
    spec fn identity(t:&Self::Ticket)->nat;
    fn submit(&mut self,k:w::Read)->(ticket:Self::Ticket)
        requires old(self).active().is_none(),
        ensures Self::identity(&ticket)==old(self).submitted(),final(self).active()==Some(k),final(self).owns(&ticket),final(self).submitted()==old(self).submitted()+1,
            final(self).finished()==old(self).finished();
    fn poll(&mut self,ticket:&mut Self::Ticket)->(status:Status)
        requires old(self).active().is_some(),old(self).owns(old(ticket)),
        ensures final(self).submitted()==old(self).submitted(),
            match status {
                Status::Waiting=>final(self).active()==old(self).active() && final(self).owns(final(ticket)) && Self::identity(final(ticket))==Self::identity(old(ticket)) &&
                    final(self).finished()==old(self).finished(),
                _=>final(self).active().is_none() && final(self).finished()==old(self).finished()+1,
            },
            status matches Status::Returned(v) ==> v.fits(old(self).active().unwrap());
}

pub struct Seat<B:Backend> {device:B,failed:bool,call:Option<(w::Read,B::Ticket)>}
impl<B:Backend> Seat<B> {
    pub closed spec fn key(&self)->Option<w::Read> {match self.call{Some((k,_))=>Some(k),None=>None}}
    pub closed spec fn ticket(&self)->Option<nat> {match self.call {Some((_,t))=>Some(B::identity(&t)),None=>None}}
    pub closed spec fn failed(&self)->bool {self.failed}
    pub closed spec fn device(&self)->B {self.device}
    pub closed spec fn valid(&self)->bool {
        (!self.failed || self.call.is_none()) && self.key()==self.device.active() && (self.call matches Some((_,t)) ==> self.device.owns(&t)) &&
        self.device.submitted()==self.device.finished()+(if self.key().is_some(){1nat}else{0nat})
    }
    pub fn idle(device:B)->(s:Self)
        requires device.active().is_none(),device.submitted()==device.finished(),
        ensures s.valid(),s.device()==device,s.key().is_none(),!s.failed(),
    {Seat{device,call:None,failed:false}}
}
pub enum Event {Wait(w::Read),Complete(w::Read,Returned),Fault(w::Read),Denied,Halt}
pub open spec fn query(k:w::Read)->r::Read {r::Read{address:k.socket as nat,budget:k.budget as nat}}
pub open spec fn memory(m:ideal::Memory,event:Event)->ideal::Memory {
    match event {Event::Complete(k,v)=>ideal::ingest(m,s::Public::Read(query(k),v.answer())),_=>m}
}
pub struct Table<B:Backend>{rows:Vec<Seat<B>>,public:Ghost<ideal::Memory>,halted:bool}
impl<B:Backend> Table<B>{
    pub closed spec fn seats(&self)->Seq<Seat<B>>{self.rows@}
    pub closed spec fn mem(&self)->ideal::Memory{self.public@}
    pub closed spec fn stopped(&self)->bool{self.halted}
    pub open spec fn valid(&self)->bool{
        forall|i:int|0<=i<self.seats().len() ==> {
            let seat=#[trigger] self.seats()[i];
            seat.valid() && (seat.key() matches Some(k) ==> k.socket==i && w::query(self.mem(),query(k))==Some(k))
        }
    }
    pub open spec fn local(&self,before:&Self,id:usize)->bool{
        self.seats().len()==before.seats().len() && forall|i:int|0<=i<self.seats().len() && i!=id ==>
            #[trigger] self.seats()[i]==before.seats()[i]
    }
    pub fn new(rows:Vec<Seat<B>>,Ghost(m):Ghost<ideal::Memory>)->(s:Self)
        requires forall|i:int|0<=i<rows.len() ==> #[trigger] rows[i].valid() && rows[i].key().is_none(),
        ensures s.valid(),s.mem()==m,s.seats()==rows@,!s.stopped(),
    {Table{rows,public:Ghost(m),halted:false}}

    pub fn begin(&mut self,k:w::Read)->(event:Event)
        requires old(self).valid(),w::query(old(self).mem(),query(k))==Some(k),
        ensures final(self).valid(),final(self).local(old(self),k.socket),final(self).mem()==old(self).mem(),
            final(self).stopped()==old(self).stopped(),
            if old(self).stopped() || k.socket>=old(self).seats().len() || old(self).seats()[k.socket as int].key().is_some() || old(self).seats()[k.socket as int].failed() {
                event is Denied && *final(self)==*old(self)
            } else {
                let oldrow=old(self).seats()[k.socket as int];let row=final(self).seats()[k.socket as int];
                event==Event::Wait(k) && row.key()==Some(k) && row.ticket()==Some(oldrow.device().submitted()) && row.device().submitted()==oldrow.device().submitted()+1 &&
                    row.device().finished()==oldrow.device().finished()
            },
    {
        if self.halted || k.socket>=self.rows.len() || self.rows[k.socket].call.is_some() || self.rows[k.socket].failed{return Event::Denied;}
        let seat=&mut self.rows[k.socket];let ticket=seat.device.submit(k);seat.call=Some((k,ticket));Event::Wait(k)
    }

    pub fn poll(&mut self,k:w::Read)->(event:Event)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).local(old(self),k.socket),final(self).stopped()==old(self).stopped(),
            final(self).mem()==memory(old(self).mem(),event),
            if old(self).stopped() || k.socket>=old(self).seats().len() || old(self).seats()[k.socket as int].key()!=Some(k) {
                event is Denied && *final(self)==*old(self)
            } else {
                let oldrow=old(self).seats()[k.socket as int];let row=final(self).seats()[k.socket as int];
                &&& row.device().submitted()==oldrow.device().submitted()
                &&& match event {
                    Event::Wait(key)=>key==k && row.key()==Some(k) && row.ticket()==oldrow.ticket() && row.device().finished()==oldrow.device().finished(),
                    Event::Complete(key,v)=>key==k && v.fits(k) && row.key().is_none() && row.device().finished()==oldrow.device().finished()+1,
                    Event::Fault(key)=>key==k && row.failed() && row.key().is_none() && row.device().finished()==oldrow.device().finished()+1,
                    _=>false,
                }
            },
    {
        if self.halted || k.socket>=self.rows.len(){return Event::Denied;}
        let Some((key,_))=&self.rows[k.socket].call else{return Event::Denied;};
        if key.socket!=k.socket || key.phase!=k.phase || key.offset!=k.offset || key.budget!=k.budget{return Event::Denied;}
        let seat=&mut self.rows[k.socket];let (_,ticket)=seat.call.as_mut().unwrap();
        let outcome=seat.device.poll(ticket);
        match outcome {
            Status::Waiting=>Event::Wait(k),
            Status::Fault=>{seat.call=None;seat.failed=true;Event::Fault(k)},
            Status::Returned(v)=>{
                seat.call=None;let event=Event::Complete(k,v);self.public=Ghost(memory(self.public@,event));
                proof {
                    assert forall|i:int|0<=i<self.seats().len() && i!=k.socket && (#[trigger] self.seats()[i]).key().is_some() implies {
                        let j=self.seats()[i].key().unwrap();
                        w::query(self.mem(),query(j))==Some(j)
                    } by {
                        let j=self.seats()[i].key().unwrap();
                        assert(old(self).seats()[i]==self.seats()[i]);assert(j.socket==i);
                        assert(self.mem().cursors[i]==old(self).mem().cursors[i]);
                    }
                }
                event
            },
        }
    }
    pub fn halt(&mut self)->(event:Event)
        ensures final(self).stopped(),final(self).seats()==old(self).seats(),final(self).mem()==old(self).mem(),event is Halt,
    {self.halted=true;Event::Halt}
}

// Embed a completed fragment into the original generator's exact command,
// public memory and receipt queue. This one-reply port is internal to the proof.
pub struct CompletionPort {reply:Option<w::Reply>,calls:Ghost<nat>}
impl PublicPort for CompletionPort {
    type State=Option<w::Reply>;type Command=w::Command;type Reply=w::Reply;
    closed spec fn state(&self)->Self::State{self.reply}
    closed spec fn calls(&self)->nat{self.calls@}
    open spec fn transition(s:Self::State,_:w::Command)->(Self::State,w::Reply){(None,s.unwrap_or(w::Reply::Unavailable))}
    fn dispatch(&mut self,_:w::Command)->(out:w::Reply){
        self.calls=Ghost(self.calls@+1);self.reply.take().unwrap_or(w::Reply::Unavailable)
    }
}
pub proof fn eager_completion<D:Hash>(k:w::Read,v:Returned,idx:Seq<Address>,x:net::State<CompletionPort>,rules:o::Rules,
    b:g::Bytes,c:net::Coin)
    requires w::query(x.1.0,query(k))==Some(k),v.fits(k),x.0.1==Some(w::Reply::Fragment(k,v.part())),
    ensures ({
        let (m,e,private)=eager::world::<CompletionPort,D>(idx,w::generator::<CompletionPort>(rules))(x,b,s::Action::Read(query(k)),c);
        &&& e==s::Public::Read(query(k),v.answer()) && private==seq![] && m.0==(x.0.0,None)
        &&& m.1==(memory(x.1.0,Event::Complete(k,v)),x.1.1)
    }),
{}
pub fn poll_eager<B:Backend,D:Hash>(table:&mut Table<B>,k:w::Read,Ghost(idx):Ghost<Seq<Address>>,
    Ghost(x):Ghost<net::State<CompletionPort>>,Ghost(rules):Ghost<o::Rules>,Ghost(b):Ghost<g::Bytes>,Ghost(c):Ghost<net::Coin>)
    ->(event:Event)
    requires old(table).valid(),old(table).mem()==x.1.0,
    ensures final(table).valid(),final(table).local(old(table),k.socket),
        match event {
            Event::Complete(key,v)=>{
                let start=((x.0.0,Some(w::Reply::Fragment(k,v.part()))),x.1);
                let (next,e,private)=eager::world::<CompletionPort,D>(idx,w::generator::<CompletionPort>(rules))(
                    start,b,s::Action::Read(query(k)),c);
                &&& key==k && e==s::Public::Read(query(k),v.answer()) && next.1==(final(table).mem(),x.1.1)
                &&& next.0==(x.0.0,None) && private==seq![]
            },
            Event::Wait(key)=>key==k && final(table).mem()==old(table).mem() && final(table).seats()[k.socket as int].key()==Some(k),
            _=>final(table).mem()==old(table).mem(),
        },
{
    let event=table.poll(k);
    let ghost witness=event; proof {if let Event::Complete(_,v)=witness {
        let start=((x.0.0,Some(w::Reply::Fragment(k,v.part()))),x.1);
        eager_completion::<D>(k,v,idx,start,rules,b,c);
    }}
    event
}

// The extended trace keeps waits as public events. Only its completion
// projection can be compared to the original synchronous read schedule.
pub open spec fn completed(events:Seq<Event>)->Seq<s::Public> decreases events.len(){
    if events.len()==0 {seq![]} else {
        let old=completed(events.drop_last());
        match events.last(){Event::Complete(k,v)=>old.push(s::Public::Read(query(k),v.answer())),_=>old}
    }
}
pub open spec fn after(m:ideal::Memory,events:Seq<Event>)->ideal::Memory decreases events.len() {
    if events.len()==0 {m} else {memory(after(m,events.drop_last()),events.last())}
}
pub open spec fn ingest(m:ideal::Memory,events:Seq<s::Public>)->ideal::Memory decreases events.len(){
    if events.len()==0 {m} else {ideal::ingest(ingest(m,events.drop_last()),events.last())}
}
pub proof fn projection(m:ideal::Memory,events:Seq<Event>)
    ensures after(m,events)==ingest(m,completed(events)),decreases events.len(),
{
    if events.len()>0 {
        let prior=events.drop_last();projection(m,prior);
        if let Event::Complete(k,v)=events.last() {
            let event=s::Public::Read(query(k),v.answer());
            assert(completed(prior).push(event).drop_last() =~= completed(prior));
        }
    }
}

pub proof fn wait_and_absence(m:ideal::Memory,k:w::Read)
    requires w::query(m,query(k))==Some(k),
    ensures memory(m,Event::Wait(k))==m,
        Returned::Absent.fits(k),
        memory(m,Event::Complete(k,Returned::Absent)).cursors[k.socket as int]==(r::Cursor{phase:k.phase as nat+1,offset:0}),
        memory(m,Event::Complete(k,Returned::Absent))!=memory(m,Event::Wait(k)),
{w::representable(m,query(k));}

pub proof fn distinguish_wait(m:ideal::Memory,k:w::Read)
    ensures seq![Event::Wait(k)]!=Seq::<Event>::empty(),
        completed(seq![Event::Wait(k)])==completed(seq![]),
        after(m,seq![Event::Wait(k)])==after(m,seq![]),
{assert(seq![Event::Wait(k)].drop_last() =~= Seq::<Event>::empty());}

}
