use super::*;
use vstd::prelude::*;

verus! {
pub enum Resident<P:Primitives> {
    First(Opening<P>), Second(Answer<P>), Application(Pair<P>), Closed,
}
impl<P:Primitives> Resident<P> {
    pub open spec fn valid(&self)->bool {
        match self {
            Self::First(a)=>a.valid(), Self::Second(a)=>a.valid(), Self::Application(a)=>a.valid(), Self::Closed=>true,
        }
    }
}
#[derive(Copy, Clone)]
pub enum Command<'a> {Respond, Finish, Send(&'a [u8]), Open(&'a [u8])}
#[derive(Debug)]
pub enum Output {Ignored, Rejected, Progress, Wire(Vec<u8>), Record(Vec<u8>)}

pub open spec fn applied<P:Primitives>(before:Resident<P>,after:Resident<P>,event:Command,out:Output)->bool {
    match (before,event) {
        (Resident::First(a),Command::Respond)=>match after {
            Resident::Second(b)=>out is Progress && b.session()==a.initiator_session() && b.first()==a.flight(),
            Resident::Closed=>out is Rejected, _=>false,
        },
        (Resident::Second(a),Command::Finish)=> after matches Resident::Application(b) &&
            out is Progress && b.session()==a.session() && b.stage()==Phase::Request
            && b.client().transcript()==seq![a.first(),a.flight()] && b.server().transcript()==b.client().transcript(),
        (Resident::Application(a),Command::Send(record))=>
            if (a.stage()==Phase::Request || a.stage()==Phase::Response) && record.len()<=65519 {
                match (after,out) {
                    (Resident::Application(b),Output::Wire(data)) =>
                        b.stable_keys(&a) && b.on_wire()==Some((record@,data@))
                        && data.len()==record.len()+16
                        && b.stage()==if a.stage()==Phase::Request {Phase::RequestOnWire} else {Phase::ResponseOnWire},
                    _=>false,
                }
            } else {before==after && out is Ignored},
        (Resident::Application(a),Command::Open(data))=>
            if a.stage()==Phase::RequestOnWire || a.stage()==Phase::ResponseOnWire {
                let (record,packet)=a.on_wire().unwrap();
                let key=if a.stage()==Phase::RequestOnWire {a.client().send_key()} else {a.server().send_key()};
                match (after,out) {
                    (Resident::Application(b),Output::Record(v)) =>
                        b.stable_keys(&a) && (data@==packet ==> v@==record)
                        && P::open_model(key,0,Seq::empty(),data@)==Some(v@)
                        && b.stage()==if a.stage()==Phase::RequestOnWire {Phase::Response} else {Phase::Done},
                    (Resident::Application(b),Output::Rejected)=>b.stable_keys(&a) && b.stage()==Phase::Failed && data@!=packet,
                    _=>false,
                }
            } else {before==after && out is Ignored},
        _=>before==after && out is Ignored,
    }
}

fn advance<P:Primitives>(before:Resident<P>,event:Command)->(out:(Resident<P>,Output))
    requires before.valid(),primitive_laws::<P>(),
    ensures out.0.valid(),applied(before,out.0,event,out.1),
{
    match (before,event) {
        (Resident::First(a),Command::Respond)=>match a.respond() {
            Some(second)=>(Resident::Second(second),Output::Progress),None=>(Resident::Closed,Output::Rejected),
        },
        (Resident::Second(a),Command::Finish)=>(Resident::Application(a.complete()),Output::Progress),
        (Resident::Application(mut a),Command::Send(record))=>{
            let result=match a.send(record) {Some(v)=>Output::Wire(v),None=>Output::Ignored};
            (Resident::Application(a),result)
        },
        (Resident::Application(mut a),Command::Open(packet))=>{
            let active=matches!(a.phase,Phase::RequestOnWire|Phase::ResponseOnWire);
            let result=match a.open(packet) {
                Some(v)=>Output::Record(v),None=>if active {Output::Rejected} else {Output::Ignored},
            };
            (Resident::Application(a),result)
        },
        (row,_)=>(row,Output::Ignored),
    }
}

pub open spec fn routed<P:Primitives>(before:Seq<Resident<P>>,after:Seq<Resident<P>>,id:usize,event:Command,out:Output)->bool {
    if id<before.len() {
        after.len()==before.len() && after==before.update(id as int,after[id as int])
            && applied(before[id as int],after[id as int],event,out)
    } else {before==after && out is Ignored}
}
pub open spec fn scheduled<P:Primitives>(states:Seq<Seq<Resident<P>>>,events:Seq<(usize,Command)>,answers:Seq<Output>)->bool {
    &&& states.len()==1+events.len() && answers.len()==events.len()
    &&& forall|i:int| 0<=i<events.len() ==> #[trigger] routed(states[i],states[i+1],events[i].0,events[i].1,answers[i])
}
pub struct Pool<P:Primitives> { rows:Vec<Resident<P>> }
impl<P:Primitives> Pool<P> {
    pub closed spec fn rows(&self)->Seq<Resident<P>> {self.rows@}
    pub open spec fn valid(&self)->bool {forall|i:int| 0<=i<self.rows().len() ==> #[trigger] self.rows()[i].valid()}
    pub fn new()->(p:Self) ensures p.valid(),p.rows()==Seq::<Resident<P>>::empty(),
    {Self{rows:Vec::new()}}
    pub fn enroll(&mut self,client:P,server:P,secret:&[u8;32],binding:&[u8;32])->(id:Option<usize>)
        requires old(self).valid(),
        ensures final(self).valid(),match id {
            Some(i)=>i==old(self).rows().len() && exists|a:Opening<P>|
                final(self).rows()==old(self).rows().push(Resident::First(a))
                && a.initiator_session().binding==*binding && a.initiator_session().key@==P::public_model(secret@),
            None=>*final(self)==*old(self),
        },
    {
        let row=Opening::start(client,server,secret,binding)?;
        let id=self.rows.len();
        let ghost new_row=Resident::First(row);
        self.rows.push(Resident::First(row));
        assert(new_row.valid());
        assert forall|j:int| 0<=j<self.rows.len() implies #[trigger] self.rows@[j].valid() by {
            if j==id {assert(self.rows@[j]==new_row);}
            else {assert(old(self).rows()[j].valid());}
        }
        Some(id)
    }
    pub fn step(&mut self,id:usize,event:Command)->(out:Output)
        requires old(self).valid(),primitive_laws::<P>(),
        ensures final(self).valid(),final(self).rows().len()==old(self).rows().len(),
            if id<old(self).rows().len() {
                &&& final(self).rows()==old(self).rows().update(id as int,final(self).rows()[id as int])
                &&& applied(old(self).rows()[id as int],final(self).rows()[id as int],event,out)
            } else {*final(self)==*old(self) && out is Ignored},
    {
        if id>=self.rows.len() {return Output::Ignored;}
        let mut row=Resident::Closed;
        self.rows.set_and_swap(id,&mut row);
        let (mut next,out)=advance(row,event);
        self.rows.set_and_swap(id,&mut next);
        assert(self.rows@ =~= old(self).rows().update(id as int,self.rows@[id as int]));
        out
    }

    /// Complete finite trace of the addressed production operations.
    pub fn schedule(&mut self,events:&[(usize,Command)])->(answers:Vec<Output>)
        requires old(self).valid(),primitive_laws::<P>(),
        ensures final(self).valid(), exists|states:Seq<Seq<Resident<P>>>|
            scheduled(states,events@,answers@) && states.first()==old(self).rows() && states.last()==final(self).rows(),
    {
        let mut answers=Vec::new();
        let ghost mut states=seq![self.rows()];
        let mut i=0usize;
        while i<events.len()
            invariant self.valid(), primitive_laws::<P>(), i<=events.len(), answers.len()==i,
                states.first()==old(self).rows(),states.last()==self.rows(),scheduled(states,events@.take(i as int),answers@),
            decreases events.len()-i,
        {
            let ghost before=self.rows();
            let (id,event)=events[i];
            let out=self.step(id,event);
            assert(routed(before,self.rows(),id,event,out));
            let ghost prior=states;
            let ghost prev_answers=answers@;
            answers.push(out);
            proof {
                states=states.push(self.rows());
                assert forall|j:int| 0<=j<i+1 implies #[trigger] routed(states[j],states[j+1],events@[j].0,events@[j].1,answers@[j]) by {
                    if j<i { assert(routed(prior[j],prior[j+1],events@.take(i as int)[j].0,events@.take(i as int)[j].1,prev_answers[j])); }
                }
                assert(scheduled(states,events@.take(i as int+1),answers@));
            }
            i+=1;
        }
        assert(events@.take(i as int) =~= events@);
        answers
    }
    pub fn emitted_flight(&self,id:usize)->(out:Option<[u8;48]>)
        ensures match out {
            Some(packet)=> id<self.rows().len() && match self.rows()[id as int] {
                Resident::First(a)=>packet@==a.flight(), Resident::Second(a)=>packet@==a.flight(), _=>false,
            },
            None=>id>=self.rows().len() || !(self.rows()[id as int] is First || self.rows()[id as int] is Second),
        },
    {
        if id>=self.rows.len() {return None;}
        match &self.rows[id] {
            Resident::First(a)=>Some(a.packet()),Resident::Second(a)=>Some(a.packet()),_=>None,
        }
    }
    /// A fresh matched pair may be moved out once for the real application.
    pub fn take_ready(&mut self,id:usize)->(out:Option<Pair<P>>)
        requires old(self).valid(),
        ensures final(self).valid(),out matches Some(p) ==> p.valid() && p.stage()==Phase::Request
            && id<old(self).rows().len() && old(self).rows()[id as int]==Resident::Application(p)
            && final(self).rows()==old(self).rows().update(id as int,Resident::Closed),
            out.is_none() ==> final(self).rows()==old(self).rows(),
    {
        if id>=self.rows.len() {return None;}
        let mut row=Resident::Closed;
        self.rows.set_and_swap(id,&mut row);
        match row {
            Resident::Application(p) if matches!(p.phase,Phase::Request)=>{
                assert(old(self).rows()[id as int].valid());
                assert(p.valid());
                assert(p.stage()==Phase::Request);
                Some(p)
            },
            mut original=>{ self.rows.set_and_swap(id,&mut original); assert(self.rows@ =~= old(self).rows()); None }
        }
    }
}
}
