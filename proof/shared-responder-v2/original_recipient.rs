//! Public labels are allocated by successful original driver enrollments before private registration.
use super::*;
use application_scheduler::{Scheduler,Event as WireEvent,Outcome,PrivateResponse,application_lane::Side,private_ports::Factory,
    flight_sessions::{Publication,SendResult,first_read_pool::flight_stream::{self as stream,flight_history::{Routed,query_driver::{Command as Setup,Action}}}}};
use mixed_receipt::Return;
use owned_application::borrowed_ideal_receipt::retry_private_port::LegacyStep;
#[cfg(verus_keep_ghost)]
use owned_application::borrowed_ideal_receipt::retry_private_port::quiet;
#[cfg(verus_keep_ghost)]
use application_scheduler::private_ports::ideal_port_events::Phase;

verus! {
#[derive(Copy,Clone)]
pub struct Opening {attempt:usize,context:usize,event:Ghost<nat>}
impl Opening {
    pub closed spec fn address(&self)->(usize,usize){(self.attempt,self.context)}
    pub closed spec fn index(&self)->nat{self.event@}
}
pub open spec fn recorded(rows:Seq<Opening>,calls:Seq<(Setup,Action)>)->bool {
    &&& forall|i:int| 0<=i<rows.len() ==> ({
        let o=#[trigger] rows[i];let a=o.address();o.index()<calls.len() && calls[o.index() as int]==(Setup::Attempt(a.1),Action::Enrolled(a.0))
    })
    &&& forall|i:int,j:int| 0<=i<j<rows.len() ==> (#[trigger] rows[i]).index()<(#[trigger] rows[j]).index()
}
proof fn record_attempt(rows:Seq<Opening>,calls:Seq<(Setup,Action)>,ctx:usize,act:Action)
    requires recorded(rows,calls),
    ensures ({
        let after=match act {Action::Enrolled(a)=>rows.push(Opening{attempt:a,context:ctx,event:Ghost(calls.len())}),_=>rows};
        recorded(after,calls.push((Setup::Attempt(ctx),act)))
    }),
{
    let after=match act {Action::Enrolled(a)=>rows.push(Opening{attempt:a,context:ctx,event:Ghost(calls.len())}),_=>rows};
    let log=calls.push((Setup::Attempt(ctx),act));
    assert forall|i:int| 0<=i<after.len() implies ({
        let o=#[trigger] after[i];let a=o.address();o.index()<log.len() && log[o.index() as int]==(Setup::Attempt(a.1),Action::Enrolled(a.0))
    }) by {
        if i<rows.len(){
            assert(after[i]==rows[i]);assert(rows[i].index()<calls.len());
            assert(log[rows[i].index() as int]==calls[rows[i].index() as int]);
        }
    }
    assert forall|i:int,j:int| 0<=i<j<after.len() implies (#[trigger] after[i]).index()<(#[trigger] after[j]).index() by {
        assert(after[i]==rows[i]);if j<rows.len(){assert(after[j]==rows[j]);}else{assert(rows[i].index()<calls.len());}
    }
}
pub struct Writers<'b>{opened:Vec<Opening>,owners:Vec<Option<Registered<'b>>>,log:Ghost<Seq<(Setup,Action)>>}
pub struct Bootstrap<'b,G:TrafficOracle,P:PublicProjection,D:Digest>{
    factory:Factory<'b>,machine:Scheduler<G,P,D>,writers:Writers<'b>,
}
impl<'b,G:TrafficOracle,P:PublicProjection,D:Digest> Bootstrap<'b,G,P,D> where G::Reply:SecondReply {
    pub open spec fn valid(&self)->bool {self.scheduler().valid() && self.connections().valid()}
    pub closed spec fn scheduler(&self)->Scheduler<G,P,D>{self.machine}
    pub closed spec fn connections(&self)->Writers<'b> {self.writers}
    pub fn new(factory:Factory<'b>,machine:Scheduler<G,P,D>)->(s:Self)
        requires machine.valid(),ensures s.valid(),s.connections().size()==0 && s.connections().allocations().len()==0,
    {Self{factory,machine,writers:Writers{opened:Vec::new(),owners:Vec::new(),log:Ghost(Seq::empty())}}}
    pub fn machine(&self)->(s:&Scheduler<G,P,D>) requires self.valid(),ensures s.valid(),{&self.machine}

    fn allocate(&mut self,context:usize)->(out:(Action,Option<usize>))
        requires old(self).valid(),
        ensures final(self).valid(),out.0 is Enrolled <==> out.1.is_some(),
            out.1 matches Some(label) ==> ({
                &&& label==old(self).connections().size() && final(self).connections().size()==label+1
                &&& final(self).connections().address(label)==Some((out.0->Enrolled_0,context))
                &&& final(self).connections().grant(label).is_none()
            }),
            final(self).connections().allocations()==old(self).connections().allocations().push((Setup::Attempt(context),out.0)),
            out.1 matches Some(label) ==> final(self).connections().allocation_index(label)==Some(old(self).connections().allocations().len()),
            out.1.is_none() ==> final(self).connections().openings()==old(self).connections().openings() && final(self).connections().registrations()==old(self).connections().registrations(),
            forall|i:usize| i<old(self).connections().size() ==> final(self).connections().address(i)==old(self).connections().address(i),
    {
        let ghost rows=self.writers.slots();
        let ghost history=self.writers.allocations();
        let action=self.machine.setup(Setup::Attempt(context));
        let ghost at=self.writers.allocations().len();
        proof {
            record_attempt(self.writers.opened@,self.writers.allocations(),context,action);
            self.writers.log=Ghost(self.writers.allocations().push((Setup::Attempt(context),action)));
        }
        if let Action::Enrolled(attempt)=action {
            let label=self.writers.opened.len();
            self.writers.opened.push(Opening{attempt,context,event:Ghost(at)});
            self.writers.owners.push(None);
            assert forall|i:usize| i<self.writers.size() implies self.writers.correct(i) by {
                if i<label {assert(old(self).writers.correct(i));}
            }
            assert(self.writers.slots()==rows.push(Opening{attempt,context,event:Ghost(at)}));
            assert(recorded(self.writers.slots(),self.writers.allocations()));
            assert(self.writers.valid());
            (action,Some(label))
        }else{
            assert forall|i:usize| i<self.writers.size() implies self.writers.correct(i) by {assert(old(self).writers.correct(i));}
            assert(self.writers.slots()==rows && self.writers.allocations()==history.push((Setup::Attempt(context),action)));
            assert(recorded(self.writers.slots(),self.writers.allocations()));
            assert(self.writers.valid());
            (action,None)
        }
    }
    pub fn open(&mut self,context:usize)->(label:Option<usize>)
        requires old(self).valid(),
        ensures final(self).valid(),label matches Some(s) ==> s==old(self).connections().size() &&
            final(self).connections().size()==s+1 && final(self).connections().address(s).is_some() &&
            final(self).connections().address(s).unwrap().1==context && final(self).connections().grant(s).is_none(),
            label matches Some(s) ==> final(self).connections().allocation_index(s)==Some(old(self).connections().allocations().len()),
            label.is_none() ==> final(self).connections().openings()==old(self).connections().openings() && final(self).connections().registrations()==old(self).connections().registrations(),
            forall|i:usize| i<old(self).connections().size() ==> final(self).connections().address(i)==old(self).connections().address(i),
    {self.allocate(context).1}
    pub fn setup(&mut self,cmd:Setup)->(action:Action)
        requires old(self).valid(),ensures final(self).valid(),
            (cmd is Attempt && action is Enrolled) ==> ({
                let n=old(self).connections().size();final(self).connections().size()==n+1 && final(self).connections().address(n as usize)==Some((action->Enrolled_0,cmd->Attempt_0))
            }),
            cmd is Attempt ==> final(self).connections().allocations()==old(self).connections().allocations().push((cmd,action)),
            !(cmd is Attempt) ==> final(self).connections()==old(self).connections(),
    {match cmd {Setup::Attempt(c)=>self.allocate(c).0,_=>self.machine.setup(cmd)}}

    pub fn initiate(&mut self,id:usize)->(r:Publication)
        requires old(self).valid(),ensures final(self).valid(),final(self).connections()==old(self).connections(),
    {self.machine.initiate(id)}

    pub fn write_first(&mut self,id:usize,transfer:stream::Transfer<usize>)->(r:SendResult)
        requires old(self).valid(),ensures final(self).valid(),final(self).connections()==old(self).connections(),
    {self.machine.write_first(id,transfer)}

    pub fn first_flush(&mut self,id:usize,ok:bool)->(r:bool)
        requires old(self).valid(),ensures final(self).valid(),final(self).connections()==old(self).connections(),
    {self.machine.first_flush(id,ok)}

    pub fn open_responder(&mut self,id:usize)->(r:bool)
        requires old(self).valid(),ensures final(self).valid(),final(self).connections()==old(self).connections(),
    {self.machine.open_responder(id)}

    pub fn read_first(&mut self,id:usize,event:stream::Transfer<&[u8]>)->(r:bool)
        requires old(self).valid(),ensures final(self).valid(),final(self).connections()==old(self).connections(),
    {self.machine.read_first(id,event)}

    pub fn respond(&mut self,id:usize)->(r:Option<Routed<G::Reply>>)
        requires old(self).valid(),ensures final(self).valid(),final(self).connections()==old(self).connections(),
    {self.machine.respond(id)}

    pub fn step(&mut self,side:Side,id:usize,event:WireEvent)->(r:Outcome)
        requires old(self).valid(),ensures final(self).valid(),final(self).connections()==old(self).connections(),
    {self.machine.step(side,id,event)}

    pub fn bind<X:Primitives,A:Handler>(self)->(out:(Writers<'b>,Ledger<'b,G,P,D,X,A>,Registrar<'b>))
        requires self.valid(),ensures out.0==self.connections(),out.0.valid(),out.1.valid(),out.1.base().view().machine()==self.scheduler(),
    {let (ledger,registrar)=Ledger::bind(self.factory,self.machine);(self.writers,ledger,registrar)}
}
impl<'b> Writers<'b>{
    pub closed spec fn slots(&self)->Seq<Opening>{self.opened@}
    pub closed spec fn allocations(&self)->Seq<(Setup,Action)> {self.log@}
    pub open spec fn allocation_index(&self,label:usize)->Option<nat> {
        if label<self.slots().len(){Some(self.slots()[label as int].index())}else{None}
    }
    pub closed spec fn openings(&self)->Seq<(usize,usize)> {
        Seq::new(self.opened.len() as nat, |i:int| (self.opened@[i].attempt,self.opened@[i].context))
    }
    pub closed spec fn registrations(&self)->Seq<Option<Registered<'b>>>{self.owners@}
    pub open spec fn size(&self)->nat {self.slots().len()}
    pub open spec fn address(&self,label:usize)->Option<(usize,usize)> {
        if label<self.size(){Some(self.slots()[label as int].address())}else{None}
    }
    pub closed spec fn registration(&self,label:usize)->Option<Registered<'b>> {
        if label<self.owners.len() {self.owners@[label as int]}else{None}
    }
    pub open spec fn grant(&self,label:usize)->Option<Grant> {
        match self.registration(label){Some(r)=>Some(r.grant()),None=>None}
    }
    pub open spec fn correct(&self,label:usize)->bool {
        self.registration(label) matches Some(r) ==> r.valid() && self.address(label)==Some(r.grant().address())
    }
    pub open spec fn valid(&self)->bool{
        &&& self.size()==self.registrations().len()
        &&& forall|i:usize| i<self.size() ==> #[trigger] self.correct(i)
        &&& recorded(self.slots(),self.allocations())
    }
    pub fn registered(&self,label:usize)->(r:Option<&Registered<'b>>)
        requires self.valid(),ensures r.is_some()==self.registration(label).is_some(),r matches Some(v) ==> Some(*v)==self.registration(label) && v.valid(),
    {
        if label>=self.owners.len(){return None;}
        assert(self.correct(label));
        self.owners[label].as_ref()
    }
    pub fn authenticate<G:TrafficOracle,P:PublicProjection,D:Digest,X:Primitives,A:Handler>(
        &mut self,label:usize,ledger:&mut Ledger<'b,G,P,D,X,A>,registrar:&Registrar<'b>,pool:&mut Pool<X>,handler:A,request:usize,response:usize,
    )->(choice:Choice) where G::Reply:SecondReply,
        requires old(self).valid(),old(ledger).valid(),old(pool).valid(),handler.ready(),
        ensures final(self).valid(),final(ledger).valid(),final(pool).valid(),final(self).openings()==old(self).openings(),final(self).allocations()==old(self).allocations(),
            (choice==Choice::Waiting)==(label>=old(self).size()),(choice==Choice::Already)==old(self).registration(label).is_some(),
            choice!=Choice::Accepted ==> *final(self)==*old(self) && final(ledger).base().view()==old(ledger).base().view() &&
                final(ledger).log()==old(ledger).log() && final(pool).rows()==old(pool).rows(),
            choice==Choice::Accepted ==> ({
                let r=final(self).registration(label).unwrap();let g=r.grant();
                &&& old(self).registration(label).is_none() && final(self).registration(label).is_some()
                &&& old(self).address(label)==Some(g.address()) && r.identity().limits()==(request,response)
                &&& final(self).registrations()==old(self).registrations().update(label as int,Some(r))
                &&& late::old_origin(*old(ledger),*final(ledger),*old(pool),*final(pool),g,g.address().0,g.address().1,request,g.seat())
            }),
    {
        if label>=self.owners.len(){return Choice::Waiting;}
        if self.owners[label].is_some(){return Choice::Already;}
        let o=self.opened[label];
        let Some(r)=Registered::connect(ledger,registrar,pool,o.attempt,o.context,handler,request,response) else{return Choice::Declined;};
        self.owners.set(label,Some(r));
        assert forall|i:usize| i<self.size() implies self.correct(i) by {
            if i!=label{assert(old(self).correct(i));}
        }
        Choice::Accepted
    }
    pub fn prompt<S:PromptSource>(&mut self,label:usize,source:&mut S)->(c:Choice)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).openings()==old(self).openings(),final(self).allocations()==old(self).allocations(),final(self).grant(label)==old(self).grant(label),
            old(self).registration(label).is_none() ==> c==Choice::Waiting && *final(self)==*old(self),
            forall|i:usize| i!=label ==> final(self).registration(i)==old(self).registration(i),
    {
        if label>=self.owners.len() || self.owners[label].is_none(){return Choice::Waiting;}
        assert(self.correct(label));
        let mut item=None;self.owners.set_and_swap(label,&mut item);
        let mut r=item.unwrap();let c=r.prompt(source);self.owners.set(label,Some(r));
        assert forall|i:usize| i<self.size() implies self.correct(i) by {if i!=label{assert(old(self).correct(i));}}
        c
    }

    pub fn submit<G:TrafficOracle,P:PublicProjection,D:Digest,X:Primitives,A:Handler>(&mut self,label:usize,ledger:&mut Ledger<'b,G,P,D,X,A>)->(c:Choice) where G::Reply:SecondReply
        requires old(self).valid(),old(ledger).valid(),
        ensures final(self).valid(),final(ledger).valid(),final(self).openings()==old(self).openings(),final(self).allocations()==old(self).allocations(),final(self).grant(label)==old(self).grant(label),
            old(self).registration(label).is_none() ==> c==Choice::Waiting && *final(self)==*old(self),
            forall|i:usize| i!=label ==> final(self).registration(i)==old(self).registration(i),
    {
        if label>=self.owners.len() || self.owners[label].is_none(){return Choice::Waiting;}
        assert(self.correct(label));
        let mut item=None;self.owners.set_and_swap(label,&mut item);
        let mut r=item.unwrap();let c=r.submit(ledger);self.owners.set(label,Some(r));
        assert forall|i:usize| i<self.size() implies self.correct(i) by {if i!=label{assert(old(self).correct(i));}}
        c
    }

    pub open spec fn window<G:TrafficOracle,P:PublicProjection,D:Digest,X:Primitives,A:Handler>(
        &self,ledger:&Ledger<'b,G,P,D,X,A>,label:usize,
    )->Option<(bool,Seq<u8>)> where G::Reply:SecondReply {
        match self.grant(label){
            Some(g) if ledger.base().matches(g)=>mixed_receipt::original_window(*ledger,g.seat()),_=>None,
        }
    }
    pub fn step<G:TrafficOracle,P:PublicProjection,D:Digest,X:Primitives,A:Handler,H:Host>(
        &mut self,label:usize,ledger:&mut Ledger<'b,G,P,D,X,A>,host:&mut H,want_wire:bool,want_private:bool,
    )->(out:(Option<Return>,Option<PrivateResponse>,Ghost<(Option<Grant>,LegacyStep)>)) where G::Reply:SecondReply,
        requires old(self).valid(),old(ledger).valid(),
        ensures final(self).valid(),final(ledger).valid(),final(self).openings()==old(self).openings(),final(self).allocations()==old(self).allocations(),
            final(self).grant(label)==old(self).grant(label),out.2@.0==old(self).grant(label),out.2@.1.returned==out.1,
            forall|i:usize| i!=label ==> final(self).registration(i)==old(self).registration(i),
            want_wire ==> mixed_receipt::observed(*old(host),*final(host),label,old(self).window(old(ledger),label),out.0),
            !want_wire ==> *final(host)==*old(host) && out.0.is_none(),
            !want_private ==> out.2@.1==quiet() && *final(self)==*old(self) && final(ledger).log()==old(ledger).log(),
            !want_private && !want_wire ==> *final(ledger)==*old(ledger),
            out.2@.1.authorized==joint_port_delivery::completion_delta(old(ledger).log(),final(ledger).log()),
            out.1.is_none() ==> out.2@.1.observed.len()==0 && out.2@.1.authorized.len()==0 && final(self).registrations()==old(self).registrations(),
            out.1 matches Some(r) ==> ({
                let g=old(self).grant(label);
                &&& g.is_some() && out.2@.1.observed==joint_port_delivery::answer(g.unwrap(),r.record@)
                &&& if out.2@.1.phase==Some(Phase::ValidatedOnly){out.2@.1.authorized.len()==0}
                    else{out.2@.1.authorized==out.2@.1.observed && out.2@.1.phase==Some(Phase::Completed)}
            }),
            old(self).registration(label).is_none() ==> *final(ledger)==*old(ledger) && *final(host)==*old(host) &&
                out.0.is_none() && out.1.is_none() && out.2@.1==quiet(),
    {
        let Some(active)=self.registered(label) else{return (None,None,Ghost((None,quiet())));};
        let ghost g=active.grant();
        let returned=if want_wire && ledger.owns_receipt(&active.service) {
            mixed_receipt::original(ledger,active.wire,label,host)
        }else{None};
        if !want_private {return (returned,None,Ghost((Some(g),quiet())));}
        assert(self.correct(label));
        let mut item=None;self.owners.set_and_swap(label,&mut item);
        let mut r=item.unwrap();
        let (record,Ghost(p))=r.owner.poll(ledger);
        self.owners.set(label,Some(r));
        proof {
            assert forall|i:usize| i<self.size() implies self.correct(i) by {if i!=label{assert(old(self).correct(i));}}
            if record.is_none() {assert(self.owners@ =~= old(self).owners@);}
        }
        (returned,record,Ghost((Some(g),p)))
    }
}
}
