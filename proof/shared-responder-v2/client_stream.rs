//! Socket-local progress for the V2 honest client. Only the owner of the
//! dispatcher can select a game attempt, using the offer delivered on this socket.
use approved_first::{Admission,Clients,Decision};
use client_stream_io::{Action,Event,Phase,Stream,StreamView};
#[cfg(verus_keep_ghost)]
use client_stream_io::{accepted,next,observed,valid};
use confined_boundary::{client,policy};
use issued_outputs::RawPort;
use query_driver::{Call,Input};
use run_custody::ApplicationRoute;
use vstd::prelude::*;
use wire_origin::{Answer,Flight,Log,Payload};

verus! {
pub struct Binding<'p> {
    pub policy:policy::Policy<'p>,
    pub attempt:Option<usize>,
    pub offer:Seq<u8>,
    pub first_at:Option<int>,
    pub finish_at:Option<int>,
}
pub open spec fn internal(p:Phase)->bool { matches!(p,Phase::Approve|Phase::First|Phase::Finish) }
pub open spec fn before_first(p:Phase)->bool {
    matches!(p,Phase::ChallengeHeader|Phase::ChallengeBody|Phase::ChallengeFlush|Phase::OfferHeader|Phase::OfferBody|Phase::Approve)
}
pub open spec fn bound<'p>(v:StreamView,b:Binding<'p>,ds:Seq<Decision<'p>>,log:Log)->bool {
    &&& valid(v)
    &&& (v.phase!=Phase::Closed ==> (b.attempt.is_none()==before_first(v.phase)))
    &&& (b.attempt matches Some(a) ==> a<ds.len() && ds[a as int].policy==b.policy
            && ds[a as int].nonce==v.nonce && ds[a as int].body==b.offer)
    &&& (v.phase!=Phase::Closed ==> (b.first_at.is_none()==(before_first(v.phase)||v.phase==Phase::First)))
    &&& (b.first_at matches Some(i) ==> {
        let a=b.attempt.unwrap();let d=ds[a as int];
        &&& b.attempt.is_some() && d.cut.len()<=i<log.len()
        &&& log[i]==(Call{channel:Input::InitiatorFirst,context:d.source().context,session:a},Payload::First,Answer::First(v.first))
    })
    &&& (v.phase==Phase::Connected)==b.finish_at.is_some()
    &&& (b.finish_at matches Some(j) ==> {
        let a=b.attempt.unwrap();let d=ds[a as int];
        &&& b.first_at.is_some() && b.first_at.unwrap()<j<log.len()
        &&& log[j].0==Call{channel:Input::InitiatorFinish,context:d.source().context,session:a}
        &&& log[j].1 matches Payload::Finish(f) && f@==v.input
        &&& log[j].2==Answer::Finished
    })
}
proof fn preserved<'p>(v:StreamView,b:Binding<'p>,ds:Seq<Decision<'p>>,es:Seq<Decision<'p>>,l:Log,k:Log)
    requires bound(v,b,ds,l),ds.is_prefix_of(es),l.is_prefix_of(k),
    ensures bound(v,b,es,k),
{
    if let Some(a)=b.attempt {assert(ds[a as int]==es[a as int]);}
    if let Some(i)=b.first_at {assert(l[i]==k[i]);}
    if let Some(j)=b.finish_at {assert(l[j]==k[j]);}
}

pub struct Socket<'p,C:client::Primitives> {
    stream:Stream,checker:C,policy:policy::Policy<'p>,attempt:Option<usize>,
    offer:Ghost<Seq<u8>>,first_at:Ghost<Option<int>>,finish_at:Ghost<Option<int>>,
}
impl<'p,C:client::Primitives> Socket<'p,C> {
    pub closed spec fn view(&self)->StreamView {self.stream.view()}
    pub closed spec fn binding(&self)->Binding<'p> {Binding{policy:self.policy,attempt:self.attempt,offer:self.offer@,
        first_at:self.first_at@,finish_at:self.finish_at@}}
    fn drive<G:RawPort,R:ApplicationRoute>(&mut self,clients:&mut Clients<'p,C,G,R>)->(moved:bool)
        requires old(clients).valid(),bound(old(self).view(),old(self).binding(),old(clients).approvals(),old(clients).log()),
        ensures final(clients).valid(),bound(final(self).view(),final(self).binding(),final(clients).approvals(),final(clients).log()),
            old(clients).log().is_prefix_of(final(clients).log()),old(clients).approvals().is_prefix_of(final(clients).approvals()),
            moved==internal(old(self).view().phase),
            !moved ==> final(self).view()==old(self).view() && final(self).binding()==old(self).binding() && final(clients).log()==old(clients).log(),
            final(self).binding().attempt!=old(self).binding().attempt ==> old(self).binding().attempt.is_none()
                && (final(self).binding().attempt matches Some(n) && n==old(clients).approvals().len()),
            old(self).view().phase!=Phase::Approve ==> final(self).binding().attempt==old(self).binding().attempt,
            old(self).view().phase==Phase::Approve ==> final(self).binding().offer==old(self).view().input && final(clients).log()==old(clients).log(),
            old(self).view().phase==Phase::First ==> ({
                let id=old(self).binding().attempt.unwrap();let d=old(clients).approvals()[id as int];
                &&& final(clients).log().len()<=old(clients).log().len()+1
                &&& (final(clients).log()!=old(clients).log() ==> final(clients).log().last().0==Call{channel:Input::InitiatorFirst,context:d.source().context,session:id})
                &&& (final(self).view().phase!=Phase::Closed ==> final(self).binding().first_at==Some(old(clients).log().len() as int))
            }),
            old(self).view().phase==Phase::Finish ==> ({
                let id=old(self).binding().attempt.unwrap();let d=old(clients).approvals()[id as int];
                &&& final(clients).log().len()<=old(clients).log().len()+1
                &&& (final(clients).log()!=old(clients).log() ==> {
                    let row=final(clients).log().last();
                    &&& row.0==Call{channel:Input::InitiatorFinish,context:d.source().context,session:id}
                    &&& row.1 matches Payload::Finish(f) && f@==old(self).view().input
                })
                &&& (final(self).view().phase!=Phase::Closed ==> final(self).binding().finish_at==Some(old(clients).log().len() as int)
                    && final(clients).raw().last().1==Some(issued_outputs::Reply::Finish(issued_outputs::Status::Ok)))
            }),
    {
        let ghost v=self.view();let ghost b=self.binding();
        let ghost ds=clients.approvals();let ghost log=clients.log();
        match self.stream.phase() {
            Phase::Approve=>{
                let (nonce,body)=self.stream.offer();
                self.offer=Ghost(body@);
                let p=policy::Policy{platform:self.policy.platform,measurement:self.policy.measurement,deployment:self.policy.deployment};
                let decision=clients.approve(&mut self.checker,p,nonce,body).0;
                self.attempt=match decision {Admission::Enrolled(a)=>Some(a),_=>None};
                self.stream.approved(self.attempt.is_some());
            },
            Phase::First=>{
                match clients.first(self.attempt.unwrap()) {
                    Some(Answer::First(f))=>{self.first_at=Ghost(Some(log.len() as int));self.stream.publish(Some(f));},
                    _=>self.stream.publish(None),
                }
            },
            Phase::Finish=>{
                let second=self.stream.second();
                let reply=clients.forward(self.attempt.unwrap(),Payload::Finish(second),None).0;
                let ok=matches!(reply,Some((Answer::Finished,_)));
                if ok {self.finish_at=Ghost(Some(log.len() as int));}
                self.stream.finish(ok);
                proof {if let Some(i)=b.first_at {assert(log[i]==clients.log()[i]);}}
            },
            _=>return false,
        }
        true
    }
}

pub struct Sockets<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute> {
    sockets:Vec<Socket<'p,C>>, clients:Clients<'p,C,G,R>,
}
impl<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute> Sockets<'p,C,G,R> {
    pub closed spec fn slots(&self)->Seq<Socket<'p,C>> {self.sockets@}
    pub closed spec fn clients(&self)->Clients<'p,C,G,R>{self.clients}
    pub open spec fn valid(&self)->bool {
        &&& self.clients().valid()
        &&& forall|i:int| 0<=i<self.slots().len() ==> {
            let s=#[trigger] self.slots()[i]; bound(s.view(),s.binding(),self.clients().approvals(),self.clients().log())
        }
        &&& forall|i:int,j:int| 0<=i<j<self.slots().len() ==> {
            let a=#[trigger] self.slots()[i].binding().attempt; let b=#[trigger] self.slots()[j].binding().attempt;
            a.is_some() ==> a!=b
        }
    }
    pub fn new(game:G,route:R,epochs:usize,attempts:usize)->(s:Self)
        requires game.sent().len()==0,route.configured(),ensures s.valid(),s.slots().len()==0,
    { Self{sockets:Vec::new(),clients:Clients::new(game,route,epochs,attempts)} }
    pub fn open(&mut self,checker:C,policy:policy::Policy<'p>,nonce:[u8;32],capacity:usize)->(id:usize)
        requires old(self).valid(),
        ensures final(self).valid(),id==old(self).slots().len(),final(self).slots().drop_last()==old(self).slots(),
            final(self).slots().len()==id+1,final(self).clients()==old(self).clients(),({
                let s=final(self).slots()[id as int];
                &&& s.view().phase==Phase::ChallengeHeader && s.view().nonce==nonce && s.view().capacity==capacity && !s.view().active
                &&& s.binding().policy==policy && s.binding().attempt.is_none()
            }),
    {
        let id=self.sockets.len();
        self.sockets.push(Socket{stream:Stream::new(nonce,capacity),checker,policy,attempt:None,
            offer:Ghost(Seq::empty()),first_at:Ghost(None),finish_at:Ghost(None)});
        assert(self.slots().drop_last() =~= old(self).slots());
        id
    }
    pub fn phase(&self,id:usize)->(p:Option<Phase>)
        ensures p==if id<self.slots().len(){Some(self.slots()[id as int].view().phase)}else{None},
    {Some(self.sockets.get(id)?.stream.phase())}
    pub fn failed_io(&self,id:usize)->(failed:bool)
        ensures failed==(id<self.slots().len() && self.slots()[id as int].view().failed_io),
    {if id<self.sockets.len(){self.sockets[id].stream.failed_io()}else{false}}
    pub fn io(&mut self,id:usize,a:Action)->(event:Option<Event>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).clients()==old(self).clients(),final(self).slots().len()==old(self).slots().len(),
            forall|i:int| 0<=i<old(self).slots().len() && i!=id ==> #[trigger] final(self).slots()[i]==old(self).slots()[i],
            if id>=old(self).slots().len(){event.is_none()}else{
                let old_slot=old(self).slots()[id as int];let slot=final(self).slots()[id as int];
                let e=accepted(old_slot.view(),a);
                &&& event.is_some()==e.is_some() && (event matches Some(x) ==> e==Some(observed(x)))
                &&& slot.view()==next(old_slot.view(),e) && slot.binding()==old_slot.binding()
            },
    {
        if id>=self.sockets.len(){return None;}
        let s=&mut self.sockets[id];
        let event=s.stream.step(a);
        event
    }
    pub fn drive(&mut self,id:usize)->(moved:bool)
        requires old(self).valid(),ensures final(self).valid(),final(self).slots().len()==old(self).slots().len(),
            forall|i:int| 0<=i<old(self).slots().len() && i!=id ==> #[trigger] final(self).slots()[i]==old(self).slots()[i],
            moved==(id<old(self).slots().len() && internal(old(self).slots()[id as int].view().phase)),
            old(self).clients().log().is_prefix_of(final(self).clients().log()),old(self).clients().approvals().is_prefix_of(final(self).clients().approvals()),
            !moved ==> old(self).clients().log()==final(self).clients().log(),
            id<old(self).slots().len() && old(self).slots()[id as int].view().phase==Phase::Approve ==>
                final(self).slots()[id as int].binding().offer==old(self).slots()[id as int].view().input && final(self).clients().log()==old(self).clients().log(),
            id<old(self).slots().len() ==> ({
                let prev=old(self).slots()[id as int];let slot=final(self).slots()[id as int];
                let before=old(self).clients().log();let after=final(self).clients().log();
                &&& (prev.view().phase!=Phase::Approve ==> slot.binding().attempt==prev.binding().attempt)
                &&& (prev.view().phase==Phase::First || prev.view().phase==Phase::Finish ==> {
                    let a=prev.binding().attempt.unwrap();let d=old(self).clients().approvals()[a as int];
                    &&& after.len()<=before.len()+1
                    &&& (after!=before ==> after.last().0==Call{channel:if prev.view().phase==Phase::First{
                        Input::InitiatorFirst}else{Input::InitiatorFinish},context:d.source().context,session:a})
                    &&& (prev.view().phase==Phase::Finish && after!=before ==> (after.last().1 matches Payload::Finish(f) && f@==prev.view().input))
                })
                &&& (!moved ==> slot.view()==prev.view() && slot.binding()==prev.binding())
            }),
            id<old(self).slots().len() && old(self).slots()[id as int].view().phase==Phase::Finish && final(self).slots()[id as int].view().phase==Phase::Connected ==>
                final(self).clients().raw().last().1==Some(issued_outputs::Reply::Finish(issued_outputs::Status::Ok)),
    {
        if id>=self.sockets.len(){return false;}
        let moved=self.sockets[id].drive(&mut self.clients);
        proof {
            self.other_slots(old(self),Some(id));
            assert forall|i:int,j:int| 0<=i<j<self.slots().len() implies ({
                let a=#[trigger] self.slots()[i].binding().attempt;let b=#[trigger] self.slots()[j].binding().attempt;
                a.is_some() ==> a!=b
            }) by {
                let x=old(self).slots()[i].binding().attempt;let y=old(self).slots()[j].binding().attempt;
                assert(x.is_some() ==> x!=y);
                if i==id {assert(old(self).slots()[j].binding().attempt matches Some(n) ==> n<old(self).clients().approvals().len());}
                if j==id {assert(old(self).slots()[i].binding().attempt matches Some(n) ==> n<old(self).clients().approvals().len());}
            }
        }
        moved
    }
    proof fn other_slots(&self,prev:&Self,skip:Option<usize>)
        requires prev.valid(),prev.clients().log().is_prefix_of(self.clients().log()),prev.clients().approvals().is_prefix_of(self.clients().approvals()),
            self.slots().len()==prev.slots().len(),forall|i:int| 0<=i<self.slots().len() && skip!=Some(i as usize) ==> #[trigger] self.slots()[i]==prev.slots()[i],
        ensures forall|i:int| 0<=i<self.slots().len() && skip!=Some(i as usize) ==> {
            let s=#[trigger] self.slots()[i];bound(s.view(),s.binding(),self.clients().approvals(),self.clients().log())
        },
    {
        assert forall|i:int| 0<=i<self.slots().len() && skip!=Some(i as usize) implies ({
            let s=#[trigger] self.slots()[i];bound(s.view(),s.binding(),self.clients().approvals(),self.clients().log())
        }) by {
            let s=self.slots()[i];assert(s==prev.slots()[i]);
            preserved(s.view(),s.binding(),prev.clients().approvals(),self.clients().approvals(),prev.clients().log(),self.clients().log());
        }
    }
    pub fn issue(&mut self,nonce:[u8;32])->(out:Option<(usize,Answer)>)
        requires old(self).valid(), ensures final(self).valid(),final(self).slots()==old(self).slots(),
            final(self).clients().approvals()==old(self).clients().approvals(),
            match out {None=>final(self).clients().log()==old(self).clients().log(),Some((ctx,a))=>final(self).clients().log()==old(self).clients().log().push((
                Call{channel:Input::Context,context:ctx,session:0},Payload::Issue(wire_origin::cursor(old(self).clients().log()),nonce),a))},
    {
        let out=self.clients.issue(nonce);
        proof {self.other_slots(old(self),None);}
        out
    }
    pub fn responder(&mut self,ctx:usize,first:Flight)->(out:Option<Answer>)
        requires old(self).valid(), ensures final(self).valid(),final(self).slots()==old(self).slots(),
            final(self).clients().approvals()==old(self).clients().approvals(),old(self).clients().log().is_prefix_of(final(self).clients().log()),
            out matches Some(a) ==> final(self).clients().log().last().1==Payload::Peer(first) && final(self).clients().log().last().2==a,
    {
        let reply=self.clients.forward(ctx,Payload::Peer(first),None).0;
        proof {self.other_slots(old(self),None);}
        match reply {Some((a,_))=>Some(a),None=>None}
    }
}
}
