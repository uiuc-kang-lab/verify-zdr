//! Route returned receipt operations through an independently admitted original
//! account and the authenticated V2 socket that owns the same handshake.
use vstd::prelude::*;
use application_scheduler::{SecondReply,application_lane::Digest,
    flight_sessions::{TrafficOracle,first_read_pool::flight_stream::flight_history::PublicProjection},
    private_ports::{Grant,Registrar,ServicePort,ideal_port_events::Ledger}};
use confined_boundary::{client,policy};
use ideal_port_boundary::{composition::Handler,handshake::Session as OriginalSession,
    noise_nk::Primitives,source_transport_handoff::pool::Pool};
use independent_private::{Original,Choice};
use issued_outputs::RawPort;
use mixed_receipt::{Host,mixed_observer::{Cuts,Command,Returned}};
use owned_application::{Checkpoint,Sessions,borrowed_ideal_receipt::late_private_port::{self as late,Deferred,PromptSource}};
use run_custody::ApplicationRoute;
#[cfg(verus_keep_ghost)]
use {
    application_scheduler::private_ports::ideal_port_events::Event,
    ideal_port_boundary::composition::Transport,
    query_driver::{Call,Input},wire_origin::{Answer,Payload},
};

verus! {

pub struct OpenSocket{label:usize}
impl OpenSocket{
    pub closed spec fn address(&self)->usize{self.label}
    pub fn label(&self)->(n:usize) ensures n==self.address(),{self.label}
    pub fn open<'p,'b,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint>(
        app:&mut Sessions<'p,C,N,R,H,Deferred<'b>>,checker:C,expected:policy::Policy<'p>,nonce:[u8;32],capacity:usize,
    )->(s:Self) requires old(app).valid(),
        ensures final(app).valid(),s.address()==old(app).seats().len(),
            final(app).seats()[s.address() as int].port().socket()==s.address(),
    {Self{label:late::open(app,checker,expected,nonce,capacity)}}
}

pub struct Identity {
    attempt:usize,context:usize,request:usize,response:usize,
    session:OriginalSession,packets:[[u8;48];2],
}
impl Identity{
    pub closed spec fn address(&self)->(usize,usize){(self.attempt,self.context)}
    pub closed spec fn limits(&self)->(usize,usize){(self.request,self.response)}
    pub closed spec fn session(&self)->OriginalSession{self.session}
    pub closed spec fn packets(&self)->[[u8;48];2]{self.packets}
    pub open spec fn transcript(&self)->Seq<Seq<u8>>{seq![self.packets()[0]@,self.packets()[1]@]}
}

pub struct Registered<'b>{
    owner:Original<'b>,service:ServicePort<'b>,wire:usize,identity:Identity,
}

impl<'b> Registered<'b>{
    pub closed spec fn owner(&self)->Original<'b>{self.owner}
    pub closed spec fn grant(&self)->Grant{self.service.binding()}
    pub closed spec fn identity(&self)->Identity{self.identity}
    pub closed spec fn valid(&self)->bool{
        &&& self.owner().grant()==Some(self.grant()) && self.wire==self.grant().seat()
        &&& self.grant().address()==self.identity().address()
    }

    /// The caller schedules an original admission. Only the registrar supplies its slot.
    pub fn connect<G:TrafficOracle,P:PublicProjection,D:Digest,X:Primitives,A:Handler>(
        ledger:&mut Ledger<'b,G,P,D,X,A>,registrar:&Registrar<'b>,pool:&mut Pool<X>,attempt:usize,context:usize,
        handler:A,request:usize,response:usize,
    )->(r:Option<Self>) where G::Reply:SecondReply,
        requires old(ledger).valid(),old(pool).valid(),handler.ready(),
        ensures final(ledger).valid(),final(pool).valid(),
            r.is_none() ==> final(ledger).base().view()==old(ledger).base().view() && final(ledger).log()==old(ledger).log() && final(pool).rows()==old(pool).rows(),
            r matches Some(v) ==> ({
                let g=v.grant();let id=v.identity();
                &&& v.valid() && v.owner().grant()==Some(g) && id.address()==(attempt,context) && id.limits()==(request,response)
                &&& late::old_origin(*old(ledger),*final(ledger),*old(pool),*final(pool),g,attempt,context,request,g.seat())
                &&& final(ledger).log()==old(ledger).log().push(Event::Connect(g,id.session(),id.transcript()))
                &&& final(ledger).base().view().at(g.seat()).receiver().transcript()==id.transcript()
                &&& final(ledger).base().view().at(g.seat()).receiver().session()==id.session()
            }),
    {
        let mut owner=Original::new();
        let (_,admission)=owner.connect(ledger,registrar,pool,attempt,context,handler,request,response);
        let (service,wire)=admission?;
        let (session,packets,_rq,_rs)=ledger.checked_receipt_owner(&service).unwrap();
        let identity=Identity{attempt,context,request,response,session,packets};
        proof{
            let g=service.binding();
            assert(owner.grant()==Some(g));
            assert(wire==g.seat() && g.address()==identity.address());
            assert(ledger.log()==old(ledger).log().push(Event::Connect(g,identity.session(),identity.transcript())));
        }
        Some(Registered{owner,service,wire,identity})
    }

    pub fn service(&self)->(s:&ServicePort<'b>) ensures s.binding()==self.grant(),{&self.service}
    pub fn prompt<S:PromptSource>(&mut self,source:&mut S)->(r:Choice)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).grant()==old(self).grant() && final(self).identity()==old(self).identity(),
            (r==Choice::Waiting)==old(self).owner().address().is_none(),
            (r==Choice::Already)==(old(self).owner().address().is_some() && old(self).owner().input().is_some()),
    {
        self.owner.prompt(source)
    }
    pub fn submit<G:TrafficOracle,P:PublicProjection,D:Digest,X:Primitives,A:Handler>(
        &mut self,ledger:&mut Ledger<'b,G,P,D,X,A>,
    )->(r:Choice) where G::Reply:SecondReply,
        requires old(self).valid(),old(ledger).valid(),
        ensures final(self).valid(),final(ledger).valid(),final(self).grant()==old(self).grant() && final(self).identity()==old(self).identity(),
            r!=Choice::Accepted ==> final(ledger).log()==old(ledger).log(),
            r==Choice::Accepted ==> final(ledger).log()==old(ledger).log().push(Event::Submit(old(self).owner().account().unwrap().grant(),old(self).owner().input().unwrap().unwrap())),
    {
        self.owner.submit(ledger)
    }
}

pub open spec fn resident<G:TrafficOracle,P:PublicProjection,D:Digest,X:Primitives,A:Handler>(
    ledger:Ledger<G,P,D,X,A>,registered:Registered,
)->bool where G::Reply:SecondReply,{
    let g=registered.grant();let id=registered.identity();let row=ledger.base().view().at(g.seat());
    &&& ledger.base().matches(g) && row.receiver().session()==id.session() && row.receiver().transcript()==id.transcript()
    &&& (row.request_limit(),row.limit())==id.limits()
}

pub open spec fn connected<'p,'b,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:Sessions<'p,C,N,R,H,Deferred<'b>>,socket:usize,id:Identity,
)->bool{
    let (a,c)=id.address();let s=app.hub().slots()[socket as int];let d=app.hub().clients().approvals()[a as int];
    &&& socket<app.seats().len() && s.view().phase==client_stream_io::Phase::Connected
    &&& s.binding().attempt==Some(a) && a<app.hub().clients().approvals().len() && d.source().context==c
    &&& (d.accepted.max_request as usize,d.accepted.max_response as usize)==id.limits()
    &&& d.accepted.key==id.session().key && d.accepted.binding==id.session().binding
    &&& s.view().first==id.packets()[0] && s.view().input==id.packets()[1]@
}
/// One accepted attempt can identify at most one socket among this run's live sockets.
pub proof fn unique_in_run<'p,'b,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:Sessions<'p,C,N,R,H,Deferred<'b>>,left:usize,right:usize,id:Identity,
)
    requires app.valid(),connected(app,left,id),connected(app,right,id),
    ensures left==right,
{
    let sockets=app.hub().slots();
    if left<right {assert(sockets[left as int].binding().attempt!=sockets[right as int].binding().attempt);}
    if right<left {assert(sockets[right as int].binding().attempt!=sockets[left as int].binding().attempt);}
}
pub open spec fn finished<'p,'b,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:Sessions<'p,C,N,R,H,Deferred<'b>>,socket:usize,id:Identity,
)->bool{
    let s=app.hub().slots()[socket as int];let (a,c)=id.address();let i=s.binding().first_at.unwrap();let j=s.binding().finish_at.unwrap();
    &&& s.binding().first_at.is_some() && s.binding().finish_at.is_some() && 0<=i<j<app.log().len()
    &&& app.log()[i]==(Call{channel:Input::InitiatorFirst,session:a,context:c},Payload::First,Answer::First(id.packets()[0]))
    &&& app.log()[j]==(Call{channel:Input::InitiatorFinish,session:a,context:c},Payload::Finish(id.packets()[1]),Answer::Finished)
}

impl<'b> Registered<'b>{
    /// This gate runs before either endpoint or host is touched. It samples only public
    /// handshake parameters from the two addressed endpoints and reads the old grant privately.
    pub fn step<'p,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,
        G:TrafficOracle,P:PublicProjection,D:Digest,X:Primitives,A:Handler,V:Host,O:Host>(
        &mut self,socket:&OpenSocket,cuts:&mut Cuts,app:&mut Sessions<'p,C,N,R,H,Deferred<'b>>,v2_host:&mut V,
        ledger:&mut Ledger<'b,G,P,D,X,A>,old_host:&mut O,cmd:Command,
    )->(out:Option<Returned>) where G::Reply:SecondReply,
        requires old(self).valid(),old(app).valid(),old(ledger).valid(),old(cuts).valid(),
        ensures final(self).valid(),final(app).valid(),final(ledger).valid(),final(cuts).valid(),
            final(self).grant()==old(self).grant() && final(self).identity()==old(self).identity(),
            out.is_some()==(connected(*old(app),socket.address(),old(self).identity()) && resident(*old(ledger),*old(self))),
            out.is_none() ==> *final(self)==*old(self) && *final(app)==*old(app) && *final(ledger)==*old(ledger)
                && *final(cuts)==*old(cuts) && *final(v2_host)==*old(v2_host) && *final(old_host)==*old(old_host),
            out matches Some(value) ==> ({
                let g=old(self).grant();let id=old(self).identity();let label=socket.address();let row=final(cuts).rows().last();
                &&& (forall|other:usize| #[trigger] connected(*old(app),other,id) ==> other==label)
                &&& finished(*old(app),label,id) && g.address()==id.address()
                &&& final(cuts).rows()==old(cuts).rows().push(row) && row.args()==(cmd,label) && row.delivery().recipient()==Some(g)
                &&& row.v2()==value.v2 && row.original()==value.old && row.delivery().original().returned==value.record && row.delivery().v2().is_some()==value.client
                &&& (cmd.wire_v2 ==> mixed_receipt::observed(*old(v2_host),*final(v2_host),label,old(app).receipt_window(label),value.v2))
                &&& (cmd.wire_old ==> mixed_receipt::observed(*old(old_host),*final(old_host),label,mixed_receipt::original_window(*old(ledger),g.seat()),value.old))
            }),
    {
        let label=socket.label();
        let (ep,s,first)=app.checked_receipt_socket(label)?;
        let (t,f,rq,rs)=ledger.checked_receipt_owner(&self.service)?;
        let id=&self.identity;
        if ep.attempt!=id.attempt || ep.context!=id.context || ep.request as usize!=id.request || ep.response as usize!=id.response ||
                rq!=id.request || rs!=id.response ||
                !policy::same_bytes(&s.key,&id.session.key) || !policy::same_bytes(&s.binding,&id.session.binding) ||
                !policy::same_bytes(&t.key,&id.session.key) || !policy::same_bytes(&t.binding,&id.session.binding) ||
                !policy::same_bytes(&first,&id.packets[0]) || !policy::same_bytes(&ep.second,&id.packets[1]) ||
                !policy::same_bytes(&f[0],&id.packets[0]) || !policy::same_bytes(&f[1],&id.packets[1]){return None;}
        proof{
            assert(t.key =~= id.session.key);
            assert(t.binding =~= id.session.binding);
            assert(s.key =~= id.session.key);
            assert(s.binding =~= id.session.binding);
            assert(t==id.session);
            assert(f[0] =~= id.packets[0]);assert(f[1] =~= id.packets[1]);
            assert(first =~= id.packets[0]);assert(ep.second =~= id.packets[1]);
            assert(f[0]==id.packets[0] && f[1]==id.packets[1]);
            assert(first==id.packets[0] && ep.second==id.packets[1]);
            assert(connected(*app,label,*id));
            assert forall|other:usize| #[trigger] connected(*app,other,*id) implies other==label
                by {unique_in_run(*app,label,other,*id);}
        }
        Some(cuts.step(app,label,v2_host,&mut self.owner,ledger,self.wire,old_host,cmd))
    }
}
}
