// Staged as a sibling of the original scheduler, for its private session views.
use confined_boundary::{effects::measured_prelude::owned::{ExternalGrant,Label},
    handshake::Session, noise_nk::{Primitives as Aead,Secret}};
use application_frame::{FrameRead,FrameWrite,Phase,ReadStatus as ReadState,WriteStatus};

verus! {
// The oracle adapter supplies a packet and whichever auxiliary value its game emitted.
#[derive(Clone,Copy)]
pub enum BranchReply { Packet(FirstFlight), Released(FirstFlight,[u8;32],[u8;32]) }
impl SecondReply for BranchReply {
    open spec fn packet(&self)->FirstFlight {
        match self { Self::Packet(f) | Self::Released(f,_,_) => *f }
    }
    fn flight(&self)->(f:FirstFlight) {
        match self { Self::Packet(f) | Self::Released(f,_,_) => *f }
    }
}

impl<G:TrafficOracle,P:PublicProjection,H:Digest> Scheduler<G,P,H> where G::Reply:SecondReply {
    pub closed spec fn external_first_slot(&self,id:usize)->flight_sessions::first_read_pool::SlotView {self.sessions.slot(id)}
    pub closed spec fn external_exchanges(&self)->Seq<(Call,FirstFlight,Option<G::Reply>)> {self.sessions.exchanges()}
    pub closed spec fn external_outputs(&self)->Seq<(Call,FirstFlight)> {self.sessions.outputs()}
}

pub struct Assignment {pub context:usize,pub owner:Label,pub session:Session}

pub struct Material { first:[u8;48], second:FirstFlight, receive:[u8;32], send:[u8;32] }
impl Material {
    pub closed spec fn first(&self)->Seq<u8> {self.first@}
    pub closed spec fn second(&self)->Seq<u8> {self.second.key@+self.second.tag@}
    pub closed spec fn rx(&self)->Seq<u8> {self.receive@}
    pub closed spec fn tx(&self)->Seq<u8> {self.send@}
}

pub open spec fn released_from<P:PublicProjection>(m:Material,ctx:usize,outputs:Seq<(Call,FirstFlight)>,
    exchanges:Seq<(Call,FirstFlight,Option<BranchReply>)>)->bool {
    let (c,f,r)=exchanges.last();
    &&& exchanges.len()>0 && c.context==ctx && c.channel==Input::ResponderFlight
    &&& !first::flight_history::member::<P>(outputs,ctx,f.key)
    &&& f.key@+f.tag@==m.first()
    &&& match r {
        Some(BranchReply::Released(p,rx,tx))=>m.second()==p.key@+p.tag@ && m.rx()==rx@ && m.tx()==tx@,
        _=>false,
    }
}

pub struct MissCut<G:TrafficOracle<Reply=BranchReply>,P:PublicProjection,H:Digest> {
    scheduler:Scheduler<G,P,H>, assignment:Assignment, pending:Option<Material>,
}
impl<G:TrafficOracle<Reply=BranchReply>,P:PublicProjection,H:Digest> MissCut<G,P,H> {
    pub closed spec fn scheduler(&self)->Scheduler<G,P,H> {self.scheduler}
    pub closed spec fn wait(&self)->Option<Material> {self.pending}
    pub closed spec fn assignment(&self)->Assignment {self.assignment}
    pub closed spec fn valid(&self)->bool {
        &&& self.scheduler.valid()
        &&& self.pending matches Some(m) ==> {
            let id=self.assignment.context;
            let s=self.scheduler;
            let (c,f,r)=s.sessions.exchanges().last();
            &&& s.sessions.exchanges().len()>0 && c.context==id && c.channel==Input::ResponderFlight
            &&& !first::flight_history::member::<P>(s.sessions.outputs(),id,f.key)
            &&& f.key@+f.tag@ == m.first()
            &&& r == Some(BranchReply::Released(m.second,m.receive,m.send))
            &&& s.writer_wire(Side::Server,id)==application_frame::frame(m.second())
            &&& s.owned_lane(Side::Server,id) matches Some(l) && !l.protected()
        }
    }

    // Caller may supply a fragmented first flight through the ordinary scheduler.
    // Only the slot's original, complete public body can be retained.
    pub fn capture(mut scheduler:Scheduler<G,P,H>, assignment:Assignment)->(s:Self)
        requires scheduler.valid(),
        ensures s.valid(),s.assignment()==assignment,
            s.scheduler().applications()==scheduler.applications(),
            s.scheduler().preserves_peers(&scheduler,Side::Server,assignment.context),
            s.wait() matches Some(m) ==> released_from::<P>(m,assignment.context,s.scheduler().external_outputs(),s.scheduler().external_exchanges())
                && s.scheduler().external_exchanges()==scheduler.external_exchanges().push(s.scheduler().external_exchanges().last()),
            s.wait().is_some() ==> s.scheduler().position(Side::Server,assignment.context)
                ==Position::Application(Stage::Writing(Phase::SecondFlight)),
    {
        let ctx=assignment.context;
        let first=scheduler.sessions.external_first(ctx);
        let routed=scheduler.respond(ctx);
        let pending=match (first,routed) {
            (Some(first),Some(r)) if !r.matched => match r.reply {
                Some(BranchReply::Released(second,receive,send)) => {
                    proof {
                        let (_,f,_)=scheduler.sessions.exchanges().last();
                        assert(f.key@+f.tag@ =~= first@);
                    }
                    Some(Material{first,second,receive,send})
                },
                _ => None,
            },
            _ => None,
        };
        MissCut{scheduler,assignment,pending}
    }

    pub fn position(&self)->(p:Position)
        requires self.valid(),
        ensures p==self.scheduler().position(Side::Server,self.assignment().context),
    {self.scheduler.status(Side::Server,self.assignment.context)}

    pub fn write(&mut self,t:Transfer<usize>)->(b:Vec<u8>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).wait()==old(self).wait(),final(self).assignment()==old(self).assignment(),
            final(self).scheduler().applications()==old(self).scheduler().applications(),
            final(self).scheduler().preserves_peers(&old(self).scheduler(),Side::Server,old(self).assignment().context),
            b.len()>0 ==> {
                let id=old(self).assignment().context;
                let prev=old(self).scheduler();
                let cur=final(self).scheduler();
                &&& cur.prefix(Side::Server,id)==prev.prefix(Side::Server,id)+b@
                &&& b@==prev.writer_wire(Side::Server,id).subrange(prev.prefix(Side::Server,id).len() as int,
                    cur.prefix(Side::Server,id).len() as int)
            },
    {
        if self.pending.is_none() {return Vec::new();}
        let result=self.scheduler.step(Side::Server,self.assignment.context,Event::Write(t));
        match result { Outcome::Bytes(b)=>b,_=>Vec::new() }
    }

    pub fn flush(mut self,ok:bool)->(out:(Scheduler<G,P,H>,Option<ExternalReady>))
        requires self.valid(),
        ensures out.0.valid(),out.0.applications()==self.scheduler().applications(),
            out.0.preserves_peers(&self.scheduler(),Side::Server,self.assignment().context),
            out.1 matches Some(ready) ==> {
                &&& self.wait().is_some() && ok && ready.valid() && ready.material()==self.wait().unwrap()
                &&& released_from::<P>(ready.material(),self.assignment().context,out.0.external_outputs(),out.0.external_exchanges())
                &&& ready.assignment()==self.assignment() && ready.prefix().len()==0
                &&& self.scheduler().prefix(Side::Server,self.assignment().context)==application_frame::frame(ready.material().second())
                &&& self.scheduler().position(Side::Server,self.assignment().context)==Position::Application(Stage::Flushing(Phase::SecondFlight))
                &&& out.0.position(Side::Server,self.assignment().context)==Position::Application(Stage::Closed)
            },
    {
        let ctx=self.assignment.context;
        let Some(material)=self.pending else {return (self.scheduler,None);};
        if !matches!(self.scheduler.status(Side::Server,ctx),Position::Application(Stage::Flushing(Phase::SecondFlight))) {
            return (self.scheduler,None);
        }
        proof {
            assert(ctx < self.scheduler.services.seats.len());
            assert(self.scheduler.services.seats@[ctx as int].fits(Side::Server,ctx));
            self.scheduler.owned_lane(Side::Server,ctx).unwrap().external_flushed();
        }
        let r=self.scheduler.step(Side::Server,ctx,Event::Flush(ok));
        if ok && matches!(r,Outcome::Applied(true)) && matches!(self.scheduler.status(Side::Server,ctx),Position::Application(Stage::Closed)) {
            (self.scheduler,Some(ExternalReady{assignment:self.assignment,material,reader:FrameRead::new(Phase::Request)}))
        } else { (self.scheduler,None) }
    }
}

pub struct ExternalReady { assignment:Assignment,material:Material,reader:FrameRead }
impl ExternalReady {
    pub closed spec fn assignment(&self)->Assignment {self.assignment}
    pub closed spec fn material(&self)->Material {self.material}
    pub closed spec fn valid(&self)->bool {self.reader.valid() && self.reader.phase()==Phase::Request}
    pub closed spec fn prefix(&self)->Seq<u8> {self.reader.prefix()}
    pub closed spec fn state(&self)->ReadState {self.reader.state()}
    pub fn read_status(&self)->(r:ReadState) requires self.valid(), ensures r==self.state(), {self.reader.status()}

    pub fn read(&mut self,t:Transfer<&[u8]>)->(active:bool)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).assignment()==old(self).assignment(),final(self).material()==old(self).material(),
            active==(old(self).state() is Need),
            t matches Transfer::Progress(v) ==> (active && 0<v.len()<=old(self).state()->Need_0
                ==> final(self).prefix()==old(self).prefix()+v@),
    { self.reader.receive(t) }

    // Consumes the only continuation and the private owner grant on every path.
    pub fn answer<K:Aead>(mut self, mut primitive:K, grant:ExternalGrant)->(out:Option<ExternalWriter>)
        requires self.valid(),
        ensures out matches Some(w) ==> {
            let m=self.material(); let a=self.assignment(); let wire=self.prefix().skip(4);
            &&& self.state()==ReadState::Ready && self.prefix()==application_frame::frame(wire)
            &&& grant.who()==a.owner && grant.binding()==a.session && grant.transcript()==seq![m.first(),m.second()]
            &&& wire==grant.wire() && K::open_model(m.rx(),0,Seq::empty(),wire)==Some(grant.request())
            &&& w.valid() && w.assignment()==a && w.cursor()==0 && w.ciphertext()==K::seal_model(m.tx(),0,Seq::empty(),grant.record())
            &&& w.wire()==application_frame::frame(K::seal_model(m.tx(),0,Seq::empty(),grant.record()))
        },
    {
        let ghost prefix=self.prefix();
        let wire=self.reader.take()?;
        assert(prefix==application_frame::frame(wire@));
        assert(prefix.skip(4) =~= wire@);

        let n=wire.len(); if n<25 || n>65535 {return None;}
        let mut plain=vec![0u8;n-16];
        let empty:[u8;0]=[]; assert(empty@ =~= Seq::<u8>::empty());
        let rx=primitive.import(&self.material.receive);
        assert(rx.view()==self.material.rx());
        let count=primitive.open(&rx,0,&empty,&wire,&mut plain)?;
        assert(plain@.take(count as int) =~= plain@);
        assert(K::open_model(rx.view(),0,empty@,wire@)==Some(plain@));
        let mut packet=Vec::new();
        packet.extend_from_slice(&self.material.second.key);
        packet.extend_from_slice(&self.material.second.tag);
        assert(packet@==self.material.second());
        let record=grant.release(self.assignment.owner,self.assignment.session,&self.material.first,&packet,&wire,&plain)?;
        if record.len()<10 || record.len()>application_frame::RESPONSE_BODY+10 {return None;}
        let mut encrypted=vec![0u8;record.len()+16];
        let tx=primitive.import(&self.material.send);
        assert(tx.view()==self.material.tx());
        let written=primitive.seal(&tx,0,&empty,&record,&mut encrypted);
        assert(encrypted@.take(written as int) =~= encrypted@);
        assert(K::open_model(self.material.rx(),0,Seq::empty(),wire@)==Some(grant.request()));
        assert(K::seal_model(self.material.tx(),0,Seq::empty(),grant.record())==encrypted@);
        let ghost sealed=encrypted@;
        let mut retained=Vec::new();retained.extend_from_slice(&encrypted);
        assert(retained@==sealed);
        let writer=FrameWrite::new(Phase::Response,encrypted)?;
        let result=ExternalWriter{assignment:self.assignment,writer,ciphertext:retained};
        assert(result.valid());
        assert(result.ciphertext()==K::seal_model(self.material.tx(),0,Seq::empty(),grant.record()));
        Some(result)
    }
}

pub struct ExternalWriter { assignment:Assignment, writer:FrameWrite, ciphertext:Vec<u8> }
impl ExternalWriter {
    pub closed spec fn assignment(&self)->Assignment {self.assignment}
    pub closed spec fn wire(&self)->Seq<u8> {self.writer.wire()}
    pub closed spec fn ciphertext(&self)->Seq<u8> {self.ciphertext@}
    pub closed spec fn cursor(&self)->nat {self.writer.cursor()}
    pub closed spec fn valid(&self)->bool {
        self.writer.valid() && self.writer.phase()==Phase::Response
            && self.wire()==application_frame::frame(self.ciphertext())
    }
    pub fn status(&self)->(r:WriteStatus) requires self.valid(), ensures r==self.writer_state(), {self.writer.status()}
    pub closed spec fn writer_state(&self)->WriteStatus {self.writer.state()}
    pub fn pending(&self)->(b:&[u8]) requires self.valid(), {self.writer.pending()}
    pub fn advance(&mut self,t:Transfer<usize>)->(b:&[u8])
        requires old(self).valid(),
        ensures final(self).valid(),final(self).assignment()==old(self).assignment(),
            final(self).wire()==old(self).wire(),final(self).ciphertext()==old(self).ciphertext(),
            b@==old(self).wire().subrange(old(self).cursor() as int,final(self).cursor() as int),
    {self.writer.advance(t)}
    pub fn finish(self,ok:bool)->(v:Option<ExternalReceipt>)
        requires self.valid(),
        ensures v.is_some()==(ok && self.writer_state()==WriteStatus::Complete),
            v matches Some(r) ==> r.valid() && r.ciphertext()==self.ciphertext() && r.assignment()==self.assignment(),
    {
        if !ok || !matches!(self.writer.status(),WriteStatus::Complete) {return None;}
        Some(ExternalReceipt{assignment:self.assignment,ciphertext:self.ciphertext,reader:FrameRead::new(Phase::Receipt)})
    }
}
pub struct ExternalReceipt {assignment:Assignment,ciphertext:Vec<u8>,reader:FrameRead}
impl ExternalReceipt {
    pub closed spec fn assignment(&self)->Assignment {self.assignment}
    pub closed spec fn ciphertext(&self)->Seq<u8> {self.ciphertext@}
    pub closed spec fn valid(&self)->bool {self.reader.valid() && self.reader.phase()==Phase::Receipt}
    pub closed spec fn state(&self)->ReadState {self.reader.state()}
    pub closed spec fn prefix(&self)->Seq<u8> {self.reader.prefix()}
    pub fn status(&self)->(r:ReadState) requires self.valid(), ensures r==self.state(), {self.reader.status()}
    pub fn read(&mut self,t:Transfer<&[u8]>)->(active:bool)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).assignment()==old(self).assignment(),final(self).ciphertext()==old(self).ciphertext(),
            active==(old(self).state() is Need),
            t matches Transfer::Progress(v) ==> (active && 0<v.len()<=old(self).state()->Need_0
                ==> final(self).prefix()==old(self).prefix()+v@),
    {self.reader.receive(t)}
    pub fn accept<D:Digest>(mut self)->(yes:bool)
        requires self.valid(),
        ensures yes==(self.state()==ReadState::Ready && self.prefix().skip(4)==D::hash(self.ciphertext())),
    {
        let ghost wire=self.prefix();
        let Some(bytes)=self.reader.take() else{return false;};
        assert(wire.skip(4) =~= bytes@);
        let digest=D::digest(&self.ciphertext);
        confined_boundary::policy::same_bytes(&bytes,&digest)
    }
}
}
