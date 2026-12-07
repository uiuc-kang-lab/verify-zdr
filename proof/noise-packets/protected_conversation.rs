// Staged inside the scheduler crate so protected lane operations stay private.
mod client_application_verdict;
verus! {

impl<G:TrafficOracle,P:PublicProjection,H:Digest> Scheduler<G,P,H> where G::Reply:SecondReply {
    pub closed spec fn protected_context(&self,attempt:usize)->usize {
        self.sessions.application_label(Input::InitiatorSend,attempt).context
    }
}

pub struct PrivateResponse { pub status:u8, pub record:Vec<u8> }

pub struct ProtectedConversation<G:TrafficOracle,P:PublicProjection,H:Digest,C:Transport,T:Transport,A:Handler> {
    owner:ServiceOwner<G,P,H>, client:C, service:ServiceEndpoint<T,A>,
    attempt:usize, request_id:[u8;8], max_request:usize,max_response:usize,
    pending:Option<PrivateResponse>, released:bool,
}

impl<G:TrafficOracle,P:PublicProjection,H:Digest,C:Transport,T:Transport,A:Handler>
ProtectedConversation<G,P,H,C,T,A> where G::Reply:SecondReply {
    pub closed spec fn valid(&self)->bool {
        (!self.released || self.pending.is_some()) &&
        (match &self.pending { Some(p) => records::response_valid(p.record@,self.request_id@,self.max_response)
            && p.record@.len()>=10 && p.status==p.record@[9] && (p.status!=0 ==> p.record@.len()==10), None=>true }) &&
        self.owner.valid() && self.max_request<=61440 && self.max_response<=61440 && self.service.producer().ready()
        && self.client.endpoint()==confined_boundary::handshake::Endpoint::Client
        && self.service.crypto().endpoint()==confined_boundary::handshake::Endpoint::Server
        && self.client.session()==self.service.crypto().session()
        && self.client.transcript()==self.service.crypto().transcript()
    }
    pub closed spec fn pending(&self)->Option<PrivateResponse>{self.pending}
    pub closed spec fn released(&self)->bool{self.released}
    pub closed spec fn id(&self)->Seq<u8>{self.request_id@}
    pub closed spec fn limit(&self)->usize{self.max_response}
    pub closed spec fn request_limit(&self)->usize{self.max_request}
    pub closed spec fn endpoint(&self)->ServiceEndpoint<T,A>{self.service}
    pub closed spec fn receiver(&self)->C{self.client}
    pub closed spec fn applications(&self)->Seq<(Call,In,Out)>{self.owner.applications()}
    pub closed spec fn position(&self,side:Side)->Position{
        self.owner.inner.position(side,if side==Side::Client {self.attempt} else {self.service.id()})
    }
    pub closed spec fn prefix(&self,side:Side)->Seq<u8>{
        self.owner.inner.prefix(side,if side==Side::Client {self.attempt} else {self.service.id()})
    }
    pub closed spec fn attempt_id(&self)->usize{self.attempt}
    pub closed spec fn receipt_wire(&self)->Seq<u8>{self.owner.inner.writer_wire(Side::Client,self.attempt)}

    pub open spec fn enrolled(s:&Scheduler<G,P,H>, attempt:usize, context:usize)->bool {
        s.protected_context(attempt)==context
    }
    // The handshake handoff supplies the matching game lanes and private transports.
    pub fn protect(s:Scheduler<G,P,H>,attempt:usize,context:usize,client:C,service:T,handler:A,
        id:[u8;8],max_request:usize,max_response:usize)->(o:Option<PrivateOwner<G,P,H,C,T,A>>)
        requires s.valid(), handler.ready(), client.endpoint()==confined_boundary::handshake::Endpoint::Client,
            service.endpoint()==confined_boundary::handshake::Endpoint::Server,
            client.session()==service.session(),client.transcript()==service.transcript(),
        ensures o matches Some(ticket) ==> {
            let p=ticket.view();
            &&& Self::enrolled(&s,attempt,context) && p.valid() && p.id()==id@ && p.attempt_id()==attempt && p.pending().is_none() && !p.released()
            &&& p.endpoint().id()==context && p.receiver()==client && p.endpoint().crypto()==service
            &&& p.limit()==max_response && p.request_limit()==max_request && p.applications()==s.applications()
        },
    {
        if s.sessions.registered_context(attempt)!=Some(context) || max_request>61440 || max_response>61440 ||
            !matches!(s.status(Side::Client,attempt),Position::Application(Stage::RequestInput)) ||
            !matches!(s.status(Side::Server,context),Position::Application(Stage::Reading(application_frame::Phase::Request))) {
            return None;
        }
        Some(PrivateOwner{conversation:Self{owner:ServiceOwner::own(s),client,service:ServiceEndpoint::new(context,service,handler),
            attempt,request_id:id,max_request,max_response, pending:None,released:false}})
    }

    pub fn status(&self,side:Side)->(p:Position) requires self.valid(), ensures p==self.position(side),
    {self.owner.inner.status(side,if matches!(side,Side::Client) {self.attempt} else {self.service.context})}

    pub fn next_read(&self,side:Side)->Option<usize> requires self.valid(),
    {self.owner.inner.next_read(side,if matches!(side,Side::Client) {self.attempt} else {self.service.context})}
    pub fn next_write(&self,side:Side)->Option<usize> requires self.valid(),
    {self.owner.inner.next_write(side,if matches!(side,Side::Client) {self.attempt} else {self.service.context})}

    // Ordinary wire progress has no access to any send, private decision, or
    // protected receive dispatch. The sole dispatch here checks a service receipt.
    pub fn wire(&mut self,side:Side,event:Event)->(o:Outcome)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).id()==old(self).id(),
            final(self).applications()==old(self).applications(),final(self).pending()==old(self).pending(),
            final(self).released()==(old(self).released() || (side==Side::Client && event==Event::Flush(true)
                && old(self).position(Side::Client)==Position::Application(Stage::Flushing(application_frame::Phase::Receipt))
                && o==Outcome::Applied(true) && old(self).pending().is_some()
                && final(self).position(Side::Client)==Position::Application(Stage::Done))),
            (event is ReceiptDecision || event is SendRecord || event is SendLength ||
                (event is Dispatch && !(side==Side::Server &&
                old(self).position(side)==Position::Application(Stage::Reading(application_frame::Phase::Receipt)))))
                ==> o==Outcome::Unavailable && *final(self)==*old(self),
    {
        match &event {
            Event::Write(_)|Event::Read(_)|Event::Flush(_)=>{},
            Event::Dispatch if matches!(side,Side::Server) && matches!(self.status(side),
                Position::Application(Stage::Reading(application_frame::Phase::Receipt)))=>{},
            _=>return Outcome::Unavailable,
        }
        let flush=matches!(side,Side::Client) && matches!(event,Event::Flush(true)) && matches!(self.status(side),
            Position::Application(Stage::Flushing(application_frame::Phase::Receipt)));
        let out=self.owner.inner.step(side,if matches!(side,Side::Client){self.attempt}else{self.service.context},event);
        if flush && matches!(out,Outcome::Applied(true)) && self.pending.is_some() &&
            matches!(self.status(Side::Client),Position::Application(Stage::Done)) {
            self.released=true;
        }
        out
    }

    // Build the only private request under the same ID used by the return path.
    pub fn request(&mut self,body:&[u8])->(o:Outcome)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).id()==old(self).id(),
            final(self).released()==old(self).released(),final(self).pending()==old(self).pending(),
            final(self).applications()!=old(self).applications() ==> {
                let row=final(self).applications().last();
                &&& final(self).applications()==old(self).applications().push(row)
                &&& row.0.channel==Input::InitiatorSend && row.0.session==old(self).attempt_id()
                &&& row.1 matches In::Request(v,false) && v@ == seq![1u8]+old(self).id()+body@
            },
    {
        if body.len()>self.max_request {return Outcome::Unavailable;}
        let mut record=vec![1u8];record.extend_from_slice(&self.request_id);record.extend_from_slice(body);
        self.owner.inner.step(Side::Client,self.attempt,Event::SendRecord(record,false))
    }

    pub open spec fn service_release(before:&Self,after:&Self,mode:ReleaseMode)->bool {
        after.applications().len()>before.applications().len()+1 ==> {
                let cipher=before.prefix(Side::Server).skip(4);
                let sent=after.applications().last();
                &&& sent.0.channel==Input::ResponderSend && sent.0.context==before.endpoint().id()
                &&& exists|r:Seq<u8>| #[trigger] authorized(&before.endpoint(),&after.endpoint(),cipher,r,
                       before.request_limit(),before.limit()) && release_input(mode,r,sent.1)
            }
    }

    pub fn serve(&mut self,mode:ReleaseMode)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).id()==old(self).id(),
            final(self).released()==old(self).released(),final(self).pending()==old(self).pending(),
            Self::service_release(old(self),final(self),mode),
    {
        self.owner.serve(&mut self.service,mode,self.max_request,self.max_response);
        proof {
            let before=old(self).applications();
            let after=self.applications();
            if after.len()>before.len()+1 {
                let recv=after[before.len() as int];
                let cipher=old(self).prefix(Side::Server).skip(4);
                assert(after!=before.push(recv));
                assert(self.service.producer().calls()!=old(self).service.producer().calls());
                let prior=&old(self).service;
                let next=&self.service;
                let mr=old(self).max_request;
                let ms=old(self).max_response;
                let rec=choose|r:Seq<u8>| #[trigger] authorized(prior,next,cipher,r,mr,ms)
                    && (after==before.push(recv) || {
                        let sent=after.last();
                        &&& after==before.push(recv).push(sent)
                        &&& sent.0.channel==Input::ResponderSend && sent.0.context==recv.0.context
                        &&& release_input(mode,r,sent.1)
                    });
                assert(authorized(prior,next,cipher,rec,mr,ms) && release_input(mode,rec,after.last().1));
                assert(after.last().0.channel==Input::ResponderSend && after.last().0.context==old(self).endpoint().id());
                assert(exists|r:Seq<u8>| #[trigger] authorized(&old(self).endpoint(),&self.endpoint(),cipher,r,
                    old(self).request_limit(),old(self).limit()) && release_input(mode,r,after.last().1)) by {
                    assert(authorized(&old(self).endpoint(),&self.endpoint(),cipher,rec,
                        old(self).request_limit(),old(self).limit()));
                }
            }
        }
    }

    // The caller cannot supply a plaintext, ciphertext, successful open, ID or verdict here.
    pub fn finish(&mut self)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).id()==old(self).id(),final(self).released()==old(self).released(),
            final(self).pending()!=old(self).pending() ==> {
                let cipher=old(self).prefix(Side::Client).skip(4);
                &&& old(self).pending().is_none()
                &&& final(self).pending() matches Some(p) && old(self).receiver().incoming(cipher)==Some(p.record@)
                    && records::response_valid(p.record@,old(self).id(),old(self).limit()) && p.status==p.record@[9]
            },
            old(self).position(Side::Client)!=Position::Application(Stage::Writing(application_frame::Phase::Receipt))
            && final(self).position(Side::Client)==Position::Application(Stage::Writing(application_frame::Phase::Receipt)) ==> {
                let cipher=old(self).prefix(Side::Client).skip(4);
                let row=final(self).applications().last();
                &&& final(self).applications()==old(self).applications().push(row)
                &&& row.0.channel==Input::InitiatorReceive && row.0.session==old(self).attempt_id()
                &&& row.1 matches In::ReceiveResponse(v) && v@==cipher
                &&& row.2 matches Out::Receipt(d) && final(self).receipt_wire()==application_frame::frame(d@)
                &&& exists|p:Seq<u8>| old(self).receiver().incoming(cipher)==Some(p)
                    && #[trigger] records::response_valid(p,old(self).id(),old(self).limit())
                    && p.len()+16==cipher.len()
            },
    {
        if self.pending.is_some() {return;}
        let s=&mut self.owner.inner;
        let id=self.attempt;
        if id>=s.clients.seats.len(){return;}
        assert(s.clients.seats@[id as int].fits(Side::Client,id));
        let Seat::Application(l)=&s.clients.seats[id] else {return;};
        let Some(cipher)=l.ready_response() else {return;};
        let Seat::Application(mut lane)=s.clients.replace(id,Seat::Closed) else {return;};
        lane.received::<G,P,H>(&mut s.sessions);
        if matches!(lane.status(),Stage::ReceiptDecision) {
            let mut plain=vec![0u8;cipher.len().saturating_sub(16)];
            let count=self.client.open(&cipher,&mut plain).ok();
            let status=client_application_verdict::apply(&mut lane,cipher.len(),count,&plain,&self.request_id,self.max_response);
            proof {
                if status.is_some() {
                    assert(plain@.subrange(0,plain.len() as int) =~= plain@);
                    assert(old(self).receiver().incoming(cipher@)==Some(plain@));
                    assert(records::response_valid(plain@,old(self).id(),old(self).limit()));
                }
            }
            if let Some(code)=status {
                self.pending=Some(PrivateResponse{status:code,record:plain});
            }
        }
        s.clients.replace(id,Seat::Application(lane));
    }
}

// Only the private handoff gets ownership. The public driver borrows the
// conversation and cannot consume this ticket or extract its retained record.
pub struct PrivateOwner<G:TrafficOracle,P:PublicProjection,H:Digest,C:Transport,T:Transport,A:Handler> {
    conversation:ProtectedConversation<G,P,H,C,T,A>,
}
impl<G:TrafficOracle,P:PublicProjection,H:Digest,C:Transport,T:Transport,A:Handler>
PrivateOwner<G,P,H,C,T,A> where G::Reply:SecondReply {
    pub closed spec fn view(&self)->ProtectedConversation<G,P,H,C,T,A>{self.conversation}
    pub fn controller(&mut self)->(p:WireController<'_,G,P,H,C,T,A>)
        requires old(self).view().valid(),
        ensures p.view()==old(self).view(),final(self).view()==p.returned(),
    { WireController{inner:&mut self.conversation} }
    pub fn request(&mut self,body:&[u8])->Outcome requires old(self).view().valid(),
        ensures final(self).view().valid(),final(self).view().released()==old(self).view().released(),
            final(self).view().pending()==old(self).view().pending(),
    {self.conversation.request(body)}
    pub fn serve(&mut self,mode:ReleaseMode) requires old(self).view().valid(),
        ensures final(self).view().valid(),final(self).view().released()==old(self).view().released(),
            final(self).view().pending()==old(self).view().pending(),
            ProtectedConversation::service_release(&old(self).view(),&final(self).view(),mode),
    {self.conversation.serve(mode)}
    pub fn deliver(self)->(r:Option<PrivateResponse>)
        requires self.view().valid(),
        ensures r==if self.view().released() {self.view().pending()} else {None},
    {
        if self.conversation.released {self.conversation.pending} else {None}
    }
}

// Returning this view by value keeps its reference private. Safe clients cannot
// swap two ticket interiors even when they temporarily control both wire views.
pub struct WireController<'a,G:TrafficOracle,P:PublicProjection,H:Digest,C:Transport,T:Transport,A:Handler> {
    inner:&'a mut ProtectedConversation<G,P,H,C,T,A>,
}
impl<'a,G:TrafficOracle,P:PublicProjection,H:Digest,C:Transport,T:Transport,A:Handler>
WireController<'a,G,P,H,C,T,A> where G::Reply:SecondReply {
    pub closed spec fn view(&self)->ProtectedConversation<G,P,H,C,T,A>{*self.inner}
    #[verifier::prophetic]
    pub closed spec fn returned(self)->ProtectedConversation<G,P,H,C,T,A>{*final(self.inner)}
    pub fn status(&self,s:Side)->(p:Position) requires self.view().valid(), ensures p==self.view().position(s),
    {self.inner.status(s)}
    pub fn next_read(&self,s:Side)->Option<usize> requires self.view().valid(), {self.inner.next_read(s)}
    pub fn next_write(&self,s:Side)->Option<usize> requires self.view().valid(), {self.inner.next_write(s)}
    pub fn wire(&mut self,s:Side,e:Event)->(o:Outcome) requires old(self).view().valid(),
        ensures final(self).view().valid(),final(self).view().applications()==old(self).view().applications(),
            final(self).view().pending()==old(self).view().pending(),
            final(self).view().released()==(old(self).view().released() || (s==Side::Client && e==Event::Flush(true)
                && old(self).view().position(s)==Position::Application(Stage::Flushing(application_frame::Phase::Receipt))
                && o==Outcome::Applied(true) && old(self).view().pending().is_some()
                && final(self).view().position(s)==Position::Application(Stage::Done))),
            (e is ReceiptDecision || e is SendRecord || e is SendLength ||
                (e is Dispatch && !(s==Side::Server &&
                old(self).view().position(s)==Position::Application(Stage::Reading(application_frame::Phase::Receipt)))))
                ==> o==Outcome::Unavailable && final(self).view()==old(self).view(),
    {self.inner.wire(s,e)}
    pub fn finish(&mut self) requires old(self).view().valid(),
        ensures final(self).view().valid(),final(self).view().released()==old(self).view().released(),
            final(self).view().pending()!=old(self).view().pending() ==> {
                let prior=old(self).view();
                &&& prior.pending().is_none()
                &&& final(self).view().pending() matches Some(p)
                    && prior.receiver().incoming(prior.prefix(Side::Client).skip(4))==Some(p.record@)
                    && records::response_valid(p.record@,prior.id(),prior.limit()) && p.status==p.record@[9]
            },
    {self.inner.finish()}
}
}
