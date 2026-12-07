// Appended to the staged scheduler module. Private fields prevent an event caller
// from injecting a responder seal or replacing an endpoint's address and key.
verus! {
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReleaseMode { Record, Length }

pub struct ServiceEndpoint<T: Transport, A: Handler> { context: usize, transport: T, handler: A, spent: bool }

impl<T: Transport,A: Handler> ServiceEndpoint<T,A> {
    pub closed spec fn id(&self) -> usize { self.context }
    pub closed spec fn crypto(&self) -> T { self.transport }
    pub closed spec fn producer(&self) -> A { self.handler }
    pub closed spec fn spent(&self) -> bool { self.spent }

    pub fn new(context: usize, transport:T, handler:A) -> (e:Self)
        requires transport.endpoint() == confined_boundary::handshake::Endpoint::Server, handler.ready(),
        ensures e.id()==context, e.crypto()==transport, e.producer()==handler, !e.spent(),
    { Self { context, transport, handler, spent:false } }
}

pub open spec fn release_input(mode: ReleaseMode, record: Seq<u8>, submitted: In) -> bool {
    match submitted {
        In::Response(v,flag) => !flag && match mode {
            ReleaseMode::Record => v@ == record,
            ReleaseMode::Length => v@ == public_record::dummy(public_record::Role::Response,record.len()),
        },
        _ => false,
    }
}

pub open spec fn authorized<T: Transport,A: Handler>(before:&ServiceEndpoint<T,A>, after:&ServiceEndpoint<T,A>,
    cipher:Seq<u8>, record:Seq<u8>, max_request:usize, max_response:usize) -> bool {
    exists|accepted:Seq<u8>,produced:Seq<u8>,completion:Completion|
        before.crypto().incoming(cipher)==Some(accepted) && records::request_valid(accepted,max_request)
        && after.producer().calls() == before.producer().calls().push((accepted.skip(9),produced,completion))
        && before.producer().allowed(accepted.skip(9),produced,completion)
        && composition::response_for(accepted,produced,completion,record,max_response)
}

pub struct ServiceOwner<G:TrafficOracle,P:PublicProjection,H:Digest> { inner:Scheduler<G,P,H> }
impl<G:TrafficOracle,P:PublicProjection,H:Digest> ServiceOwner<G,P,H> where G::Reply:SecondReply {
    pub closed spec fn valid(&self)->bool { self.inner.valid() }
    pub closed spec fn applications(&self)->Seq<(Call,In,Out)> { self.inner.applications() }
    pub closed spec fn prefix(&self,id:usize)->Seq<u8> { self.inner.prefix(Side::Server,id) }

    pub fn own(scheduler:Scheduler<G,P,H>)->(s:Self)
        requires scheduler.valid(),
        ensures s.valid(),s.applications()==scheduler.applications(),
    { Self {inner:scheduler} }

    pub fn status(&self,side:Side,id:usize)->(p:Position)
        requires self.valid(),
    { self.inner.status(side,id) }

    pub fn next_read(&self,side:Side,id:usize)->Option<usize>
        requires self.valid(),
    { self.inner.next_read(side,id) }

    pub fn next_write(&self,side:Side,id:usize)->Option<usize>
        requires self.valid(),
    { self.inner.next_write(side,id) }

    // Pass ordinary application events through, including service receipt dispatch.
    pub fn step(&mut self, side:Side,id:usize,event:Event)->(o:Outcome)
        requires old(self).valid(),
        ensures final(self).valid(),
            final(self).applications()!=old(self).applications() ==> {
                let e=final(self).applications().last();
                &&& final(self).applications()==old(self).applications().push(e)
                &&& e.0.channel != Input::ResponderSend && e.0.channel != Input::ResponderReceive
            },
    {
        if matches!(side,Side::Server) {
            if matches!(event,Event::SendRecord(_,_)|Event::SendLength(_)) { return Outcome::Unavailable; }
            if matches!(event,Event::Dispatch) && matches!(self.inner.status(side,id),
                Position::Application(Stage::Reading(application_frame::Phase::Request))) { return Outcome::Unavailable; }
        }
        self.inner.step(side,id,event)
    }

    pub fn serve<T:Transport,A:Handler>(&mut self, endpoint:&mut ServiceEndpoint<T,A>,
        mode:ReleaseMode, max_request:usize,max_response:usize)
        requires old(self).valid(),old(endpoint).producer().ready(),
            old(endpoint).crypto().endpoint()==confined_boundary::handshake::Endpoint::Server,
        ensures final(self).valid(),final(endpoint).id()==old(endpoint).id(),
            final(endpoint).producer().ready(), final(endpoint).crypto().session()==old(endpoint).crypto().session(),
            final(endpoint).crypto().endpoint()==old(endpoint).crypto().endpoint(),
            final(endpoint).crypto().transcript()==old(endpoint).crypto().transcript(),
            final(self).applications()==old(self).applications() ==> *final(endpoint)==*old(endpoint),
            final(self).applications()!=old(self).applications() ==> {
                let before=old(self).applications();
                let after=final(self).applications();
                let cipher=old(self).prefix(old(endpoint).id()).skip(4);
                let r=after[before.len() as int];
                &&& !old(endpoint).spent() && final(endpoint).spent()
                &&& r.0.channel==Input::ResponderReceive && r.0.context==old(endpoint).id()
                &&& (r.1 matches In::ReceiveRequest(v) && v@==cipher) && r.2==Out::Silent
                &&& if final(endpoint).producer().calls()==old(endpoint).producer().calls() {
                    after==before.push(r)
                } else {
                    exists|record:Seq<u8>| #[trigger] authorized(old(endpoint),final(endpoint),cipher,record,max_request,max_response)
                        && (after==before.push(r) || {
                            let sent=after.last();
                            &&& after==before.push(r).push(sent)
                            &&& sent.0.channel==Input::ResponderSend && sent.0.context==r.0.context
                            &&& release_input(mode,record,sent.1)
                        })
                }
            },
    {
        let ctx=endpoint.context;
        if endpoint.spent { return; }
        let Some(ciphertext)=self.inner.consume_request(ctx) else { return; };
        let ghost received=self.applications();
        let ghost cut=received.last();
        assert(received==old(self).applications().push(cut));
        endpoint.spent=true;
        if max_request>61440 || max_response>61440 || ciphertext.len()<16 {
            return;
        }
        let mut gate=Gate::new();
        let mut request=vec![0u8;ciphertext.len()-16];
        let mut response=vec![0u8;max_response+10];
        let mut encrypted=vec![0u8;max_response+26];
        let Ok(length)=prepare_service(&mut gate,&mut endpoint.transport,&mut endpoint.handler,&ciphertext,
            &mut request,&mut response,&mut encrypted,max_request,max_response) else {
            return;
        };
        let ghost record=response@.take(length as int);
        assert(authorized(old(endpoint),endpoint,ciphertext@,record,max_request,max_response));
        let event=match mode {
            ReleaseMode::Record => {
                let mut plain=Vec::new(); plain.extend_from_slice(&response[..length]);
                Event::SendRecord(plain,false)
            },
            ReleaseMode::Length => Event::SendLength(length),
        };
        let ghost ev=event;
        let ghost pos=self.inner.position(Side::Server,ctx);
        let ghost prefix=self.inner.prefix(Side::Server,ctx);
        assert(pos==Position::Application(Stage::ResponseInput));
        assert(record.len()==length);
        assert(match mode { ReleaseMode::Record => ev matches Event::SendRecord(v,false) && v@==record,
            ReleaseMode::Length => ev==Event::SendLength(length) });
        self.inner.step(Side::Server,ctx,event);
        proof {
            let after=self.applications();
            let first=old(self).applications().len() as int;
            assert(authorized(old(endpoint),endpoint,ciphertext@,record,max_request,max_response));
            if after!=received {
                let sent=after.last();
                assert(submitted(ev,pos,prefix,sent.1));
                match mode {
                    ReleaseMode::Record => { assert(sent.1 matches In::Response(v,false) && v@==record); },
                    ReleaseMode::Length => { assert(sent.1 matches In::Response(v,false)
                        && v@==public_record::dummy(public_record::Role::Response,record.len())); },
                }
                assert(release_input(mode,record,sent.1));
                assert(sent.0.channel==Input::ResponderSend && sent.0.context==ctx);
                assert(after==received.push(sent));
            }
            assert(after[first]==cut);
            assert(endpoint.producer().calls()!=old(endpoint).producer().calls());
            let before=old(self).applications();
            let r=after[before.len() as int];
            let cipher=old(self).prefix(old(endpoint).id()).skip(4);
            assert(cipher==ciphertext@);
            assert(r==cut && received==before.push(r));
            assert(!old(endpoint).spent() && endpoint.spent());
            assert(r.0.channel==Input::ResponderReceive && r.0.context==old(endpoint).id());
            assert((r.1 matches In::ReceiveRequest(v) && v@==cipher) && r.2==Out::Silent);
            assert(exists|x:Seq<u8>| #[trigger] authorized(old(endpoint),endpoint,cipher,x,max_request,max_response)
                && (after==before.push(r) || {
                    let sent=after.last();
                    &&& after==before.push(r).push(sent)
                    &&& sent.0.channel==Input::ResponderSend && sent.0.context==r.0.context
                    &&& release_input(mode,x,sent.1)
                })) by {
                assert(authorized(old(endpoint),endpoint,ciphertext@,record,max_request,max_response));
            }
        }
    }
}
}
