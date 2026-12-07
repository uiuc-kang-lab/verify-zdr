// Appended inside the scheduler crate. An origin indexes the actual application
// log, including the addressed responder send and its returned ciphertext.
verus! {
pub open spec fn recorded_response(log:Seq<(Call,In,Out)>,i:int,ctx:usize,bytes:Seq<u8>) -> bool {
    &&& 0 <= i < log.len()
    &&& log[i].0.channel == Input::ResponderSend && log[i].0.context == ctx
    &&& log[i].1 is Response
    &&& log[i].2 matches Out::Ciphertext(v) && v@ == bytes
}

pub open spec fn returned_response(before:Seq<(Call,In,Out)>,after:Seq<(Call,In,Out)>) -> Option<Seq<u8>> {
    if after.len() > before.len()+1 {
        match after.last().2 {
            Out::Ciphertext(v) if application_frame::record_length(application_frame::Phase::Response,v.len() as int)
                => Some(v@),
            _ => None,
        }
    } else {None}
}

impl<G:TrafficOracle,P:PublicProjection,H:Digest> ServiceOwner<G,P,H> where G::Reply:SecondReply {
    pub closed spec fn machine(&self)->Scheduler<G,P,H> {self.inner}
}
impl<G:TrafficOracle,P:PublicProjection,H:Digest> Scheduler<G,P,H> where G::Reply:SecondReply {
    pub closed spec fn retained(&self,ctx:usize)->Option<Seq<u8>> {
        match self.owned_lane(Side::Server,ctx) {Some(l)=>l.held_response(), None=>None}
    }
}
impl<G:TrafficOracle,P:PublicProjection,H:Digest,C:Transport,T:Transport,A:Handler>
ProtectedConversation<G,P,H,C,T,A> where G::Reply:SecondReply {
    pub closed spec fn retained(&self)->Option<Seq<u8>> {self.owner.inner.retained(self.service.id())}
    pub closed spec fn service_lane(&self)->Option<Lane> {self.owner.inner.owned_lane(Side::Server,self.endpoint().id())}
    pub closed spec fn origin(&self)->Option<int> {self.origin@}
    pub closed spec fn work_log(&self)->Seq<ReceiptOp> {self.owner.inner.receipt_ops()}
    pub closed spec fn origin_valid(&self)->bool {
        match (self.retained(),self.origin()) {
            (None,None) => true,
            (Some(c),Some(i)) => self.service.spent() && recorded_response(self.applications(),i,self.service.id(),c),
            _ => false,
        }
    }
    pub open spec fn observed(&self,after:&Self,side:Side,event:Event,report:Option<ReceiptWork>)->bool {
        &&& after.retained()==self.retained() && after.origin()==self.origin()
        &&& after.attempt_id()==self.attempt_id() && after.endpoint()==self.endpoint() && after.receiver()==self.receiver()
        &&& if let Some(w)=report {
            let c=self.retained().unwrap();
            let body=self.prefix(Side::Server).skip(4);
            &&& side==Side::Server && event is Dispatch && self.retained().is_some() && self.origin().is_some()
            &&& recorded_response(self.applications(),self.origin().unwrap(),self.endpoint().id(),c)
            &&& after.work_log()==application_lane::receipt_trace::<H>(self.work_log(),c,body)
            &&& w.hashed_bytes==c.len() && w.compared==(body.len()==32)
            &&& after.position(Side::Server)==Position::Application(
                if body.len()==32 && body==H::hash(c) {Stage::Done} else {Stage::Closed})
        } else { after.work_log()==self.work_log() }
        &&& report.is_some() == (side==Side::Server && event is Dispatch &&
            self.position(Side::Server)==Position::Application(Stage::Reading(application_frame::Phase::Receipt)) &&
            (self.service_lane() matches Some(l)
                && (l.read_cut()==Some(ReadStatus::Ready) || l.read_cut()==Some(ReadStatus::ShortReceipt))))
    }
}
}
