// Erased, per-enrollment record provenance on the live shared application owner.
verus! {
// Set immediately after the production prepare_service prefix returns successfully.
pub struct ServiceOpening { pub wire:Seq<u8>, pub record:Seq<u8>, pub selected:Seq<u8> }
impl<T:Transport,A:Handler> ServiceEndpoint<T,A> {
    pub closed spec fn source_open(&self)->Option<ServiceOpening>{self.live_open@}
}
// Each position indexes the real application's interleaved query log.
pub struct SendOrigin {pub pos:int,pub call:Call,pub submitted:Seq<u8>,pub named:Seq<u8>,pub wire:Seq<u8>,pub service_input:Option<OpenOrigin>}
pub struct OpenOrigin {pub pos:int,pub call:Call,pub record:Seq<u8>,pub wire:Seq<u8>}
pub struct LiveOrigins {
    pub qkey:Seq<u8>,pub rkey:Seq<u8>,
    pub qsend:Option<SendOrigin>,pub qopen:Option<OpenOrigin>,pub rsend:Option<SendOrigin>,pub ropen:Option<OpenOrigin>,
}
impl LiveOrigins {
    pub open spec fn fresh(qkey:Seq<u8>,rkey:Seq<u8>)->Self {
        LiveOrigins{qkey,rkey,qsend:None,qopen:None,rsend:None,ropen:None}
    }
    pub open spec fn key(&self,q:bool)->Seq<u8>{if q {self.qkey} else {self.rkey}}
    pub open spec fn sent(&self,q:bool)->Option<SendOrigin>{if q {self.qsend} else {self.rsend}}
    pub open spec fn opened(&self,q:bool)->Option<OpenOrigin>{if q {self.qopen} else {self.ropen}}
    pub open spec fn attached<X:ResidentPrimitives,A:Handler>(&self,row:Parked<X,A>)->bool {
        &&& forall|c:Seq<u8>| #[trigger] row.receiver().incoming(c)==X::open_model(self.rkey,0,Seq::empty(),c)
        &&& forall|c:Seq<u8>| #[trigger] row.service().crypto().incoming(c)==X::open_model(self.qkey,0,Seq::empty(),c)
    }
    pub open spec fn valid<X:ResidentPrimitives>(&self,log:Seq<(Call,In,Out)>)->bool {
        self.qkey.len()==32 && self.rkey.len()==32
        && (self.qsend matches Some(s) ==> s.logged(log,true)) && (self.rsend matches Some(s) ==> s.logged(log,false) && s.service_input.is_some() && s.service_input==self.qopen && s.service_input.unwrap().pos+1==s.pos)
        && (self.qopen matches Some(o) ==> o.logged(log,true) && X::open_model(self.qkey,0,Seq::empty(),o.wire)==Some(o.record))
        && (self.ropen matches Some(o) ==> o.logged(log,false) && X::open_model(self.rkey,0,Seq::empty(),o.wire)==Some(o.record))
    }
    pub open spec fn owned(&self,a:usize,c:usize)->bool {
        &&& self.qsend matches Some(s) ==> s.call.channel==Input::InitiatorSend && s.call.session==a
        &&& self.qopen matches Some(o) ==> o.call.channel==Input::ResponderReceive && o.call.context==c
        &&& self.rsend matches Some(s) ==> s.call.channel==Input::ResponderSend && s.call.context==c
        &&& self.ropen matches Some(o) ==> o.call.channel==Input::InitiatorReceive && o.call.session==a
    }
    pub open spec fn extends(&self,old:Self)->bool {
        &&& self.qkey==old.qkey && self.rkey==old.rkey
        &&& old.qsend.is_some() ==> self.qsend==old.qsend
        &&& old.qopen.is_some() ==> self.qopen==old.qopen
        &&& old.rsend.is_some() ==> self.rsend==old.rsend
        &&& old.ropen.is_some() ==> self.ropen==old.ropen
    }
}
impl SendOrigin {
    pub open spec fn logged(&self,log:Seq<(Call,In,Out)>,q:bool)->bool {
        &&& 0<=self.pos<log.len() && log[self.pos].0==self.call
        &&& (if q {log[self.pos].1 matches In::Request(v,false) && v@==self.submitted}
                  else {log[self.pos].1 matches In::Response(v,false) && v@==self.submitted})
        &&& log[self.pos].2 matches Out::Ciphertext(v) && v@==self.wire
    }
}
impl OpenOrigin {
    pub open spec fn logged(&self,log:Seq<(Call,In,Out)>,q:bool)->bool {
        &&& 0<=self.pos<log.len() && log[self.pos].0==self.call
        &&& (if q {log[self.pos].1 matches In::ReceiveRequest(v) && v@==self.wire}
                  else {log[self.pos].1 matches In::ReceiveResponse(v) && v@==self.wire})
        &&& (if q {log[self.pos].2==Out::Silent} else {log[self.pos].2 is Receipt})
    }
}
impl<X:ResidentPrimitives,A:Handler> Entry<X,A> {
    pub closed spec fn live(&self)->LiveOrigins{self.live@}
}

pub open spec fn source_send(log:Seq<(Call,In,Out)>,pos:int,q:bool,named:Seq<u8>,service_input:Option<OpenOrigin>)->Option<SendOrigin> {
    if !(0<=pos<log.len()){None} else {
        let (call,input,output)=log[pos];
        match (q,input,output) {
            (true,In::Request(v,false),Out::Ciphertext(c))|(false,In::Response(v,false),Out::Ciphertext(c))=>
                Some(SendOrigin{pos,call,submitted:v@,named,wire:c@,service_input}),_=>None,
        }
    }
}
pub open spec fn source_open(log:Seq<(Call,In,Out)>,pos:int,q:bool,wire:Seq<u8>,record:Seq<u8>)->Option<OpenOrigin> {
    if !(0<=pos<log.len()){None} else {
        let e=OpenOrigin{pos,call:log[pos].0,wire,record};
        if e.logged(log,q){Some(e)}else{None}
    }
}
// Keep the first witnessed event of each kind for this enrolled row.
pub open spec fn retain_live<T>(old:Option<T>,new:Option<T>)->Option<T>{if old.is_some(){old}else{new}}

pub open spec fn live_step<G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>(
    live:LiveOrigins,prior:Conversation<G,P,H,X,A>,next:Conversation<G,P,H,X,A>,op:SharedOp)->LiveOrigins where G::Reply:SecondReply,
{
    let before=prior.applications().len() as int;
    let log=next.applications();let last=log.len() as int-1;
    match op {
        SharedOp::Request(body) if log.len()==before+1 => LiveOrigins{
            qsend:retain_live(live.qsend,source_send(log,last,true,seq![1u8]+prior.id()+body@,None)),..live},
        SharedOp::Serve(_) if next.endpoint().source_open()!=prior.endpoint().source_open() && log.len()>before => {
            let w=next.endpoint().source_open().unwrap();
            let actual=source_open(log,before,true,w.wire,w.record);
            let retained=retain_live(live.qopen,actual);
            LiveOrigins{qopen:retained,
                rsend:retain_live(live.rsend,if log.len()==before+2 && actual.is_some() && actual==retained {
                    source_send(log,last,false,w.selected,actual)}else{None}),..live}
        },
        SharedOp::Finish if prior.pending()!=next.pending() && next.pending().is_some() && log.len()==before+1 => LiveOrigins{
            ropen:retain_live(live.ropen,source_open(log,last,false,prior.prefix(Side::Client).skip(4),next.pending().unwrap().record@)),..live},
        _=>live,
    }
}

pub proof fn live_log_extension<X:ResidentPrimitives>(j:LiveOrigins,before:Seq<(Call,In,Out)>,after:Seq<(Call,In,Out)>)
    requires j.valid::<X>(before),before.is_prefix_of(after),
    ensures j.valid::<X>(after),
{
    if let Some(s)=j.qsend {assert(before[s.pos]==after[s.pos]);}
    if let Some(s)=j.rsend {assert(before[s.pos]==after[s.pos]);}
    if let Some(o)=j.qopen {assert(before[o.pos]==after[o.pos]);}
    if let Some(o)=j.ropen {assert(before[o.pos]==after[o.pos]);}
}

pub open spec fn addressed_live(a:usize,c:usize,q:bool,s:SendOrigin,o:OpenOrigin)->bool {
    s.call==(if q {Call{channel:Input::InitiatorSend,session:a,context:c}}else{Call{channel:Input::ResponderSend,session:0,context:c}})
    && o.call==(if q {Call{channel:Input::ResponderReceive,session:0,context:c}}else{Call{channel:Input::InitiatorReceive,session:a,context:c}})
    && s.pos<o.pos
}
/// Every accepted different plaintext has either a source comparison failure or
/// a different ciphertext authenticated at this enrollment's same key and zero nonce.
pub proof fn live_record_integrity<X:ResidentPrimitives>(j:LiveOrigins,log:Seq<(Call,In,Out)>,a:usize,c:usize,q:bool)
    requires j.valid::<X>(log),confined_boundary::source_transport_handoff::primitive_laws::<X>(),
        j.sent(q).is_some(),j.opened(q).is_some(),
    ensures {
        let s=j.sent(q).unwrap();let o=j.opened(q).unwrap();let key=j.key(q);let ad=Seq::empty();
        let faithful=addressed_live(a,c,q,s,o) && s.named.len()<=65519 && s.submitted==s.named && s.wire==X::seal_model(key,0,ad,s.named);
        &&& s.logged(log,q) && o.logged(log,q) && X::open_model(key,0,ad,o.wire)==Some(o.record)
        &&& faithful && o.wire==s.wire ==> o.record==s.named
        &&& o.record!=s.named ==> !faithful || (o.wire!=s.wire && X::open_model(key,0,ad,o.wire)==Some(o.record))
    },
{
    let s=j.sent(q).unwrap();
    if s.named.len()<=65519 {
        assert(X::open_model(j.key(q),0,Seq::empty(),X::seal_model(j.key(q),0,Seq::empty(),s.named))==Some(s.named));
    }
}
}
verus! {
pub open spec fn real_service_change<T:Transport,A:Handler>(before:ServiceEndpoint<T,A>,after:ServiceEndpoint<T,A>,
    ports:Seq<(Call,In,Out)>,log:Seq<(Call,In,Out)>,wire:Seq<u8>,rq:usize,rs:usize,mode:ReleaseMode)->bool {
    after.source_open()!=before.source_open() ==> {
        let w=after.source_open().unwrap();
        &&& after.source_open().is_some() && w.wire==wire
        &&& before.crypto().incoming(w.wire)==Some(w.record) && records::request_valid(w.record,rq)
        &&& authorized(&before,&after,w.wire,w.selected,rq,rs)
        &&& ports.len()<log.len() && (log[ports.len() as int].1 matches In::ReceiveRequest(v) && v@==w.wire)
        &&& log[ports.len() as int].2==Out::Silent && log[ports.len() as int].0.channel==Input::ResponderReceive
        &&& log[ports.len() as int].0.context==before.id()
        &&& log.len()==ports.len()+2 ==> (log.last().0.channel==Input::ResponderSend && log.last().0.context==before.id() && release_input(mode,w.selected,log.last().1))
    }
}
proof fn live_advance<G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>(
    j:LiveOrigins,prior:Conversation<G,P,H,X,A>,next:Conversation<G,P,H,X,A>,op:SharedOp,out:SharedOutcome)
    where G::Reply:SecondReply,
    requires j.valid::<X>(prior.applications()),j.owned(prior.attempt_id(),prior.endpoint().id()),routed_private(prior,next,op,out),
        forall|c:Seq<u8>| #[trigger] prior.receiver().incoming(c)==X::open_model(j.rkey,0,Seq::empty(),c),
        forall|c:Seq<u8>| #[trigger] prior.endpoint().crypto().incoming(c)==X::open_model(j.qkey,0,Seq::empty(),c),
    ensures live_step(j,prior,next,op).valid::<X>(next.applications()),live_step(j,prior,next,op).extends(j),
        origin_operands(j,live_step(j,prior,next,op),prior,next,op),
        live_step(j,prior,next,op).owned(prior.attempt_id(),prior.endpoint().id()),
{
    live_log_extension::<X>(j,prior.applications(),next.applications());
    match op {
        SharedOp::Serve(_) if next.endpoint().source_open()!=prior.endpoint().source_open()=>{
            let w=next.endpoint().source_open().unwrap();
            assert(prior.endpoint().crypto().incoming(w.wire)==Some(w.record));
            assert(X::open_model(j.qkey,0,Seq::empty(),w.wire)==Some(w.record));
        },
        SharedOp::Finish if prior.pending()!=next.pending()=>{
            let c=prior.prefix(Side::Client).skip(4);let p=next.pending().unwrap();
            assert(prior.receiver().incoming(c)==Some(p.record@));
            assert(X::open_model(j.rkey,0,Seq::empty(),c)==Some(p.record@));
        },_=>(),
    }
}
}
verus! {
pub open spec fn faithful_live_send<X:ResidentPrimitives>(key:Seq<u8>,s:SendOrigin)->bool {
    s.named.len()<=65519 && s.submitted==s.named && s.wire==X::seal_model(key,0,Seq::empty(),s.named)
}
pub open spec fn different_accepted<X:ResidentPrimitives>(key:Seq<u8>,s:SendOrigin,o:OpenOrigin)->bool {
    o.wire!=s.wire && X::open_model(key,0,Seq::empty(),o.wire)==Some(o.record)
}
impl<G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler> SharedConversations<G,P,H,X,A>
where G::Reply:SecondReply {
    /// The caller chooses only the enrolled seat and direction. Both keys, both ports,
    /// the canonical named payload and the opened plaintext come from that seat.
    pub proof fn live_origin_at(&self,k:usize,q:bool)
        requires self.valid(),k<self.entries().len(),confined_boundary::source_transport_handoff::primitive_laws::<X>(),
            self.entries()[k as int].live().sent(q).is_some(),self.entries()[k as int].live().opened(q).is_some(),
        ensures {
            let e=self.entries()[k as int];let j=e.live();let s=j.sent(q).unwrap();let o=j.opened(q).unwrap();let key=j.key(q);
            &&& j.owned(e.addr().0,e.addr().1)
            &&& s.logged(self.machine().applications(),q) && o.logged(self.machine().applications(),q)
            &&& X::open_model(key,0,Seq::empty(),o.wire)==Some(o.record)
            &&& faithful_live_send::<X>(key,s) && s.wire==o.wire ==> s.named==o.record
            &&& o.record!=s.named ==> !faithful_live_send::<X>(key,s) || different_accepted::<X>(key,s,o)
        },
    {
        let e=self.entries()[k as int]; let j=e.live(); let s=j.sent(q).unwrap();let o=j.opened(q).unwrap();
        assert(Self::fits(e,self.machine()));
        if s.named.len()<=65519 {assert(X::open_model(j.key(q),0,Seq::empty(),X::seal_model(j.key(q),0,Seq::empty(),s.named))==Some(s.named));}
    }
}
}
verus! {
pub open spec fn origin_operands<G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>(
    j:LiveOrigins,after:LiveOrigins,prior:Conversation<G,P,H,X,A>,next:Conversation<G,P,H,X,A>,op:SharedOp)->bool
where G::Reply:SecondReply,
{
    let log=next.applications(); let start=prior.applications().len() as int;
    &&& after.qsend!=j.qsend ==> (op matches SharedOp::Request(body) && (after.qsend matches Some(s)
        && s.named==seq![1u8]+prior.id()+body@ && s.pos==start && s.submitted==s.named
        && s.call.session==prior.attempt_id() && s.call.channel==Input::InitiatorSend))
    &&& (op is Serve && next.endpoint().source_open()!=prior.endpoint().source_open() && j.qopen.is_none()) ==> {
        let w=next.endpoint().source_open().unwrap();
        &&& after.qopen matches Some(o) && o.record==w.record && o.wire==w.wire && o.pos==start
            && o.call.context==prior.endpoint().id() && o.call.channel==Input::ResponderReceive
        &&& authorized(&prior.endpoint(),&next.endpoint(),w.wire,w.selected,prior.request_limit(),prior.limit())
    }
    &&& after.rsend!=j.rsend ==> {
        let w=next.endpoint().source_open().unwrap();let s=after.rsend.unwrap();
        &&& op matches SharedOp::Serve(mode) && release_input(mode,w.selected,log[s.pos].1)
        &&& after.rsend.is_some() && s.named==w.selected && s.pos==start+1
        &&& s.call.context==prior.endpoint().id() && s.call.channel==Input::ResponderSend
        &&& authorized(&prior.endpoint(),&next.endpoint(),w.wire,s.named,prior.request_limit(),prior.limit())
    }
    &&& (op is Finish && prior.pending()!=next.pending() && j.ropen.is_none()) ==> {
        let p=next.pending().unwrap();
        &&& after.ropen matches Some(o) && o.record==p.record@ && o.wire==prior.prefix(Side::Client).skip(4)
            && o.pos==start && o.call.session==prior.attempt_id() && o.call.channel==Input::InitiatorReceive
        &&& records::response_valid(p.record@,prior.id(),prior.limit()) && p.status==p.record@[9]
    }
}
}
verus! {
pub open spec fn journal_step<G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>(
    before:SharedConversations<G,P,H,X,A>,after:SharedConversations<G,P,H,X,A>,k:usize,op:SharedOp)->bool
where G::Reply:SecondReply,
{
    let old=before.entries()[k as int].live();let now=after.entries()[k as int].live();
    &&& now==live_step(old,before.at(k),after.at(k),op) && now.extends(old)
    &&& origin_operands(old,now,before.at(k),after.at(k),op)
}
}
