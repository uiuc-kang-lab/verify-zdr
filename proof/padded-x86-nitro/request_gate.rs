//! Defer the reference seal until the issued channel opens a complete padded request.
use super::{copy, frame, same, Offered, Reserved, Receiver, Route};
use confined_boundary::{composition::{clear, Transport}, effects::{self,Io}, freshness::Nonces,
    handshake::Endpoint, noise_nk::{Channel, Primitives}, offer};
use vstd::prelude::*;

use confined_boundary::operations;
use super::{Host, handshake_game::{Application,policy}, issued_keys::{self as keys,history}};
use roster::{odh_traffic as odh, probability::Population, selected, stopped};

verus! {
pub const REQUEST_CAP:u32 = 16392;
pub const REQUEST_PLAIN:usize = 16405;
pub const REQUEST_FRAME:usize = 16425;

pub struct Waiting<P:Primitives,I:Io> {
    channel: Channel<P>,
    route: Route,
    stream: I,
    prefix: Vec<u8>,
    published: usize,
    request: Vec<u8>,
    offer_body: Ghost<Seq<u8>>,
}

pub struct Decision<P:Primitives,I:Io> {
    pub response: Option<Reserved<P,I>>,
    opened: Ghost<Channel<P>>,
}

impl<P:Primitives,I:Io> Decision<P,I> {
    pub closed spec fn opened(&self) -> Channel<P> { self.opened@ }
    pub closed spec fn result(&self) -> Option<Reserved<P,I>> { self.response }
    pub closed spec fn seals(&self) -> nat {
        match self.response { Some(r) => r.receiver().seals(), None => self.opened().seal_calls() }
    }
}

pub open spec fn reverse(route:Route) -> Route {
    Route {src_cid:route.dst_cid,src_port:route.dst_port,dst_cid:route.src_cid,dst_port:route.src_port}
}

pub open spec fn eligible<P:Primitives>(c:Channel<P>,wire:Seq<u8>) -> bool {
    let plain = P::open_model(c.receive_key(),0,seq![],wire.skip(4));
    &&& wire.len()==REQUEST_FRAME && offer::word(wire,0)==REQUEST_FRAME-4
    &&& plain.is_some()
    &&& exists|record:Seq<u8>| #[trigger] operations::codec::formatted(plain.unwrap(),record,REQUEST_CAP,false)
        && operations::valid(operations::Kind::Request,REQUEST_CAP,record)
}

impl<P:Primitives,I:Io> Waiting<P,I> {
    pub closed spec fn channel(&self)->Channel<P> {self.channel}
    pub closed spec fn request(&self)->Seq<u8> {self.request@}
    pub closed spec fn route(&self)->Route {self.route}
    pub closed spec fn stream(&self)->I {self.stream}
    pub closed spec fn prefix(&self)->Seq<u8> {self.prefix@}
    pub closed spec fn published(&self)->nat {self.published as nat}
    pub closed spec fn body(&self)->Seq<u8> {self.offer_body@}
    pub open spec fn valid(&self)->bool {
        let c=self.channel();
        &&& c.open_calls()==0 && c.seal_calls()==0
        &&& c.endpoint()==Endpoint::Server && !c.failed() && !c.send_used() && !c.receive_used()
        &&& confined_boundary::noise_nk::issued_split(c) && c.transcript().len()==2
        &&& self.prefix()==effects::frame(self.body())+effects::frame(c.transcript()[1])
        &&& self.published()<=self.prefix().len()<=4+offer::HEADER+offer::MAX_EVIDENCE+52
        &&& self.request().len()<=REQUEST_FRAME
    }

    pub fn answer(o:Offered<P,I>,first:&[u8],second:&mut[u8;48])->(out:Option<Self>)
        requires o.valid(),
        ensures out matches Some(s) ==> s.valid() && s.channel().session()==o.responder().session()
            && s.channel().transcript()==seq![first@,final(second)@] && s.body()==o.body()
            && s.route()==o.route() && s.stream()==o.stream() && s.published()==o.published()
            && s.request().len()==0,
    {
        let body=Ghost(o.body());
        let (channel,_,_) = o.responder.finish(first,second)?;
        let mut prefix=o.framed;
        let mut reply=frame(copy(second.as_slice()));
        prefix.append(&mut reply);
        Some(Self{channel,route:o.route,stream:o.stream,prefix,published:o.published,request:Vec::new(),offer_body:body})
    }

    pub fn handshake_packet(&mut self,route:Route,rw:bool,len:usize)->(out:Option<Vec<u8>>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).channel()==old(self).channel(),final(self).prefix()==old(self).prefix(),
            final(self).body()==old(self).body(),final(self).request()==old(self).request(),final(self).route()==old(self).route(),final(self).stream()==old(self).stream(),
            out.is_some()==(route==old(self).route() && rw && len>0 && old(self).published()+len<=old(self).prefix().len()),
            out.is_none() ==> *final(self)==*old(self),
            out matches Some(v) ==> final(self).published()==old(self).published()+len
                && v@==final(self).prefix().subrange(old(self).published() as int,final(self).published() as int),
    {
        if !same(route,self.route) || !rw || len==0 || len>self.prefix.len()-self.published {return None;}
        let start=self.published;
        self.published+=len;
        Some(copy(&self.prefix[start..self.published]))
    }

    // Return the number of request bytes consumed. The caller owns any suffix
    // crossing the fixed request boundary and may route it to the next phase.
    pub fn receive(&mut self,route:Route,rw:bool,bytes:&[u8])->(n:usize)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).channel()==old(self).channel(),final(self).prefix()==old(self).prefix(),
            final(self).published()==old(self).published(),final(self).route()==old(self).route(),final(self).stream()==old(self).stream(),
            n==(if route==reverse(old(self).route()) && rw {
                if bytes.len()<=REQUEST_FRAME-old(self).request().len(){bytes.len() as int}
                else{REQUEST_FRAME-old(self).request().len()}
            } else {0}), final(self).request()==old(self).request()+bytes@.take(n as int),
    {
        let peer=Route{src_cid:self.route.dst_cid,src_port:self.route.dst_port,dst_cid:self.route.src_cid,dst_port:self.route.src_port};
        if !same(route,peer) || !rw {proof { assert(bytes@.take(0) =~= seq![]); } return 0;}
        let remaining=REQUEST_FRAME-self.request.len();
        let n=if bytes.len()<=remaining{bytes.len()}else{remaining};
        self.request.extend_from_slice(&bytes[..n]);
        n
    }

    pub fn decide(mut self,worker:usize)->(d:Decision<P,I>)
        requires self.valid(),
        ensures d.result().is_some()==eligible(self.channel(),self.request()),
            d.seals()==self.channel().seal_calls()+(if d.result().is_some(){1nat}else{0nat}),
            d.opened().open_calls()==self.channel().open_calls()+
                (if self.request().len()==REQUEST_FRAME && offer::word(self.request(),0)==REQUEST_FRAME-4 {1nat}else{0nat}),
            d.result() matches Some(r) ==> r.valid() && r.channel()==self.channel() && r.offer_body()==self.body() && r.prefix()==self.prefix()
                && r.published()==self.published() && r.receiver().route()==self.route()
                && r.receiver().stream()==self.stream() && r.receiver().offset()==0,
    {
        let original=Ghost(self.channel);
        if self.request.len()!=REQUEST_FRAME || offer::read_word(&self.request,0)!=16421 {
            return Decision {response:None,opened:original};
        }
        let mut scratch=vec![0u8;REQUEST_PLAIN];
        let mut dest=vec![0u8;REQUEST_PLAIN-4];
        let ok=operations::open(&mut self.channel,&operations::Kind::Request,REQUEST_CAP,&self.request,&mut scratch,&mut dest);
        proof {
            if eligible(original@,self.request@) {
                let plain=P::open_model(original@.receive_key(),0,seq![],self.request@.skip(4)).unwrap();
                let record=choose|r:Seq<u8>| operations::codec::formatted(plain,r,REQUEST_CAP,false)
                    && operations::valid(operations::Kind::Request,REQUEST_CAP,r);
                assert(self.channel.received().last()==plain);
                assert(ok.is_some());
            }
            if let Some(n)=ok {
                let record=dest@.take(n as int);
                assert(operations::codec::formatted(self.channel.received().last(),record,REQUEST_CAP,false));
                assert(eligible(original@,self.request@));
            }
        }
        clear(&mut dest);
        let opened=Ghost(self.channel);
        if ok.is_none() {return Decision{response:None,opened};}
        let receiver=Receiver::reserve(worker,self.route,self.channel,self.stream);
        let r=Reserved{receiver,prefix:self.prefix,published:self.published,handshake_channel:original,offer_body:self.offer_body};
        Decision{response:Some(r),opened}
    }
}
pub struct Connected<P:Primitives,I:Io> {
    pub waiting: Waiting<P,I>,
    pub peer: confined_boundary::client::Established<Channel<P>>,
}

pub fn connect<P:Primitives,I:Io,S:confined_boundary::server::Primitives<Handshake=confined_boundary::noise_nk::Handshake<P>>,
    C:confined_boundary::client::Primitives<Handshake=confined_boundary::noise_nk::Handshake<P>>>(
    issuer:&mut S,client:&mut C,expected:confined_boundary::policy::Policy,nonce:&[u8;32],
    deployment:&[[u8;32];4],route:Route,stream:I)->(out:Option<Connected<P,I>>)
    requires *expected.deployment==*deployment,confined_boundary::noise_nk::dh_agreement::<P>(),
        forall|b:Seq<u8>| #[trigger] C::digest(b)==S::digest(b),
    ensures out matches Some(p) ==> {
        let s=p.waiting.channel();let c=p.peer.transport();
        &&& p.waiting.valid() && p.peer.valid() && p.peer.approval().max_request==REQUEST_CAP && p.peer.approval().max_response==61440
        &&& p.waiting.route()==route && p.waiting.stream()==stream && p.waiting.request().len()==0
        &&& p.waiting.published()==p.waiting.prefix().len()
        &&& p.peer.approval().key==s.session().key && p.peer.approval().binding==s.session().binding
        &&& confined_boundary::client::approval_matches::<C>(expected,p.waiting.body(),nonce,p.peer.approval())
        &&& S::issued(p.waiting.body().skip(176),s.session().binding)
        &&& !c.failed() && !c.send_used() && !c.receive_used()
        &&& c.session()==s.session() && c.transcript()==s.transcript() && confined_boundary::noise_nk::client_split(c)
        &&& c.send_key()==s.receive_key() && c.receive_key()==s.send_key()
    },
{
    let mut o=Offered::<P,I>::issue(issuer,nonce,deployment,route,stream)?;
    let n=o.framed.len();
    let offer=o.offer_packet(route,true,n).unwrap();
    let mut first=[0u8;48];
    let body=&offer[4..];
    let accepted=confined_boundary::client::approve(client,expected,nonce,body,&mut first)?;
    proof {
        assert(offer@ =~= o.wire());
        assert(body@ =~= o.body());
        confined_boundary::client::accepted_binding::<C>(expected,body@,nonce,accepted,first@);
        assert(accepted.session().key =~= o.responder().session().key);
        assert(accepted.session()==o.responder().session());
    }
    let mut second=[0u8;48];
    let mut waiting=Waiting::answer(o,&first,&mut second)?;
    let reply=waiting.handshake_packet(route,true,52).unwrap();
    let received=&reply[4..];
    proof {assert(received@ =~= second@);}
    let peer=accepted.finish(received)?;
    proof {
        peer.endpoint_binding();
        confined_boundary::noise_nk::matching_keys(peer.transport(),waiting.channel());
    }
    Some(Connected{waiting,peer})
}

// Sufficient conditions at the ordinary client's successful padded send. The
// request record and plaintext come from its retained one-use history.
pub proof fn admitted_send<P:Primitives>(c:Channel<P>,wire:Seq<u8>,record:Seq<u8>,plain:Seq<u8>)
    requires wire.len()==REQUEST_FRAME && wire==effects::frame(wire.skip(4)),
        operations::codec::formatted(plain,record,REQUEST_CAP,false) && operations::valid(operations::Kind::Request,REQUEST_CAP,record),
        wire.skip(4)==P::seal_model(c.receive_key(),0,seq![],plain),
        P::open_model(c.receive_key(),0,seq![],P::seal_model(c.receive_key(),0,seq![],plain))==Some(plain),
    ensures eligible(c,wire),
{
    assert(wire.take(4) =~= offer::word_bytes(16421));
    let header=seq![0u8,0,64,37];
    offer::canonical_word(header,16421);
    assert(offer::word(wire,0)==16421);
    assert(operations::codec::formatted(P::open_model(c.receive_key(),0,seq![],wire.skip(4)).unwrap(),record,REQUEST_CAP,false));
}

pub open spec fn inverse<P:Primitives>(key:Seq<u8>)->bool {
    forall|plain:Seq<u8>| plain.len()==REQUEST_PLAIN ==> P::open_model(key,0,seq![],
        #[trigger] P::seal_model(key,0,seq![],plain))==Some(plain)
}

pub fn send<P:Primitives,I:Io>(p:Connected<P,I>,id:&[u8;8],body:&[u8],wire:&mut[u8])
    ->(out:Option<(Waiting<P,I>,confined_boundary::client::PaddedAwaiting<P>)>)
    requires p.waiting.valid(),p.waiting.request().len()==0,p.peer.valid(),
        p.peer.approval().max_request==REQUEST_CAP, p.peer.transport().send_key()==p.waiting.channel().receive_key(),
        inverse::<P>(p.waiting.channel().receive_key()),old(wire).len()==REQUEST_FRAME,
    ensures body.len()<=REQUEST_CAP && !p.peer.transport().failed() && !p.peer.transport().send_used() ==> out.is_some(),
        out matches Some((w,peer)) ==> w==p.waiting && peer.valid() && peer.request_id()==id@ &&
        peer.approval()==p.peer.approval() && peer.request_record()==confined_boundary::packet_game::request(id@,body@) &&
        operations::codec::formatted(peer.transport().sent()[0],peer.request_record(),REQUEST_CAP,false) &&
        final(wire)@==effects::frame(P::seal_model(p.peer.transport().send_key(),0,seq![],peer.transport().sent()[0])) &&
        eligible(w.channel(),final(wire)@),
{
    let mut original=vec![0u8;16401];
    let mut scratch=vec![0u8;REQUEST_PLAIN];
    let peer=p.peer.padded_send(id,body,&mut original,&mut scratch,wire)?;
    proof {
        let plain=peer.transport().sent()[0];
        let record=peer.request_record();
        assert(operations::valid(operations::Kind::Request,REQUEST_CAP,record));
        admitted_send::<P>(p.waiting.channel(),wire@,record,plain);
    }
    Some((p.waiting,peer))
}

// Construct the honest fixed-arm wire client without reading a private prompt.
pub fn reference_request<P:Primitives,I:Io>(p:Connected<P,I>,wire:&mut[u8])
    -> (out:Option<(Waiting<P,I>,confined_boundary::client::PaddedAwaiting<P>)>)
    requires p.waiting.valid(),p.waiting.request().len()==0,p.peer.valid(),
        p.peer.approval().max_request==REQUEST_CAP,p.peer.transport().send_key()==p.waiting.channel().receive_key(),
        inverse::<P>(p.waiting.channel().receive_key()),old(wire).len()==REQUEST_FRAME,
    ensures !p.peer.transport().failed() && !p.peer.transport().send_used() ==> out.is_some(),
        out matches Some((w,peer)) ==> {
        let operand=roster::stock::public_operand(roster::Direction::Initiator,REQUEST_CAP);
        &&& w==p.waiting && peer.valid() && peer.request_id()==roster::stock::zero_id()
        &&& peer.approval()==p.peer.approval()
        &&& peer.transport().sent()[0]==operand && eligible(w.channel(),final(wire)@)
        &&& final(wire)@==effects::frame(P::seal_model(w.channel().receive_key(),0,seq![],operand))
    },
{
    let id=[0u8;8];
    let body=[90u8,78,82,49,0,0,0,1];
    let (w,peer)=send(p,&id,&body,wire)?;
    proof {
        let plain=peer.transport().sent()[0];
        let record=peer.request_record();
        let d=roster::Direction::Initiator;
        assert(id@ =~= roster::stock::zero_id());
        assert(body@ =~= roster::stock::one_token());
        assert forall|i:int|0<=i<plain.len() implies plain[i]==#[trigger] roster::stock::public_operand(d,REQUEST_CAP)[i] by {
            if i==2 || i==3 {assert(256*(plain[2] as int)+plain[3] as int==17);}
            else if 4<=i<21 {assert(plain.subrange(4,21)[i-4]==record[i-4]);}
        }
        assert(plain =~= roster::stock::public_operand(d,REQUEST_CAP));
    }
    Some((w,peer))
}

pub proof fn game_request<P:Primitives,I:Io>(w:Waiting<P,I>,msg:roster::selected::Send)
    requires w.valid(),msg.valid(),!msg.known(),
        msg.alternate()==roster::stock::public_operand(roster::Direction::Initiator,REQUEST_CAP),
        w.request()==effects::frame(P::seal_model(w.channel().receive_key(),0,seq![],msg.alternate())),
        P::seal_model(w.channel().receive_key(),0,seq![],msg.alternate())==
            roster::wire_source::seal(w.channel().receive_key(),msg.alternate()),
    ensures roster::traffic_keys::wire(Some(msg),false,w.channel().receive_key())==Some(w.request()),
{}

// Test the actual assembled public request against the fixed-arm row before
// using that row to interpret the host's vote.
pub open spec fn reached<P:Primitives,I:Io,H:Host>(w:Waiting<P,I>,host:H,budget:nat,
    p:stopped::Policy,app:Application<H>,q:selected::Send,r:selected::Send)->bool {
    let c=w.channel();
    let h=history(c,p);
    let first=stopped::offered(p,c.session().key);
    let next=stopped::first_read(p,first,c.transcript()[0]);
    &&& (p.offer)(c.session().key)==Some(w.body()) && stopped::accept(p,c.session().key,first)
    &&& next.first==Some(effects::frame(c.transcript()[0])) && h.second==Some(effects::frame(c.transcript()[1]))
    &&& (app.request)(h)==Some(q) && q.valid() && !q.known()
    &&& q.alternate()==roster::stock::public_operand(roster::Direction::Initiator,REQUEST_CAP)
    &&& w.request()==effects::frame(P::seal_model(c.receive_key(),0,seq![],q.alternate()))
    &&& P::seal_model(c.receive_key(),0,seq![],q.alternate())==roster::wire_source::seal(c.receive_key(),q.alternate())
    &&& (app.response)(h,Some(w.request()))==Some(r) && r.valid() && !r.known() && r.alternate()==crate::operand()
    &&& P::seal_model(c.send_key(),0,seq![],r.alternate())==roster::wire_source::seal(c.send_key(),r.alternate())
    &&& (app.observer)(h,Some(w.request()))==(host,w.route(),w.published(),budget)
}

pub fn decide_and_drive<P:Primitives,I:Io,H:Host>(w:Waiting<P,I>,worker:usize,host:&mut H,budget:usize,
    Ghost(client):Ghost<Channel<P>>,Ghost(base):Ghost<Population>,Ghost(u):Ghost<nat>,Ghost(x):Ghost<odh::Caller>,
    Ghost(prior):Ghost<stopped::Policy>,Ghost(app):Ghost<Application<H>>,Ghost(q):Ghost<selected::Send>,
    Ghost(r):Ghost<selected::Send>)->(out:Option<bool>)
    requires w.valid(),
        eligible(w.channel(),w.request()) ==> {
            &&& confined_boundary::noise_nk::dh_agreement::<P>() && confined_boundary::noise_nk::client_split(client)
            &&& client.session()==w.channel().session() && client.transcript()==w.channel().transcript()
            &&& keys::sampled(w.channel(),base,u,x)
            &&& reached(w,*old(host),budget as nat,policy(prior,app),app,q,r)
        },
    ensures out.is_some()==eligible(w.channel(),w.request()),out.is_none() ==> *final(host)==*old(host),
        out matches Some(v) ==> v==final(host).accepts() && v==stopped::run::<P>(
            base.group,x,policy(prior,app),base.setup(u).public().names,roster::first::honest(base,u),false),
{
    let decision=w.decide(worker);
    let mut state=decision.response?;
    proof {
        game_request(w,q);
        keys::peer_first(state,client,base,u,x);
        assert(keys::delivered(state,policy(prior,app)));
        keys::reached_vote(state,base,u,x,prior,app,r);
    }
    Some(super::drive(&mut state,host,budget))
}

}
