//! Reserve response bytes on the channel returned by the issuer of this offer.
use super::{Notice, Receiver, Route, packet_test::Host};
use roster::{blocks, duplex, selected, traffic, wire_source};
use confined_boundary::{client, policy, composition::Transport, effects::{self, Io}, handshake::Endpoint,
    noise_nk::{Channel, Handshake, Primitives}, offer, preimage, server};
use vstd::prelude::*;

verus! {

fn same(a: Route, b: Route) -> (yes: bool) ensures yes == (a == b) {
    a.src_cid == b.src_cid && a.src_port == b.src_port && a.dst_cid == b.dst_cid && a.dst_port == b.dst_port
}

fn frame(mut body: Vec<u8>) -> (bytes: Vec<u8>)
    requires body.len() <= 65535,
    ensures bytes@ == effects::frame(body@), bytes.len() == body.len() + 4,
{
    let mut bytes = vec![0u8; 4];
    offer::write_word(&mut bytes, 0, body.len() as u32);
    proof { assert(bytes@.subrange(0,4) =~= bytes@); }
    bytes.append(&mut body);
    bytes
}

fn copy(bytes: &[u8]) -> (v: Vec<u8>) ensures v@ == bytes@ {
    let mut v = vec![0u8; bytes.len()];
    v.as_mut_slice().copy_from_slice(bytes);
    v
}

pub struct Offered<P: Primitives, I: Io> {
    responder: server::Started<Handshake<P>>,
    route: Route,
    stream: I,
    framed: Vec<u8>,
    published: usize,
}

pub struct Reserved<P: Primitives, I: Io> {
    receiver: Receiver<I>,
    prefix: Vec<u8>,
    published: usize,
    handshake_channel: Ghost<Channel<P>>,
    offer_body: Ghost<Seq<u8>>,
}

impl<P: Primitives, I: Io> Offered<P,I> {
    pub closed spec fn responder(&self) -> server::Started<Handshake<P>> { self.responder }
    pub closed spec fn route(&self) -> Route { self.route }
    pub closed spec fn stream(&self) -> I { self.stream }
    pub closed spec fn body(&self) -> Seq<u8> { self.framed@.skip(4) }
    pub closed spec fn wire(&self) -> Seq<u8> { self.framed@ }
    pub closed spec fn published(&self) -> nat { self.published as nat }
    pub open spec fn valid(&self) -> bool {
        self.responder().valid() && self.responder().encoded(self.body()) &&
            self.wire() == effects::frame(self.body()) && self.published() <= self.wire().len() &&
            self.wire().len() <= 4 + offer::HEADER + offer::MAX_EVIDENCE
    }

    pub fn issue<S: server::Primitives<Handshake=Handshake<P>>>(issuer: &mut S,
        challenge: &[u8;32], deployment: &[[u8;32];4], route: Route, stream: I)
        -> (out: Option<Self>)
        ensures out matches Some(x) ==> {
            &&& x.valid() && x.published() == 0 && x.stream() == stream && x.route() == route
            &&& offer::valid(x.body()) && offer::word(x.body(),164)==16392 && offer::word(x.body(),168)==61440
            &&& x.responder().request_limit() == 16392 && x.responder().response_limit() == 61440
            &&& x.responder().session().key@ == x.body().subrange(4,36)
            &&& S::issued(x.body().skip(176), x.responder().session().binding)
            &&& x.responder().session().binding == S::digest(preimage::binding_input(
                challenge, &x.responder().session().key, &S::digest(preimage::deployment_input(deployment))))
        },
    {
        let responder = server::start(issuer, challenge, deployment, 16392, 61440)?;
        let mut body = vec![0u8; responder.offer_length()];
        if !responder.encode(&mut body) { return None; }
        proof { server::offered_binding::<S>(responder, challenge, deployment, 16392, 61440, body@); }
        let framed = frame(body);
        proof { assert(framed@.skip(4) =~= body@); }
        Some(Self { responder, route, stream, framed, published: 0 })
    }

    pub fn offer_packet(&mut self, route: Route, rw: bool, len: usize) -> (out: Option<Vec<u8>>)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).responder() == old(self).responder(),
            final(self).stream() == old(self).stream(), final(self).route() == old(self).route(),
            final(self).wire() == old(self).wire(),
            out.is_some() == (rw && route == old(self).route() && len > 0 &&
                old(self).published() + len <= old(self).wire().len()),
            out.is_none() ==> *final(self) == *old(self),
            out matches Some(v) ==> final(self).published() == old(self).published() + len &&
                v@ == final(self).wire().subrange(old(self).published() as int, final(self).published() as int),
    {
        if !same(route, self.route) || !rw || len == 0 || len > self.framed.len() - self.published { return None; }
        let start = self.published;
        self.published += len;
        Some(copy(&self.framed[start..self.published]))
    }

    pub fn finish(self, worker: usize, first: &[u8], second: &mut [u8;48])
        -> (out: Option<Reserved<P,I>>)
        requires self.valid(),
        ensures out matches Some(x) ==> {
            let c = x.channel();
            &&& c.session() == self.responder().session() && c.endpoint() == Endpoint::Server
            &&& c.transcript() == seq![first@, final(second)@]
            &&& !c.failed() && !c.send_used() && !c.receive_used()
            &&& x.offer_body() == self.body()
            &&& x.prefix() == self.wire() + effects::frame(final(second)@)
            &&& x.published() == self.published() && x.valid()
            &&& x.receiver().valid() && x.receiver().offset() == 0
            &&& x.receiver().route() == self.route() && x.receiver().stream() == self.stream()
            &&& x.receiver().wire() == effects::frame(P::seal_model(c.send_key(), 0, seq![], crate::operand()))
        },
    {
        let offer_body = Ghost(self.body());
        let (channel, _, _) = self.responder.finish(first, second)?;
        let saved = Ghost(channel);
        let receiver = Receiver::reserve(worker, self.route, channel, self.stream);
        let mut prefix = self.framed;
        let mut reply = frame(copy(second.as_slice()));
        prefix.append(&mut reply);
        Some(Reserved { receiver, prefix, published: self.published, handshake_channel: saved, offer_body })
    }
}
impl<P: Primitives, I: Io> Reserved<P,I> {
    pub closed spec fn receiver(&self) -> Receiver<I> { self.receiver }
    pub closed spec fn channel(&self) -> Channel<P> { self.handshake_channel@ }
    pub closed spec fn offer_body(&self) -> Seq<u8> { self.offer_body@ }
    pub closed spec fn prefix(&self) -> Seq<u8> { self.prefix@ }
    pub closed spec fn published(&self) -> nat { self.published as nat + self.receiver.offset() as nat }
    pub open spec fn wire(&self) -> Seq<u8> { self.prefix() + self.receiver().wire() }
    pub closed spec fn valid(&self) -> bool {
        &&& self.prefix() == effects::frame(self.offer_body()) + effects::frame(self.channel().transcript()[1])
        &&& self.channel().transcript().len() == 2
        &&& confined_boundary::noise_nk::issued_split(self.channel())
        &&& self.receiver.valid()
        &&& self.receiver.wire() == effects::frame(P::seal_model(self.channel().send_key(), 0, seq![], crate::operand()))
        &&& self.published <= self.prefix.len() <= 4 + offer::HEADER + offer::MAX_EVIDENCE + 52
        &&& self.receiver.offset() > 0 ==> self.published == self.prefix.len()
    }

    pub proof fn key_origin(&self)
        requires self.valid(),
        ensures confined_boundary::noise_nk::issued_split(self.channel()),
            self.prefix() == effects::frame(self.offer_body()) + effects::frame(self.channel().transcript()[1]),
    {}

    pub fn packet(&mut self, route: Route, rw: bool, len: usize) -> (out: Option<Vec<u8>>)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).wire() == old(self).wire(),
            final(self).receiver().route() == old(self).receiver().route(),
            final(self).receiver().stream() == old(self).receiver().stream(),
            final(self).channel() == old(self).channel(),
            out.is_some() == (rw && route == old(self).receiver().route() && len > 0 &&
                old(self).published() + len <= old(self).wire().len()),
            out.is_none() ==> *final(self) == *old(self),
            out matches Some(v) ==> final(self).published() == old(self).published() + len &&
                v@ == final(self).wire().subrange(old(self).published() as int, final(self).published() as int),
    {
        let left = self.prefix.len() - self.published;
        let available = left + self.receiver.flight.wire.len() - self.receiver.offset;
        if !same(route, self.receiver.route) || !rw || len == 0 || len > available { return None; }
        let take = if len < left { len } else { left };
        let start = self.published;
        self.published += take;
        let mut bytes = copy(&self.prefix[start..self.published]);
        if take < len {
            let mut application = self.receiver.packet(route, true, len - take).unwrap();
            bytes.append(&mut application);
        }
        proof { assert(bytes@ =~= self.wire().subrange(old(self).published() as int, self.published() as int)); }
        Some(bytes)
    }
}

pub struct Approved<P:Primitives,I:Io> {
    pub peer: client::Established<Channel<P>>,
    pub service: Reserved<P,I>,
}

// Execute both ordinary roles on the offer and flights produced in this call.
pub fn connect<P:Primitives,I:Io,S:server::Primitives<Handshake=Handshake<P>>,
    C:client::Primitives<Handshake=Handshake<P>>>(issuer:&mut S, client:&mut C,
    expected:policy::Policy, nonce:&[u8;32], deployment:&[[u8;32];4], worker:usize, route:Route, stream:I)
    -> (out:Option<Approved<P,I>>)
    requires *expected.deployment == *deployment, confined_boundary::noise_nk::dh_agreement::<P>(),
        forall|bytes:Seq<u8>| #[trigger] C::digest(bytes) == S::digest(bytes),
    ensures out matches Some(pair) ==> {
        let c = pair.peer.transport();
        let s = pair.service.channel();
        &&& pair.service.valid() && pair.service.receiver().route() == route && pair.service.receiver().stream() == stream
        &&& pair.peer.valid() && confined_boundary::noise_nk::client_split(c)
        &&& client::approval_matches::<C>(expected,pair.service.offer_body(),nonce,pair.peer.approval())
        &&& S::issued(pair.service.offer_body().skip(176),s.session().binding)
        &&& c.session() == s.session() && c.transcript() == s.transcript()
        &&& c.send_key() == s.receive_key() && c.receive_key() == s.send_key()
    },
{
    let offered = Offered::<P,I>::issue(issuer,nonce,deployment,route,stream)?;
    let mut first = [0u8;48];
    let bytes = &offered.framed[4..];
    let accepted = client::approve(client,expected,nonce,bytes,&mut first)?;
    proof {
        assert(bytes@ =~= offered.body());
        client::accepted_binding::<C>(expected,bytes@,nonce,accepted,first@);
        assert(accepted.session().key =~= offered.responder().session().key);
        assert(accepted.session() == offered.responder().session());
    }
    let mut second = [0u8;48];
    let service = offered.finish(worker,&first,&mut second)?;
    let peer = accepted.finish(&second)?;
    proof {
        service.key_origin();
        peer.endpoint_binding();
        confined_boundary::noise_nk::matching_keys(peer.transport(),service.channel());
    }
    Some(Approved { peer, service })
}

pub open spec fn next_bytes(route: Route, wire: Seq<u8>, pos: nat, n: Notice)
    -> (nat, Option<Seq<u8>>)
{
    let end = pos + n.2 as nat;
    if route == n.0 && n.1 && n.2 > 0 && end <= wire.len() {
        (end, Some(wire.subrange(pos as int, end as int)))
    } else {
        (pos, None)
    }
}

pub open spec fn walk<H: Host>(host: H, route: Route, wire: Seq<u8>, pos: nat, fuel: nat)
    -> bool decreases fuel
{
    if fuel == 0 { host.accepts() } else {
        match host.choice() {
            None => host.accepts(),
            Some(n) => {
                let (end, bytes) = next_bytes(route, wire, pos, n);
                walk(host.successor(n, bytes), route, wire, end, (fuel - 1) as nat)
            },
        }
    }
}

pub fn drive<P: Primitives,I: Io,H: Host>(state: &mut Reserved<P,I>, host: &mut H, budget: usize)
    -> (vote: bool)
    requires old(state).valid(),
    ensures final(state).valid(), vote == final(host).accepts(),
        vote == walk(*old(host), old(state).receiver().route(), old(state).wire(),
            old(state).published(), budget as nat),
{
    let mut fuel = budget;
    let ghost route = state.receiver().route();
    let ghost wire = state.wire();
    let ghost result = walk(*host, route, wire, state.published(), fuel as nat);
    while fuel > 0
        invariant state.valid(), state.receiver().route() == route, state.wire() == wire,
            route == old(state).receiver().route(), wire == old(state).wire(),
            result == walk(*old(host), route, wire, old(state).published(), budget as nat),
            result == walk(*host, route, wire, state.published(), fuel as nat),
        decreases fuel,
    {
        let Some(n) = host.next() else { return host.vote(); };
        let ghost start = state.published();
        let payload = state.packet(n.0, n.1, n.2);
        proof { assert(next_bytes(route, wire, start, n) ==
            (state.published(), match payload { Some(v) => Some(v@), None => None })); }
        host.deliver(n, payload);
        fuel -= 1;
    }
    host.vote()
}

// A row carries the public handshake prefix and its pre-handoff delivery cursor.
pub type Context<H> = (H, Route, Seq<u8>, nat, nat);
pub open spec fn test<H: Host>() -> spec_fn(Context<H>,duplex::Frame)->bool {
    |ctx: Context<H>, frame: duplex::Frame|
        walk(ctx.0, ctx.1, ctx.2 + (match frame {Some(v) => v, None => Seq::empty()}), ctx.3, ctx.4)
}

pub proof fn game_frame<P: Primitives,I: Io,H: Host>(state: Reserved<P,I>, host: H,
    budget: nat, send: selected::Send, table: blocks::Table)
    requires state.valid(), send.valid(), !send.known(), send.alternate() == crate::operand(),
        P::seal_model(state.channel().send_key(), 0, seq![], send.alternate()) ==
            wire_source::seal(state.channel().send_key(), send.alternate()),
        forall|c:u32| (#[trigger] table(0,c))@ == blocks::real_block(state.channel().send_key(),0,c),
    ensures test::<H>()((host, state.receiver().route(), state.prefix(), state.published(), budget),
                duplex::frame(Some(send),false,table)) ==
            walk(host, state.receiver().route(), state.wire(), state.published(), budget),
{
    super::packet_test::reserved_game::<P,I>(state.receiver(), send, state.channel().send_key(), table);
}

pub proof fn bound<H: Host>(rows: traffic::Local<selected::Row<Context<H>>>, keys: duplex::Keys)
    requires forall|i:int| 0 <= i < rows.len() ==> match #[trigger] rows[i].0.1 {
        Some(s) => s.valid(), None => true },
    ensures ({
        let vote = selected::test(test::<H>());
        let a = selected::ask::<Context<H>>(true);
        let b = selected::ask::<Context<H>>(false);
        let horizon = duplex::horizon();
        let original = traffic::real(rows,keys,a,vote,horizon,false);
        let fixed = traffic::real(rows,keys,b,vote,horizon,false);
        let ref_a = traffic::ideal(rows,keys,a,vote,horizon,false);
        let ref_b = traffic::ideal(rows,keys,b,vote,horizon,false);
        &&& ref_a == ref_b
        &&& traffic::dist(original,fixed) <= traffic::dist(original,ref_a) + traffic::dist(fixed,ref_b)
    }),
{
    selected::selected(rows, keys, test::<H>());
}

}

/// Instantiate the two-flight Noise reduction with the adaptive packet vote.
pub mod handshake_game {
use super::{Host, Reserved, Route, test, walk};
use confined_boundary::{effects::Io, noise_nk::Primitives};
use roster::{continuation, direct, duplex, finite, odh_traffic as odh, probability::Population,
    product, reduction, second_mix, selected, stopped, traffic, traffic_keys, wire_source};
use vstd::prelude::*;

verus! {
pub struct Application<H:Host> {
    pub request: spec_fn(stopped::History) -> Option<selected::Send>,
    pub response: spec_fn(stopped::History, duplex::Frame) -> Option<selected::Send>,
    pub observer: spec_fn(stopped::History, duplex::Frame) -> (H, Route, nat, nat),
}

pub open spec fn prefix(h: stopped::History) -> Seq<u8> {
    h.offer.unwrap() + h.second.unwrap()
}
pub open spec fn application<H:Host>(app: Application<H>, h: stopped::History) -> duplex::Context {
    ((app.request)(h),
     |request:duplex::Frame| (app.response)(h,request),
     |request:duplex::Frame, response:duplex::Frame| {
         let (host,route,pos,budget) = (app.observer)(h,request);
         test::<H>()((host,route,prefix(h),pos,budget),response)
     })
}
pub open spec fn policy<H:Host>(prior: stopped::Policy, app: Application<H>) -> stopped::Policy {
    stopped::Policy { application: |h:stopped::History| application(app,h), ..prior }
}
pub open spec fn policies<H:Host>(prior: stopped::Policies, apps: spec_fn(nat)->Application<H>)
    -> stopped::Policies
{
    |i:nat| policy(prior(i),apps(i))
}

// The request is sealed under the actual receive key of the responder. It can
// influence both the response choice and the adaptive host's initial state.
pub proof fn fixed_vote<P:Primitives,I:Io,H:Host>(state: Reserved<P,I>, h: stopped::History,
    app: Application<H>, request: duplex::Frame, send: selected::Send)
    requires state.valid(), h.offer.is_some(), h.second.is_some(), prefix(h) == state.prefix(),
        request == traffic_keys::wire((app.request)(h),false,state.channel().receive_key()),
        (app.response)(h,request) == Some(send), send.valid(), !send.known(), send.alternate() == crate::operand(),
        (app.observer)(h,request).1 == state.receiver().route(),
        (app.observer)(h,request).2 == state.published(),
        P::seal_model(state.channel().send_key(),0,seq![],send.alternate()) ==
            wire_source::seal(state.channel().send_key(),send.alternate()),
    ensures ({
        let (host,route,pos,budget) = (app.observer)(h,request);
        traffic_keys::trial(application(app,h),false,(state.channel().receive_key(),state.channel().send_key())) ==
            walk(host,route,state.wire(),pos,budget)
    }),
{
    let key = state.channel().send_key();
    let (host,_,_,budget) = (app.observer)(h,request);
    traffic_keys::numerical(key);
    traffic_keys::issued(Some(send),key,false);
    super::game_frame(state,host,budget,send,traffic_keys::table(key));
}

pub proof fn comparison<P:Primitives,H:Host>(base: Population, callers: odh::Callers,
    prior: stopped::Policies, apps: spec_fn(nat)->Application<H>)
    requires direct::represented(base), base.h == second_mix::mac::<P>(),
        odh::legal::<P>(base,stopped::callers(callers,policies(prior,apps))),
    ensures ({
        let ps = policies(prior,apps);
        let y = stopped::callers(callers,ps);
        let scale = continuation::real_scale();
        let deck = reduction::space(1);
        traffic::dist(scale*(deck*stopped::count::<P>(base,callers,ps,false)),
                      scale*(deck*stopped::count::<P>(base,callers,ps,true))) <=
            scale*(odh::charge::<P>(base,y,false)+odh::charge::<P>(base,y,true)) +
            product::unused()*finite::sum(base.contexts,|i:nat|odh::subtotal::<P>(base,y,i))
    }),
{
    stopped::comparison::<P>(base,callers,policies(prior,apps));
}
}
}

#[path="issued_keys.rs"] pub mod issued_keys;

#[path="request_gate.rs"] pub mod request_gate;
