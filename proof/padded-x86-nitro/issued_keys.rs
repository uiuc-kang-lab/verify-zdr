//! Identify the issued responder's keys and packet-host vote in an honest Noise population row.
use super::{Approved, Host, Reserved, drive, walk};
use super::handshake_game::{Application, fixed_vote, policy};
use confined_boundary::{composition::Transport, effects::Io, noise_nk::{self as nk, Primitives}};
use roster::{odh_traffic as odh, probability::Population, reduction, second_mix, selected, stopped,
    traffic_keys, wire_source};
use vstd::prelude::*;

verus! {
// Relate the population's public powers and DH encodings to the protected
// provider. These conditions mention neither an application traffic key nor
// either flight's authentication tag.
pub open spec fn sampled<P:Primitives>(c:confined_boundary::noise_nk::Channel<P>,
    base:Population, u:nat, caller:odh::Caller) -> bool {
    let setup = base.setup(u);
    let n = setup.public().names;
    let ep = (base.group.public)(caller.ephemeral);
    let shared = (base.group.encode)(base.group.shared(setup.keys));
    let next = (base.group.encode)((base.group.dh)(caller.ephemeral,n.0));
    &&& base.h == second_mix::mac::<P>()
    &&& c.session().key == n.1 && c.session().binding@ == (caller.binding)(n.1)
    &&& c.transcript()[0].take(32) == n.0@
    &&& c.transcript()[1].take(32) == ep@
    &&& forall|s:Seq<u8>| P::public_model(s) == n.1@ ==> #[trigger] P::dh_model(s,n.0@) == Some(shared)
    &&& forall|s:Seq<u8>| P::public_model(s) == ep@ ==> #[trigger] P::dh_model(s,n.0@) == Some(next)
}

pub open spec fn authentic_empty<P:Primitives>() -> bool {
    forall|k:Seq<u8>,ad:Seq<u8>,tag:Seq<u8>|
        #[trigger] P::open_model(k,0,ad,tag) == Some(Seq::empty()) ==>
            tag == P::seal_model(k,0,ad,Seq::empty())
}

pub open spec fn second_pair<P:Primitives>(base:Population,u:nat,x:odh::Caller) -> reduction::Pair {
    let n = base.setup(u).public().names;
    let a = roster::first::honest(base,u);
    let z = odh::flight::<P>(base.group,x,n,a.1);
    second_mix::derive(second_mix::mac::<P>(),a.0,z.input)
}

pub open spec fn first_matches<P:Primitives>(c:nk::Channel<P>,base:Population,u:nat,x:odh::Caller) -> bool {
    c.transcript()[0] == odh::packet::<P>(x,base.setup(u).public().names,roster::first::honest(base,u).1)
}

pub proof fn peer_first<P:Primitives,I:Io>(s:Reserved<P,I>,client:nk::Channel<P>,base:Population,u:nat,x:odh::Caller)
    requires s.valid(), sampled(s.channel(),base,u,x), nk::dh_agreement::<P>(), nk::client_split(client),
        client.session() == s.channel().session(), client.transcript() == s.channel().transcript(),
    ensures first_matches(s.channel(),base,u,x),
{
    let c = s.channel();
    s.key_origin();
    let (a,ck,h,e,ck2,h2) = choose|a:Seq<u8>,ck:Seq<u8>,h:Seq<u8>,e:Seq<u8>,ck2:Seq<u8>,h2:Seq<u8>|
        #[trigger] nk::derived_server_keys(c,a,ck,h,e,ck2,h2);
    let (i,ic,ih) = choose|i:nk::Initiator<P>,ic:Seq<u8>,ih:Seq<u8>| #[trigger] nk::client_split_witness(client,i,ic,ih);
    let n = base.setup(u).public().names;
    let shared = (base.group.encode)(base.group.shared(base.setup(u).keys));
    let z = i.ephemeral();
    assert(P::public_model(z).len() == 32);
    assert(i.first().take(32) =~= P::public_model(z));
    assert(P::dh_model(a,P::public_model(z)) == Some(shared));
    assert(P::dh_model(z,P::public_model(a)).is_some());
    assert(P::dh_model(z,P::public_model(a)) == Some(shared));
    roster::first::protocol();
    roster::first::noise::<P>(base,u);
    second_mix::reached::<P>(nk::protocol_model(),odh::initial::<P>(x,n),z,n.1@,i.first(),
        i.chaining(),i.transcript_hash(),shared);
}

pub proof fn derived<P:Primitives,I:Io>(state:Reserved<P,I>,base:Population,u:nat,x:odh::Caller)
    requires state.valid(), sampled(state.channel(),base,u,x),
        authentic_empty::<P>() || first_matches(state.channel(),base,u,x),
    ensures ({
        let c = state.channel();
        let n = base.setup(u).public().names;
        let a = roster::first::honest(base,u);
        let z = odh::flight::<P>(base.group,x,n,a.1);
        let pair = second_pair::<P>(base,u,x);
        &&& c.transcript() == seq![odh::packet::<P>(x,n,a.1),second_mix::flight::<P>(z.public,z.prior,pair)]
        &&& (c.receive_key(),c.send_key()) == roster::split_law::derive(second_mix::mac::<P>(),pair.0)
    }),
{
    let c = state.channel();
    state.key_origin();
    let (s,ck,h,e,ck2,h2) = choose|s:Seq<u8>,ck:Seq<u8>,h:Seq<u8>,e:Seq<u8>,ck2:Seq<u8>,h2:Seq<u8>|
        #[trigger] nk::derived_server_keys(c,s,ck,h,e,ck2,h2);
    let n = base.setup(u).public().names;
    let a = roster::first::honest(base,u);
    let one = c.transcript()[0];
    let two = c.transcript()[1];
    let shared = (base.group.encode)(base.group.shared(base.setup(u).keys));
    assert(P::dh_model(s,n.0@) == Some(shared));
    roster::first::protocol();
    roster::first::noise::<P>(base,u);
    let ad = P::sha(odh::initial::<P>(x,n) + n.0@);
    assert(P::open_model(a.1,0,ad,one.subrange(32,48)) == Some(Seq::empty()));
    assert(one.take(32) + one.subrange(32,48) =~= one);
    assert(one == odh::packet::<P>(x,n,a.1));
    let z = odh::flight::<P>(base.group,x,n,a.1);
    assert(ck == a.0 && h == z.prior);
    assert(two.take(32) =~= P::public_model(e));
    assert(P::dh_model(e,n.0@) == Some(z.input));
    second_mix::reached::<P>(ck,h,e,n.0@,two,ck2,h2,z.input);
    reduction::source::<P>(ck2,Seq::empty());
    assert(c.transcript() =~= seq![one,two]);
}

pub open spec fn history<P:Primitives>(c:nk::Channel<P>, p:stopped::Policy) -> stopped::History {
    let offer = stopped::offered(p,c.session().key);
    let one = stopped::first_read(p,offer,c.transcript()[0]);
    stopped::second_read(p,one,c.transcript()[1])
}

pub open spec fn delivered<P:Primitives,I:Io>(s:Reserved<P,I>, p:stopped::Policy) -> bool {
    let c = s.channel();
    let offer = stopped::offered(p,c.session().key);
    let one = stopped::first_read(p,offer,c.transcript()[0]);
    let two = history(c,p);
    &&& (p.offer)(c.session().key) == Some(s.offer_body())
    &&& stopped::accept(p,c.session().key,offer)
    &&& one.first == Some(confined_boundary::effects::frame(c.transcript()[0]))
    &&& two.second == Some(confined_boundary::effects::frame(c.transcript()[1]))
}

pub proof fn reached_vote<P:Primitives,I:Io,H:Host>(s:Reserved<P,I>,base:Population,u:nat,
    x:odh::Caller,prior:stopped::Policy,app:Application<H>,send:selected::Send)
    requires s.valid(), sampled(s.channel(),base,u,x),
        authentic_empty::<P>() || first_matches(s.channel(),base,u,x),
        delivered(s,policy(prior,app)), send.valid(), !send.known(), send.alternate() == crate::operand(),
        ({
            let h = history(s.channel(),policy(prior,app));
            let request = traffic_keys::wire((app.request)(h),false,s.channel().receive_key());
            let observer = (app.observer)(h,request);
            &&& (app.response)(h,request) == Some(send)
            &&& observer.1 == s.receiver().route() && observer.2 == s.published()
        }),
        P::seal_model(s.channel().send_key(),0,seq![],send.alternate()) ==
            wire_source::seal(s.channel().send_key(),send.alternate()),
    ensures ({
        let p = policy(prior,app);
        let h = history(s.channel(),p);
        let request = traffic_keys::wire((app.request)(h),false,s.channel().receive_key());
        let (host,route,pos,budget) = (app.observer)(h,request);
        stopped::run::<P>(base.group,x,p,base.setup(u).public().names,roster::first::honest(base,u),false)
            == walk(host,route,s.wire(),pos,budget)
    }),
{
    derived(s,base,u,x);
    s.key_origin();
    let p = policy(prior,app);
    let h = history(s.channel(),p);
    let request = traffic_keys::wire((app.request)(h),false,s.channel().receive_key());
    fixed_vote(s,h,app,request,send);
}

// On a joined honest run, execute the adaptive host at its actual stop budget.
// Every premise about the two traffic keys follows from connect.
pub fn drive_peer<P:Primitives,I:Io,H:Host>(mut pair:Approved<P,I>,host:&mut H,budget:usize,
    Ghost(base):Ghost<Population>,Ghost(u):Ghost<nat>,Ghost(x):Ghost<odh::Caller>,
    Ghost(prior):Ghost<stopped::Policy>,Ghost(app):Ghost<Application<H>>,Ghost(send):Ghost<selected::Send>)
    -> (vote:bool)
    requires pair.service.valid(), nk::dh_agreement::<P>(), nk::client_split(pair.peer.transport()),
        pair.peer.transport().session() == pair.service.channel().session(),
        pair.peer.transport().transcript() == pair.service.channel().transcript(),
        sampled(pair.service.channel(),base,u,x), delivered(pair.service,policy(prior,app)),
        send.valid(), !send.known(), send.alternate() == crate::operand(),
        ({
            let s = pair.service;
            let h = history(s.channel(),policy(prior,app));
            let request = traffic_keys::wire((app.request)(h),false,pair.peer.transport().send_key());
            &&& (app.response)(h,request) == Some(send)
            &&& (app.observer)(h,request) == (*old(host),s.receiver().route(),s.published(),budget as nat)
        }),
        P::seal_model(pair.service.channel().send_key(),0,seq![],send.alternate()) ==
            wire_source::seal(pair.service.channel().send_key(),send.alternate()),
    ensures vote == final(host).accepts(),
        vote == stopped::run::<P>(base.group,x,policy(prior,app),base.setup(u).public().names,
            roster::first::honest(base,u),false),
{
    proof {
        pair.service.key_origin();
        nk::matching_keys(pair.peer.transport(),pair.service.channel());
        peer_first(pair.service,pair.peer.transport(),base,u,x);
        reached_vote(pair.service,base,u,x,prior,app,send);
    }
    drive(&mut pair.service,host,budget)
}

}
