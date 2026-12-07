//! Relate the addressed issuer handoff to both successful Noise finish calls.
use vstd::prelude::*;
use confined_boundary::{client,composition::Transport,effects,policy,preimage};
use roster::{noise,read,stopped as st,traffic_keys};
use crate::{continuation as c,keys,machine as m,overlap as z,timed_issuer as t};
verus! {

pub open spec fn framed(h:t::TimedHistory,k:nat)->Seq<u8> { h[k as int].3.skip(1) }
pub open spec fn recorded(h:t::TimedHistory,x:c::Handoff)->st::History {
    st::History{offer:Some(framed(h,x.offer)),first:Some(framed(h,x.first)),second:Some(framed(h,x.second))}
}
pub open spec fn finishes(rule:read::Rule,frame:Seq<u8>)->bool {
    forall|k:int| 0<=k<frame.len() ==> !rule(#[trigger] frame.take(k))
}
proof fn complete_read(rule:read::Rule,frame:Seq<u8>,k:nat)
    requires finishes(rule,frame),k<=frame.len(),
    ensures read::cut(rule,frame,k)==k, decreases k,
{
    if k>0 {
        complete_read(rule,frame,(k-1) as nat);
        assert(!rule(frame.take(k as int-1)));
    }
}

// Inputs of the stopped reader are exactly the archived length-prefixed frames.
pub open spec fn reader(j:keys::Row,h:t::TimedHistory,x:c::Handoff)->bool {
    let p=(j.policy)(j.index()); let offer=framed(h,x.offer); let one=framed(h,x.first);
    &&& (p.offer)(j.names().1)==Some(c::open_frame(h,x.offer))
    &&& (p.approve)(offer)
    &&& finishes(p.offer_read,offer)
    &&& finishes((p.first_read)(offer),one)
    &&& finishes((p.second_read)(offer,one),framed(h,x.second))
}
proof fn read_all(j:keys::Row,h:t::TimedHistory,x:c::Handoff)
    requires c::handoff(h,x),reader(j,h,x),
    ensures keys::reads(j,c::open_frame(h,x.first),c::open_frame(h,x.second)),
        st::offered((j.policy)(j.index()),j.names().1).offer==recorded(h,x).offer,
{
    let p=(j.policy)(j.index()); let offer=framed(h,x.offer);let one=framed(h,x.first);let two=framed(h,x.second);
    complete_read(p.offer_read,offer,offer.len());
    complete_read((p.first_read)(offer),one,one.len());
    complete_read((p.second_read)(offer,one),two,two.len());
    assert(offer.take(offer.len() as int) =~= offer);
    assert(one.take(one.len() as int) =~= one);
    assert(two.take(two.len() as int) =~= two);
}

pub open spec fn claim_at(h:t::TimedHistory,x:c::Handoff)->t::Claim {
    h[x.issued as int].2[0].1.claim
}
pub open spec fn digest_bound<C:client::Primitives>(claim:t::Claim)->bool {
    claim.binding==C::digest(preimage::binding_input(&claim.challenge,&claim.key,
        &C::digest(preimage::deployment_input(&claim.deployment))))
}

// Run the real client approval call before projecting the journal claim.
pub fn approve<C:client::Primitives>(provider:&mut C,expected:policy::Policy,challenge:&[u8;32],
    encoded:&[u8],first:&mut [u8;48],Ghost(h):Ghost<t::TimedHistory>,Ghost(x):Ghost<c::Handoff>)
    ->(out:Option<client::Accepted<C::Handshake>>)
    ensures out matches Some(v) ==> {
        let claim=claim_at(h,x);
        &&& client::accepted::<C>(expected,encoded@,challenge,v,final(first)@)
        &&& c::handoff(h,x) && encoded@==c::open_frame(h,x.offer) && *challenge==claim.challenge && digest_bound::<C>(claim)
            ==> {
                &&& v.session().key==claim.key && v.session().binding==claim.binding
                &&& v.approval().deployment==claim.deployment
                &&& v.approval().max_request==claim.request && v.approval().max_response==claim.response
                &&& C::authenticated(encoded@.skip(176),v.approval().claims)
                &&& v.approval().claims.binding@==claim.binding@
            }
    },
{
    let v=client::approve(provider,expected,challenge,encoded,first)?;
    proof {
        client::accepted_binding::<C>(expected,encoded@,challenge,v,first@);
        if c::handoff(h,x) && encoded@==c::open_frame(h,x.offer) {
            let claim=claim_at(h,x);
            assert(v.session().key =~= claim.key);
            assert forall|i:int|0<=i<4 implies v.approval().deployment@[i]==#[trigger] claim.deployment@[i] by {
                assert(claim.deployment@[i]@==encoded@.subrange(36+32*i,68+32*i));
                assert(v.approval().deployment@[i]@ =~= claim.deployment@[i]@);
            }
            assert(v.approval().deployment =~= claim.deployment);
            assert(*expected.deployment =~= claim.deployment);
        }
    }
    Some(v)
}

pub open spec fn bound<P:noise::Primitives>(pair:keys::PairOfChannels<P>,j:keys::Row,h:t::TimedHistory,x:c::Handoff)->bool {
    let parked=j.park::<P>();let client=pair.client;let server=pair.server;
    let claim=h[x.issued as int].2[0].1.claim;
    &&& c::handoff(h,x) && parked.history==recorded(h,x)
    &&& client.session()==server.session() && client.session().key==claim.key && client.session().binding==claim.binding
    &&& client.transcript()==seq![c::open_frame(h,x.first),c::open_frame(h,x.second)]
    &&& server.transcript()==client.transcript()
    &&& parked.keys==Some((client.send_key(),client.receive_key()))
    &&& parked.keys==Some((server.receive_key(),server.send_key()))
}

// Successful Noise calls are necessary even for a reader which never stops.
pub fn finish<P:noise::Primitives>(i:noise::Initiator<P>,r:noise::Responder<P>,first:&[u8;48],
    Ghost(j):Ghost<keys::Row>,Ghost(h):Ghost<t::TimedHistory>,Ghost(x):Ghost<c::Handoff>)
    ->(out:Option<keys::PairOfChannels<P>>)
    requires keys::starts(j,i,r),keys::provider(j,i,r),first@==i.first(),
    ensures out matches Some(pair) ==> (
        c::handoff(h,x) && reader(j,h,x) &&
        i.session().key==h[x.issued as int].2[0].1.claim.key &&
        i.session().binding==h[x.issued as int].2[0].1.claim.binding &&
        first@==c::open_frame(h,x.first) && pair.second@==c::open_frame(h,x.second) &&
        pair.second@.take(32)==j.responder_ephemeral() ==> bound(pair,j,h,x)),
{
    let pair=keys::join(i,r,first,Ghost(j))?;
    proof {
        if c::handoff(h,x) && reader(j,h,x) && first@==c::open_frame(h,x.first)
            && pair.second@==c::open_frame(h,x.second) && pair.second@.take(32)==j.responder_ephemeral() {
            read_all(j,h,x);
            keys::parked::<P>(j,first@,pair.second@);
            assert(j.park::<P>().history==recorded(h,x));
        }
    }
    Some(pair)
}

pub proof fn launch<P:noise::Primitives,A,S>(a:A,ideal:bool,p:z::Policy<S>,f:z::Tape<S>,
    cs:Seq<m::Channel>,s:m::State<z::Joint<S>>,pair:keys::PairOfChannels<P>,j:keys::Row,x:c::Handoff)
    requires bound(pair,j,s.local.issuer.history,x), x.seat<cs.len(),x.seat<s.phases.len(),
        cs[x.seat as int].state==j.park::<P>(), s.phases[x.seat as int] is Waiting,
        (p.turn)(s.local.packet,s.local.issuer.history) is Packet,
        ((p.packet)(s.local.issuer.history).choose)(s.local.packet)==Some(m::Command::Launch(x.seat)),
    ensures ({
        let h=s.local.issuer.history;let d=z::driver(a,ideal,p,f);let cmd=m::Command::Launch(x.seat);
        let next=m::step(cs,d,s,cmd);let channel=cs[x.seat as int];
        &&& (d.choose)(s.local)==Some(cmd)
        &&& next.local.issuer==s.local.issuer
        &&& next.local.packet==((p.packet)(h).receive)(s.local.packet,m::Event::Launched(x.seat,recorded(h,x),true))
        &&& next.phases==s.phases.update(x.seat as int,m::Phase::Request)
        &&& forall|op| #[trigger] m::seal(channel,m::Direction::Request,op)==traffic_keys::wire(op,channel.bit,pair.server.receive_key())
        &&& forall|op| #[trigger] m::seal(channel,m::Direction::Response,op)==traffic_keys::wire(op,channel.bit,pair.client.receive_key())
    }),
{}
}
