//! Re-evaluate the issued game's external responder on the source invocation's own DH operands.
//! The comparison adds only erased state to the measured arm.
use confined_boundary::{composition::{Handler,Transport}, effects::measured_prelude::owned,
    noise_nk as nk, server};
use issued_inputs::Submission;
use issued_outputs::opaque_challenger as middle;
#[cfg(verus_keep_ghost)] use issued_outputs::{first_publications::{extracted,point},prior_membership::member};
use issued_outputs::{first_publications::History,prior_membership::PublicProjection,
    issuer_mailbox::{Command,Mail,issuer_replies::classified_reply::deferred_delivery::Deferred}};
use vstd::prelude::*;
pub mod external_write_return;
pub mod external_round;

verus! {
pub struct Evaluation {
    pub point:Seq<u8>, pub tag:Seq<u8>, pub receive:Seq<u8>, pub send:Seq<u8>,
}

pub open spec fn nonzero(shared:Seq<u8>)->bool {
    exists|i:int| 0<=i<32 && shared[i]!=0
}

/// Concrete byte interpretation of process1 and prepare2 on the admitted tuple.
pub open spec fn evaluate<K:nk::Primitives>(
    stat:Seq<u8>, ephemeral:Seq<u8>, prologue:Seq<u8>, first:Seq<u8>,
)->Option<Evaluation> {
    let peer=first.take(32);
    let es=K::dh_model(stat,peer);
    let ee=K::dh_model(ephemeral,peer);
    let initial=nk::protocol_model();
    let h2=K::sha(K::sha(K::sha(initial+prologue)+K::public_model(stat))+peer);
    let tag1=first.skip(32);
    if first.len()!=48 || es.is_none() || !nonzero(es.unwrap())
        || K::open_model(nk::hkdf_second::<K>(initial,es.unwrap()),0,h2,tag1)!=Some(Seq::empty())
        || ee.is_none() || !nonzero(ee.unwrap()) {
        None
    } else {
        let ck1=nk::hkdf_first::<K>(initial,es.unwrap());
        let ck2=nk::hkdf_first::<K>(ck1,ee.unwrap());
        let point=K::public_model(ephemeral);
        let h4=K::sha(K::sha(h2+tag1)+point);
        let tag=K::seal_model(nk::hkdf_second::<K>(ck1,ee.unwrap()),0,h4,Seq::empty());
        Some(Evaluation{point,tag,receive:nk::hkdf_first::<K>(ck2,Seq::empty()),
            send:nk::hkdf_second::<K>(ck2,Seq::empty())})
    }
}

pub open spec fn actual<K:nk::Primitives>(c:nk::Channel<K>)->Evaluation {
    let (s,e)=c.responder_coins().unwrap();
    evaluate::<K>(s,e,c.session().binding@,c.transcript()[0]).unwrap()
}

/// Both operands are stamped where the native-shaped responder calls split.
/// This implication needs neither a peer secret nor agreement with an enrolled client.
pub proof fn issued<K:nk::Primitives>(c:nk::Channel<K>)
    requires nk::issued_split(c),
    ensures ({
        let (s,e)=c.responder_coins().unwrap();
        let q=evaluate::<K>(s,e,c.session().binding@,c.transcript()[0]);
        &&& c.responder_coins().is_some() && c.session().key@==K::public_model(s)
        &&& q.is_some() && q.unwrap().point+q.unwrap().tag==c.transcript()[1]
        &&& q.unwrap().receive==c.receive_key() && q.unwrap().send==c.send_key()
        &&& q.unwrap().receive.len()==32 && q.unwrap().send.len()==32 && q.unwrap().point.len()==32
    }),
{
    let (s,ck1,h1,e,ck2,h2)=choose|s:Seq<u8>,ck1:Seq<u8>,h1:Seq<u8>,e:Seq<u8>,ck2:Seq<u8>,h2:Seq<u8>|
        #[trigger] nk::derived_server_keys(c,s,ck1,h1,e,ck2,h2);
    let first=c.transcript()[0];let second=c.transcript()[1];
    let initial=nk::protocol_model();let before=K::sha(K::sha(initial+c.session().binding@)+c.session().key@);
    assert(nk::read_relation::<K>(initial,before,s,first,ck1,h1));
    assert(nk::write_relation::<K>(ck1,h1,e,first.take(32),second,ck2,h2));
    assert(first.subrange(32,48) =~= first.skip(32));
    let es=K::dh_model(s,first.take(32)).unwrap();
    let ee=K::dh_model(e,first.take(32)).unwrap();
    assert(nonzero(es));assert(nonzero(ee));
}

pub open spec fn origin<'a,S:server::Primitives<Handshake=nk::Handshake<K>>,K:nk::Primitives,H:Handler>(
    w:owned::SourceSecond<'a,S,K,H>)->bool {
    let c=w.worker().channel();
    let (s,e)=c.responder_coins().unwrap();
    let q=evaluate::<K>(s,e,w.original().start().session().binding@,w.first()@);
    &&& c.responder_coins().is_some() && q.is_some()
    &&& w.original().encoded().subrange(4,36)==K::public_model(s)
    &&& q.unwrap().point+q.unwrap().tag==w.flight()
    &&& q.unwrap().receive==c.receive_key() && q.unwrap().send==c.send_key()
}

/// Real callback, raw user-selected first and the history tested at that callback.
pub fn classified<'a,S:server::Primitives<Handshake=nk::Handshake<K>>,K:nk::Primitives,H:Handler,P:PublicProjection>(
    mail:&mut Mail<'a,S,K,H>,input:&Submission<'_>,past:&History)->(out:Option<Deferred<'a,S,K,H>>)
    requires past.valid(),old(mail).mode() matches Command::Respond(_,o) ==> o.prepared().valid(),
    ensures out matches Some(Deferred::External(x)) ==> ({
        let w=x.source();
        &&& final(mail).mode() is Empty && x.context()==w.address().0 && w.original()==old(mail).mode()->Respond_1.prepared()
        &&& input.event().address==query_driver::Address::Session((x.context() as int+1) as u128,1)
        &&& input.event().value==issued_inputs::Value::Peer(w.first()@.take(32),w.first()@.skip(32))
        &&& !member::<P>(extracted(past.events()),x.context(),point(w.first()))
        &&& owned::source_record::<S,K,H>(w.original(),w.worker(),w.first(),w.flight()) && origin(w) && w.flight().len()==48
    }),
    out matches Some(Deferred::Protected(r)) ==> ({
        let w=final(mail).mode()->Responded_1;
        &&& member::<P>(extracted(past.events()),w.address().0,point(w.first()))
        &&& issued_outputs::interpret(input.event(),Some(r))==(issued_outputs::AnswerView::Protected(w.flight()),None)
    }),
    out.is_none() ==> *final(mail)==*old(mail) || final(mail).mode() is Empty,
{
    let out=mail.deferred::<P>(input,past);
    proof {
        if let Some(Deferred::External(x))=&out {
            let w=x.source();let c=w.worker().channel();
            issued(c);
        }
    }
    out
}

/// Byte interpretation of the four actual fields on the external responder port.
pub open spec fn emitted(q:Evaluation,r:issued_outputs::Reply)->bool {
    r matches issued_outputs::Reply::Second(p,status)
        && p.point@==q.point && p.tag@==q.tag
        && middle::encoding(status)==seq![1u8]+q.receive+q.send
        && p.frame@==confined_boundary::effects::frame(q.point+q.tag)
}

pub open spec fn bound<K:nk::Primitives,H:Handler>(slot:middle::RecordSlot<K,H>,ctx:usize,
    first:[u8;48],flight:Seq<u8>,channel:nk::Channel<K>)->bool {
    let m=slot.slot().material();
    &&& slot.valid() && slot.slot().cursor().address()==ctx && m.context==ctx as int+1
    &&& slot.slot().cursor().wire()==confined_boundary::effects::frame(flight)
    &&& m.first==first && m.second@==flight
    &&& m.receive@==channel.receive_key() && m.send@==channel.send_key()
}

proof fn projection<K:nk::Primitives>(c:nk::Channel<K>,ctx:usize,first:[u8;48],r:issued_outputs::Reply)
    requires nk::issued_split(c),c.transcript()[0]==first@,c.transcript()[1].len()==48,emitted(actual(c),r),
    ensures ({
        let d=issued_outputs::interpret(middle::event(ctx,first),Some(r));
        &&& d.0==issued_outputs::AnswerView::External(c.transcript()[1])
        &&& d.1 matches Some(issued_outputs::PrivateView::External(address,f,s,rx,tx))
            && address==ctx as int+1 && f==first@ && s==c.transcript()[1] && rx@==c.receive_key() && tx@==c.send_key()
    }),
{
    issued(c);let q=actual(c);
    if let issued_outputs::Reply::Second(packet,status)=r {
        let bytes=middle::encoding(status);
        match status {
            issued_outputs::Status::Ok=>{assert(bytes.len()==1);},
            issued_outputs::Status::Leak(rx,tx)=>{
                assert(bytes.subrange(1,33) =~= rx@);assert(bytes.subrange(1,33) =~= q.receive);
                assert(bytes.subrange(33,65) =~= tx@);assert(bytes.subrange(33,65) =~= q.send);
            },
        }
        let h=confined_boundary::offer::word_bytes(48);
        assert(confined_boundary::offer::word_bytes(48)==seq![0u8,0u8,0u8,48u8]) by(compute);
        assert(packet.frame@.take(4) =~= h);
        assert(confined_boundary::offer::word(packet.frame@,0)==confined_boundary::offer::word(h,0));
        assert(packet.frame@.skip(4) =~= q.point+q.tag);
        assert(issued_outputs::authentic_frame(packet));
        assert(first@.take(32)+first@.skip(32) =~= first@);
    }
}

/// Both executions receive the same publicly selected address and first on every call.
/// The middle never waits for acceptance, the real worker, a peer secret or a private classification.
pub fn on_first<'a,S:server::Primitives<Handshake=nk::Handshake<K>>,K:nk::Primitives,H:Handler,J:Handler,
    P:PublicProjection,G:issued_outputs::RawPort>(
    mail:&mut Mail<'a,S,K,H>,past:&History,program:middle::Program<K,J>,game:&mut G,ctx:usize,first:&[u8;48],
)->(out:(Option<Deferred<'a,S,K,H>>,wire_origin::Answer,Option<middle::RecordSlot<K,J>>))
    requires past.valid(),old(mail).mode() matches Command::Respond(_,o) ==> o.prepared().valid(),
    ensures final(game).sent()==old(game).sent().push((middle::event(ctx,*first),final(game).sent().last().1)),
        out.0 matches Some(Deferred::External(x)) ==> ({
            let w=x.source();let c=w.worker().channel();
            &&& x.context()==ctx && w.address().0==ctx && w.first()==*first && w.original()==old(mail).mode()->Respond_1.prepared()
            &&& !member::<P>(extracted(past.events()),ctx,point(*first))
            &&& owned::source_record::<S,K,H>(w.original(),w.worker(),w.first(),w.flight()) && origin(w) && w.flight().len()==48
            &&& (final(game).sent().last().1 matches Some(r) && emitted(actual(c),r)) ==> ({
                &&& issued_outputs::view(out.1)==issued_outputs::AnswerView::External(w.flight())
                &&& out.2 matches Some(s) && s.installed()==program && bound(s,ctx,*first,w.flight(),c)
                    && s.slot().cursor().phase()==issued_outputs::public_second_writer::Phase::Header
                    && s.slot().cursor().offset()==0
            })
        }),
        out.0 matches Some(Deferred::Protected(r)) ==> ({
            let w=final(mail).mode()->Responded_1;
            &&& member::<P>(extracted(past.events()),w.address().0,point(w.first()))
            &&& issued_outputs::interpret(middle::event(ctx,*first),Some(r))==(issued_outputs::AnswerView::Protected(w.flight()),None)
        }),
{
    let payload=wire_origin::Payload::Peer(*first);
    let call=query_driver::Call{channel:query_driver::Input::ResponderFlight,context:ctx,session:0};
    let input=issued_inputs::encode(call,&payload);
    let (answer,slot)=program.respond_issued(game,ctx,first);
    let local=classified::<S,K,H,P>(mail,&input,past);
    proof {
        assert(game.sent().drop_last().push(game.sent().last()) =~= game.sent());
        if let Some(Deferred::External(x))= &local {
            let w=x.source();let c=w.worker().channel();
            assert(w.first()@.take(32)+w.first()@.skip(32) =~= w.first()@);
            assert(first@.take(32)+first@.skip(32) =~= first@);
            assert(*first =~= w.first());
            if let Some(r)=game.sent().last().1 {
                if emitted(actual(c),r){
                    projection(c,ctx,*first,r);
                    middle::published_frame(ctx,*first,Some(r),(answer,middle::underlying(slot)));
                }
            }
        }
    }
    (local,answer,slot)
}
}
