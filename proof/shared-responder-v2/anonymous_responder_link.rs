//! Couple the selected route's actual issued return to the measured responder on the same input.
use confined_boundary::{client,composition::{Handler,Transport},effects::{self,measured_prelude::owned},
    noise_nk as nk,server};
use confined_inference::{native_float,text};
use issued_outputs::{first_publications::History,issuer_mailbox::{Command,Mail,issuer_replies::classified_reply::deferred_delivery::{Deferred,ExternalWrite,Recorded}},
    opaque_challenger as middle,prior_membership::PublicProjection,public_second_writer::Phase,RawPort};
use owned_application::{anonymous_selected,selected_producer::{self as selected,Selected}};
use issued_outputs::{opaque_record_service::RawPacket,opaque_service_comparison as records};
use public_external::application_lane::Digest;
use responder_origin::{self as origin,external_write_return::{self,Returned}};
use run_custody::{AnonymousLane,ModelSlot,Profile,Run};
use vstd::prelude::*;
use wire_origin::{Answer,Owner,Payload};

verus! {
pub open spec fn matching<K:nk::Primitives>(row:run_custody::Exchange,c:nk::Channel<K>)->bool {
    row.1 matches Some(r) && origin::emitted(origin::actual(c),r)
}

/// The run already interprets both arrays from this actual journal entry. The
/// measured channel derives its arrays from the evaluated responder's own coins.
pub proof fn keys<K:nk::Primitives>(row:run_custody::Exchange,ctx:usize,first:[u8;48],
    m:issued_outputs::Material,c:nk::Channel<K>)
    requires run_custody::released(row,ctx,first,m),nk::issued_split(c),matching(row,c),
    ensures m.receive@==c.receive_key(),m.send@==c.send_key(),m.second@==c.transcript()[1],
{
    origin::issued(c);
    let q=origin::actual(c);
    let s=row.1.unwrap()->Second_1;
    let v=middle::encoding(s);
    assert(v.subrange(1,33) =~= m.receive@);assert(v.subrange(1,33) =~= q.receive);
    assert(v.subrange(33,65) =~= m.send@);assert(v.subrange(33,65) =~= q.send);
}

/// The generic raw-port interface also accepts a different status with exactly
/// the same public second. This is an interface distinction, not a claim of
/// reachability in the cryptographic game with the measured coins fixed.
pub proof fn public_packet<K:nk::Primitives>(row:run_custody::Exchange,ctx:usize,first:[u8;48],
    m:issued_outputs::Material,c:nk::Channel<K>,other_rx:[u8;32])
    requires run_custody::released(row,ctx,first,m),nk::issued_split(c),matching(row,c),other_rx@!=c.receive_key(),
    ensures ({
        let p=row.1.unwrap()->Second_0;
        let other=Some(issued_outputs::Reply::Second(p,issued_outputs::Status::Leak(other_rx,m.send)));
        &&& issued_outputs::interpret(row.0,row.1).0==issued_outputs::interpret(row.0,other).0
        &&& !matching((row.0,other),c)
    }),
{
    origin::issued(c);
    let p=row.1.unwrap()->Second_0;
    let s=issued_outputs::Status::Leak(other_rx,m.send);
    let changed=issued_outputs::Reply::Second(p,s);
    if matching((row.0,Some(changed)),c) {
        let bytes=middle::encoding(s);let q=origin::actual(c);
        assert(bytes.subrange(1,33) =~= other_rx@);assert(bytes.subrange(1,33) =~= q.receive);
    }
}

/// Submit the public input independently on both arms. Neither operation
/// receives the other arm's responder output or its private channel.
pub fn on_first<'r,'m,'w:'a,'a,S:server::Primitives<Handshake=nk::Handshake<K>>,K:nk::Primitives,H:Handler,
    G:RawPort,P:server::Primitives,D:Digest,C:client::Primitives,F:FnMut()->bool,T:PublicProjection>(
    run:&mut Run<G,Profile<'m,'w,P,D>>,mail:&mut Mail<'r,S,K,H>,past:&History,
    ctx:usize,first:&[u8;48],primitive:K,cache:&'a mut[u32],buffers:text::Buffers<'a>,cancel:F,
)->(out:(Option<Deferred<'r,S,K,H>>,Option<(Answer,Owner)>,Option<AnonymousLane<'m,'w,P,D,K,Selected<'a,C,F>>>))
    requires old(run).valid(),past.valid(),old(mail).mode() matches Command::Respond(_,o) ==> o.prepared().valid(),
        native_float::native_model(),forall|f:F| f.requires(()),
    ensures final(run).valid(),final(run).route()==old(run).route(),
        out.1 matches Some((_,owner)) ==> owner==Owner::Missing && final(run).raw()==old(run).raw().push(final(run).raw().last()),
        out.1.is_none() ==> final(run).raw()==old(run).raw(),
        out.2 matches Some(AnonymousLane::Model(v)) ==> ({
            let m=v.record.slot().material();let row=final(run).raw().last();let cursor=v.record.slot().cursor();
            &&& v.record.valid() && v.profile.selected() && v.profile.epoch().context()==ctx
            &&& run_custody::model_at(old(run).slots(),ctx,v.profile)
            &&& run_custody::born::<Profile<P,D>>(run_custody::Prepared::WithModel(v.profile),ctx,old(run).raw())
            &&& prior_offer(final(run).raw(),v.profile)
            &&& out.1==Some((Answer::External(m.second),Owner::Missing)) && run_custody::released(row,ctx,*first,m)
            &&& cursor.address()==ctx && cursor.phase()==Phase::Header && cursor.offset()==0
            &&& cursor.wire()==effects::frame(m.second@)
            &&& v.profile.epoch().valid::<P>() && v.profile.model().approval()==owned_application::selected_producer::MODEL_SHA256@
            &&& v.record.installed().handler().bytes()==v.profile.model().bytes()
            &&& v.record.installed().handler().ready() && v.record.installed().handler().shape()==buffers.shape()
            &&& v.record.installed().limits()==((confined_producer::MAX_INPUT+8) as u32,confined_producer::MAX_OUTPUT as u32)
            &&& out.0 matches Some(Deferred::External(x)) ==> {
                let w=x.source();matching(row,w.worker().channel()) ==> origin::bound(v.record,ctx,*first,w.flight(),w.worker().channel())
            }
        }),
        out.0 matches Some(Deferred::External(x)) ==> ({
            let w=x.source();
            &&& x.context()==ctx && w.address().0==ctx && w.first()==*first && w.flight().len()==48 && origin::origin(w)
            &&& owned::source_record::<S,K,H>(w.original(),w.worker(),w.first(),w.flight())
        }),
{
    let (answer,lane)=anonymous_selected::anonymous::<G,P,D,C,K,F>(run,ctx,first,primitive,cache,buffers,cancel);
    let first_payload=Payload::Peer(*first);
    let call=query_driver::Call{channel:query_driver::Input::ResponderFlight,context:ctx,session:0};
    let input=issued_inputs::encode(call,&first_payload);
    let measured=origin::classified::<S,K,H,T>(mail,&input,past);
    proof {
        if let Some(Deferred::External(x))=&measured {
            let w=x.source();assert(w.first()@.take(32)+w.first()@.skip(32) =~= w.first()@);
            assert(first@.take(32)+first@.skip(32) =~= first@);assert(w.first() =~= *first);
            if let Some(AnonymousLane::Model(v))=&lane {
                let c=w.worker().channel();let row=run.raw().last();
                if matching(row,c) {keys(row,ctx,*first,v.record.slot().material(),c);}
            }
        }
    }
    proof {
        if let Some(AnonymousLane::Model(v))=&lane {
            let at=v.profile.epoch().at() as int;
            assert(run.raw()[at]==old(run).raw()[at]);
        }
    }
    (measured,answer,lane)
}

/// Both sides publish even when their private encodings differ, provided the publicly
/// routed second flight agrees. The private encoding match is used only by the proof.
pub fn write<'r,'m,'w,S:server::Primitives<Handshake=nk::Handshake<K>>,K:nk::Primitives,H:Handler,J:Handler,
    G:RawPort,P:server::Primitives,D:Digest,I:Recorded>(
    run:&Run<G,Profile<'m,'w,P,D>>,source:ExternalWrite<'r,S,K,H>,v:&mut ModelSlot<'m,'w,D,K,J>,
    ctx:usize,first:&[u8;48],io:I,
)->(out:Returned<'r,S,K,H,K,J,I>)
    requires ({
        let w=source.source();let v=old(v);let s=v.record.slot();let m=s.material();let cursor=s.cursor();
        &&& run.valid() && run_custody::released(run.raw().last(),ctx,*first,m) && v.record.valid()
        &&& source.context()==ctx && w.address().0==ctx && w.first()==*first && w.flight().len()==48
        &&& owned::source_record::<S,K,H>(w.original(),w.worker(),w.first(),w.flight())
        &&& m.second@==w.flight() && cursor.address()==ctx && cursor.phase()==Phase::Header && cursor.offset()==0
        &&& cursor.wire()==effects::frame(m.second@)
    }),
    ensures ({
        let w=source.source();let bytes=out.bytes@;let c=w.worker().channel();
        &&& final(v).profile==old(v).profile && final(v).record.valid()
        &&& out.raw.is_some()==out.service.is_some() && owned::flight_return(io.log(),out.io.log(),bytes,w.flight(),48,out.raw.is_some())
        &&& out.io.observed()==io.observed()+bytes && bytes==effects::frame(w.flight()).take(bytes.len() as int)
        &&& final(v).record.slot().cursor().offset()==bytes.len()
        &&& final(v).record.slot().cursor().phase()==if out.service.is_some(){Phase::Taken}else{Phase::Failed}
        &&& out.raw matches Some(raw) ==> {
            let done=out.service.unwrap();let worker=done.worker();
            &&& done.worker()==w.worker() && done.original()==w.original() && done.first()==*first && done.second()==w.flight()
            &&& done.address()==w.address() && raw.context()==ctx
            &&& owned::source_record::<S,K,H>(done.original(),worker,done.first(),done.second())
            &&& raw.actor().producer()==old(v).record.installed().handler() && raw.actor().limits()==old(v).record.installed().limits()
            &&& matching(run.raw().last(),c) ==> (raw.receive()==worker.channel().receive_key() && raw.send()==worker.channel().send_key())
        }
    }),
{
    proof {
        let w=source.source();let c=w.worker().channel();let row=run.raw().last();
        if matching(row,c){keys(row,ctx,*first,v.record.slot().material(),c);}
    }
    external_write_return::paired(source,&mut v.record,ctx,first,io)
}
pub open spec fn prior_offer<D:Digest>(history:Seq<run_custody::Exchange>,profile:public_external::ModelEpoch<D>)->bool {
    let issued=profile.epoch();let i=issued.at() as int;
    i+1<history.len() && issued.exchange()==history[i]
}
pub open spec fn offered<D:Digest>(history:Seq<run_custody::Exchange>,profile:public_external::ModelEpoch<D>,body:Seq<u8>)->bool {
    let row=history[profile.epoch().at() as int];
    issued_outputs::interpret(row.0,row.1).0==issued_outputs::AnswerView::Ready(body)
}

pub struct Compared<'a,'b,'r,K:nk::Primitives,C:client::Primitives,F:FnMut()->bool,L:FnMut()->bool,I:Recorded>{
    pub io:I,pub handshake:Vec<u8>,
    pub reports:Option<(owned::RecordStreamReport<'static,RawPacket<K>,Selected<'a,C,F>>,owned::ServiceStreamReport<'r,K,Selected<'b,C,L>>)>,
}

/// Under a common issued offer and responder evaluation, consume precisely the
/// two services made available by the returned handshake. The selected handlers
/// keep their own buffers, cancellation callbacks and record streams.
pub fn compare<'a,'b,'r,'m,'w,K:nk::Primitives,S:server::Primitives<Handshake=nk::Handshake<K>>,C:client::Primitives,
    F:FnMut()->bool,L:FnMut()->bool,G:RawPort,D:Digest,I:Recorded,A:effects::Io,B:effects::Io>(
    run:&Run<G,Profile<'m,'w,S,D>>,source:ExternalWrite<'r,S,K,Selected<'b,C,L>>,
    v:&mut ModelSlot<'m,'w,D,K,Selected<'a,C,F>>,ctx:usize,first:&[u8;48],io:I,
    app_ctx:usize,left:&mut A,right:&mut B,
)->(out:Compared<'a,'b,'r,K,C,F,L,I>)
    requires ({
        let w=source.source();let slot=old(v).record.slot();let cur=slot.cursor();let profile=old(v).profile;
        let history=run.raw();let m=slot.material();let h=old(v).record.installed().handler();let j=w.worker().producer();
        &&& run.valid() && run_custody::released(history.last(),ctx,*first,m) && old(v).record.valid()
        &&& source.context()==ctx && w.address().0==ctx && w.first()==*first && w.flight().len()==48
        &&& owned::source_record::<S,K,Selected<'b,C,L>>(w.original(),w.worker(),w.first(),w.flight())
        &&& cur.address()==ctx && cur.phase()==Phase::Header && cur.offset()==0 && cur.wire()==effects::frame(m.second@)
        &&& matching(history.last(),w.worker().channel())
        &&& profile.selected() && profile.epoch().valid::<S>() && profile.epoch().context()==ctx
        &&& prior_offer(history,profile) && offered(history,profile,w.original().encoded())
        &&& profile.model().approval()==selected::MODEL_SHA256@ && h.bytes()==profile.model().bytes()
        &&& old(v).record.installed().limits()==((confined_producer::MAX_INPUT+8) as u32,confined_producer::MAX_OUTPUT as u32)
        &&& h.ready() && j.ready() && h.shape()==j.shape()
    }),
    ensures ({
        let bytes=out.handshake@;let w=source.source();let h=old(v).record.installed().handler();let j=w.worker().producer();
        &&& final(v).profile==old(v).profile && final(v).record.valid()
        &&& owned::flight_return(io.log(),out.io.log(),bytes,w.flight(),48,out.reports.is_some())
        &&& out.io.observed()==io.observed()+bytes && bytes==effects::frame(w.flight()).take(bytes.len() as int)
        &&& final(v).record.slot().cursor().offset()==bytes.len()
        &&& final(v).record.slot().cursor().phase()==if out.reports.is_some(){Phase::Taken}else{Phase::Failed}
        &&& out.reports.is_none() ==> *final(left)==*old(left) && *final(right)==*old(right)
        &&& out.reports matches Some((ra,rb)) ==> ({
            let a=records::middle(ra);let b=records::measured(rb);
            let p=ra.after().callback_decisions();let q=rb.after().callback_decisions();
            &&& records::comparison(a,b)
            &&& a.input==b.input ==> (
                (selected::record_return(a,b) && (a.plain.is_some() ==> p==q && a.after.last().2==b.after.last().2))
                || (h.bytes()!=j.bytes() && C::digest(h.bytes())==selected::MODEL_SHA256 && C::digest(j.bytes())==selected::MODEL_SHA256)
                || (a.plain.is_some() && b.plain==a.plain && exists|i:int| #[trigger] selected::different_return(p,q,i)))
            &&& final(left).observed()==old(left).observed()+a.prefix && final(right).observed()==old(right).observed()+b.prefix
        })
    }),
{
    proof {
        let w=source.source();let c=w.worker().channel();let m=v.record.slot().material();
        keys(run.raw().last(),ctx,*first,m,c);
        let e=v.profile.epoch();let row=run.raw()[e.at() as int];
        assert(row==e.exchange());
        assert(issued_outputs::interpret(row.0,row.1).0==issued_outputs::AnswerView::Ready(e.offer()));
        assert(e.offer()==w.original().encoded());
    }
    let result=write(run,source,v,ctx,first,io);
    let reports=match (result.raw,result.service) {
        (Some(raw),Some(done))=>{
            proof {selected::eligible(v.profile,done);}
            Some(selected::compare_returned_polls(raw,done,app_ctx,left,right,&v.profile))
        },
        _=>None,
    };
    Compared{io:result.io,handshake:result.bytes,reports}
}

}
