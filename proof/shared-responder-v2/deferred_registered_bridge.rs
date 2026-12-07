//! Compare the eager issued return and the registered request ticket from a separately delivered frame.
use application_frame::ReadStatus;
use confined_boundary::{composition::{Handler,Transport as _},effects::{self,Io,measured_prelude::owned},noise_nk as nk,server};
use issued_inputs::{Event,Submission};
use issued_outputs::{AnswerView,PrivateView,Reply,interpret,first_publications::{History,extracted,point},
    issuer_mailbox::{Command,Mail,issuer_replies::classified_reply::{Unpublished,deferred_delivery::{Deferred,ExternalWrite,Recorded}}},
    peer_transport::PeerTransport,prior_membership::{PublicProjection,member}};
use vstd::prelude::*;

verus! {
/// Interpret the eager game's two private keys against that client's own completed session.
pub open spec fn normalized<'run,K:nk::Primitives>(event:Event,raw:Reply,c:owned::ExternalClient<'run,K>)->bool {
    let d=interpret(event,Some(raw));
    &&& c.originated() && c.ready()
    &&& d.0==AnswerView::External(c.link().1[1])
    &&& d.1 matches Some(PrivateView::External(a,first,second,rx,tx))
        && a==c.address().0 as int+1 && c.link().1==seq![first,second]
        && rx@==c.local().send_key() && tx@==c.local().receive_key()
}

/// Run both source operations under independent run loans with the same public input and history.
pub fn classify<'e,'d,S:server::Primitives<Handshake=nk::Handshake<K>>,K:nk::Primitives,H:Handler,P:PublicProjection>(
    early:Unpublished<'e,P>,peer:owned::ExternalInitiator<'e,K>,late:&mut Mail<'d,S,K,H>,raw:&Submission<'_>,history:&History)
    ->(out:(Option<(Reply,[u8;32],owned::ExternalClient<'e,K>)>,Option<Deferred<'d,S,K,H>>))
    requires early.valid(),peer.start().generated(),history.valid(),early.decision().events()==history.events(),
        raw.event()==early.flight().event(), old(late).mode() matches Command::Respond(_,o) ==> o.prepared().valid(),
    ensures out.0.is_some()==peer.will_complete(early.flight().id(),early.flight().key(),early.flight().first(),early.flight().second()),
        out.0 matches Some((r,_,c)) ==> normalized(raw.event(),r,c) && c.address()==peer.address()
            && c.link()==(peer.start().binding(),seq![early.flight().first()@,early.flight().second()@]),
        out.0 matches Some((r,_,_)) ==> issued_outputs::issued_public::returned_frame(Some(r))==Some(effects::frame(early.flight().second()@)),
        out.0.is_some() ==> (out.1 matches Some(Deferred::External(e)) ==>
            (interpret(raw.event(),Some(out.0.unwrap().0)).0==AnswerView::External(e.source().flight()))==(early.flight().second()@==e.source().flight())),
        !(out.1 matches Some(Deferred::Protected(_))),
        out.1 matches Some(Deferred::External(e)) ==> ({let w=e.source();
            &&& e.context()==early.flight().id() && w.address().0==e.context() && w.first()==early.flight().first()
            &&& w.flight().len()==48 && owned::source_record::<S,K,H>(w.original(),w.worker(),w.first(),w.flight())
            &&& !member::<P>(extracted(history.events()),e.context(),point(w.first()))
            &&& w.original()==old(late).mode()->Respond_1.prepared()
        }),
{
    let ghost f=early.flight();
    let eager=early.registered(peer);
    let delayed=late.deferred::<P>(raw,history);
    let ghost eager_result=eager;
    let ghost delayed_result=delayed;
    proof {
        if let Some((r,_,_))=eager_result {issued_outputs::issued_public::wire(raw.event(),Some(r));}
        if let Some(value)=delayed_result {
            let w=match value {
                Deferred::Protected(_)=>late.mode()->Responded_1,
                Deferred::External(e)=>e.source(),
            };
            assert(w.first()@.take(32)+w.first()@.skip(32) =~= w.first()@);
            assert(f.first()@.take(32)+f.first()@.skip(32) =~= f.first()@);
            assert(w.first() =~= f.first());
            assert(w.address().0==f.id());
        }
    }
    (eager,delayed)
}

/// Transfer the measured second once; only physical bytes become available to the independent reader.
pub fn publish<'d,'r,S:server::Primitives<Handshake=nk::Handshake<K>>,K:nk::Primitives,H:Handler,I:Recorded>(
    issued:ExternalWrite<'d,S,K,H>,io:&mut I,loan:&owned::SourceLoan<'d,'_>,seat:owned::SourceSeat<'d>,reader:owned::ExternalInitiator<'r,K>)
    ->(out:(wire_origin::Answer,PeerTransport<'r,K>,Option<owned::SourceAuthorized<'d,S,K,H>>))
    requires reader.start().generated(),reader.address().0==issued.context(),
        ({let w=issued.source();
          &&& issued.context()==w.address().0 && w.flight().len()==48 && w.original().producer().ready()
          &&& owned::source_record::<S,K,H>(w.original(),w.worker(),w.first(),w.flight())
        }),
    ensures ({let w=issued.source();let t=out.1;let calls=final(io).log().skip(old(io).log().len() as int);
        let ok=calls==effects::committed(w.flight());
        &&& out.0 matches wire_origin::Answer::External(bytes) && bytes@==w.flight()
        &&& t.valid() && t.peer().origin()==reader && t.peer().address()==issued.context() && t.peer().prefix().len()==0
        &&& t.source().len()<=52 && t.source()==effects::frame(w.flight()).take(t.source().len() as int)
        &&& final(io).observed()==old(io).observed()+t.source()
        &&& owned::flight_return(old(io).log(),final(io).log(),t.source(),w.flight(),48,ok)
        &&& out.2.is_some()==(ok && w.address()==seat.address() && owned::roster_authorizes(loan.actual(),w.worker().who()))
        &&& calls.len()==3 && calls.last()==effects::Call::Flush(false) ==> out.2.is_none() && t.source()==effects::frame(w.flight())
        &&& t.source().len()==52 && !ok ==> out.2.is_none() && t.source()==effects::frame(w.flight())
        &&& out.2 matches Some(a) ==> a.valid() && a.finished().worker()==w.worker() && t.source()==effects::frame(w.flight())
    }),
{
    let answer=issued.public_answer();
    let (sent,worker)=issued.publish(io,loan,seat);
    let transport=sent.attach(reader).unwrap();
    (answer,transport,worker)
}

/// Only the receiver and its request are executable inputs. The game record and matching issuer are proof witnesses.
pub fn ticket<'e,'r,'d,S:server::Primitives<Handshake=nk::Handshake<K>>,K:nk::Primitives,H:Handler>(
    receiver:&mut PeerTransport<'r,K>,ctx:usize,id:[u8;8],body:&[u8],
    Ghost(event):Ghost<Event>,Ghost(raw):Ghost<Reply>,Ghost(early):Ghost<owned::ExternalClient<'e,K>>,
    Ghost(issued):Ghost<owned::SourceSecond<'d,S,K,H>>)->(out:Option<owned::ExternalTicket<'r,K>>)
    requires old(receiver).valid(),normalized(event,raw,early),nk::dh_agreement::<K>(),
        issued.flight().len()==48 && owned::source_record::<S,K,H>(issued.original(),issued.worker(),issued.first(),issued.flight()),
        early.address().0==issued.address().0, early.link()==(issued.worker().channel().session(),seq![issued.first()@,issued.flight()]),
        old(receiver).peer().origin().start().binding()==early.link().0,
        old(receiver).peer().origin().delivery().2==issued.first(),old(receiver).peer().address()==issued.address().0,
        old(receiver).source().is_prefix_of(effects::frame(issued.flight())),
    ensures final(receiver).valid(),final(receiver).source()==old(receiver).source(),final(receiver).peer().prefix()==old(receiver).peer().prefix(),
        old(receiver).peer().prefix().len()<52 ==> out.is_none(),
        out matches Some(bound) ==> ({let t=bound.ticket();let c=issued.worker().channel();let d=interpret(event,Some(raw));
            &&& old(receiver).peer().state()==ReadStatus::Ready && final(receiver).peer().state()==ReadStatus::Taken
            &&& ctx==issued.address().0 && bound.context()==ctx && t.minted() && t.owner_id()==id@ && t.submitted().skip(9)==body@
            &&& old(receiver).peer().prefix()==old(receiver).source() && old(receiver).source()==effects::frame(issued.flight())
            &&& t.link()==early.link() && d.0==AnswerView::External(issued.flight())
            &&& d.1 matches Some(PrivateView::External(address,first,second,rx,tx))
                && address==ctx as int+1 && first==issued.first()@ && second==issued.flight()
                && rx@==t.sealer().send_key() && tx@==t.sealer().receive_key()
                && rx@==c.receive_key() && tx@==c.send_key()
        }),
{
    let out=receiver.ticket(ctx,id,body);
    let ghost result=out;
    proof {
        if let Some(bound)=result {
            let t=bound.ticket();let s=issued.worker().channel();
            let c=choose|c:owned::ExternalClient<'r,K>| #[trigger] c.originated() && c.link()==t.link() && c.local()==t.sealer();
            assert(old(receiver).source() =~= effects::frame(issued.flight()));
            assert(old(receiver).source().skip(4) =~= issued.flight());
            assert(t.link()==early.link());
            c.agrees_with_issuer(s);
            early.agrees_with_issuer(s);
        }
    }
    out
}
}
