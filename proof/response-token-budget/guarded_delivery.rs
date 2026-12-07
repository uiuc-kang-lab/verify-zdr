//! Continue the guarded socket-zero header through public frame I/O and actual private completion.
use crate::{fresh_request::App,fresh_publication as fresh,mixed_sizing as mixed,provider_publication,selected_provider::Port};
use confined_boundary::{client::Primitives,composition::Handler,effects,offer,policy::Policy,prompt::Source};
use ideal_port_boundary::noise_nk;
use issued_outputs::RawPort;
use owned_application::{self as real,application_read::Phase,Checkpoint,InputStep,Order,Outcome,Output,Place,ReadEnd,selected_producer::Selected};
#[cfg(verus_keep_ghost)]
use crate::guarded_receipt_origin::{completed,receipt_row,same_cut,sent};
use run_custody::ApplicationRoute;
use vstd::prelude::*;
use wire_origin::{Answer,Log};

verus! {
pub struct Delivered<H:Checkpoint> {
    pub ciphertext:Vec<u8>,pub receipt:Vec<u8>,pub value:Ghost<real::PrivateResult<H>>,
}

fn part<C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:&mut App<'_,'_,C,G,R,H>,at:Place,piece:Vec<u8>)->(ok:bool)
    requires old(app).valid(),
    ensures final(app).valid(),final(app).log()==old(app).log(),final(app).request_bindings()==old(app).request_bindings(),ok ==> ({
        &&& old(app).reader(at).is_some() && final(app).reader(at).is_some()
        &&& final(app).reader(at).unwrap().wire()==old(app).reader(at).unwrap().wire()+piece@
    }),
{
    app.input(at,InputStep::Enter) && app.input(at,InputStep::Bytes(piece)) && app.input(at,InputStep::Return(true))
}

fn receive<C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:&mut App<'_,'_,C,G,R,H>,at:Place,header:Vec<u8>,body:Vec<u8>)->(out:ReadEnd)
    requires old(app).valid(),header.len()==4,
    ensures final(app).valid(),old(app).log().is_prefix_of(final(app).log()),
        out is Receipt ==> final(app).log()==old(app).log(),final(app).request_bindings()==old(app).request_bindings(),
        (out matches ReadEnd::Packet(Outcome::Published) && at==Place::Client(0)) ==> ({
            let w=final(app).seats()[0].account()->Active_0;
            &&& w.ack().unwrap().cut()==final(app).log() && w.response().unwrap().ciphertext()==body@
        }),
{
    let Some(st)=app.read_status(at) else{return ReadEnd::Pending;};
    if !matches!(st.phase,Phase::Header) || st.remaining!=4 {return ReadEnd::Pending;}
    assert(app.reader(at).unwrap().wire().len()==0);
    if !part(app,at,header) || !part(app,at,body) {return ReadEnd::Pending;}
    assert(app.reader(at).unwrap().wire().skip(4) =~= body@);
    app.dispatch_read(at)
}

fn receipt_piece<C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:&mut App<'_,'_,C,G,R,H>,n:usize)->(out:Option<Vec<u8>>)
    requires old(app).valid(),0<n,
    ensures final(app).valid(),final(app).log()==old(app).log(),final(app).request_bindings()==old(app).request_bindings(),
        out matches Some(b) ==> ({
            let a=old(app).receipt_writer(0).unwrap();let z=final(app).receipt_writer(0).unwrap();
            &&& old(app).receipt_writer(0).is_some() && final(app).receipt_writer(0).is_some()
            &&& b.len()==n && a.cursor()+n<=a.wire().len() && b@==a.wire().subrange(a.cursor() as int,a.cursor()+n)
            &&& z.wire()==a.wire() && z.cursor()==a.cursor()+n
        }),
{
    if !matches!(app.receipt_offer(0),Some((false,k)) if k==n){return None;}
    let ghost a=app.receipt_writer(0).unwrap();
    assert(app.receipt_writer(0).is_some());
    assert(app.seats()[0].valid::<C>(app.log()));
    assert(a.valid());
    let b=app.progress(0,Output::Receipt,n);
    if b.len()!=n || !app.returned(0,Output::Receipt,true){return None;}
    Some(b)
}

proof fn receipt_origin<C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint>(app:&App<'_,'_,C,G,R,H>)
    requires app.valid(),app.receipt_writer(0).is_some(),
    ensures ({
        let seat=app.seats()[0];let w=seat.account()->Active_0;let a=w.ack().unwrap();let wr=app.receipt_writer(0).unwrap();
        &&& 0<app.seats().len() && seat.account() is Active && w.valid::<C>() && w.ack().is_some()
        &&& a.valid::<C,H>(w.order(),w.grant().unwrap(),w.response().unwrap())
        &&& wr.wire()==effects::frame(a.digest()@) && wr.wire().len()==36
    }),
{
    let seat=app.seats()[0];
    assert(seat.valid::<C>(app.log()));
    match seat.account(){real::Account::Active(w)=>{assert(w.valid::<C>());},_=>{}}
}

proof fn receipt_fragments(a:Seq<u8>,offset:int,h:Seq<u8>,b:Seq<u8>)
    requires 0<=offset,a.len()==36,h.len()==4,b.len()==32,offset+4+32<=a.len(),
        h==a.subrange(offset as int,offset+4),b==a.subrange(offset+4,offset+36),
    ensures h+b==a,
{
    assert(offset==0);assert(h+b =~= a);
}

fn confirm_receipt<C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:&mut App<'_,'_,C,G,R,H>,header:Vec<u8>,body:Vec<u8>)->(ok:bool)
    requires old(app).valid(),header.len()==4,
    ensures final(app).valid(),final(app).request_bindings()==old(app).request_bindings(),
        ok ==> final(app).log()==old(app).log(),
{
    app.returned(0,Output::Receipt,true)
        && matches!(receive(app,Place::Receipt(0),header,body),ReadEnd::Receipt(true))
}

fn flush_receipt<C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:&mut App<'_,'_,C,G,R,H>)->(out:Option<Vec<u8>>)
    requires old(app).valid(),
    ensures final(app).valid(),final(app).request_bindings()==old(app).request_bindings(),
        out.is_some() ==> final(app).log()==old(app).log(),
        out matches Some(receipt) ==> ({
            let seat=old(app).seats()[0];let w=seat.account()->Active_0;let ack=w.ack().unwrap();
            &&& old(app).seats().len()>0 && seat.account() is Active && w.valid::<C>() && w.ack().is_some()
            &&& ack.valid::<C,H>(w.order(),w.grant().unwrap(),w.response().unwrap())
            &&& receipt@==effects::frame(ack.digest()@)
        }),
{
    let ghost first=app.receipt_writer(0).unwrap();
    let h=receipt_piece(app,4)?;
    proof {receipt_origin(old(app));}
    let ghost second=app.receipt_writer(0).unwrap();
    let body=receipt_piece(app,32)?;
    proof {receipt_fragments(first.wire(),first.cursor() as int,h@,body@);}
    let mut receipt=h.clone();receipt.extend_from_slice(&body);assert(receipt@ =~= first.wire());
    if !confirm_receipt(app,h,body){return None;}
    Some(receipt)
}

fn receive_response<C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:&mut App<'_,'_,C,G,R,H>,header:Vec<u8>)->(out:Option<Vec<u8>>)
    requires old(app).valid(),
    ensures final(app).valid(),old(app).log().is_prefix_of(final(app).log()),
        out matches Some(cipher) ==> ({
            let w=final(app).seats()[0].account()->Active_0;
            &&& w.ack().unwrap().cut()==final(app).log() && w.response().unwrap().ciphertext()==cipher@
        }),
{
    if header.len()!=4 {return None;}
    let n=offer::read_word(&header,0) as usize;
    if n<26 || n>314 || !app.returned(0,Output::Response,true) {return None;}
    let cipher=app.progress(0,Output::Response,n);
    if cipher.len()!=n || !app.returned(0,Output::Response,true) || !app.returned(0,Output::Response,true) {return None;}
    if !matches!(receive(app,Place::Client(0),header,cipher.clone()),ReadEnd::Packet(Outcome::Published)){return None;}
    Some(cipher)
}

pub open spec fn delivered<C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:&App<'_,'_,C,G,R,H>,d:Delivered<H>,past:Log,o:Order,msg:Seq<u8>,ct:Seq<u8>)->bool {
    let v=d.value@;let port=app.seats()[0].port();
    &&& v.valid::<C>() && v.order().cut()==o.cut() && v.order().request()==o.request() && v.order().ciphertext()==o.ciphertext()
    &&& v.response().cut()==past && v.response().produced().bytes()==msg && v.response().ciphertext()==ct
    &&& d.ciphertext@==ct && d.receipt@==v.flush().wire() && d.receipt@==effects::frame(C::digest(ct)@)
    &&& app.seats()[0].account() is Ended && port.values().last()==msg && v.order().home()==port.socket()
    &&& v.receipt().cut().is_prefix_of(app.log())
    &&& 0<=v.receipt().cut().len()-1<app.raw().len()
    &&& receipt_row(app.raw()[v.receipt().cut().len()-1],v.order(),ct,d.receipt@)
}

fn take_private<C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:&mut App<'_,'_,C,G,R,H>)->(out:(bool,Ghost<Option<real::PrivateResult<H>>>))
    requires old(app).valid(),
    ensures final(app).valid(),final(app).log()==old(app).log(),out.0==out.1@.is_some(),
        out.0==(0<old(app).seats().len() && (old(app).seats()[0].account() matches real::Account::Active(w)
                && (w.receipt_write() matches Some(writer) && writer.part()==real::owned_records::Part::Done))),
        out.1@ matches Some(v) ==> ({
            let before=old(app).seats()[0];let after=final(app).seats()[0];
            &&& before.account() matches real::Account::Active(w) && w.order()==v.order()
            &&& v.valid::<C>() && v.receipt().cut().is_prefix_of(final(app).log())
            &&& after.account() is Ended && v.order().home()==after.port().socket()
            &&& after.port().values()==before.port().values().push(v.response().produced().bytes())
        }),
{
    app.complete(0)
}

fn received<H:Checkpoint>(cipher:Vec<u8>,receipt:Vec<u8>,Ghost(v):Ghost<real::PrivateResult<H>>)->(d:Delivered<H>)
    ensures d.ciphertext@==cipher@,d.receipt@==receipt@,d.value@==v,
{
    Delivered{ciphertext:cipher,receipt,value:Ghost(v)}
}

fn release<C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:&mut App<'_,'_,C,G,R,H>,cipher:Vec<u8>,receipt:Vec<u8>,Ghost(w):Ghost<real::Work<H>>,
    Ghost(past):Ghost<Log>,Ghost(o):Ghost<Order>,Ghost(msg):Ghost<Seq<u8>>,Ghost(ct):Ghost<Seq<u8>>,
)->(out:Option<Delivered<H>>)
    requires old(app).valid(),sent(past,o,msg,ct),past.is_prefix_of(old(app).log()),
        0<old(app).seats().len(),old(app).seats()[0].request_binding().2==Some(w.order()),
        w.valid::<C>(),w.ack().is_some(),w.ack().unwrap().cut()==old(app).log(),
        w.response().unwrap().ciphertext()==cipher@,receipt@==effects::frame(w.ack().unwrap().digest()@),
    ensures final(app).valid(),out matches Some(d) ==> delivered(final(app),d,past,o,msg,ct),
{
    let Some((ep,_,_))=app.checked_receipt_socket(0) else{return None;};
    if ep.context!=0 || ep.attempt!=0{return None;}
    let ghost prior=*app;
    let (done,Ghost(v))=take_private(app);
    if !done{return None;}
    proof {
        prior.active_order_handshake(0);
        let v=v.unwrap();let log=app.log();let relay=app.hub().clients().run().relay();
        relay.resources();
        completed(app,v,past,o,msg,ct);
        assert(w.order()==v.order());
        same_cut(w.ack().unwrap().cut(),v.receipt().cut(),log);
        assert(w.response().unwrap().ciphertext()==v.response().ciphertext());
        assert(receipt@==v.flush().wire());
    }
    Some(received(cipher,receipt,Ghost(v.unwrap())))
}

fn finish<C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:&mut App<'_,'_,C,G,R,H>,header:Vec<u8>,Ghost(o):Ghost<Order>,Ghost(msg):Ghost<Seq<u8>>,Ghost(ct):Ghost<Seq<u8>>,
)->(out:Option<Delivered<H>>)
    requires old(app).valid(),sent(old(app).log(),o,msg,ct),
    ensures final(app).valid(),out matches Some(d) ==> delivered(final(app),d,old(app).log(),o,msg,ct),
{
    let cipher=receive_response(app,header)?;
    let ghost state=*app;let ghost w=app.seats()[0].account()->Active_0;
    let receipt=flush_receipt(app)?;
    assert(state.request_bindings().len()==state.seats().len());
    assert(app.request_bindings().len()==app.seats().len());
    assert(state.request_bindings()[0]==app.request_bindings()[0]);
    assert(state.seats()[0].request_binding()==app.seats()[0].request_binding());
    release(app,cipher,receipt,Ghost(w),Ghost(old(app).log()),Ghost(o),Ghost(msg),Ghost(ct))
}

/// One source invocation owns the transport, receipts and private recipient throughout.
pub fn run<'p,'a,'b,C:Primitives,P:noise_nk::Primitives,G:RawPort,R:ApplicationRoute,
    X:Primitives,F:FnMut()->bool,S:Source>(
    game:Port<P,G>,route:R,handler:Selected<'a,X,F>,checker:C,policy:Policy<'p>,nonce:[u8;32],source:S,
)->(out:(fresh::End<'p,'a,'b,C,Port<P,G>,R,X,F>,Option<Delivered<Selected<'a,X,F>>>))
    requires crate::approved_provider::common_digest::<C,P>(),game.sent().len()==0,route.configured(),handler.ready(),crate::budget::table_bound(),
    ensures out.0.app.valid(),out.1 matches Some(d) ==> ({
        let o=out.0.origin@.unwrap().order;let e=out.0.trace@.unwrap();let held=e.key.0.0.pending(0).unwrap();
        let sealed=e.result.0.0;let pair=sealed.hub().clients().run().relay().oracle().lower().provider().current_transport().unwrap();
        let v=d.value@;
        &&& out.0.trace@.is_some() && out.0.origin@.is_some() && out.0.stage is Issued
        &&& pair.session().key==o.approval().key && pair.session().binding==o.approval().binding
        &&& pair.on_wire()==Some((held.bytes(),d.ciphertext@)) && held.valid(o.request(),61440)
        &&& e.key.0.0.handler().calls()==held.before().calls().push((o.request().skip(9),held.output(),held.completion()))
        &&& v.valid::<C>() && v.order().cut()==o.cut() && v.order().request()==o.request() && v.order().ciphertext()==o.ciphertext()
        &&& v.response().cut()==sealed.log() && v.response().produced().bytes()==held.bytes() && v.response().ciphertext()==d.ciphertext@
        &&& d.receipt@==v.flush().wire() && d.receipt@==effects::frame(C::digest(d.ciphertext@)@)
        &&& out.0.app.seats()[0].account() is Ended && out.0.app.seats()[0].port().values().last()==held.bytes()
        &&& v.order().home()==out.0.app.seats()[0].port().socket() && v.receipt().cut().is_prefix_of(out.0.app.log())
        &&& 0<=v.receipt().cut().len()-1<out.0.app.raw().len()
        &&& receipt_row(out.0.app.raw()[v.receipt().cut().len()-1],v.order(),d.ciphertext@,d.receipt@)
    }),
{
    let mut end=provider_publication::run(game,route,handler,checker,policy,nonce,source);
    if !matches!(end.stage,fresh::Stage::Issued){return (end,None);}
    let Some((_,mixed::Status::Returned(mixed::Return::Bytes(header),_)))=&end.issued else{return (end,None);};
    let ghost o=end.origin@.unwrap().order;let ghost e=end.trace@.unwrap();
    let ghost msg=e.key.0.0.pending(0).unwrap().bytes();let ghost ct=end.app.raw().last().1.unwrap()->Response_1@;
    proof {
        issued_outputs::issued_public::history(&end.app.hub().clients().run().relay());
        let row=end.app.log().last();
        assert(crate::source_publication::sent(Some(end.app.raw().last()),o.ep().context,msg));
        match row.2 {Answer::Cipher(v)=>{},_=>{}}
        assert(sent(end.app.log(),o,msg,ct));
    }
    let d=finish(&mut end.app,header.clone(),Ghost(o),Ghost(msg),Ghost(ct));
    (end,d)
}
}
