//! A returned private read carried through addressed I/O to the selected response round.
use crate::{admission::{BudgetReader,ReturnedRead},full_record,singleton::Support,submission};
use confined_boundary::{client::Primitives,prompt::Source};
use issued_outputs::RawPort;
use owned_application::{self as real,Checkpoint,InputStep,Order,Outcome,Output,Place,ReadEnd,Sessions};
use real::borrowed_ideal_receipt::late_private_port::{Deferred,PromptResult};
use real::selected_producer::Selected;
use real::borrowed_ideal_receipt::{late_private_port as late,retry_private_port::LegacyStep};
use ideal_port_boundary::{composition::Handler as IdealHandler,noise_nk::Primitives as Noise,
    source_transport_handoff::pool::Pool};
use application_scheduler::{SecondReply,application_lane::Digest,flight_sessions::{TrafficOracle,
    first_read_pool::flight_stream::flight_history::PublicProjection},
    private_ports::{Registrar,ServicePort,ideal_port_events::Ledger}};
use run_custody::ApplicationRoute;
use vstd::prelude::*;

verus! {

pub ghost struct Origin<const U:u32> { pub read:ReturnedRead<U>, pub order:Order }

pub open spec fn retained<C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,const U:u32>(
    app:&Sessions<'_,C,G,R,H,Deferred<'_>>,o:Origin<U>,
)->bool {
    let s=o.read.socket as int;
    &&& 1<=U<=cli_input::MAX_TOKENS && s<app.seats().len()
    &&& o.read.socket==o.order.socket() && o.read.home==o.order.home() && o.read.endpoint==o.order.ep()
    &&& o.read.cut.record().is_some() && o.read.cut.tokens<=U
    &&& o.order.request().skip(9)==o.read.cut.record().unwrap()
    &&& confined_boundary::records::token_count(o.order.request().skip(9))==o.read.cut.tokens
    &&& app.request_bindings()[s].0==o.read.home
    &&& app.request_bindings()[s].1.body()==o.read.cut.record()
    &&& app.request_bindings()[s].2==Some(o.order)
}

/// Only a fresh input and a published order jointly produce this witness.
pub fn begin<C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,S:Source,const U:u32>(
    app:&mut Sessions<'_,C,G,R,H,Deferred<'_>>,socket:usize,source:&mut BudgetReader<S,U>,
)->(out:(PromptResult,Outcome,Ghost<Option<Origin<U>>>))
    requires old(app).valid(),
    ensures final(app).valid(),out.2@.is_some()==(out.0==PromptResult::Ready && out.1==Outcome::Published),
        out.2@ matches Some(o) ==> retained(final(app),o) && o.read.socket==socket
            && o.order.cut()==final(app).log() && o.order.cut().len()==old(app).log().len()+1
            && old(app).log().is_prefix_of(o.order.cut())
            && final(app).raw().len()==old(app).raw().len()+1 && old(app).raw().is_prefix_of(final(app).raw())
            && final(app).raw().last().0.port==query_driver::Input::InitiatorSend
            && final(app).raw().last().0.address==issued_inputs::replica(o.order.cut().last().0)
            && final(app).raw().last().0.value==issued_inputs::tuple(o.order.cut().last().1)
            && o.read.ordinal==old(source).events().len() && o.read.cut==final(source).events().last(),
{
    let (prompt,sent,Ghost(read),Ghost(order))=submission::prompt_and_send(app,socket,source);
    let ghost witness=match (read,order) {
        (Some(r),Some(o))=>Some(Origin{read:r,order:o}), _=>None,
    };
    (prompt,sent,Ghost(witness))
}

pub enum Action {
    Input(Place,InputStep), Dispatch(Place), Progress(usize,Output,usize), Returned(usize,Output,bool),
}
pub enum Result { Applied(bool), Read(ReadEnd), Bytes(Vec<u8>) }

/// Each call can target any socket or context, including a different client.
pub fn step<C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,const U:u32>(
    app:&mut Sessions<'_,C,G,R,H,Deferred<'_>>,action:Action,Ghost(origin):Ghost<Origin<U>>,
)->(out:Result)
    requires old(app).valid(),retained(old(app),origin),
    ensures final(app).valid(),retained(final(app),origin),
{
    let result=match action {
        Action::Input(at,input)=>Result::Applied(app.input(at,input)),
        Action::Dispatch(at)=>Result::Read(app.dispatch_read(at)),
        Action::Progress(s,output,n)=>Result::Bytes(app.progress(s,output,n)),
        Action::Returned(s,output,ok)=>Result::Applied(app.returned(s,output,ok)),
    };
    assert(app.request_bindings().len()==app.seats().len());
    assert(old(app).request_bindings().len()==old(app).seats().len());
    result
}

/// The old private admission may install a grant on the same port.
pub fn admit<'p,'b,C:Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,
    G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,A:IdealHandler,const U:u32>(
    app:&mut Sessions<'p,C,N,R,H,Deferred<'b>>,socket:usize,ledger:&mut Ledger<'b,G,P,D,X,A>,
    reg:&Registrar<'b>,pool:&mut Pool<X>,handler:A,Ghost(origin):Ghost<Origin<U>>,
)->(result:(late::Admission,Option<(ServicePort<'b>,usize)>)) where G::Reply:SecondReply,
    requires old(app).valid(),retained(old(app),origin),old(ledger).valid(),old(pool).valid(),handler.ready(),
    ensures final(app).valid(),retained(final(app),origin),final(ledger).valid(),final(pool).valid(),
        result.1.is_some()==(result.0==late::Admission::Admitted),
        result.1 matches Some((p,_)) ==> final(app).seats()[socket as int].port().grant()==Some(p.binding()),
{
    let out=late::admit(app,socket,ledger,reg,pool,handler);
    let ghost i=origin.read.socket as int;
    assert(app.seats()[i].account()==old(app).seats()[i].account());
    out
}

/// A separately addressed old private poll can advance its own history.
pub fn poll_original<'p,'b,C:Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,
    G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,A:IdealHandler,const U:u32>(
    app:&mut Sessions<'p,C,N,R,H,Deferred<'b>>,socket:usize,ledger:&mut Ledger<'b,G,P,D,X,A>,
    Ghost(origin):Ghost<Origin<U>>,
)->(result:Ghost<LegacyStep>) where G::Reply:SecondReply,
    requires old(app).valid(),retained(old(app),origin),old(ledger).valid(),
    ensures final(app).valid(),retained(final(app),origin),final(ledger).valid(),
        result@.returned.is_none() ==> final(app).seats()==old(app).seats(),
{
    let out=late::original(app,socket,ledger);
    let ghost i=origin.read.socket as int;
    assert(app.seats()[i].account()==old(app).seats()[i].account());
    out
}

/// Run the selected producer at the nominated seat. A ready result is sampled
/// at the real header deadline with a separately addressed private poll.
pub fn prepare_and_sample<'p,'a,'b,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,const U:u32>(
    app:&mut Sessions<'p,C,G,R,Selected<'a,X,F>,Deferred<'b>>,
    journal:&mut real::response_cut_observer::Journal<Selected<'a,X,F>>,socket:usize,
    enabled:bool,poll:Option<usize>,deadlines:&mut real::Deadlines,support:&Support,cap:u32,word:u16,
    Ghost(origin):Ghost<Origin<U>>,
)->(out:Option<(Option<Outcome>,Vec<u8>,bool)>)
    requires old(app).valid(),old(journal).valid::<C>(),crate::budget::table_bound(),support.valid(),
        retained(old(app),origin),origin.read.socket==socket,origin.order.ep().response==cap,
    ensures final(app).valid(),final(journal).valid::<C>(),
        out.is_some()==old(app).response_due(socket),
        out.is_none() ==> *final(app)==*old(app) && *final(journal)==*old(journal),
        out matches Some((result,bytes,delivered)) ==> ({
            let row=final(journal).rows().last();
            &&& final(journal).rows()==old(journal).rows().push(row)
            &&& row.socket==socket && row.poll==poll && row.count==Some(4usize)
            &&& row.bytes==bytes@ && row.reply.is_some()==delivered
            &&& row.initial_header()==(result==Some(Outcome::Published))
            &&& !row.initial_header() ==> bytes.len()==0
            &&& row.initial_header() ==> ({
                let w=row.work.unwrap();
                let p=w.response().unwrap().produced();
                &&& w.order().request()==origin.order.request() && w.order().ep()==origin.order.ep()
                &&& w.order().cut()==origin.order.cut() && w.order().socket()==socket
                &&& p.valid(origin.order.request(),cap)
                &&& p.bytes().skip(10).len()<=144*(U as nat)
                &&& U==1 ==> support.lengths().contains(p.bytes().skip(10).len() as u32)
                &&& bytes@==full_record::header(p.bytes().skip(10).len() as u32)
            })
        }),
{
    let ghost before=*app;
    if !app.prepare_response(socket) {return None;}
    let ghost w=app.seats()[socket as int].account()->Active_0;
    let ghost held=app.pending(socket).unwrap();
    proof {
        assert(before.seats()[socket as int].request_binding().2==Some(origin.order));
        assert(w.order()==origin.order);
        crate::application::selected_record(held,origin.order.request(),cap,U as nat);
        if U==1 {full_record::source_length(held,origin.order.request(),cap,support);}
    }
    let result=full_record::real_sample(app,journal,socket,enabled,poll,deadlines,support,cap,word);
    proof {
        let row=journal.rows().last();
        if row.initial_header() {
            let v=row.work.unwrap();
            // The work sampled after publication has the same registered request.
            assert(v.order().request()==origin.order.request());
        }
    }
    Some(result)
}
}
