//! Run a fixed public relay schedule from a new session to its addressed request grant.
use client_stream_io::{Action,Event,Phase,Query};
use confined_boundary::{client::Primitives,policy::{self,Policy},prompt::Source};
use issued_outputs::RawPort;
use owned_application::{self as real,Checkpoint,InputStep,Outcome,Output,Place,ReadEnd,Sessions};
use real::borrowed_ideal_receipt::late_private_port::{self as late,Deferred,PromptResult};
use run_custody::ApplicationRoute;
use wire_origin::Answer;
use crate::{admission::BudgetReader,retained_request::{self as retained,Origin}};
use vstd::prelude::*;

verus! {
pub type App<'p,'b,C,G,R,H>=Sessions<'p,C,G,R,H,Deferred<'b>>;

fn write<C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:&mut App<'_,'_,C,G,R,H>,n:usize)->(out:Option<Vec<u8>>)
    requires old(app).valid(), ensures final(app).valid(),final(app).seats()==old(app).seats(),
{
    if !matches!(app.io(0,Action::Enter),Some(Event::Enter(Query::Write(_)))) {return None;}
    let Some(Event::Write(bytes))=app.io(0,Action::Write(n)) else{return None;};
    if !matches!(app.io(0,Action::Return(true)),Some(Event::Return(true))) {return None;}
    Some(bytes)
}

fn flush<C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint>(app:&mut App<'_,'_,C,G,R,H>)->(ok:bool)
    requires old(app).valid(), ensures final(app).valid(),final(app).seats()==old(app).seats(),
{
    matches!(app.io(0,Action::Enter),Some(Event::Enter(Query::Flush)))
        && matches!(app.io(0,Action::Return(true)),Some(Event::Return(true)))
}

fn read<C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:&mut App<'_,'_,C,G,R,H>,bytes:Vec<u8>)->(ok:bool)
    requires old(app).valid(), ensures final(app).valid(),final(app).seats()==old(app).seats(),
{
    matches!(app.io(0,Action::Enter),Some(Event::Enter(Query::Read(n))) if n==bytes.len())
        && matches!(app.io(0,Action::Read(bytes)),Some(Event::Read(_)))
        && matches!(app.io(0,Action::Return(true)),Some(Event::Return(true)))
}

fn connection<C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:&mut App<'_,'_,C,G,R,H>,ctx:usize,offer:Vec<u8>,nonce:&[u8;32])->(ok:bool)
    requires old(app).valid(),ensures final(app).valid(),final(app).seats()==old(app).seats(),
        ok ==> final(app).hub().slots()[0].view().phase==Phase::Connected && final(app).seats().len()>0,
{
    let Some(header)=write(app,4) else{return false;};
    let Some(challenge)=write(app,32) else{return false;};
    if !policy::same_bytes(&header,&[0u8,0,0,32]) || !policy::same_bytes(&challenge,nonce)
        || !flush(app) || offer.len()>16560 {return false;}
    let mut len=vec![0u8;4];
    confined_boundary::offer::write_word(&mut len,0,offer.len() as u32);
    if !read(app,len) || !read(app,offer) || !app.drive(0) || !app.drive(0) {return false;}
    let Some(header)=write(app,4) else{return false;};
    let Some(bytes)=write(app,48) else{return false;};
    if !policy::same_bytes(&header,&[0u8,0,0,48]) || bytes.len()!=48 || !flush(app) {return false;}
    let mut first=[0u8;48];first.copy_from_slice(&bytes);
    if app.peer(ctx,first)!=Outcome::Published {return false;}
    let header=app.second_bytes(ctx,4);
    if !app.second_return(ctx,true) {return false;}
    let second=app.second_bytes(ctx,48);
    if !app.second_return(ctx,true) || !app.second_return(ctx,true) {return false;}
    read(app,header) && read(app,second) && app.drive(0) && matches!(app.phase(0),Some(Phase::Connected))
}

/// Each result describes where this execution ended, including a rejected offer or a silent send.
pub enum Start { Offer, Connection, Request(usize,PromptResult,Outcome) }

pub fn begin<'p,'b,C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,S:Source>(
    game:G,route:R,handler:H,checker:C,policy:Policy<'p>,nonce:[u8;32],source:S
)->(out:(App<'p,'b,C,G,R,H>,Start,Ghost<Option<Origin<2>>>))
    requires game.sent().len()==0,route.configured(),handler.ready(),
    ensures out.0.valid(),out.2@.is_some()==(out.1 matches Start::Request(_,PromptResult::Ready,Outcome::Published)),
        out.2@ matches Some(o) ==> ({
            &&& out.0.seats().len()==1 && retained::retained(&out.0,o)
            &&& o.read.socket==0 && o.read.ordinal==0 && o.order.cut()==out.0.log()
            &&& o.order.valid() && o.read.cut.tokens<=2
            &&& out.0.raw().last().0.port==query_driver::Input::InitiatorSend
        }),
{
    let mut app=Sessions::new(game,route,handler,1,1);
    let Some((ctx,Answer::Ready(offer)))=app.issue(nonce) else{return (app,Start::Offer,Ghost(None));};
    let s=late::open(&mut app,checker,policy,nonce,offer.len());
    assert(s==0);
    if !connection(&mut app,ctx,offer,&nonce) {return (app,Start::Connection,Ghost(None));}
    let mut reader=BudgetReader::<S,2>::new(source,2).unwrap();
    let (prompt,result,Ghost(read),Ghost(order))=crate::submission::prompt_and_send(&mut app,s,&mut reader);
    let ghost origin=match (read,order) {
        (Some(read),Some(order))=>Some(Origin{read,order}),_=>None,
    };
    proof {
        if let Some(o)=origin {
            let seat=app.seats()[0];assert(seat.valid::<C>(app.log()));
            assert(seat.account() is Active);
            assert(seat.account()->Active_0.valid::<C>());
        }
    }
    (app,Start::Request(ctx,prompt,result),Ghost(origin))
}

fn feed<C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:&mut App<'_,'_,C,G,R,H>,ctx:usize,bytes:Vec<u8>)->(ok:bool)
    requires old(app).valid(),
    ensures final(app).valid(),final(app).request_bindings()==old(app).request_bindings(),
{
    let at=Place::Server(ctx);
    let ok=app.input(at,InputStep::Enter) && app.input(at,InputStep::Bytes(bytes)) && app.input(at,InputStep::Return(true));
    ok
}

/// Relay only bytes obtained from this socket's actual request writer. The one-seat
/// premise identifies the grantee in the server reader's dispatch postcondition.
pub fn grant<C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:&mut App<'_,'_,C,G,R,H>,ctx:usize,Ghost(o):Ghost<Origin<2>>)->(ok:bool)
    requires old(app).valid(),old(app).seats().len()==1,retained::retained(old(app),o),o.read.socket==0,
    ensures final(app).valid(),retained::retained(final(app),o),
        ok ==> ({
            let w=final(app).seats()[0].account()->Active_0;
            &&& w.grant()==Some(final(app).log()) && w.order()==o.order && o.order.ep().context==ctx
        }),
{
    let ok=relay_request(app,ctx);
    assert(app.request_bindings().len()==app.seats().len());
    assert(old(app).request_bindings().len()==old(app).seats().len());
    ok
}

fn relay_request<C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:&mut App<'_,'_,C,G,R,H>,ctx:usize)->(ok:bool)
    requires old(app).valid(),old(app).seats().len()==1,
    ensures final(app).valid(),final(app).request_bindings()==old(app).request_bindings(),
        ok ==> ({
            let w=final(app).seats()[0].account()->Active_0;
            &&& final(app).seats()[0].account() is Active
            &&& w.grant()==Some(final(app).log()) && w.order().ep().context==ctx
        }),
{
    let Some((header,body))=request_frame(app) else{return false;};
    if !feed(app,ctx,header) || !feed(app,ctx,body) {return false;}
    assert(app.request_bindings().len()==app.seats().len());
    assert(old(app).request_bindings().len()==1);
    dispatch(app,ctx)
}

fn request_frame<C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:&mut App<'_,'_,C,G,R,H>)->(out:Option<(Vec<u8>,Vec<u8>)>)
    requires old(app).valid(),
    ensures final(app).valid(),final(app).request_bindings()==old(app).request_bindings(),
{
    let h=app.progress(0,Output::Request,4);
    if h.len()!=4 || !app.returned(0,Output::Request,true) {return None;}
    let n=confined_boundary::offer::read_word(&h,0) as usize;
    if n<25 || n>61466 {return None;}
    let body=app.progress(0,Output::Request,n);
    if body.len()!=n || !app.returned(0,Output::Request,true) || !app.returned(0,Output::Request,true) {return None;}
    Some((h,body))
}

fn dispatch<C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:&mut App<'_,'_,C,G,R,H>,ctx:usize)->(ok:bool)
    requires old(app).valid(),old(app).seats().len()==1,
    ensures final(app).valid(),final(app).request_bindings()==old(app).request_bindings(),
        ok ==> ({
            let w=final(app).seats()[0].account()->Active_0;
            &&& final(app).seats()[0].account() is Active
            &&& w.grant()==Some(final(app).log()) && w.order().ep().context==ctx
        }),
{
    let ok=matches!(app.dispatch_read(Place::Server(ctx)),ReadEnd::Packet(Outcome::Granted));
    assert(app.request_bindings().len()==app.seats().len());
    assert(old(app).request_bindings().len()==old(app).seats().len());
    ok
}
}
