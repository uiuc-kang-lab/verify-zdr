//! One returned wire command followed by an independently enabled activation
//! of the actual private port installed on the selected V2 socket.
use vstd::prelude::*;
use owned_application::{Sessions, Checkpoint, PrivatePort, PrivateResult, owned_records::Part};
use confined_boundary::client;
use issued_outputs::RawPort;
use run_custody::ApplicationRoute;
use mixed_receipt::{Host, Return};
#[cfg(verus_keep_ghost)]
use joint_environment::{PrivateReply, Reply};

verus! {
pub open spec fn replies<H:Checkpoint>(value:Option<PrivateResult<H>>)->Seq<PrivateReply>{
    match value{
        Some(v)=>seq![PrivateReply{address:(v.order().ep().attempt,v.order().ep().context),
            reply:Reply::Record(v.response().produced().bytes())}],
        None=>Seq::empty(),
    }
}
pub open spec fn flushed(r:Option<Return>)->bool{
    r matches Some(Return::Flush{raw:Ok(()),..})
}
pub open spec fn ready<'p,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>>(
    app:Sessions<'p,C,N,R,H,P>,s:usize)->bool
{
    app.receipt_writer(s) matches Some(w) && w.part()==Part::Done
}

/// Raw errno and transferred bytes are returned to the caller of the writer.
/// Only the installed private port receives the response. The returned proof
/// records that private call independently of the scheduling status boolean.
pub fn step<'p,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>,T:Host>(
    app:&mut Sessions<'p,C,N,R,H,P>,socket:usize,io:&mut T,want_wire:bool,want_private:bool)
    ->(out:(Option<Return>,bool,Ghost<Option<PrivateResult<H>>>))
    requires old(app).valid(),
    ensures final(app).valid(), final(app).log()==old(app).log(),
        want_wire ==> mixed_receipt::observed(*old(io),*final(io),socket,old(app).receipt_window(socket),out.0),
        !want_wire ==> out.0.is_none() && *final(io)==*old(io),
        out.0.is_some()==(want_wire && super::callable_receipt(old(app).receipt_window(socket))),
        final(io).events().len()==old(io).events().len()+if out.0.is_some(){1int}else{0int},
        out.1==out.2@.is_some(),
        out.1==(want_private && (ready(*old(app),socket) || flushed(out.0))),
        !want_wire && !want_private ==> *final(app)==*old(app),
        socket>=old(app).seats().len() ==> out.0.is_none() && !out.1 && final(app).seats()==old(app).seats(),
        !out.1 && socket<old(app).seats().len() ==> final(app).seats()[socket as int].port()==old(app).seats()[socket as int].port(),
        !out.1 && old(app).receipt_window(socket).is_none() ==> final(app).seats()==old(app).seats(),
        out.1 ==> !ready(*final(app),socket),
        out.2@ matches Some(v) ==> ({
            let p=old(app).seats()[socket as int].port();let n=final(app).seats()[socket as int];
            &&& socket<old(app).seats().len() && socket<final(app).seats().len() && v.valid::<C>() && v.receipt().cut().is_prefix_of(final(app).log())
            &&& v.order().socket()==socket && v.order().home()==p.address() && v.order().home()==n.port().address() && n.account() is Ended
            &&& p.completed(&n.port(),v) && n.port().delivered()==p.delivered().push(v.response().produced().bytes())
            &&& n.port().submitted()==p.submitted()
        }),
{
    let ghost before=*app;
    let raw=if want_wire { mixed_receipt::v2(app,socket,io) }else{ None };
    let ghost mid=*app;
    proof {
        if want_wire {
            super::available_return(*old(io),*io,socket,before.receipt_window(socket),raw);
            match raw {
                Some(Return::Write{..})=>{
                    assert(raw.unwrap().exact(socket,before.receipt_window(socket)));
                    assert(before.receipt_window(socket).is_some());
                    assert(!ready(before,socket));
                    assert(!ready(mid,socket));
                },
                Some(Return::Flush{raw:result,..})=>{
                    assert(!ready(before,socket));
                    assert(ready(mid,socket)==result.is_ok());
                },
                None=>{
                    if before.receipt_window(socket).is_none(){assert(mid==before);}
                    else{
                        assert(before.receipt_window(socket)==Some((false,Seq::empty())));
                        assert(!ready(before,socket));
                        assert(!ready(mid,socket));
                    }
                },
            }
        }
        assert(ready(mid,socket)==(ready(before,socket)||flushed(raw)));
    }
    let (done,value)=if want_private { app.complete(socket) }else{ (false,Ghost(None)) };
    (raw,done,value)
}
}
