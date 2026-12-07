//! Keep the originating read until the private recipient's actual receipt-gated completion.
use crate::retained_request::{Origin,retained};
use confined_boundary::client::Primitives;
use issued_outputs::RawPort;
use owned_application::{self as real,Outcome,Sessions,selected_producer::Selected};
use real::borrowed_ideal_receipt::late_private_port::Deferred;
use run_custody::ApplicationRoute;
use vstd::prelude::*;

verus! {

pub fn prepare<'p,'a,'b,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,const U:u32>(
    app:&mut Sessions<'p,C,G,R,Selected<'a,X,F>,Deferred<'b>>,socket:usize,Ghost(o):Ghost<Origin<U>>,
)->(did:bool)
    requires old(app).valid(),retained(old(app),o),o.read.socket==socket,crate::budget::table_bound(),
    ensures final(app).valid(),retained(final(app),o),did==old(app).response_due(socket),
        !did ==> *final(app)==*old(app),
        did ==> ({
            let p=final(app).pending(socket).unwrap();
            &&& final(app).pending(socket).is_some() && p.valid(o.order.request(),o.order.ep().response)
            &&& p.bytes().skip(10).len()<=144*(U as nat)
        }),
{
    let did=app.prepare_response(socket);
    proof {
        if did {
            assert(old(app).seats()[socket as int].request_binding().2==Some(o.order));
            assert(app.seats()[socket as int].valid::<C>(app.log()));
            crate::application::selected_record(app.pending(socket).unwrap(),o.order.request(),o.order.ep().response,U as nat);
        }
    }
    did
}

/// The source game retains the private read even if submission is disabled,
/// withheld or refused. A published record comes from the previously parked call.
pub fn submit<'p,'a,'b,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,const U:u32>(
    app:&mut Sessions<'p,C,G,R,Selected<'a,X,F>,Deferred<'b>>,socket:usize,enabled:bool,Ghost(o):Ghost<Origin<U>>,
)->(out:(Option<Outcome>,Ghost<Origin<U>>))
    requires old(app).valid(),retained(old(app),o),o.read.socket==socket,old(app).pending(socket).is_some(),
    ensures final(app).valid(),out.0.is_some()==enabled,retained(final(app),out.1@),
        out.1@.read==o.read && out.1@.order.cut()==o.order.cut()
            && out.1@.order.ciphertext()==o.order.ciphertext() && out.1@.order.request()==o.order.request(),
        !enabled ==> *final(app)==*old(app),
        out.0==Some(Outcome::Published) ==> ({
            let w=final(app).seats()[socket as int].account()->Active_0;
            &&& w.response().is_some() && w.response().unwrap().produced()==old(app).pending(socket).unwrap()
        }),
{
    let result=app.submit_prepared_real(enabled,socket);
    let ghost s=app.seats()[socket as int];
    let ghost w=s.account()->Active_0;
    proof {
        assert(old(app).seats()[socket as int].request_binding().2==Some(o.order));
        assert(s.valid::<C>(app.log()));
        assert(old(app).seats()[socket as int].valid::<C>(old(app).log()));
        assert(s.port().socket()==old(app).seats()[socket as int].port().socket());
    }
    (result,Ghost(Origin{read:o.read,order:w.order()}))
}

/// An early or differently addressed poll leaves this request live. Only a
/// completed receipt write on its own socket consumes the retained witness.
pub fn complete<'p,'a,'b,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,const U:u32>(
    app:&mut Sessions<'p,C,G,R,Selected<'a,X,F>,Deferred<'b>>,poll:usize,Ghost(o):Ghost<Origin<U>>,
)->(out:(bool,Ghost<Option<real::PrivateResult<Selected<'a,X,F>>>>))
    requires old(app).valid(),retained(old(app),o),crate::budget::table_bound(),
    ensures final(app).valid(),out.0==out.1@.is_some(),
        out.0==(poll<old(app).seats().len() && (old(app).seats()[poll as int].account() matches real::Account::Active(w)
            && (w.receipt_write() matches Some(writer) && writer.part()==real::owned_records::Part::Done))),
        (!out.0 || poll!=o.read.socket) ==> retained(final(app),o),
        poll==o.read.socket && out.0 ==> ({
            let v=out.1@.unwrap();let p=v.response().produced();
            let prior=old(app).seats()[poll as int].port();
            let seat=final(app).seats()[poll as int];
            &&& seat.account() is Ended && seat.port().socket()==o.read.home
            &&& v.order()==o.order && v.valid::<C>() && v.order().request().skip(9)==o.read.cut.record().unwrap()
            &&& v.receipt().digest()==C::digest(v.response().ciphertext())
            &&& v.flush().part()==real::owned_records::Part::Done
            &&& v.flush().wire()==confined_boundary::effects::frame(v.receipt().digest()@)
            &&& p.valid(o.order.request(),o.read.endpoint.response) && p.bytes().skip(10).len()<=144*(U as nat)
            &&& seat.port().values()==prior.values().push(p.bytes())
        }),
{
    let (ok,Ghost(v))=app.complete(poll);
    proof {
        if poll==o.read.socket && ok {
            assert(old(app).seats()[poll as int].request_binding().2==Some(o.order));
            let value=v.unwrap();
            crate::application::selected_record(value.response().produced(),o.order.request(),o.read.endpoint.response,U as nat);
        }
    }
    (ok,Ghost(v))
}

}
