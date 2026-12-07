//! One private input turn immediately followed by a send on the same seat.
use super::admission::{self, BudgetReader, ReturnedRead};
use confined_boundary::{client::Primitives, prompt::Source};
use issued_outputs::RawPort;
use owned_application::{Checkpoint, Order, Outcome, Sessions};
use owned_application::borrowed_ideal_receipt::late_private_port::{self as late, Deferred, PromptResult};
#[cfg(verus_keep_ghost)]
use owned_application::{Account, borrowed_ideal_receipt::late_private_port::{InputState, PromptSource}};
use run_custody::ApplicationRoute;
use vstd::prelude::*;

verus! {

/// All endpoint fields are fixed by one connected socket's approval and final flight.
pub proof fn unique_endpoint<'p,'b,C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:Sessions<'p,C,G,R,H,Deferred<'b>>, socket:usize, a:client_stream::Endpoint, b:client_stream::Endpoint,
)
    requires late::authenticated(app,socket,a), late::authenticated(app,socket,b),
    ensures a==b,
{
    assert(a.second@ =~= b.second@);
    assert(a.second =~= b.second);
}

/// The private scheduler receives the original prompt and send results.
/// The private proof values distinguish a fresh read from a previously ready seat.
pub fn prompt_and_send<'p,'b,C:Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,S:Source,const U:u32>(
    app:&mut Sessions<'p,C,G,R,H,Deferred<'b>>,
    socket:usize,
    source:&mut BudgetReader<S,U>,
)->(out:(PromptResult,Outcome,Ghost<Option<ReturnedRead<U>>>,Ghost<Option<Order>>))
    requires old(app).valid(),
    ensures
        final(app).valid(),
        final(app).seats().len()==old(app).seats().len(),
        forall|i:int| 0<=i<old(app).seats().len() && i!=socket ==>
            #[trigger] final(app).seats()[i]==old(app).seats()[i],
        (out.0==PromptResult::Waiting)==(socket>=old(app).seats().len() ||
            old(app).hub().slots()[socket as int].view().phase!=client_stream_io::Phase::Connected),
        (out.0==PromptResult::Already)==(socket<old(app).seats().len()
            && old(app).hub().slots()[socket as int].view().phase==client_stream_io::Phase::Connected
            && old(app).seats()[socket as int].port().state()!=InputState::Waiting),
        out.2@.is_none()==matches!(out.0,PromptResult::Waiting|PromptResult::Already),
        out.2@.is_none() ==> *final(source)==*old(source),
        socket>=old(app).seats().len() ==> out.1==Outcome::Waiting && final(app).seats()==old(app).seats(),
        matches!(out.0,PromptResult::Stopped|PromptResult::Oversize) ==> out.1==Outcome::Refused,
        socket<old(app).seats().len() && out.2@.is_none() ==> ({
            let before=old(app).seats()[socket as int].port();
            let after=final(app).seats()[socket as int].port();
            &&& before.state()==after.state() && before.body()==after.body()
            &&& before.state()==InputState::Waiting ==> out.1==Outcome::Waiting
            &&& matches!(before.state(),InputState::Stopped|InputState::Oversize) ==> out.1==Outcome::Refused
        }),
        out.3@.is_some()==(out.1==Outcome::Published),
        out.3@ matches Some(order) ==> ({
            let seat=final(app).seats()[socket as int];
            &&& socket<final(app).seats().len() && seat.account() is Active
            &&& order==seat.account()->Active_0.order() && order.valid()
            &&& order.socket()==socket && order.home()==seat.home() && order.home()==seat.port().socket()
            &&& late::authenticated(*final(app),socket,order.ep())
            &&& order.id()==late::zero() && seat.port().read_once() && seat.port().state()==InputState::Ready
            &&& seat.port().body().is_some()
            &&& order.request()==seq![1u8]+late::zero()@+seat.port().body().unwrap()
            &&& order.cut().is_prefix_of(final(app).log())
            &&& out.2@.is_none() ==> order.request().skip(9)==old(app).seats()[socket as int].port().body().unwrap()
        }),
        out.2@ matches Some(w) ==> ({
            let s=*final(source);
            let seat=final(app).seats()[socket as int];
            &&& w.socket==socket && w.home==old(app).seats()[socket as int].home()
            &&& late::authenticated(*old(app),socket,w.endpoint)
            &&& s.events().len()==w.ordinal+1 && w.ordinal==old(source).events().len()
            &&& w.cut==s.events().last() && w.cut.record()==seat.port().body()
            &&& s.traces().len()==s.events().len() && cli_input::prompt_read_cuts::matches_cut(s.traces().last(),w.cut)
            &&& final(source).returns()==old(source).returns().push(w.cut.record())
            &&& w.cut.tokens==s.tokens() && admission::admits(U,w.cut.tokens)
            &&& (out.0==PromptResult::Ready)==(seat.port().state()==InputState::Ready)
            &&& (out.0==PromptResult::Oversize)==(seat.port().state()==InputState::Oversize)
            &&& (out.0==PromptResult::Stopped)==(seat.port().state()==InputState::Stopped)
            &&& (out.0==PromptResult::Stopped)==w.cut.record().is_none()
            &&& w.cut.record() matches Some(body) ==> ({
                &&& (out.0==PromptResult::Ready)==(body.len()<=w.endpoint.request)
                &&& (out.0==PromptResult::Oversize)==(body.len()>w.endpoint.request)
                &&& confined_boundary::records::inference_request_valid(body,cli_input::MAX_INPUT,U)
                &&& confined_boundary::records::token_count(body)==w.cut.tokens && w.cut.tokens<=U
            })
            &&& out.3@ matches Some(order) ==> ({
                &&& late::authenticated(*old(app),socket,order.ep()) ==> order.ep()==w.endpoint
                &&& out.0==PromptResult::Ready && w.cut.record().is_some()
                &&& w.home==order.home() && w.socket==order.socket()
                &&& order.request()==seq![1u8]+late::zero()@+w.cut.record().unwrap()
                &&& order.request().skip(9)==w.cut.record().unwrap()
            })
        }),
{
    let (read,Ghost(witness))=admission::prompt(app,socket,source);
    let ghost prompted=*app;
    let result=late::send(app,socket);
    let ghost published=if result==Outcome::Published {
        Some(app.seats()[socket as int].account()->Active_0.order())
    } else { None };
    proof {
        if let Some(w)=witness {
            if let Some(b)=w.cut.record() {
                crate::client::returned_body(w.cut,b,U);
            }
        }
        if let Some(order)=published {
            let seat=app.seats()[socket as int];
            let work=seat.account()->Active_0;
            assert(seat.valid::<C>(app.log()));
            assert(work.valid::<C>());
            app.active_order_handshake(socket);
            assert(order.cut().is_prefix_of(work.cut()));
            assert(order.cut().is_prefix_of(app.log()));
            if let Some(w)=witness {
                if late::authenticated(*old(app),socket,order.ep()) {
                    unique_endpoint(*old(app),socket,w.endpoint,order.ep());
                }
            }
            let body=prompted.seats()[socket as int].port().body().unwrap();
            assert(order.request().skip(9) =~= body);
        }
    }
    (read,result,Ghost(witness),Ghost(published))
}
}
