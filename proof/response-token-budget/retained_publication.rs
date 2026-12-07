//! Prepare the addressed retained request once and submit its parked response once.
use crate::{interval_policy as ip,mixed_sizing as mixed,retained_request::{self,Origin},source_publication as raw};
use confined_boundary::client::Primitives;
use issued_outputs::RawPort;
use owned_application::{self as real,borrowed_ideal_receipt::late_private_port::Deferred,selected_producer::Selected};
use run_custody::ApplicationRoute;
use vstd::prelude::*;

verus! {

pub fn recorded<'p,'a,'b,E:mixed::Environment,H:mixed::MixedHost,C:Primitives,G:RawPort,R:ApplicationRoute,
    X:Primitives,F:FnMut()->bool>(
    env:&E,driver:&mut mixed::Driver<H>,app:&mut real::Sessions<'p,C,G,R,Selected<'a,X,F>,Deferred<'b>>,
    journal:&mut real::response_cut_observer::Journal<Selected<'a,X,F>>,deadlines:&mut real::Deadlines,
    socket:usize,Ghost(origin):Ghost<Origin<2>>,
)->(out:Option<(Option<(mixed::Issued<E::U,H::A>,mixed::Status)>,
    Ghost<Option<raw::Record<'p,'a,C,G,R,X,F,Deferred<'b>,E::U,H::AView>>>)>)
    requires old(driver).valid(),env.full()==old(driver).full(),old(app).valid(),old(journal).valid::<C>(),crate::budget::table_bound(),
        retained_request::retained(old(app),origin),origin.read.socket==socket,origin.order.ep().response==61440,
        mixed::next(env,old(driver)) matches Some(mixed::Move::At(mixed::Action::Submit(s,_,4))) && s==socket,
    ensures final(app).valid(),final(journal).valid::<C>(),final(driver).valid(),
        out.is_some()==old(app).response_due(socket),
        out.is_none() ==> (*final(app)==*old(app) && *final(journal)==*old(journal)
            && *final(driver)==*old(driver) && *final(deadlines)==*old(deadlines)),
        out matches Some((issued,step)) ==> (step@.is_some() && issued matches Some((_,mixed::Status::Returned(..)))),
        out matches Some((issued,step)) ==> (step@ matches Some(e) ==> ({
            let prepared=e.key.0.0;let w=prepared.seats()[socket as int].account()->Active_0;
            let held=prepared.pending(socket).unwrap();let c=final(journal).rows().last();
            &&& issued.unwrap().1 matches mixed::Status::Returned(r,b) && e.row().public.1==mixed::value(r) && b==c.reply.is_some()
            &&& prepared.preparation(old(app),socket,true) && w.order()==origin.order
            &&& prepared.pending(socket).is_some() && held.valid(origin.order.request(),61440)
            &&& held.bytes().skip(10).len()<=288 && held.bytes().len()==10+held.bytes().skip(10).len()
            &&& e.key.0.1==*old(journal) && e.key.0.2==*old(deadlines)
            &&& e.result.0==(*final(app),*final(journal),*final(deadlines))
            &&& (env.law())(old(driver).full())==Some((e.key.1,e.signal))
            &&& (H::rule(old(driver).config()))(joint_environment::host_history(old(driver).full()),e.signal)==e.key.2
            &&& e.key.2==mixed::Move::At(e.row().public.0)
            &&& e.row().public.0 matches mixed::Action::Submit(s,_,4) && s==socket
            &&& final(driver).full()==old(driver).full().push(e.row())
            &&& final(journal).rows()==old(journal).rows().push(c) && c.socket==socket && c.count==Some(4usize)
            &&& c.registered(final(driver).registrations().last()) && e.row().private==mixed::source_private(c)
            &&& e.row().public.1==mixed::Value::Bytes(c.bytes) && c.initial_header()==raw::raw_length(e,socket).is_some()
            &&& match raw::raw_length(e,socket) {
                Some(n)=>26<=n<=314 && n==held.bytes().len()+16 && c.bytes==ip::prefix((n-26) as u32,4),
                None=>c.bytes==Seq::<u8>::empty(),
            }
        })),
{
    if !app.prepare_response(socket) {return None;}
    proof {
        assert(old(app).seats()[socket as int].request_binding().2==Some(origin.order));
        assert(app.seats()[socket as int].account()->Active_0.order()==origin.order);
        crate::application::selected_record(app.pending(socket).unwrap(),origin.order.request(),61440,2);
        assert(app.pending(socket).unwrap().bytes().len()>=10);
    }
    Some(raw::recorded(env,driver,app,journal,deadlines))
}
}
