//! Identify the raw game reply that actually published a parked source response.
use crate::interval_policy as ip;
use confined_boundary::client::Primitives;
use issued_outputs::RawPort;
#[cfg(verus_keep_ghost)]
use issued_outputs::{issued_public,Reply};
use owned_application as real;
use run_custody::ApplicationRoute;
#[cfg(verus_keep_ghost)]
use run_custody::Exchange;
#[cfg(verus_keep_ghost)]
use query_driver::{Call,Input};
#[cfg(verus_keep_ghost)]
use wire_origin::Log;
use crate::mixed_sizing::{self as mixed,Action,Move,Value};
use real::selected_producer::Selected;
use vstd::prelude::*;

verus! {

/// The application's issue log uses the hub's context index. The raw event
/// uses the issued game's address for the same call.
pub open spec fn addressed(row:Exchange,context:usize,operand:Seq<u8>)->bool {
    &&& row.0.port==Input::ResponderSend
    &&& row.0.address==issued_inputs::replica(Call{channel:Input::ResponderSend,context,session:0})
    &&& row.0.value==issued_inputs::Value::Send(operand,false,0)
}

pub open spec fn valid_response(row:Exchange,operand:Seq<u8>)->bool {
    match row.1 {
        Some(Reply::Response(n,ct,frame))=>issued_outputs::ciphertext(n,ct@,frame@,operand),
        _=>false,
    }
}

/// Index from the start of this invocation. A prior reply in the same log
/// cannot be credited again when the current invocation issues no call.
pub open spec fn appended(before:Log,after:Seq<Exchange>)->Option<Exchange> {
    if before.len()<after.len(){Some(after[before.len() as int])}else{None}
}

pub open spec fn sent(row:Option<Exchange>,context:usize,operand:Seq<u8>)->bool {
    row matches Some(x) && addressed(x,context,operand) && valid_response(x,operand)
}

pub proof fn raw_origin<'p,C:Primitives,G:RawPort,R:ApplicationRoute,H:real::Checkpoint,P:real::PrivatePort<H>>(
    after:&real::Sessions<'p,C,G,R,H,P>,before:Log,context:usize,operand:Seq<u8>)
    requires after.valid(),before.is_prefix_of(after.log()),after.log().len()<=before.len()+1,
        after.log().len()>before.len() ==> ({
            let row=after.log().last();
            &&& row.0==Call{channel:Input::ResponderSend,context,session:0}
            &&& row.1 matches wire_origin::Payload::Response(v,false) && v@==operand
        }),
    ensures ({
        let issued=appended(before,after.raw());
        &&& after.raw().len()==after.log().len()
        &&& issued.is_some()==(after.log().len()>before.len())
        &&& issued matches Some(x) ==> addressed(x,context,operand)
        &&& sent(issued,context,operand)==(after.log().len()>before.len() && after.log().last().2 is Cipher)
        &&& issued matches Some(x) ==> ((after.log().last().2 is Quiet)==x.1.is_none())
        &&& issued matches Some(x) ==> ((after.log().last().2 is Fault)==(x.1.is_some() && !valid_response(x,operand)))
    }),
{
    issued_public::history(&after.hub().clients().run().relay());
    if before.len()<after.log().len() {
        let i=before.len() as int;let x=after.raw()[i];let r=after.log()[i];
        assert(r==after.log().last());
        assert(x.0.port==r.0.channel && x.0.value==issued_inputs::tuple(r.1));
        assert(issued_outputs::view(r.2)==issued_outputs::interpret(x.0,x.1).0);
        if x.1 matches Some(Reply::Response(..)) {}
    }
}

/// Number of ciphertext bytes whose intact frame was returned by the issued
/// responder. Invalid replies have no published length, even if they contain
/// a byte string of the requested size.
pub open spec fn published_length(x:Option<Exchange>,ctx:usize,msg:Seq<u8>)->Option<nat> {
    if sent(x,ctx,msg) {Some(x.unwrap().1.unwrap()->Response_1@.len())}else{None}
}

pub proof fn returned_header<'p,C:Primitives,G:RawPort,R:ApplicationRoute,H:real::Checkpoint,P:real::PrivatePort<H>>(
    after:&real::Sessions<'p,C,G,R,H,P>,before:Log,context:usize,msg:Seq<u8>,body:u32,bytes:Seq<u8>,published:bool)
    requires after.valid(),before.is_prefix_of(after.log()),after.log().len()<=before.len()+1,
        after.log().len()>before.len() ==> ({
            let row=after.log().last();
            &&& row.0==Call{channel:Input::ResponderSend,context,session:0}
            &&& row.1 matches wire_origin::Payload::Response(v,false) && v@==msg
        }),
        published==(before.len()<after.log().len() && after.log().last().2 is Cipher),
        msg.len()==10+body,body<=61440,
        bytes==if published {ip::prefix(body,4)} else {Seq::empty()},
    ensures ({
        let x=appended(before,after.raw());let length=published_length(x,context,msg);
        &&& published==length.is_some()
        &&& length matches Some(n) ==> (n==body+26 && bytes==x.unwrap().1.unwrap()->Response_2@.take(4))
        &&& (bytes==ip::prefix(6,4))==(length==Some(32nat))
    }),
{
    raw_origin(after,before,context,msg);
    let x=appended(before,after.raw());
    if published {
        let reply=x.unwrap().1.unwrap();let ct=reply->Response_1@;let frame=reply->Response_2@;
        assert(issued_outputs::wraps(frame,ct) && ct.len()==msg.len()+16);
        issued_public::canonical(frame);
        assert(frame==confined_boundary::effects::frame(ct));
        assert(frame.take(4) =~= crate::full_record::header(body));
    }
    assert(ip::prefix(6,4).len()==4);
    ip::prefix_class(body,6,4);
}

pub type Record<'p,'a,C,G,R,X,F,P,U,A>=mixed::Transition<mixed::SourceState<'p,'a,C,G,R,X,F,P>,(),U,A>;

/// Read the currently issued exchange from the successor, using only the
/// addressed parked operand and the prior log length. A reply to an earlier
/// call at the same context is excluded.
pub open spec fn raw_length<'p,'a,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,
    P:real::PrivatePort<Selected<'a,X,F>>,U,A>(e:Record<'p,'a,C,G,R,X,F,P,U,A>,s:usize)->Option<nat>
{
    let before=e.key.0.0;let after=e.result.0.0;
    if s<before.seats().len() && before.pending(s).is_some() {
        let ctx=before.seats()[s as int].account()->Active_0.order().ep().context;
        published_length(appended(before.log(),after.raw()),ctx,before.pending(s).unwrap().bytes())
    } else {None}
}

/// Execute the same mixed dispatcher and attach the raw-length equivalence to
/// its original record. Only the selected four-byte submission is scored.
pub fn recorded<'p,'a,E:mixed::Environment,H:mixed::MixedHost,C:Primitives,G:RawPort,R:ApplicationRoute,
    X:Primitives,F:FnMut()->bool,P:real::PrivatePort<Selected<'a,X,F>>>(
    env:&E,driver:&mut mixed::Driver<H>,app:&mut real::Sessions<'p,C,G,R,Selected<'a,X,F>,P>,
    journal:&mut real::response_cut_observer::Journal<Selected<'a,X,F>>,deadlines:&mut real::Deadlines,
)->(out:(Option<(mixed::Issued<E::U,H::A>,mixed::Status)>,Ghost<Option<Record<'p,'a,C,G,R,X,F,P,E::U,H::AView>>>))
    requires old(driver).valid(),env.full()==old(driver).full(),old(app).valid(),old(journal).valid::<C>(),crate::budget::table_bound(),
        mixed::next(env,old(driver)) matches Some(Move::At(Action::Submit(s,_,k))) ==> ({
            &&& old(app).pending(s).is_some() && 0<k<=4
            &&& old(app).seats()[s as int].account()->Active_0.order().ep().response==61440
        }),
    ensures final(app).valid(),final(journal).valid::<C>(),final(driver).valid(),
        out.1@.is_some()==(out.0 matches Some((_,mixed::Status::Returned(..)))),
        out.1@.is_some()==(mixed::next(env,old(driver)) matches Some(Move::At(_))),
        out.1@ matches Some(e) ==> ({
            &&& out.0.unwrap().1 matches mixed::Status::Returned(r,b) && e.row().public.1==mixed::value(r)
                && b==final(journal).rows().last().reply.is_some()
            &&& e.key.0==(*old(app),*old(journal),*old(deadlines))
            &&& e.result.0==(*final(app),*final(journal),*final(deadlines))
            &&& (env.law())(old(driver).full())==Some((e.key.1,e.signal))
            &&& (H::rule(old(driver).config()))(joint_environment::host_history(old(driver).full()),e.signal)==e.key.2
            &&& e.key.2==Move::At(e.row().public.0)
            &&& final(driver).full()==old(driver).full().push(e.row())
            &&& e.row().public.0 matches Action::Submit(s,_,4) ==> ({
                let c=final(journal).rows().last();let msg=old(app).pending(s).unwrap().bytes();
                &&& final(journal).rows()==old(journal).rows().push(c) && c.socket==s && c.count==Some(4usize)
                &&& c.registered(final(driver).registrations().last()) && e.row().private==mixed::source_private(c)
                &&& e.row().public.1==Value::Bytes(c.bytes)
                &&& c.initial_header()==raw_length(e,s).is_some()
                &&& raw_length(e,s) matches Some(n) ==> (n==msg.len()+16 && c.bytes==ip::prefix((msg.len()-10) as u32,4))
                &&& !c.initial_header() ==> c.bytes==Seq::<u8>::empty()
                &&& (e.row().public.1==Value::Bytes(ip::prefix(6,4)))==(raw_length(e,s)==Some(32nat))
            })
        }),
{
    let out=mixed::source_recorded_unit(env,driver,app,journal,deadlines);
    proof {
        if let Some(e)=out.1@ {
            if let Action::Submit(s,on,4)=e.row().public.0 {
                let c=journal.rows().last();
                let t=choose|t:ip::Source<Selected<'a,X,F>>| #[trigger] t.cut()==c
                    && t.origin(old(app).log(),app.log(),on)
                    && t.order()==old(app).seats()[s as int].account()->Active_0.order()
                    && t.record()==old(app).pending(s).unwrap() && t.valid::<C>(s,256,61440,4);
                let msg=t.record().bytes();let ctx=t.order().ep().context;
                assert(t.record().valid(t.order().request(),61440));
                assert(10<=msg.len()<=61450);
                assert(old(app).pending(s).is_some());
                returned_header(app,old(app).log(),ctx,msg,t.body(),c.bytes,c.initial_header());
            }
        }
    }
    out
}
}
