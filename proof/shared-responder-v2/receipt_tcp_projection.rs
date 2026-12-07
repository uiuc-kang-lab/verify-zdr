//! Returned TCP sends and independently scheduled local completion of the selected receipt writers.
use super::{original_recipient::Writers, v2_recipient, *};
use application_scheduler::{PrivateResponse, application_lane::Side};
use mixed_receipt::{HostCall, RawWrite};
use application_scheduler::{Position, application_lane::Stage, application_frame::{Phase,Transfer as LegacyTransfer}, Outcome, Event as WireEvent};
use owned_application::Output;
use owned_application::{PrivatePort, PrivateResult, owned_records::Part};
use owned_application::borrowed_ideal_receipt::retry_private_port::LegacyStep;

verus! {
pub type Call = (usize, usize, RawWrite);

// The network transcript contains completed calls. A synchronous call that has
// not returned is separately represented by the entry observer.
pub trait SendPort {
    spec fn calls(&self) -> Seq<Call>;
    open spec fn allows(&self, call:Call) -> bool { true }
    fn send(&mut self, address: usize, offered: usize) -> (r: RawWrite)
        requires offered > 0,
        ensures old(self).allows((address,offered,r)), r matches RawWrite::Bytes(n) ==> n <= offered,
            final(self).calls() == old(self).calls().push((address, offered, r));
}

#[derive(Debug)]
pub struct Transfer {
    pub address: usize,
    pub offered: usize,
    pub raw: RawWrite,
    pub bytes: Vec<u8>,
}
impl Transfer {
    pub open spec fn call(&self) -> Call { (self.address, self.offered, self.raw) }

    pub open spec fn exact(&self, label: usize, window: Option<(bool, Seq<u8>)>) -> bool {
        &&& self.address == label && self.offered > 0
        &&& window matches Some((false, tail)) && tail.len() == self.offered && match self.raw {
            RawWrite::Bytes(n) => n <= self.offered && self.bytes@ == tail.take(n as int),
            RawWrite::Error(_) => self.bytes.len() == 0,
        }
    }
}
pub open spec fn offered(window: Option<(bool, Seq<u8>)>) -> Option<usize> {
    match window {
        Some((false, tail)) if 0 < tail.len() => Some(tail.len() as usize),
        _ => None,
    }
}
pub open spec fn sent(before: Seq<Call>, after: Seq<Call>, label: usize,
                      window: Option<(bool, Seq<u8>)>, transfer: Option<Transfer>) -> bool {
    &&& transfer.is_some() == offered(window).is_some()
    &&& match transfer {
        Some(t) => t.exact(label, window) && after == before.push(t.call()),
        None => after == before,
    }
}
fn positive(o: Option<(bool, usize)>) -> (v: Option<usize>)
    ensures v == match o { Some((false, n)) if n > 0 => Some(n), _ => None },
{
    match o { Some((false, n)) if n > 0 => Some(n), _ => None }
}

// This host is only passed to the disabled wire branch of the existing private
// poll. Its log must be empty when that call returns.
struct Disabled { events: Ghost<Seq<HostCall>> }
impl Host for Disabled {
    closed spec fn events(&self) -> Seq<HostCall> { self.events@ }
    fn write(&mut self, address:usize, n:usize) -> (r:RawWrite) {
        proof { self.events=Ghost(self.events@.push(HostCall::Write(address,n,RawWrite::Bytes(0)))); }
        RawWrite::Bytes(0)
    }
    fn flush(&mut self,address:usize) -> (r:Result<(),i32>) {
        proof { self.events=Ghost(self.events@.push(HostCall::Flush(address,Ok(())))); }
        Ok(())
    }
}

pub fn v2_offer<'p,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>>(
    app: &Sessions<'p,C,N,R,H,P>, label: usize,
) -> (n: Option<usize>)
    requires app.valid(), ensures n == offered(app.receipt_window(label)),
        n matches Some(k) ==> k>0 && k==app.receipt_window(label).unwrap().1.len(),
{
    positive(app.receipt_offer(label))
}
// The original API loans its public wire through a mutable borrow. Closing it
// without an event returns exactly the conversation store that was borrowed.
fn probe<'b,G:TrafficOracle,P:PublicProjection,D:Digest,X:Primitives,A:Handler>(
    w: &Writers<'b>, l: &mut Ledger<'b,G,P,D,X,A>, label: usize,
) -> (o: Option<(bool,usize)>) where G::Reply:SecondReply,
    requires w.valid(), old(l).valid(),
    ensures final(l).valid(), final(l).base().view() == old(l).base().view(), final(l).log() == old(l).log(),
        o == match w.window(old(l),label) { Some((b,s)) => Some((b,s.len() as usize)), None => None },
        o matches Some((_,n)) ==> w.window(old(l),label).unwrap().1.len() == n,
{
    let Some(active) = w.registered(label) else { return None; };
    if !l.owns_receipt(&active.service) { return None; }
    let a = l.public(active.wire);
    let o = a.receipt_offer();
    a.close_without_event();
    o
}
pub fn original_offer<'b,G:TrafficOracle,P:PublicProjection,D:Digest,X:Primitives,A:Handler>(
    w: &Writers<'b>, l: &mut Ledger<'b,G,P,D,X,A>, label: usize,
) -> (n: Option<usize>) where G::Reply:SecondReply,
    requires w.valid(), old(l).valid(),
    ensures final(l).valid(), final(l).base().view() == old(l).base().view(), final(l).log() == old(l).log(),
        n == offered(w.window(old(l),label)),
        n matches Some(k) ==> k>0 && k==w.window(old(l),label).unwrap().1.len(),
{
    positive(probe(w,l,label))
}

pub fn v2_wire<'p,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>,T:SendPort>(
    app: &mut Sessions<'p,C,N,R,H,P>, label: usize, port: &mut T,
) -> (out: Option<Transfer>)
    requires old(app).valid(),
    ensures final(app).valid(), final(app).log() == old(app).log(),
        sent(old(port).calls(),final(port).calls(),label,old(app).receipt_window(label),out),
        out matches Some(t) ==> old(port).allows(t.call()),
        out.is_none() ==> *final(app) == *old(app) && *final(port) == *old(port),
        out matches Some(t) ==> ({
            let b=old(app).receipt_writer(label).unwrap(); let a=final(app).receipt_writer(label).unwrap();
            &&& a.wire()==b.wire() && a.cursor()==b.cursor()+t.bytes.len() && a.part()!=Part::Done
            &&& match t.raw {
                RawWrite::Error(4) => a==b,
                RawWrite::Error(_) | RawWrite::Bytes(0) => a.part()==Part::Failed,
                RawWrite::Bytes(k) => a.part()==if k<t.offered { b.part() }
                    else if b.part()==Part::Header { Part::Body }else{ Part::Flush },
            }
        }),
{
    let Some(n) = v2_offer(app,label) else { return None; };
    let ghost previous=app.receipt_writer(label).unwrap();
    let ghost tail=app.receipt_window(label).unwrap().1;
    let raw=port.send(label,n);
    let bytes=match raw {
        RawWrite::Bytes(0) => {app.returned(label,Output::Receipt,false); Vec::new()},
        RawWrite::Bytes(k) => {
            let b=app.progress(label,Output::Receipt,k);
            assert(tail==previous.wire().subrange(previous.cursor() as int,previous.limit()));
            assert(k<=previous.limit()-previous.cursor());
            assert(b@ =~= tail.take(k as int));
            if k==n {app.returned(label,Output::Receipt,true);}
            b
        },
        RawWrite::Error(4) => Vec::new(),
        RawWrite::Error(_) => {app.returned(label,Output::Receipt,false);Vec::new()},
    };
    proof { if raw==RawWrite::Bytes(0){assert(bytes@ =~= tail.take(0));} }
    Some(Transfer{address:label,offered:n,raw,bytes})
}

pub fn original_wire<'b,G:TrafficOracle,P:PublicProjection,D:Digest,X:Primitives,A:Handler,T:SendPort>(
    w: &Writers<'b>, l: &mut Ledger<'b,G,P,D,X,A>, label: usize, port: &mut T,
) -> (out: Option<Transfer>) where G::Reply:SecondReply,
    requires w.valid(), old(l).valid(),
    ensures final(l).valid(), final(l).log() == old(l).log(),
        sent(old(port).calls(),final(port).calls(),label,w.window(old(l),label),out),
        out matches Some(t) ==> old(port).allows(t.call()),
        out.is_none() ==> final(l).base().view()==old(l).base().view() && *final(port)==*old(port),
        out matches Some(t) ==> ({
            let g=w.grant(label).unwrap();let b=old(l).base().view().at(g.seat());let a=final(l).base().view().at(g.seat());
            &&& old(l).base().matches(g) && w.grant(label).is_some()
            &&& final(l).base().view().active(g.seat())
            &&& a.prefix(Side::Client)==b.prefix(Side::Client)+t.bytes@ && a.released()==b.released() && a.pending()==b.pending()
            &&& match t.raw {
                RawWrite::Error(4) => a.position(Side::Client)==b.position(Side::Client),
                RawWrite::Error(_) | RawWrite::Bytes(0) => a.position(Side::Client)==application_scheduler::Position::Application(application_scheduler::application_lane::Stage::Closed),
                RawWrite::Bytes(_) => a.position(Side::Client)==Position::Application(
                    if a.prefix(Side::Client).len()==b.receipt_wire().len(){Stage::Flushing(Phase::Receipt)}else{Stage::Writing(Phase::Receipt)}),
            }
        }),
{
    let Some(n) = original_offer(w,l,label) else { return None; };
    let active=w.registered(label).unwrap();
    let raw=port.send(label,n);
    let action=match raw {RawWrite::Bytes(k)=>LegacyTransfer::Progress(k),RawWrite::Error(4)=>LegacyTransfer::Interrupted,
        RawWrite::Error(_)=>LegacyTransfer::Stopped};
    let (r,_) = l.public(active.wire).wire_returned(Side::Client,WireEvent::Write(action));
    let Outcome::Bytes(bytes)=r else{unreachable!()};
    Some(Transfer{address:label,offered:n,raw,bytes})
}

pub open spec fn local_ready(window: Option<(bool,Seq<u8>)>) -> bool {
    window == Some((true,Seq::empty()))
}
// A lower progress client can leave an exhausted header/body awaiting its
// write_all return. This CPU step retires it too, with zero network calls.
pub fn v2_local<'p,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>>(
    app: &mut Sessions<'p,C,N,R,H,P>, label: usize,
) -> (done:bool)
    requires old(app).valid(),
    ensures final(app).valid(),final(app).log()==old(app).log(),
        done == local_ready(old(app).receipt_window(label)),
        done ==> ({let b=old(app).receipt_writer(label).unwrap();let a=final(app).receipt_writer(label).unwrap();
            b.part()==Part::Flush && a.part()==Part::Done && a.wire()==b.wire() && a.cursor()==b.cursor() && b.cursor()==b.wire().len()}),
        !done && old(app).receipt_window(label)!=Some((false,Seq::empty())) ==> *final(app)==*old(app),
{
    let Some((flush,n))=app.receipt_offer(label) else{return false;};
    if !flush && n>0{return false;}
    proof {
        assert(old(app).seats()[label as int].valid::<C>(old(app).log()));
        if !flush {
            assert(old(app).receipt_window(label).unwrap().1 =~= Seq::<u8>::empty());
        }
    }
    let applied=app.returned(label,Output::Receipt,true);
    flush && applied
}
pub fn original_local<'b,G:TrafficOracle,P:PublicProjection,D:Digest,X:Primitives,A:Handler>(
    w: &Writers<'b>, l: &mut Ledger<'b,G,P,D,X,A>, label: usize,
) -> (done:bool) where G::Reply:SecondReply,
    requires w.valid(), old(l).valid(),
    ensures final(l).valid(), final(l).log()==old(l).log(),
        done == local_ready(w.window(old(l),label)),
        !done ==> final(l).base().view()==old(l).base().view(),
        done ==> ({let g=w.grant(label).unwrap();let b=old(l).base().view().at(g.seat());let a=final(l).base().view().at(g.seat());
            w.grant(label).is_some() && old(l).base().matches(g) && final(l).base().view().active(g.seat()) &&
                b.position(Side::Client)==Position::Application(Stage::Flushing(Phase::Receipt)) &&
                a.position(Side::Client)==Position::Application(Stage::Done) && a.pending()==b.pending() &&
                a.released()==(b.released() || b.pending().is_some())}),
{
    let Some((true,_))=probe(w,l,label) else{return false;};
    let active=w.registered(label).unwrap();
    let (r,_) = l.public(active.wire).wire_returned(Side::Client,WireEvent::Flush(true));
    matches!(r,Outcome::Applied(true))
}

pub fn v2_private<'p,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>>(
    app:&mut Sessions<'p,C,N,R,H,P>,label:usize,
)->(out:(bool,Ghost<Option<PrivateResult<H>>>))
    requires old(app).valid(),
    ensures final(app).valid(),final(app).log()==old(app).log(),out.0==out.1@.is_some(),
        out.0==v2_recipient::ready(*old(app),label),
        out.1@ matches Some(v) ==> v.valid::<C>() && v.order().socket()==label &&
            final(app).seats()[label as int].port().delivered()==old(app).seats()[label as int].port().delivered().push(v.response().produced().bytes()),
{
    app.complete(label)
}

pub fn original_private<'b,G:TrafficOracle,P:PublicProjection,D:Digest,X:Primitives,A:Handler>(
    w: &mut Writers<'b>, l: &mut Ledger<'b,G,P,D,X,A>, label:usize,
)->(out:(Option<PrivateResponse>,Ghost<(Option<Grant>,LegacyStep)>)) where G::Reply:SecondReply,
    requires old(w).valid(),old(l).valid(),
    ensures final(w).valid(),final(l).valid(),out.1@.0==old(w).grant(label),out.1@.1.returned==out.0,
        out.1@.1.authorized==joint_port_delivery::completion_delta(old(l).log(),final(l).log()),
        out.0 matches Some(ret) ==> ({
            let g=old(w).grant(label).unwrap();let row=old(l).base().view().at(g.seat());
            &&& old(w).grant(label).is_some() && old(l).base().matches(g) && row.released() && row.pending()==Some(ret)
            &&& out.1@.1.observed==joint_port_delivery::answer(g,ret.record@)
        }),
{
    let mut h=Disabled{events:Ghost(Seq::empty())};
    let (_,r,proof)=w.step(label,l,&mut h,false,true);
    assert(h.events().len()==0);
    (r,proof)
}
}
