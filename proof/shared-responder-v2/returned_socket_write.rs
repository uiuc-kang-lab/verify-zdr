//! Record a physical write or flush return on its addressed external socket.
use crate::{Checkpoint, PrivatePort, Sessions};
use crate::external_flights::{Flight, Flights, Phase};
use confined_boundary::client;
use issued_outputs::RawPort;
use run_custody::ApplicationRoute;
use vstd::prelude::*;

verus! {
pub open spec fn keeps<R: ApplicationRoute>(before: Flights<R>, after: Flights<R>, ctx: usize) -> bool {
    &&& after.ids() == before.ids()
    &&& forall|i: int| 0 <= i < before.all().len() && before.ids()[i] != ctx
        ==> #[trigger] after.all()[i] == before.all()[i]
}

proof fn keep_transitive<R: ApplicationRoute>(a: Flights<R>, b: Flights<R>, c: Flights<R>, ctx: usize)
    requires keeps(a, b, ctx), keeps(b, c, ctx),
    ensures keeps(a, c, ctx),
{
    assert(a.ids().len() == a.all().len() && b.ids().len() == b.all().len());
    assert forall|i: int| 0 <= i < a.all().len() && a.ids()[i] != ctx
        implies #[trigger] c.all()[i] == a.all()[i] by {
        assert(b.all()[i] == a.all()[i]);
    }
}

pub open spec fn put_input<R: ApplicationRoute>(f: Flight<R>, bytes: Seq<u8>) -> bool {
    &&& (f.phase() == Phase::Header && f.offset() == 0 || f.phase() == Phase::Body && f.offset() == 4)
    &&& f.wire().len() == 52 && bytes == f.wire().subrange(f.offset() as int, f.limit())
}

/// A failed host write can transfer its entire argument.
pub fn put<C: client::Primitives, G: RawPort, R: ApplicationRoute, H: Checkpoint, P: PrivatePort<H>>(
    app: &mut Sessions<'_, C, G, R, H, P>, ctx: usize, bytes: &[u8], n: usize, ok: bool,
) -> (out: (Vec<u8>, bool))
    requires old(app).valid(), old(app).flights().at(ctx) matches Some(f) && put_input(f, bytes@),
        n <= bytes.len(), ok ==> n == bytes.len(),
    ensures final(app).valid(), final(app).seats() == old(app).seats(), final(app).log() == old(app).log(),
        keeps(old(app).flights(), final(app).flights(), ctx),
        out.0@ == bytes@.take(n as int), out.1 == ok,
        ({
            let f = old(app).flights().at(ctx).unwrap();
            let t = final(app).flights().at(ctx).unwrap();
            &&& final(app).flights().at(ctx).is_some() && t.origin() == f.origin()
            &&& t.offset() as int == f.offset() as int + n
            &&& t.phase() == if !ok { Phase::Failed }
                else if f.phase() == Phase::Header { Phase::Body } else { Phase::Flush }
        }),
{
    let sent = app.second_bytes(ctx, n);
    assert(sent@ =~= bytes@.take(n as int));
    let ghost mid = app.flights();
    let accepted = app.second_return(ctx, ok);
    assert(accepted);
    proof { keep_transitive(old(app).flights(), mid, app.flights(), ctx); }
    (sent, ok)
}

pub fn flush<C: client::Primitives, G: RawPort, R: ApplicationRoute, H: Checkpoint, P: PrivatePort<H>>(
    app: &mut Sessions<'_, C, G, R, H, P>, ctx: usize, ok: bool,
) -> (res: bool)
    requires old(app).valid(), old(app).flights().at(ctx) matches Some(f) && f.phase() == Phase::Flush,
    ensures final(app).valid(), final(app).seats() == old(app).seats(), final(app).log() == old(app).log(),
        keeps(old(app).flights(), final(app).flights(), ctx), res == ok,
        ({
            let f = old(app).flights().at(ctx).unwrap();
            let t = final(app).flights().at(ctx).unwrap();
            &&& final(app).flights().at(ctx).is_some() && t.origin() == f.origin() && t.offset() == f.offset()
            &&& t.phase() == if ok { Phase::Flushed } else { Phase::Failed }
        }),
{
    let accepted = app.second_return(ctx, ok);
    assert(accepted);
    ok
}
}

use confined_boundary::{composition::Handler, effects::{Io, Call, Calls, measured_prelude::owned::{PendingSecond, Ready}}, noise_nk as nk};
#[cfg(verus_keep_ghost)]
use confined_boundary::effects::{self, measured_prelude::owned::flight_return};

verus! {
/// The host selects the number of bytes that cross this primitive boundary, and its return.
pub trait Host {
    fn write(&mut self,b:&[u8])->(out:(usize,bool))
        ensures out.0<=b.len(),out.1 ==> out.0==b.len();
    fn flush(&mut self)->bool;
}
spec fn transfer(c:Call)->Seq<u8> { match c { Call::Write(_,v,_)=>v,_=>Seq::empty() } }
spec fn visible(cs:Calls)->Seq<u8> decreases cs.len() {
    if cs.len()==0 {Seq::empty()} else {visible(cs.drop_last()) + transfer(cs.last())}
}
proof fn appended(cs:Calls,c:Call) ensures visible(cs.push(c))==visible(cs)+transfer(c), {
    assert(cs.push(c).drop_last() =~= cs);
}
spec fn legal(c:Call)->bool { match c { Call::Write(b,s,ok)=>s.is_prefix_of(b) && (!ok || s==b),_=>true } }
spec fn all_legal(cs:Calls)->bool { forall|i:int| 0<=i<cs.len() ==> legal(#[trigger] cs[i]) }
proof fn law_append(cs:Calls,c:Call) requires all_legal(cs),legal(c),ensures all_legal(cs.push(c)), {}
spec fn next(state:Option<(Phase,int)>,body:Seq<u8>,c:Call)->Option<(Phase,int)> {
    if state.is_none(){None}else{
    let (p,i)=state.unwrap();
    match c {
        Call::Write(b,s,ok) if (p==Phase::Header && b==confined_boundary::offer::word_bytes(48)
            || p==Phase::Body && b==body) && s.is_prefix_of(b) && (!ok || s==b) =>
            Some((if !ok {Phase::Failed}else if p==Phase::Header{Phase::Body}else{Phase::Flush},i+s.len())),
        Call::Flush(ok) if p==Phase::Flush=>Some((if ok {Phase::Flushed}else{Phase::Failed},i)),
        _=>None,
    }}
}
// Fold each completed physical operation into a phase and a visible offset.
spec fn ledger(cs:Calls,b:Seq<u8>)->Option<(Phase,int)> decreases cs.len() {
    if cs.len()==0 {Some((Phase::Header,0))} else {next(ledger(cs.drop_last(),b),b,cs.last())}
}
proof fn progress(cs:Calls,b:Seq<u8>,c:Call) ensures ledger(cs.push(c),b)==next(ledger(cs,b),b,c), {
    assert(cs.push(c).drop_last() =~= cs);
}
struct Inline<'a,'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>,T:Host> {
    app:Option<&'a mut Sessions<'p,C,G,R,H,P>>,ctx:usize,body:&'a [u8;48],host:&'a mut T,
    prior:Ghost<Sessions<'p,C,G,R,H,P>>,calls:Ghost<Calls>,
}
impl<'a,'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>,T:Host> Inline<'a,'p,C,G,R,H,P,T> {
    #[verifier::prophetic]
    spec fn returned(&self)->Option<Sessions<'p,C,G,R,H,P>> {
        match self.app { Some(app)=>Some(*final(app)),None=>None }
    }
    #[verifier::type_invariant]
    spec fn valid(self)->bool {
        all_legal(self.calls@) && if self.app.is_none(){true}else{
        let app=self.app.unwrap();
        let f=app.flights().at(self.ctx).unwrap();
        &&& app.valid() && app.flights().at(self.ctx).is_some()
        &&& (ledger(self.calls@,self.body@) matches Some((p,n)) ==> f.phase()==p && f.offset()==n)
        &&& f.wire()==effects::frame(self.body@) && f.wire().len()==52
        &&& (f.phase()==Phase::Header ==> f.offset()==0)
        &&& (f.phase()==Phase::Body ==> f.offset()==4)
        &&& (f.phase()==Phase::Flush ==> f.offset()==52)
        &&& keeps(self.prior@.flights(),app.flights(),self.ctx)
        &&& app.seats()==self.prior@.seats() && app.log()==self.prior@.log()
        &&& f.origin()==self.prior@.flights().at(self.ctx).unwrap().origin()
        }
    }
}
impl<C:client::Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>,T:Host> Io for Inline<'_,'_,C,G,R,H,P,T> {
    closed spec fn observed(&self)->Seq<u8>{visible(self.calls@)}
    closed spec fn log(&self)->Calls{self.calls@}
    closed spec fn received(&self)->Seq<u8>{Seq::empty()}
    #[verifier::prophetic]
    closed spec fn site(&self,anchor:&Self)->bool {
        self.returned()==anchor.returned() && self.app.is_some()==anchor.app.is_some() && self.ctx==anchor.ctx && self.body@==anchor.body@ && self.prior@==anchor.prior@
    }
    fn read_exact(&mut self,b:&mut[u8])->(ok:bool) {
        proof{use_type_invariant(&*self);}
        let ok=b.len()==0;let ghost op=Call::Read(b@.len(),Seq::empty(),ok);
        proof {appended(old(self).log(),op);progress(old(self).log(),self.body@,op);law_append(old(self).log(),op);}
        self.calls=Ghost(self.calls@.push(op));
        assert(self.received().skip(0) =~= Seq::<u8>::empty());
        assert(b@.take(0) =~= Seq::<u8>::empty());
        ok
    }
    fn write_all(&mut self,b:&[u8])->(ok:bool) {
        proof{use_type_invariant(&*self);}
        let (n,ok)=self.host.write(b);
        let ghost prefix=b@.take(n as int);let ghost op=Call::Write(b@,prefix,ok);
        let mut header=[0u8;4];confined_boundary::offer::write_word(&mut header,0,48);
        assert(header@ =~= confined_boundary::offer::word_bytes(48));
        assert(prefix.is_prefix_of(b@));
        if ok {assert(prefix =~= b@);}
        assert(legal(op));
        let saved=self.app.take();
        proof {appended(old(self).log(),op);progress(old(self).log(),self.body@,op);law_append(old(self).log(),op);}
        self.calls=Ghost(self.calls@.push(op));
        if let Some(app)=saved {
            assert(*app==*old(self).app.unwrap());
            let phase=app.external_phase(self.ctx);
            if (matches!(phase,Some(Phase::Header)) && confined_boundary::policy::same_bytes(b,&header))
                || (matches!(phase,Some(Phase::Body)) && confined_boundary::policy::same_bytes(b,self.body)) {
                let ghost f=app.flights().at(self.ctx).unwrap();
                assert(header@ =~= f.wire().take(4));assert(self.body@ =~= f.wire().subrange(4,52));
                proof { if f.phase()==Phase::Header {
                    assert(f.offset()==0);assert(f.wire().subrange(0,4) =~= header@);assert(b@==header@);
                } else { assert(f.phase()==Phase::Body && f.offset()==4 && b@==self.body@); } }
                assert(put_input(f,b@));
                put(app,self.ctx,b,n,ok);
                proof {keep_transitive(self.prior@.flights(),old(self).app.unwrap().flights(),app.flights(),self.ctx);}
            }
            self.app=Some(app);
        }
        assert(self.observed().skip(old(self).observed().len() as int) =~= prefix);
        if ok {assert(prefix =~= b@);}
        ok
    }
    fn flush(&mut self)->(ok:bool) {
        proof{use_type_invariant(&*self);}
        let ok=self.host.flush();
        let saved=self.app.take();
        proof {appended(old(self).log(),Call::Flush(ok));progress(old(self).log(),self.body@,Call::Flush(ok));law_append(old(self).log(),Call::Flush(ok));}
        self.calls=Ghost(self.calls@.push(Call::Flush(ok)));
        if let Some(app)=saved {
            assert(*app==*old(self).app.unwrap());
            if matches!(app.external_phase(self.ctx),Some(Phase::Flush)) {
                assert(app.flights().at(self.ctx).is_some());
                assert(app.flights().at(self.ctx).unwrap().phase()==Phase::Flush);
                flush(app,self.ctx,ok);
                proof {keep_transitive(self.prior@.flights(),old(self).app.unwrap().flights(),app.flights(),self.ctx);}
            }
            self.app=Some(app);
        }
        ok
    }
}
}

verus! {
proof fn outcome(c:Calls,b:Seq<u8>,ok:bool)
    requires b.len()==48,all_legal(c),flight_return(Seq::empty(),c,visible(c),b,48,ok),
    ensures ledger(c,b)==Some((if ok{Phase::Flushed}else{Phase::Failed},visible(c).len() as int)),
{
    assert(c.skip(0) =~= c);
    let e=Seq::empty();let h=confined_boundary::offer::word_bytes(48);
    assert(1<=c.len()<=3);
    let a=e.push(c[0]);progress(e,b,c[0]);appended(e,c[0]);assert(legal(c[0]));
    assert(h.len()==4);
    if c.len()==1 {assert(a =~= c);} else {
        assert(c[0]==Call::Write(h,h,true));assert(legal(c[1]));
        let t=a.push(c[1]);progress(a,b,c[1]);appended(a,c[1]);
        if c.len()==2 {assert(t =~= c);} else {
            assert(c[1]==Call::Write(b,b,true));assert(c[2]==Call::Flush(ok));
            progress(t,b,c[2]);appended(t,c[2]);assert(t.push(c[2]) =~= c);
        }
    }
}
// Consuming the adapter resolves its one mutable application borrow.
fn finish_borrow<T>(value:T) ensures has_resolved(value), {}
pub struct Publication<W> {
    pub worker: Option<W>,
    pub calls: Ghost<Calls>,
    pub observed: Ghost<Seq<u8>>,
}
/// Consume a single measured writer on the addressed external flight. Each host
/// return updates the application before the measured writer can call the host again.
pub fn publish<C:client::Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>,
    K:nk::Primitives,F:Handler,T:Host>(app:&mut Sessions<'_,C,G,R,H,P>,ctx:usize,
    pending:PendingSecond<K,F>,body:&[u8;48],host:&mut T)->(out:Publication<Ready<K,F>>)
    requires old(app).valid(),pending.flight()==body@,
             old(app).flights().at(ctx) matches Some(f) && f.phase()==Phase::Header && f.offset()==0
                && f.wire()==effects::frame(body@),
    ensures final(app).valid(),final(app).seats()==old(app).seats(),final(app).log()==old(app).log(),
        keeps(old(app).flights(),final(app).flights(),ctx),
        flight_return(Seq::empty(),out.calls@,out.observed@,body@,48,out.worker.is_some()),
        out.worker matches Some(w) ==> w==pending.worker(),
        ({let f=old(app).flights().at(ctx).unwrap();let t=final(app).flights().at(ctx).unwrap();
            &&& final(app).flights().at(ctx).is_some() && t.origin()==f.origin()
            &&& t.offset()==out.observed@.len() && out.observed@==f.wire().take(t.offset() as int)
            &&& t.phase()==if out.worker.is_some(){Phase::Flushed}else{Phase::Failed}
        }),
{
    let ghost start=*app;
    let mut io=Inline{app:Some(app),ctx,body,host,prior:Ghost(start),calls:Ghost(Seq::empty())};
    let ghost anchor=io;
    assert(anchor.returned()==Some(after_borrow(*app)));
    assert(io.site(&anchor));
    let worker=pending.write_second(&mut io);
    proof {use_type_invariant(&io);}
    assert(io.site(&anchor));
    let ghost calls=io.log();let ghost observed=io.observed();
    assert(observed.skip(0) =~= observed);
    proof {outcome(calls,body@,worker.is_some());}
    assert(io.app.unwrap().flights().at(ctx).unwrap().offset()==observed.len());
    assert(observed =~= effects::frame(body@).take(observed.len() as int));
    let ghost final_io=io;
    finish_borrow(io);
    assert(has_resolved(final_io));
    assert(has_resolved(final_io.app));
    assert(has_resolved(final_io.app.unwrap()));
    assert(final_io.returned()==Some(*final_io.app.unwrap()));
    assert(*app==*final_io.app.unwrap());
    Publication{worker,calls:Ghost(calls),observed:Ghost(observed)}
}
}
