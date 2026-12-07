//! Apply the concrete service's public write lengths and returns to the opaque middle.
use confined_boundary::{composition::Handler,effects::{self,Call,Calls,Io,measured_prelude::owned},
    noise_nk as nk,server};
use issued_outputs::{opaque_challenger::RecordSlot,opaque_record_service::RawService,
    issuer_mailbox::issuer_replies::classified_reply::deferred_delivery::{ExternalWrite,Recorded},
    public_second_writer::{Action,Phase,Observation}};
use vstd::prelude::*;

verus! {
spec fn recorded(c:Call)->(usize,bool) {
    match c {Call::Write(_,sent,ok)=>(sent.len() as usize,ok),Call::Flush(ok)|Call::Read(_,_,ok)=>(0,ok)}
}

// Retain just the public return values needed to replay this one write. Its
// underlying Recorded host can have an arbitrary previous input/output history.
struct Trace<I:Recorded>{io:I,seen:Vec<(usize,bool)>,start:Ghost<Calls>,base:Ghost<nat>}
spec fn total(s:Seq<(usize,bool)>)->nat decreases s.len() {
    if s.len()==0 {0} else {total(s.drop_last())+(s.last().0 as nat)}
}
proof fn sum(s:Seq<(usize,bool)>,v:(usize,bool))
    ensures total(s.push(v))==total(s)+v.0,
{assert(s.push(v).drop_last() =~= s);}
spec fn consistent(h:Calls,start:Calls,seen:Seq<(usize,bool)>)->bool {
    &&& h.len()==start.len()+seen.len()
    &&& forall|j:int| 0<=j<start.len() ==> #[trigger] h[j]==start[j]
    &&& forall|i:int| 0<=i<seen.len() ==> (seen[i]==recorded(#[trigger] h[start.len()+i]) && owned::legal_transfer(h[start.len()+i]))
}
proof fn entry(h:Calls,start:Calls,seen:Seq<(usize,bool)>,i:int)
    requires consistent(h,start,seen),0<=i<seen.len(),
    ensures seen[i]==recorded(h[start.len()+i]),owned::legal_transfer(h[start.len()+i]),
{}
proof fn append(h:Calls,start:Calls,seen:Seq<(usize,bool)>,op:Call)
    requires owned::legal_transfer(op),
    ensures consistent(h,start,seen)==consistent(h.push(op),start,seen.push(recorded(op))),
{
    let k=h.push(op); let r=seen.push(recorded(op));
    if consistent(h,start,seen) {
        assert forall|j:int| 0<=j<start.len() implies #[trigger] k[j]==start[j] by {assert(h[j]==start[j]);}
        assert forall|i:int| 0<=i<r.len() implies (r[i]==recorded(#[trigger] k[start.len()+i]) && owned::legal_transfer(k[start.len()+i])) by {
            if i<seen.len() {assert(h[start.len()+i]==k[start.len()+i]);}
        }
    }
    if consistent(k,start,r) {
        assert forall|j:int| 0<=j<start.len() implies #[trigger] h[j]==start[j] by {assert(k[j]==start[j]);}
        assert forall|i:int| 0<=i<seen.len() implies (seen[i]==recorded(#[trigger] h[start.len()+i]) && owned::legal_transfer(h[start.len()+i])) by {
            assert(k[start.len()+i]==h[start.len()+i]); assert(r[i]==seen[i]);
        }
    }
}
impl<I:Recorded> Trace<I>{
    spec fn well(&self)->bool {consistent(self.io.log(),self.start@,self.seen@) && self.io.observed().len()==self.base@+total(self.seen@)}
}
impl<I:Recorded> Io for Trace<I>{
    closed spec fn log(&self)->Calls{self.io.log()}
    closed spec fn received(&self)->Seq<u8>{self.io.received()}
    closed spec fn observed(&self)->Seq<u8>{self.io.observed()}
    #[verifier::prophetic]
    closed spec fn site(&self,anchor:&Self)->bool {self.start@==anchor.start@ && self.base@==anchor.base@ && self.well()==anchor.well()}

    fn read_exact(&mut self,bytes:&mut[u8])->(ok:bool){
        let ok=self.io.read_exact(bytes);
        self.seen.push((0,ok));
        proof {sum(old(self).seen@,self.seen@.last());append(old(self).io.log(),self.start@,old(self).seen@,self.io.log().last());}
        ok
    }
    fn write_all(&mut self,bytes:&[u8])->(ok:bool){
        let before=self.io.emitted().len();
        let ok=self.io.write_all(bytes);
        let count=self.io.emitted().len()-before;
        proof {
            let n=choose|n:int| 0<=n<=bytes@.len() && self.io.observed()==old(self).io.observed()+bytes@.take(n);
            assert(self.io.observed().skip(before as int) =~= bytes@.take(n));
            let sent=self.io.observed().skip(before as int);
            assert(bytes@.take(n).is_prefix_of(bytes@));
            if ok {assert(sent =~= bytes@);}
            assert(self.io.log().last()==Call::Write(bytes@,sent,ok));
            assert(owned::legal_transfer(self.io.log().last()));
            assert(count==sent.len());
        }
        self.seen.push((count,ok));
        proof {sum(old(self).seen@,self.seen@.last());append(old(self).io.log(),self.start@,old(self).seen@,self.io.log().last());}
        ok
    }
    fn flush(&mut self)->(ok:bool){
        let ok=self.io.flush();
        self.seen.push((0,ok));
        proof {sum(old(self).seen@,self.seen@.last());append(old(self).io.log(),self.start@,old(self).seen@,self.io.log().last());}
        ok
    }
}

fn put<R:nk::Primitives,F:Handler>(slot:&mut RecordSlot<R,F>,ctx:usize,n:usize,ok:bool)->(out:Vec<u8>)
    requires old(slot).valid(),
        ({let c=old(slot).slot().cursor(); let end:int=if c.phase()==Phase::Header{4}else{52};
          &&& c.address()==ctx && c.wire().len()==52
          &&& ((c.phase()==Phase::Header && c.offset()==0) || (c.phase()==Phase::Body && c.offset()==4))
          &&& n<=end-c.offset() && (ok ==> n==end-c.offset())}),
    ensures final(slot).valid(),final(slot).slot().material()==old(slot).slot().material(),final(slot).installed()==old(slot).installed(),
        ({let a=old(slot).slot().cursor();let b=final(slot).slot().cursor();
          &&& a.address()==b.address() && a.wire()==b.wire()
          &&& b.offset()==a.offset()+n && out@==a.wire().subrange(a.offset() as int,b.offset() as int)
          &&& b.phase()==if !ok{Phase::Failed}else if a.phase()==Phase::Header{Phase::Body}else{Phase::Flush}}),
{
    let Some(Observation::Bytes(bytes))=slot.progress(ctx,Action::Bytes(n)) else{unreachable!()};
    slot.progress(ctx,Action::Returned(ok));
    bytes
}

proof fn shape(body:Seq<u8>,start:Calls,end:Calls,wire:Seq<u8>,ok:bool,seen:Seq<(usize,bool)>)
    requires body.len()==48,owned::flight_return(start,end,wire,body,48,ok),consistent(end,start,seen),wire.len()==total(seen),
    ensures 1<=seen.len()<=3,
        seen[0].0<=4 && seen[0].1==(seen.len()>1) && (seen[0].1 ==> seen[0].0==4),
        seen.len()>1 ==> seen[1].0<=48 && seen[1].1==(seen.len()>2) && (seen[1].1 ==> seen[1].0==48),
        seen.len()==3 ==> seen[2]==(0usize,ok),
        ok==(seen.len()==3 && seen[2].1),
        wire.len()==seen[0].0+if seen.len()>1 {seen[1].0 as int}else{0},
{
    let cs=end.skip(start.len() as int);
    assert(1<=cs.len()<=3);
    let h=confined_boundary::offer::word_bytes(48);
    assert(h.len()==4);
    assert(cs[0] matches Call::Write(b,s,v) && b==h && v==(cs.len()>1));
    assert(end[start.len() as int]==cs[0]);
    entry(end,start,seen,0);
    assert(owned::legal_transfer(cs[0]) && recorded(cs[0])==seen[0]);
    assert(cs[0]->Write_1.len()<=4);
    let a=Seq::empty().push(seen[0]);sum(Seq::empty(),seen[0]);
    if cs.len()==1 {assert(a =~= seen);} else {
        assert(cs[1] matches Call::Write(b,s,v) && b==body && v==(cs.len()>2));
        assert(end[start.len() as int+1]==cs[1]);
        entry(end,start,seen,1);
        assert(owned::legal_transfer(cs[1]) && recorded(cs[1])==seen[1]);
        let b=a.push(seen[1]);sum(a,seen[1]);
        if cs.len()==2 {assert(b =~= seen);} else {
            entry(end,start,seen,2);
            assert(end[start.len() as int+2]==cs[2]);
            sum(b,seen[2]);assert(b.push(seen[2]) =~= seen);
        }
    }
}

pub struct Returned<'run,S:server::Primitives,K:nk::Primitives,H:Handler,R:nk::Primitives,F:Handler,I:Recorded>{
    pub io:I,pub bytes:Vec<u8>,pub service:Option<owned::SourceCompleted<'run,S,K,H>>,pub raw:Option<RawService<R,F>>,
}

pub fn paired<'run,S:server::Primitives<Handshake=nk::Handshake<K>>,K:nk::Primitives,H:Handler,R:nk::Primitives,F:Handler,I:Recorded>(
    source:ExternalWrite<'run,S,K,H>,slot:&mut RecordSlot<R,F>,ctx:usize,first:&[u8;48],io:I,
)->(out:Returned<'run,S,K,H,R,F,I>)
    requires ({
        let w=source.source();let s=old(slot).slot();let c=s.cursor();
        &&& source.context()==ctx && w.address().0==ctx && w.first()==*first && w.flight().len()==48
        &&& owned::source_record::<S,K,H>(w.original(),w.worker(),w.first(),w.flight())
        &&& old(slot).valid() && s.material().first==*first && s.material().second@==w.flight()
        &&& c.address()==ctx && c.wire()==effects::frame(w.flight()) && c.phase()==Phase::Header && c.offset()==0
    }),
    ensures ({
        let w=source.source();let m=old(slot).slot().material();let c=final(slot).slot().cursor();
        let p=old(slot).installed();let bytes=out.bytes@;let suffix=out.io.log().skip(io.log().len() as int);
        &&& final(slot).valid() && final(slot).installed()==p && final(slot).slot().material()==m
        &&& c.wire()==effects::frame(w.flight()) && c.address()==ctx && c.offset()==bytes.len()
        &&& c.phase()==if out.service.is_some(){Phase::Taken}else{Phase::Failed}
        &&& out.io.observed()==io.observed()+bytes && bytes==effects::frame(w.flight()).take(bytes.len() as int)
        &&& out.io.log()==io.log()+suffix
        &&& owned::flight_return(io.log(),out.io.log(),bytes,w.flight(),48,out.service.is_some())
        &&& out.raw.is_some()==out.service.is_some() && out.service.is_some()==(suffix==effects::committed(w.flight()))
        &&& out.service matches Some(d) ==> d.address()==w.address() && d.worker()==w.worker()
            && d.first()==w.first() && d.second()==w.flight() && d.original()==w.original()
            && owned::source_record::<S,K,H>(d.original(),d.worker(),d.first(),d.second())
        &&& out.raw matches Some(r) ==> r.context()==ctx && r.receive()==m.receive@ && r.send()==m.send@
            && r.actor().producer()==p.handler() && r.actor().limits()==p.limits()
    }),
{
    let start=Ghost(io.log());
    let base=Ghost(io.observed().len());
    let mut trace=Trace{io,seen:Vec::new(),start,base};
    assert(trace.io.log().skip(start@.len() as int) =~= Seq::<Call>::empty());
    let ghost before=trace;
    assert(before.well());
    let service=source.write_service(&mut trace);
    proof {assert(before.site(&before));assert(trace.site(&before));assert(trace.well());}
    let ghost cs=trace.io.log().skip(start@.len() as int);
    let ghost moved=trace.io.observed().skip(before.io.observed().len() as int);
    let ghost body=source.source().flight();
    proof {
        assert(trace.io.observed().len()==base@+moved.len());
        shape(body,start@,trace.io.log(),moved,service.is_some(),trace.seen@);
    }
    assert(cs.len()>=1 && cs.len()<=3);
    assert(trace.seen@[0]==recorded(cs[0]));
    let (nh,header)=trace.seen[0];
    let mut bytes=put(slot,ctx,nh,header);
    if header {
        assert(cs.len()>=2 && trace.seen@[1]==recorded(cs[1]));
        let (nb,body_ok)=trace.seen[1];
        let b=put(slot,ctx,nb,body_ok);
        bytes.extend_from_slice(&b);
        if body_ok {
            assert(cs.len()==3 && trace.seen@[2]==recorded(cs[2]));
            let flush_ok=trace.seen[2].1;
            slot.progress(ctx,Action::Returned(flush_ok));
        }
    }
    assert(bytes@ =~= moved);
    assert(bytes@ =~= effects::frame(body).take(bytes.len() as int));
    assert(trace.io.observed() =~= before.io.observed()+moved);
    let raw=slot.handoff(ctx,first);
    Returned{io:trace.io,bytes,service,raw}
}
}
