use alloc::vec::Vec;
use vstd::prelude::*;
use crate::{incremental_signing_monitor as monitor, online_signing_adapter as online};
use monitor::{Input,Monitor,Outcome,Slot};
use online::{Exchange,RawOracle,Request};
use crate::receipt_registry_law as law;

verus! {
pub type Observation = law::Observation<Seq<u8>>;

pub open spec fn verifications(xs:Seq<Observation>)->Seq<Exchange> decreases xs.len() {
    if xs.len()==0 {Seq::empty()} else {
        let before=verifications(xs.drop_last());
        match xs.last() {
            law::Observation::Verify(key,message,signature,answer)=>before.push(Exchange{key,message,signature,answer}),
            _=>before,
        }
    }
}

pub open spec fn event(row:Exchange)->Observation {law::Observation::Verify(row.key,row.message,row.signature,row.answer)}
pub open spec fn events<K:online::Normalizer>(xs:Seq<crate::offer_verifier_queries::Query>)->Seq<Observation>{
    xs.map(|_:int,q:crate::offer_verifier_queries::Query| event(online::project::<K>(q)))
}

pub proof fn event_append<K:online::Normalizer>(a:Seq<Observation>,q:Seq<crate::offer_verifier_queries::Query>,
    r:crate::offer_verifier_queries::Query)
    ensures (a+events::<K>(q)).push(event(online::project::<K>(r)))==a+events::<K>(q.push(r)),
{
    assert(events::<K>(q).push(event(online::project::<K>(r))) =~= events::<K>(q.push(r)));
    assert((a+events::<K>(q)).push(event(online::project::<K>(r))) =~= a+events::<K>(q.push(r)));
}

pub struct Recorder<'a> {
    monitor:Monitor<'a>,
    events:Ghost<Seq<Observation>>,
    length:Ghost<int>,
}
impl Recorder<'_> {
    pub closed spec fn trace(&self)->Seq<Observation>{self.events@}
    pub closed spec fn covered_len(&self)->int{self.length@}
    pub closed spec fn stopped(&self)->bool{self.monitor.stopped()}
    pub closed spec fn limits(&self)->(nat,nat){(self.monitor.entry_limit(),self.monitor.byte_limit())}
    pub closed spec fn reported(&self)->Option<bool>{
        if self.monitor.stopped() {None}else{Some(self.monitor.tables().missing)}
    }
    pub closed spec fn coherent(&self)->bool{
        let t=self.events@;let n=self.length@;let p=t.take(n);
        &&& self.monitor.valid() && 0<=n<=t.len() && self.monitor.tables()==law::monitored(p)
        &&& self.monitor.entries()<=monitor::demand(p).0 && self.monitor.stored_bytes()<=monitor::demand(p).1
        &&& if self.monitor.stopped() {
            let x=monitor::demand(t.take(n+1));
            n<t.len() && (x.0>self.monitor.entry_limit() || x.1>self.monitor.byte_limit())
        }else{n==t.len()}
    }
    fn observe(&mut self,e:Input)
        requires old(self).coherent(),
        ensures final(self).coherent(),final(self).trace()==old(self).trace().push(e.observation()),
            final(self).limits()==old(self).limits(), old(self).stopped() ==> final(self).stopped(),
            e is Verify ==> final(self).stopped()==old(self).stopped(),
            final(self).covered_len()==if final(self).stopped(){old(self).covered_len()}else{old(self).covered_len()+1},
    {
        let ghost t=self.events@;
        let ghost n=self.length@;
        let ghost was=self.monitor.stopped();
        let ghost m=self.monitor;
        let ghost next=t.push(e.observation());
        proof {
            if !was {
                assert(t.take(n) =~= t);
                assert(next.drop_last() =~= t);
                let d=monitor::demand(next);
                match e {Input::Enroll(_)=>{},Input::Sign(_,_)=>{},Input::Verify(_,_,_,_)=>{}}
                assert(m.entries()+(if m.needed(e) is Some {1int}else{0int})<=d.0);
                assert(m.stored_bytes()+m.needed(e).unwrap_or(0nat)<=d.1);
                assert(d.0<=m.entry_limit() && d.1<=m.byte_limit() ==> m.fits(e));
            }
        }
        let result=self.monitor.step(e);
        self.events=Ghost(next);
        match result.outcome {
            Outcome::Capacity=>{
                proof {
                    assert(next.take(n) =~= t.take(n));
                    if was { assert(next.take(n+1) =~= t.take(n+1)); }
                    else { assert(next.take(n+1) =~= next); }
                }
            }
            Outcome::Applied{..}=>{
                self.length=Ghost(n+1);
                proof {
                    assert(next.take(n+1) =~= next);
                    assert(law::monitored(t)==m.tables());
                }
            }
        }
    }
    pub fn status(&self)->(feedback:Option<bool>)
        ensures feedback==self.reported(),
    {self.monitor.status()}
}

// One native-normalized key remains live across the original split callback.
// Raw/signature slices are borrowed from this invocation, and the token is moved on return.
pub struct Ticket<'a> {key:Vec<u8>,raw:&'a [u8],signature:&'a [u8]}
impl Ticket<'_> {
    pub closed spec fn request(&self)->Request{Request{key:self.key@,message:self.raw@,signature:self.signature@}}
}
pub struct Port<'a,K:online::Normalizer,O:RawOracle>{
    pub keys:K,pub oracle:O,pub base:Ghost<Seq<Exchange>>,pub anchor:Ghost<Seq<Observation>>,pub origin:Ghost<Seq<Exchange>>,pub audit:Recorder<'a>,
}
impl<'a,K:online::Normalizer,O:RawOracle> Port<'a,K,O> {
    pub closed spec fn trace(&self)->Seq<Observation>{self.audit.trace()}
    pub closed spec fn covered_len(&self)->int{self.audit.covered_len()}
    pub closed spec fn limits(&self)->(nat,nat){self.audit.limits()}
    pub closed spec fn stopped(&self)->bool{self.audit.stopped()}
    pub closed spec fn reported(&self)->Option<bool>{self.audit.reported()}
    pub open spec fn charged(&self)->int {
        self.oracle.history().len() as int-self.base@.len()+if self.oracle.pending() is Some {1int}else{0int}
    }
    pub closed spec fn coherent(&self)->bool{
        self.audit.coherent() && self.oracle.history()==self.origin@+verifications(self.audit.trace())
    }
    pub open spec fn joined(&self,log:Seq<crate::offer_verifier_queries::Query>)->bool{
        self.coherent() && self.oracle.pending() is None && self.oracle.history()==self.base@+online::projected::<K>(log)
        && self.trace()==self.anchor@+events::<K>(log)
    }
    pub fn new(keys:K,oracle:O,slots:&'a mut [Slot],bytes:&'a mut [u8])->(out:Self)
        requires oracle.pending() is None,
        ensures out.joined(Seq::empty()),out.base@==oracle.history(),out.oracle==oracle,
            out.trace()==Seq::empty(),out.covered_len()==0,!out.stopped(),
            out.limits()==(old(slots).len() as nat,old(bytes).len() as nat),
    {
        let base=Ghost(oracle.history());
        let mon=Monitor::new(slots,bytes);
        let audit=Recorder{monitor:mon,events:Ghost(Seq::empty()),length:Ghost(0)};
        proof {
            let t=Seq::<Observation>::empty();
            assert(t.take(0) =~= t);
            assert(online::projected::<K>(Seq::empty()) =~= Seq::empty());
            assert(events::<K>(Seq::empty()) =~= Seq::empty());
            assert(t+events::<K>(Seq::empty()) =~= t);
            assert(base@+verifications(t) =~= base@);
        }
        Port{keys,oracle,audit,base,origin:base,anchor:Ghost(Seq::empty())}
    }
    pub fn start_client(&mut self)
        requires old(self).coherent(),old(self).oracle.pending() is None,
        ensures final(self).joined(Seq::empty()),final(self).oracle==old(self).oracle,
            final(self).base@==old(self).oracle.history(),final(self).anchor@==old(self).trace(),
            final(self).trace()==old(self).trace(),final(self).reported()==old(self).reported(),
    {
        self.base=Ghost(self.oracle.history());self.anchor=Ghost(self.trace());
        proof{
            assert(self.base@+online::projected::<K>(Seq::empty()) =~= self.base@);
            assert(self.anchor@+events::<K>(Seq::empty()) =~= self.anchor@);
        }
    }
    pub fn enrollment_report(&mut self,key:&[u8])
        requires old(self).coherent(),
        ensures final(self).trace()==old(self).trace().push(law::Observation::Enroll(key@)), final(self).coherent(),
            final(self).oracle==old(self).oracle,final(self).base==old(self).base,
            final(self).limits()==old(self).limits(),final(self).charged()==old(self).charged(),
    {
        let ghost t=self.audit.trace();
        self.audit.observe(Input::Enroll(key));
        proof { assert(self.audit.trace().drop_last() =~= t); }
    }
    pub fn signing_report(&mut self,key:&[u8],raw:&[u8])
        requires old(self).coherent(),
        ensures final(self).trace()==old(self).trace().push(law::Observation::Sign(key@,raw@)), final(self).coherent(),
            final(self).oracle==old(self).oracle,final(self).base==old(self).base,
            final(self).limits()==old(self).limits(),final(self).charged()==old(self).charged(),
    {
        let ghost t=self.audit.trace();
        self.audit.observe(Input::Sign(key,raw));
        proof { assert(self.audit.trace().drop_last() =~= t); }
    }
    pub fn audit_status(&self)->(out:Option<bool>) ensures out==self.reported() {self.audit.status()}
    pub fn send<'b>(&mut self,point:&[u8],raw:&'b[u8],sig:&'b[u8],cose:Ghost<bool>)->(ticket:Ticket<'b>)
        requires old(self).coherent(),old(self).oracle.pending() is None,sig.len()==96,
            0<=old(self).charged()<online::cap(cose@),raw.len()<=online::message_cap(cose@),
        ensures final(self).coherent(),final(self).base==old(self).base,final(self).anchor==old(self).anchor,final(self).trace()==old(self).trace(),
            final(self).stopped()==old(self).stopped(),final(self).limits()==old(self).limits(),final(self).oracle.history()==old(self).oracle.history(),
            final(self).charged()==old(self).charged()+1 && final(self).charged()<=online::cap(cose@),
            ticket.request()==(Request{key:K::identity(point@),message:raw@,signature:sig@}),
            final(self).oracle.pending()==Some(ticket.request()),
    {
        let key=self.keys.normalize(point);
        self.oracle.send_check_raw(&key,raw,sig);
        Ticket{key,raw,signature:sig}
    }
    pub fn receive(&mut self,ticket:Ticket)->(answer:bool)
        requires old(self).coherent(),old(self).oracle.pending()==Some(ticket.request()),
        ensures final(self).coherent(),final(self).base==old(self).base,final(self).anchor==old(self).anchor,final(self).oracle.pending() is None,
            final(self).limits()==old(self).limits(),final(self).stopped()==old(self).stopped(),
            final(self).charged()==old(self).charged(), ({
              let q=ticket.request();let row=online::answered(q,answer);
              &&& final(self).oracle.history()==old(self).oracle.history().push(row) && O::possible(row)
              &&& final(self).trace()==old(self).trace().push(law::Observation::Verify(q.key,q.message,q.signature,answer))
            }),
    {
        let ghost t=self.trace();
        let answer=self.oracle.receive_check_raw();
        self.audit.observe(Input::Verify(&ticket.key,ticket.raw,ticket.signature,answer));
        proof {
            assert(self.trace().drop_last() =~= t);
            assert(self.oracle.history() =~= self.origin@+verifications(self.trace()));
        }
        answer
    }
    pub fn submit(&mut self,point:&[u8],raw:&[u8],sig:&[u8],cose:Ghost<bool>)->(answer:bool)
        requires old(self).coherent(),old(self).oracle.pending() is None,sig.len()==96,
            0<=old(self).charged()<online::cap(cose@),raw.len()<=online::message_cap(cose@),
        ensures final(self).coherent(),final(self).base==old(self).base,final(self).anchor==old(self).anchor,final(self).oracle.pending() is None,
            final(self).limits()==old(self).limits(), final(self).stopped()==old(self).stopped(),
            final(self).charged()==old(self).charged()+1, ({
              let k=K::identity(point@);let row=Exchange{key:k,message:raw@,signature:sig@,answer};
              &&& final(self).oracle.history()==old(self).oracle.history().push(row) && O::possible(row)
              &&& final(self).trace()==old(self).trace().push(law::Observation::Verify(k,raw@,sig@,answer))
            }),
    { let current=self.send(point,raw,sig,cose); self.receive(current) }
}
pub type CanonicalPort<'a,O> = Port<'a,crate::signing_key_identity::Keys,O>;
pub fn canonical<'a,O:RawOracle>(oracle:O,slots:&'a mut [Slot],arena:&'a mut [u8])
    ->(port:CanonicalPort<'a,O>)
    requires oracle.pending() is None,
    ensures port.joined(Seq::empty()),port.base@==oracle.history(),port.oracle==oracle,
        port.trace()==Seq::empty(),port.covered_len()==0,!port.stopped(),
        port.limits()==(old(slots).len() as nat,old(arena).len() as nat),
{Port::new(crate::signing_key_identity::Keys,oracle,slots,arena)}

impl<O:RawOracle> Port<'_,crate::signing_key_identity::Keys,O>{
    pub fn enrollment_point(&mut self,point:&[u8])
        requires old(self).coherent(),
        ensures final(self).coherent(),final(self).oracle==old(self).oracle,
            final(self).trace()==old(self).trace().push(law::Observation::Enroll(crate::signing_key_identity::identity(point@))),
            final(self).charged()==old(self).charged(),
    {
        let key=crate::signing_key_identity::canonical_key(point);
        self.enrollment_report(&key);
    }
    pub fn signing_point(&mut self,point:&[u8],raw:&[u8])
        requires old(self).coherent(),
        ensures final(self).coherent(),final(self).oracle==old(self).oracle,
            final(self).trace()==old(self).trace().push(law::Observation::Sign(crate::signing_key_identity::identity(point@),raw@)),
            final(self).charged()==old(self).charged(),
    {
        let key=crate::signing_key_identity::canonical_key(point);
        self.signing_report(&key,raw);
    }
}

pub proof fn demand_prefix(t:Seq<Observation>,n:int)
    requires 0<=n<=t.len(),
    ensures monitor::demand(t.take(n)).0<=monitor::demand(t).0,
            monitor::demand(t.take(n)).1<=monitor::demand(t).1,
    decreases t.len(),
{
    if n==t.len(){assert(t.take(n) =~= t);} else {
        demand_prefix(t.drop_last(),n);
        assert(t.drop_last().take(n) =~= t.take(n));
        match t.last() {law::Observation::Enroll(_)=>{},law::Observation::Sign(_,_)=>{},law::Observation::Verify(_,_,_,_)=>{}}
    }
}

pub proof fn coverage<K:online::Normalizer,O:RawOracle>(port:&Port<K,O>)
    requires port.coherent(),
    ensures 0<=port.covered_len()<=port.trace().len(),
        port.stopped() ==> port.covered_len()<port.trace().len() && port.reported() is None && ({
            let d=monitor::demand(port.trace().take(port.covered_len()+1));
            d.0>port.limits().0 || d.1>port.limits().1
        }),
        !port.stopped() ==> port.covered_len()==port.trace().len() &&
            port.reported()==Some(law::monitored(port.trace()).missing),
        monitor::demand(port.trace()).0<=port.limits().0 && monitor::demand(port.trace()).1<=port.limits().1
            ==> !port.stopped(),
{
    if port.stopped(){demand_prefix(port.trace(),port.covered_len()+1);}
    else {assert(port.trace().take(port.covered_len()) =~= port.trace());}
}

}
