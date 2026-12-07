// Repeated calls to the same public pre-submit observer. Its additional
// history, audit and integer positions are all erased.
use vstd::prelude::*;
use crate::{advantage, binding_game::Call, binding_monitor::Archive,
    nitro_client::{Attested,Authority,Initiator}, observer, policy, probe, receipt_gate::Epoch, setup};

verus! {

pub type History = Seq<setup::Trial>;
pub open spec fn distinct(h: History) -> nat {
    observer::keys(h, |t:setup::Trial| observer::approved(t)).len()
}

pub struct Capture {pub rows:Seq<probe::Entry>, pub pair:Option<probe::Pair>, pub log:Seq<Call>}
pub open spec fn observed<A:Authority,N:Initiator>(h:History,x:Capture) -> bool {
    probe::associated::<A,N>(x.rows,x.pair,x.log)
    && probe::nonces(x.rows)==observer::keys(h,|t:setup::Trial|observer::approved(t))
}

pub struct Watch { inner:probe::Probe, history:Ghost<History> }
impl Watch {
    pub closed spec fn completed(&self)->History {self.history@}
    pub closed spec fn snapshot(&self,log:Seq<Call>)->Capture {
        Capture{rows:self.inner.entries(),pair:self.inner.pair(),log}
    }
    pub closed spec fn current<A:Authority,N:Initiator>(&self,log:Seq<Call>)->bool {
        self.inner.ready::<A,N>(log) && observed::<A,N>(self.completed(),self.snapshot(log))
    }
    pub proof fn capture<A:Authority,N:Initiator>(&self,log:Seq<Call>)
        requires self.current::<A,N>(log),
        ensures observed::<A,N>(self.completed(),self.snapshot(log)),
    {}
    pub proof fn advance_log<A:Authority,N:Initiator>(&self,old_log:Seq<Call>,log:Seq<Call>)
        requires self.current::<A,N>(old_log),old_log.len()<=log.len(),
            log.take(old_log.len() as int)==old_log,
        ensures self.current::<A,N>(log),
    {extend::<A,N>(self.snapshot(old_log),log);}
    pub fn new<A:Authority,N:Initiator>(Ghost(log):Ghost<Seq<Call>>)->(w:Self)
        ensures w.current::<A,N>(log),w.completed().len()==0,
    {
        Self{inner:probe::Probe::new::<A,N>(Ghost(log)),history:Ghost(Seq::empty())}
    }
    pub fn attempt<A:Authority,N:Initiator,P:probe::Port>(&mut self,port:&mut P,
        v:&mut Attested<A,N>,policy:policy::Policy,challenge:&[u8;32],offer:&[u8],cut:usize,
        Ghost(epochs):Ghost<Seq<Epoch>>,Ghost(archive):Ghost<Archive>)
        ->(bit:bool)
        requires old(self).current::<A,N>(old(port).calls()),
        ensures final(self).current::<A,N>(final(port).calls()),
            final(self).completed().drop_last()==old(self).completed(),
            final(self).completed().len()==old(self).completed().len()+1,
            final(self).completed().last().nonce==*challenge,final(self).completed().last().offer==offer@,
            setup::valid::<A,N>(final(self).completed().last()),bit==(distinct(final(self).completed())>cut),
    {
        let (out,t)=self.inner.observe(port,v,policy,challenge,offer,cut,Ghost(epochs),Ghost(archive),self.history);
        self.history=Ghost(self.history@.push(t@));
        proof{assert(self.history@.drop_last() =~= old(self).history@);}
        out
    }
}

pub proof fn extend<A:Authority,N:Initiator>(x:Capture,whole:Seq<Call>)
    requires probe::associated::<A,N>(x.rows,x.pair,x.log),x.log.len()<=whole.len(),
        whole.take(x.log.len() as int)==x.log,
    ensures probe::associated::<A,N>(x.rows,x.pair,whole),
{
    assert forall|i:int| 0<=i<x.rows.len() implies {
        let e=#[trigger] x.rows[i];let k=e.position@;
        &&& e.report.sound::<A,N>(e.trial@) && 0<=k<whole.len()
        &&& whole[k]==Call::Submit(crate::binding_monitor::Query::Verify(e.report.raw()))
    } by {let k=x.rows[i].position@;assert(whole[k]==x.log[k]);}
    if let Some(p)=x.pair{assert(whole[p.position@]==x.log[p.position@]);}
}
}
