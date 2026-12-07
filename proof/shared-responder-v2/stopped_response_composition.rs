//! First disagreement between the actual stopped public/private response journals.
//! Attribution annotates existing rows; it cannot replace either arm's observations.
use crate::{header_deadline as deadline, response_header_calibration as sizes,
            response_deadline_record::DecisionRecord};
use committed_application::{Checkpoint, response_observation_bound as observer};
use confined_boundary::client;
use owned_application::Checkpoint as RealCheckpoint;
use joint_environment::pushforward;
use vstd::prelude::*;

verus! {

pub enum Cause { WrongOffer, MatchedEmpty, OtherPublic, Private, Unmatched, Agree }

pub ghost struct Evidence<K:Checkpoint> {
    pub record:DecisionRecord<K>,
    pub attempt:deadline::Attempt,
}

pub ghost struct Classified<H:RealCheckpoint,K:Checkpoint> {
    pub trial:observer::Trial<H,K>,
    pub evidence:Seq<Option<Evidence<K>>>,
}

impl<H:RealCheckpoint,K:Checkpoint> Classified<H,K> {
    pub open spec fn lv(self)->Seq<observer::View> { self.trial.lv() }
    pub open spec fn rv(self)->Seq<observer::View> { self.trial.rv() }
    pub open spec fn first_index(self)->nat { observer::first(self.lv(),self.rv()).0 }

    // Independently stopped arms need not have the same number of samples.
    // Sparse annotations do not alter the prefix or the index of the first difference.
    pub open spec fn covered<C:client::Primitives>(self,i:int)->bool {
        &&& 0<=i<self.trial.a.rows().len() && i<self.trial.b.rows().len()
        &&& i<self.evidence.len() && self.evidence[i].is_some()
        &&& ({
            let e=self.evidence[i].unwrap();
            let d=e.record.decision(); let cap=e.record.cap();
            let l=self.trial.a.rows()[i]; let r=self.trial.b.rows()[i];
            &&& e.record.valid::<C>() && e.record.before()==self.trial.b.rows().take(i) && e.record.cut()==r
            &&& sizes::positive::<C,H>(l,d.socket(),cap)
            &&& sizes::represents(e.attempt,l.bytes,cap)
            &&& sizes::accounted::<C,K>(r,d,d.socket(),cap,l.count.unwrap())
        })
    }

    pub open spec fn matches(self,i:int)->bool {
        let e=self.evidence[i].unwrap();
        deadline::matches(e.attempt,sizes::offer_for(e.record.decision().body(),e.record.cap()))
    }

    pub open spec fn cause<C:client::Primitives>(self)->Cause {
        let (k,end)=observer::first(self.lv(),self.rv()); let i=k as int;
        match end {
            observer::End::Public=>if !self.covered::<C>(i){Cause::OtherPublic}
                else if self.matches(i){Cause::MatchedEmpty}else{Cause::WrongOffer},
            observer::End::Private=>Cause::Private,
            observer::End::Unmatched=>Cause::Unmatched,
            observer::End::Agree=>Cause::Agree,
        }
    }
}

pub proof fn first_event<C:client::Primitives,H:RealCheckpoint,K:Checkpoint>(s:Classified<H,K>)
    ensures ({
        let i=s.first_index() as int;let cause=s.cause::<C>();
        let a=s.lv();let b=s.rv();let end=s.trial.end();
        &&& i<=a.len() && i<=b.len() && a.take(i)==b.take(i)
        &&& (cause==Cause::Agree)==(a==b)
        &&& (cause==Cause::Unmatched)==(end==observer::End::Unmatched)
        &&& (cause==Cause::Private)==(end==observer::End::Private)
        &&& (cause==Cause::WrongOffer || cause==Cause::MatchedEmpty || cause==Cause::OtherPublic)
            ==(end==observer::End::Public)
        &&& cause==Cause::Private ==> i<a.len() && i<b.len() && a[i].0==b[i].0 && a[i].1!=b[i].1
        &&& cause==Cause::Unmatched ==> (i==a.len() && i<b.len() || i==b.len() && i<a.len())
        &&& cause==Cause::OtherPublic ==> i<a.len() && i<b.len() && a[i].0!=b[i].0 && !s.covered::<C>(i)
        &&& (cause==Cause::WrongOffer || cause==Cause::MatchedEmpty) ==> ({
            let l=s.trial.a.rows()[i];let r=s.trial.b.rows()[i];let e=s.evidence[i].unwrap();
            &&& s.covered::<C>(i) && r==e.record.cut() && e.record.before()==s.trial.b.rows().take(i)
            &&& l.socket==r.socket && r.socket==e.record.decision().socket() && l.count==r.count
            &&& 0<l.bytes.len()<=4 && l.bytes.len()==l.count.unwrap() && l.bytes!=r.bytes
            &&& (cause==Cause::WrongOffer)==(!s.matches(i))
            &&& (cause==Cause::MatchedEmpty)==(s.matches(i) && r.bytes.len()==0)
        })
    }),
{
    let a=s.lv();let b=s.rv();
    let (k,end)=observer::first(a,b);let i=k as int;
    observer::first_cut(a,b);
    if end==observer::End::Public && s.covered::<C>(i) {
        let l=s.trial.a.rows()[i];let r=s.trial.b.rows()[i];let e=s.evidence[i].unwrap();
        let d=e.record.decision();let cap=e.record.cap();
        assert(a[i]==observer::left(l) && b[i]==observer::right(r));
        assert(l.socket==r.socket && l.count==r.count);
        assert(l.bytes!=r.bytes);
        l.header_bytes::<C>();
        sizes::compare::<C,H,K>(l,e.attempt,r,d,d.socket(),cap);
        if s.matches(i) && r.bytes.len()>0 {
            assert(sizes::installed(r,d));
            assert(false);
        }
    }
}

pub open spec fn incurred<C:client::Primitives,H:RealCheckpoint,K:Checkpoint>(
    rows:observer::Law<Classified<H,K>>,cause:Cause,
)->nat {
    observer::mass(rows,|s:Classified<H,K>| s.cause::<C>()==cause)
}

pub open spec fn loss<C:client::Primitives,H:RealCheckpoint,K:Checkpoint>(rows:observer::Law<Classified<H,K>>)->nat {
    incurred::<C,H,K>(rows,Cause::WrongOffer) + incurred::<C,H,K>(rows,Cause::MatchedEmpty)
    + incurred::<C,H,K>(rows,Cause::OtherPublic) + incurred::<C,H,K>(rows,Cause::Private)
    + incurred::<C,H,K>(rows,Cause::Unmatched)
}

pub open spec fn trials<H:RealCheckpoint,K:Checkpoint>(rows:observer::Law<Classified<H,K>>)
    ->observer::Law<observer::Trial<H,K>> {
    pushforward(rows,|s:Classified<H,K>|s.trial)
}

// Projecting away the annotation leaves all the original rows and weights.
pub proof fn partition<C:client::Primitives,H:RealCheckpoint,K:Checkpoint>(rows:observer::Law<Classified<H,K>>)
    ensures ({
        let t=trials(rows);
        &&& observer::charged(t,observer::End::Public)==incurred::<C,H,K>(rows,Cause::WrongOffer)
            +incurred::<C,H,K>(rows,Cause::MatchedEmpty)+incurred::<C,H,K>(rows,Cause::OtherPublic)
        &&& observer::charged(t,observer::End::Private)==incurred::<C,H,K>(rows,Cause::Private)
        &&& observer::charged(t,observer::End::Unmatched)==incurred::<C,H,K>(rows,Cause::Unmatched)
        &&& observer::charged(t,observer::End::Agree)==incurred::<C,H,K>(rows,Cause::Agree)
        &&& loss::<C,H,K>(rows)+incurred::<C,H,K>(rows,Cause::Agree)==observer::mass(rows,|_:Classified<H,K>|true)
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let tail=rows.drop_last();let (s,w)=rows.last();
        partition::<C,H,K>(tail);
        first_event::<C,H,K>(s);
        assert(trials(rows) =~= trials(tail).push((s.trial,w)));
        assert(trials(rows).drop_last()==trials(tail));
        match s.cause::<C>() {
            Cause::WrongOffer=>{}, Cause::MatchedEmpty=>{}, Cause::OtherPublic=>{}, Cause::Private=>{},
            Cause::Unmatched=>{}, Cause::Agree=>{},
        }
    }
}

// Applies to a deployment when the two projected trial laws are its actual
// independently stopped marginals. No slot selection or random independence is inferred.
pub proof fn stopped_test<C:client::Primitives,H:RealCheckpoint,K:Checkpoint>(
    rows:observer::Law<Classified<H,K>>,test:spec_fn(Seq<observer::View>)->bool,
)
    ensures ({
        let t=trials(rows);
        let a=observer::mass(pushforward(t,|s:observer::Trial<H,K>|s.lv()),test);
        let b=observer::mass(pushforward(t,|s:observer::Trial<H,K>|s.rv()),test);
        let costs=loss::<C,H,K>(rows);
        &&& a<=b+costs && b<=a+costs
        &&& costs+incurred::<C,H,K>(rows,Cause::Agree)==observer::mass(rows,|_:Classified<H,K>|true)
    }),
{
    observer::stopped_mass(trials(rows),test);
    partition::<C,H,K>(rows);
}
}
