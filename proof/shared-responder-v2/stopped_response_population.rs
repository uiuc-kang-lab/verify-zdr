//! Empirical costs at one prespecified observation deadline. The candidate population is
//! selected before its current return; observations that continue to agree remain in it.
use crate::{handoff_profile_outcome as outcome, header_deadline as deadline,
            response_header_calibration as sizes, stopped_response_composition as stopped};
use crate::header_law::weight;
use committed_application::{Checkpoint, response_observation_bound as obs};
use confined_boundary::client;
use owned_application::{causal_sizing::Decision, Checkpoint as RealCheckpoint};
use stopped::{Cause,Classified};
use vstd::prelude::*;

verus! {

pub ghost struct Window {
    pub ordinal:nat,
    pub prior:spec_fn(Seq<obs::Wire>)->bool,
    pub decision:Decision,
    pub cap:u32,
}

impl Window {
    // No current return or socket choice enters the public gate. Equality of both
    // earlier views is a joint accounting condition; it is not available to one host.
    pub open spec fn selected<H:RealCheckpoint,K:Checkpoint>(self,s:Classified<H,K>)->bool {
        let i=self.ordinal as int;
        &&& i<=s.lv().len() && i<=s.rv().len()
        &&& s.lv().take(i)==s.rv().take(i)
        &&& (self.prior)(s.lv().take(i).map(|_j:int,v:obs::View|v.0))
    }

    pub open spec fn eligible<C:client::Primitives,H:RealCheckpoint,K:Checkpoint>(self,s:Classified<H,K>)->bool {
        let i=self.ordinal as int;
        &&& self.selected(s) && s.covered::<C>(i)
        &&& ({ let rec=s.evidence[i].unwrap().record;
            rec.cap()==self.cap && rec.decision().socket()==self.decision.socket() &&
            rec.decision().body()==self.decision.body()
        })
    }

    pub open spec fn source<H:RealCheckpoint,K:Checkpoint>(self,s:Classified<H,K>)->sizes::Row<H> {
        let i=self.ordinal as int;
        (s.trial.a.rows()[i],s.evidence[i].unwrap().attempt)
    }

    pub open spec fn at_header<C:client::Primitives,H:RealCheckpoint,K:Checkpoint>(self,s:Classified<H,K>,c:Cause)->bool {
        self.eligible::<C,H,K>(s) && s.first_index()==self.ordinal && s.cause::<C>()==c
            && (c==Cause::WrongOffer || c==Cause::MatchedEmpty)
    }

    pub open spec fn other_at<C:client::Primitives,H:RealCheckpoint,K:Checkpoint>(self,s:Classified<H,K>)->bool {
        s.cause::<C>()!=Cause::Agree && s.first_index()==self.ordinal
          && !self.at_header::<C,H,K>(s,Cause::WrongOffer) && !self.at_header::<C,H,K>(s,Cause::MatchedEmpty)
    }
}

// Equal histories through the previous window cannot change membership by
// returning different bytes now, remaining equal, or ending exactly at the window.
pub proof fn prior_only<H:RealCheckpoint,K:Checkpoint>(w:Window,a:Classified<H,K>,b:Classified<H,K>)
    requires w.ordinal<=a.lv().len(),w.ordinal<=a.rv().len(),w.ordinal<=b.lv().len(),w.ordinal<=b.rv().len(),
        a.lv().take(w.ordinal as int)==b.lv().take(w.ordinal as int),
        a.rv().take(w.ordinal as int)==b.rv().take(w.ordinal as int),
    ensures w.selected(a)==w.selected(b),
{}

proof fn reached(a:Seq<obs::View>,b:Seq<obs::View>,i:int)
    requires 0<=i<a.len(),i<b.len(),a.take(i)==b.take(i),
    ensures ({let (k,e)=obs::first(a,b);
        &&& i<=k
        &&& (k==i && e==obs::End::Public)==(a[i].0!=b[i].0)
    }),
    decreases i,
{
    if i>0 {
        assert(a.take(i)[0]==a[0] && b.take(i)[0]==b[0]);
        assert(a.skip(1).take(i-1) =~= a.take(i).skip(1));
        assert(b.skip(1).take(i-1) =~= b.take(i).skip(1));
        reached(a.skip(1),b.skip(1),i-1);
        assert(a.skip(1)[i-1]==a[i] && b.skip(1)[i-1]==b[i]);
    }

}

// Evaluate the earlier exact theorem on this *particular* source/returned pair.
// The same source value may occur again with a different committed return.
pub proof fn paired<C:client::Primitives,H:RealCheckpoint,K:Checkpoint>(w:Window,s:Classified<H,K>)
    requires w.eligible::<C,H,K>(s),
    ensures ({
        let i=w.ordinal as int;let row=w.source(s);let r=s.trial.b.rows()[i];
        let m=deadline::matches(row.1,sizes::offer_for(w.decision.body(),w.cap));
        &&& w.at_header::<C,H,K>(s,Cause::WrongOffer)==!m
        &&& w.at_header::<C,H,K>(s,Cause::MatchedEmpty)==(m && r.bytes.len()==0)
        &&& sizes::term(row,r)==(if w.at_header::<C,H,K>(s,Cause::WrongOffer){1nat}else{0nat})
            +(if w.at_header::<C,H,K>(s,Cause::MatchedEmpty){1nat}else{0nat})
    }),
{
    let i=w.ordinal as int;let row=w.source(s);let l=row.0;let r=s.trial.b.rows()[i];
    let rec=s.evidence[i].unwrap().record;
    let action=sizes::offer_for(w.decision.body(),w.cap);
    let rows=seq![(row,1nat)];
    let at=|_:sizes::Row<H>|r;
    assert(sizes::attributed::<C,H>(rows,w.decision.socket(),w.cap));
    assert forall|j:int| 0<=j<rows.len() implies ({
        let q=(#[trigger] rows[j]).0;
        sizes::accounted::<C,K>(at(q),w.decision,w.decision.socket(),w.cap,q.0.count.unwrap())
    }) by {assert(j==0);}
    outcome::exact::<C,H,K>(rows,w.decision.socket(),w.cap,w.decision,at);
    assert(rows.len()==1 && rows.last()==(row,1nat));
    assert(rows.drop_last() =~= Seq::empty());
    reveal_with_fuel(sizes::attempts,2);
    reveal_with_fuel(crate::header_law::expectation,2);
    assert(sizes::attempts(rows) =~= seq![(row.1,1nat)]);
    assert(sizes::attempts(rows).drop_last() =~= Seq::empty());
    assert(deadline::miss(sizes::attempts(rows),action)==if deadline::matches(row.1,action){0nat}else{1nat});
    assert(sizes::term(row,r)==deadline::miss(sizes::attempts(rows),action)
        +outcome::unreturned_match(row,r,w.decision,w.cap));
    reached(s.lv(),s.rv(),i);
    stopped::first_event::<C,H,K>(s);
    assert(s.lv()[i]==obs::left(l) && s.rv()[i]==obs::right(r));
    assert((s.lv()[i].0!=s.rv()[i].0)==(l.bytes!=r.bytes));
    if l.bytes!=r.bytes { assert(s.first_index()==i && s.trial.end()==obs::End::Public); }
}

pub open spec fn pool<C:client::Primitives,H:RealCheckpoint,K:Checkpoint>(w:Window,rows:obs::Law<Classified<H,K>>)
    ->obs::Law<sizes::Row<H>> decreases rows.len(),
{
    if rows.len()==0 { Seq::empty() } else {
        let (s,n)=rows.last();let tail=pool::<C,H,K>(w,rows.drop_last());
        if w.eligible::<C,H,K>(s) {tail.push((w.source(s),n))} else {tail}
    }
}

pub open spec fn misses<C:client::Primitives,H:RealCheckpoint,K:Checkpoint>(w:Window,rows:obs::Law<Classified<H,K>>)->nat {
    deadline::miss(sizes::attempts(pool::<C,H,K>(w,rows)),sizes::offer_for(w.decision.body(),w.cap))
}
pub open spec fn empty_matches<C:client::Primitives,H:RealCheckpoint,K:Checkpoint>(w:Window,rows:obs::Law<Classified<H,K>>)->nat {
    obs::mass(rows,|s:Classified<H,K>| w.eligible::<C,H,K>(s) &&
        deadline::matches(w.source(s).1,sizes::offer_for(w.decision.body(),w.cap)) &&
        s.trial.b.rows()[w.ordinal as int].bytes.len()==0)
}

pub open spec fn residual<C:client::Primitives,H:RealCheckpoint,K:Checkpoint>(w:Window,rows:obs::Law<Classified<H,K>>)->nat {
    obs::mass(rows,|s:Classified<H,K>|s.cause::<C>()!=Cause::Agree && s.first_index()<w.ordinal)
    +obs::mass(rows,|s:Classified<H,K>|w.other_at::<C,H,K>(s))
    +obs::mass(rows,|s:Classified<H,K>|s.cause::<C>()!=Cause::Agree && s.first_index()>w.ordinal)
}

pub proof fn empirical<C:client::Primitives,H:RealCheckpoint,K:Checkpoint>(w:Window,rows:obs::Law<Classified<H,K>>)
    ensures ({
        let sources=pool::<C,H,K>(w,rows);
        let absent=obs::mass(rows,|s:Classified<H,K>| w.selected(s) && !w.eligible::<C,H,K>(s));
        &&& weight(sources)==obs::mass(rows,|s:Classified<H,K>| w.eligible::<C,H,K>(s))
        &&& weight(sources)+absent==obs::mass(rows,|s:Classified<H,K>| w.selected(s))
        &&& misses::<C,H,K>(w,rows)==obs::mass(rows,|s:Classified<H,K>|w.at_header::<C,H,K>(s,Cause::WrongOffer))
        &&& empty_matches::<C,H,K>(w,rows)==obs::mass(rows,|s:Classified<H,K>|w.at_header::<C,H,K>(s,Cause::MatchedEmpty))
        &&& stopped::loss::<C,H,K>(rows)==misses::<C,H,K>(w,rows)+empty_matches::<C,H,K>(w,rows)+residual::<C,H,K>(w,rows)
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let tail=rows.drop_last();let (s,n)=rows.last();
        empirical::<C,H,K>(w,tail);
        let source=pool::<C,H,K>(w,rows);
        let earlier=pool::<C,H,K>(w,tail);
        if w.eligible::<C,H,K>(s) {
            paired::<C,H,K>(w,s);
            assert(source==earlier.push((w.source(s),n)) && source.drop_last()==earlier);
            let attempts=sizes::attempts(source);let prior=sizes::attempts(earlier);
            assert(attempts==prior.push((w.source(s).1,n)) && attempts.drop_last()==prior);
            let a=sizes::offer_for(w.decision.body(),w.cap);
            let missing=if deadline::matches(w.source(s).1,a){0nat}else{1nat};
            assert(deadline::miss(attempts,a)==deadline::miss(prior,a)+n*missing);
        } else {assert(source==earlier);}
        match s.cause::<C>() {
            Cause::WrongOffer=>{}, Cause::MatchedEmpty=>{}, Cause::OtherPublic=>{}, Cause::Private=>{},
            Cause::Unmatched=>{}, Cause::Agree=>{},
        }
    }
}
}
