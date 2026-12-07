use vstd::prelude::*;
use crate::{attestation_document as doc, attestation_parser as cose, attestation_path as path,
    client, client_approval_query_origin as origin, monitored_signing_callback as port,
    monitored_signing_positions as ord, nitro_client::{Authority,Initiator},
    offer_signing_history::{self as history,Check}, offer_verifier_queries as query,
    online_signing_adapter as online, policy, receipt_gate as gate, receipt_owner_signing as owner,
    receipt_registry_law as law, signing_key_identity::{self as key, Keys}, signing_registry as registry};

verus! {
pub type Row = owner::Row<Seq<u8>>;
pub type Trace = Seq<port::Observation>;
pub open spec fn id() -> spec_fn(Seq<u8>)->Seq<u8> { |b:Seq<u8>| key::identity(b) }
pub open spec fn observed<A:Authority>(a:&A,rows:Seq<Row>) -> Trace {
    law::observations(a,id(),owner::events(rows))
}
pub open spec fn first<O:online::RawOracle>(p:&port::Port<Keys,O>) -> int {
    port::verifications(p.anchor@).len() as int
}
pub open spec fn faithful<A:Authority,O:online::RawOracle>(a:&A,p:&port::Port<Keys,O>,at:Seq<Row>)->bool {
    port::verifications(observed(a,at)) == port::verifications(p.trace())
}
pub open spec fn positions(t:Trace,base:int,n:nat)->Seq<int> {
    Seq::new(n,|j:int| ord::position(t,base+j))
}

// Verification rows in the authority history can use another SEC1 encoding
// of the same public key. At this invocation's exact verification ordinals,
// use the original raw source Check, retaining all other row fields.
pub open spec fn current(t:Trace,base:int,n:nat,i:int) -> bool {
    t[i] is Verify && base <= ord::rank(t,i) < base+n
}
pub open spec fn lift<A:Authority>(a:&A,at:Seq<Row>,base:int,log:Seq<query::Query>)->Seq<Row> {
    let t=observed(a,at);
    at.map(|i:int,r:Row| if current(t,base,log.len(),i) {
        Row {event:registry::Event::Verify(log[ord::rank(t,i)-base].check),..r}
    } else {r})
}

pub proof fn located<A:Authority,O:online::RawOracle>(a:&A,p:&port::Port<Keys,O>,
    at:Seq<Row>,log:Seq<query::Query>,j:int)
    requires faithful(a,p,at),p.joined(log),0<=j<log.len(),
    ensures ({let t=observed(a,at);let k=first(p)+j;let i=ord::position(t,k);
        &&& 0<=i<at.len() && ord::rank(t,i)==k
        &&& t[i]==port::event(online::project::<Keys>(log[j]))
        &&& p.oracle.history()[p.base@.len()+j]==online::project::<Keys>(log[j])
        &&& lift(a,at,first(p),log)[i].event==registry::Event::Verify(log[j].check)
    }),
{
    let t=observed(a,at);
    ord::client_position(p,log,j);
    ord::suffix::<Keys>(p.anchor@,log);
    let n=first(p)+j;
    assert(port::verifications(p.trace())[n]==online::project::<Keys>(log[j]));
    ord::reached(t,n);
}

pub proof fn preserves<A:Authority,O:online::RawOracle>(a:&A,p:&port::Port<Keys,O>,at:Seq<Row>,log:Seq<query::Query>)
    requires faithful(a,p,at),p.joined(log),query::actual_rows(a,log),
    ensures ({let rows=lift(a,at,first(p),log);
        &&& rows.len()==at.len() && observed(a,rows)==observed(a,at)
        &&& forall|i:int| 0<=i<at.len() ==> {
            &&& (#[trigger] rows[i]).starts==at[i].starts && rows[i].note==at[i].note
            &&& !(at[i].event is Verify) ==> rows[i]==at[i]
            &&& !(current(observed(a,at),first(p),log.len(),i)) ==> rows[i]==at[i]
            &&& (at[i].event is Verify)==(rows[i].event is Verify)
        }
    }),
{
    let t=observed(a,at);let base=first(p);let rows=lift(a,at,base,log);
    ord::suffix::<Keys>(p.anchor@,log);
    assert forall|i:int| 0<=i<at.len() implies #[trigger] observed(a,rows)[i]==t[i] by {
        let r=at[i];
        if current(t,base,log.len(),i) {
            let j=ord::rank(t,i)-base;
            ord::unique(t,base+j,i);located(a,p,at,log,j);
            assert(query::actual(a,log[j]));
            assert(history::checked(a,log[j].check)==log[j].answer);
        }
    }
    assert(observed(a,rows) =~= t);
    assert forall|i:int| 0<=i<at.len() implies {
        &&& (#[trigger] rows[i]).starts==at[i].starts && rows[i].note==at[i].note
        &&& !(at[i].event is Verify) ==> rows[i]==at[i]
        &&& !(current(t,base,log.len(),i)) ==> rows[i]==at[i]
        &&& (at[i].event is Verify)==(rows[i].event is Verify)
    } by {
        if t[i] is Verify {match at[i].event {
            registry::Event::Enroll(_)=>{},registry::Event::Sign(_,_)=>{},registry::Event::Verify(_)=>{},
        }}
    }
}

pub proof fn same_epochs(rows:Seq<Row>,actual:Seq<Row>,cut:int)
    requires rows.len()==actual.len(),0<=cut<=rows.len(),
        forall|i:int| 0<=i<cut ==> (#[trigger] rows[i]).starts==actual[i].starts,
    ensures owner::epochs(rows,cut)==owner::epochs(actual,cut),
    decreases cut,
{
    if cut>0 {same_epochs(rows,actual,cut-1);}
}

pub open spec fn root_seen<A:Authority,O:online::RawOracle>(a:&A,p:&port::Port<Keys,O>,
    at:Seq<Row>,log:Seq<query::Query>)->bool {
    let pos=positions(observed(a,at),first(p),log.len());
    registry::enrolled(owner::events(at),pos[0],key::identity(log[0].check.key))
}

pub proof fn embedding<A:Authority,O:online::RawOracle>(a:&A,p:&port::Port<Keys,O>,
    at:Seq<Row>,future:Seq<Row>,log:Seq<query::Query>)
    requires faithful(a,p,at),p.joined(log),query::actual_rows(a,log),log.len()>0,
    ensures ({let t=observed(a,at);let pos=positions(t,first(p),log.len());
        let rows=lift(a,at,first(p),log)+future;
        &&& registry::embedded(owner::events(rows),pos,owner::checks(log))
        &&& 0<=pos.last()<at.len()<=rows.len()
        &&& root_seen(a,p,at,log) ==> registry::enrolled(owner::events(rows),pos[0],id()(log[0].check.key))
    }),
{
    let t=observed(a,at);let base=first(p);let pos=positions(t,base,log.len());
    let changed=lift(a,at,base,log);let rows=changed+future;

    assert forall|i:int| 0<=i<log.len() implies 0<=#[trigger] pos[i]<rows.len()
        && owner::events(rows)[pos[i]]==registry::Event::Verify(owner::checks(log)[i]) by {
        located(a,p,at,log,i);
        assert(rows[pos[i]]==changed[pos[i]]);
    }
    assert forall|i:int| 0<=i<log.len()-1 implies #[trigger] pos[i]<pos[i+1] by {
        ord::suffix::<Keys>(p.anchor@,log);
        ord::increasing(t,base+i,base+i+1);
    }
    located(a,p,at,log,log.len()-1);
    assert(pos.last()==pos[log.len()-1]);
    if root_seen(a,p,at,log) {
        let signer=key::identity(log[0].check.key);
        let j=choose|j:int| 0<=j<pos[0] && #[trigger] owner::events(at)[j]==registry::Event::Enroll(signer);
        located(a,p,at,log,0);
        assert(at[j].event==registry::Event::Enroll(signer));
        assert(t[j]==law::Observation::Enroll(signer));
        assert(changed[j]==at[j] && rows[j]==changed[j]);
        assert(owner::events(rows)[j]==registry::Event::Enroll(signer));
    }
}

// The deployment chooses the authentic decision snapshot, never a position
// for a particular check. Future rows are kept separate from that snapshot.
pub proof fn approved_owner<A:Authority,N:Initiator,O:online::RawOracle>(
    a:&A,p:&port::Port<Keys,O>,expected:policy::Policy,wire:Seq<u8>,nonce:&[u8;32],
    approval:client::Approval,now:u64,log:Seq<query::Query>,at:Seq<Row>,future:Seq<Row>)
    requires origin::approved::<A,N>(a,expected,wire,nonce,approval,now,log),
        p.joined(log),faithful(a,p,at),root_seen(a,p,at,log),
    ensures ({let pos=positions(observed(a,at),first(p),log.len());let before=lift(a,at,first(p),log);
        let rows=before+future;let cut=at.len() as int;
        &&& 2<=log.len()<=17 && 0<=pos.last()<cut
        &&& registry::embedded(owner::events(rows),pos,owner::checks(log))
        &&& observed(a,before)==observed(a,at)
        &&& owner::epochs(before,cut)==owner::epochs(at,cut)
        &&& owner::ownership::<Seq<u8>,A,N>(a,id(),rows,pos,log,cut,*nonce,approval)
        &&& owner::ownership::<Seq<u8>,A,N>(a,id(),before,pos,log,cut,*nonce,approval)
    }),
{
    let (e,v,ps)=choose|e:cose::Envelope,v:doc::ParsedClaims,ps:Seq<path::Profile>|
        #[trigger] origin::occurrence::<A,N>(a,expected,wire,nonce,approval,now,log,e,v,ps);
    query::successful_history(a,A::trust_root(),wire.skip(176),log,e,v,ps);
    let pos=positions(observed(a,at),first(p),log.len());let before=lift(a,at,first(p),log);
    let rows=before+future;let cut=at.len() as int;
    embedding(a,p,at,future,log);
    preserves(a,p,at,log);
    same_epochs(before,at,cut);
    assert(rows.take(cut) =~= before);
    owner::owner_from_approval::<Seq<u8>,A,N>(a,id(),rows,pos,cut,expected,wire,nonce,approval,now,log);
}
}

verus! {
pub open spec fn same_records(left:Seq<Row>,right:Seq<Row>)->bool {
    &&& left.len()==right.len()
    &&& forall|i:int| 0<=i<left.len() ==> {
        let r=#[trigger] left[i];let s=right[i];
        &&& r.starts==s.starts && r.note==s.note
        &&& (r.event==s.event || ((r.event is Verify) && (s.event is Verify)))
    }
}

proof fn prior_reports(left:Seq<Row>,right:Seq<Row>,cut:int,k:Seq<u8>,m:Seq<u8>)
    requires same_records(left,right),0<=cut<=left.len(),
    ensures registry::enrolled(owner::events(left),cut,k)==registry::enrolled(owner::events(right),cut,k),
        registry::issued(owner::events(left),cut,k,m)==registry::issued(owner::events(right),cut,k,m),
{
    let a=owner::events(left);let b=owner::events(right);
    assert forall|i:int| 0<=i<cut implies
        (#[trigger] a[i]==registry::Event::Enroll(k))==(b[i]==registry::Event::Enroll(k)) &&
        (a[i]==registry::Event::Sign(k,m))==(b[i]==registry::Event::Sign(k,m)) by {
        assert(left[i].event==right[i].event || ((left[i].event is Verify) && (right[i].event is Verify)));
    }
    if registry::enrolled(a,cut,k) {
        let i=choose|i:int| 0<=i<cut && #[trigger] a[i]==registry::Event::Enroll(k);
        assert(b[i]==registry::Event::Enroll(k));
    }
    if registry::enrolled(b,cut,k) {
        let i=choose|i:int| 0<=i<cut && #[trigger] b[i]==registry::Event::Enroll(k);
        assert(a[i]==registry::Event::Enroll(k));
    }
    if registry::issued(a,cut,k,m) {
        let i=choose|i:int| 0<=i<cut && #[trigger] a[i]==registry::Event::Sign(k,m);
        assert(b[i]==registry::Event::Sign(k,m));
    }
    if registry::issued(b,cut,k,m) {
        let i=choose|i:int| 0<=i<cut && #[trigger] b[i]==registry::Event::Sign(k,m);
        assert(a[i]==registry::Event::Sign(k,m));
    }
}

proof fn notes<A:Authority,N:Initiator>(left:Seq<Row>,right:Seq<Row>,c:Check,j:int)
    requires same_records(left,right),
    ensures owner::explains::<Seq<u8>,A,N>(left,id(),c,j)==owner::explains::<Seq<u8>,A,N>(right,id(),c,j),
{
    if 0<=j<left.len() {
        assert forall|i:int| 0<=i<j+1 implies (#[trigger] left[i]).starts==right[i].starts by {}
        same_epochs(left,right,j+1);
    }
}

proof fn delegated(left:Seq<Row>,right:Seq<Row>,pos:Seq<int>,calls:Seq<Check>,i:int)
    requires same_records(left,right),registry::embedded(owner::events(left),pos,calls),
        registry::enrollment_gap(id(),owner::events(left),pos,calls,i),
    ensures registry::enrollment_gap(id(),owner::events(right),pos,calls,i),
{
    assert forall|j:int| 0<=j<i+1 implies
        #[trigger] registry::issued(owner::events(right),pos[j],id()(calls[j].key),calls[j].message)
        && registry::enrolled(owner::events(right),pos[j],id()(calls[j].key)) by {
        assert(0<=pos[j]<left.len());
        prior_reports(left,right,pos[j],id()(calls[j].key),calls[j].message);
        assert(registry::issued(owner::events(left),pos[j],id()(calls[j].key),calls[j].message));
    }
    let delegate=crate::signed_certificate_subject::subject_key(calls[i].message);
    assert(0<=pos[i+1]<left.len());
    prior_reports(left,right,pos[i+1],id()(delegate),Seq::empty());
}

// All evidence in this predicate is drawn from the original issuer snapshot.
// At the report check the issuer may retain another encoding of the same key.
pub open spec fn result<A:Authority,N:Initiator,O:online::RawOracle>(a:&A,p:&port::Port<Keys,O>,
    at:Seq<Row>,log:Seq<query::Query>,nonce:[u8;32],approval:client::Approval)->bool {
    let es=owner::events(at);let epochs=owner::epochs(at,at.len() as int);
    let t=observed(a,at);let pos=positions(t,first(p),log.len());let calls=owner::checks(log);
    let report=calls.last();let checked=pos.last();
    ||| gate::good_owner(epochs,nonce,approval)
    ||| gate::bad_binding(|b| N::digest(b),epochs,nonce,approval)
    ||| gate::reused_key(epochs,nonce,approval)
    ||| (t[checked]==port::event(online::project::<Keys>(log.last())) &&
         registry::issued(es,checked,id()(report.key),report.message) &&
         !(exists|j:int| j<checked && #[trigger] owner::explains::<Seq<u8>,A,N>(at,id(),report,j)))
    ||| exists|i:int| #[trigger] registry::enrollment_gap(id(),es,pos,calls,i)
    ||| law::monitored(t).missing
}

pub proof fn issuer_owner<A:Authority,N:Initiator,O:online::RawOracle>(
    a:&A,p:&port::Port<Keys,O>,expected:policy::Policy,wire:Seq<u8>,nonce:&[u8;32],
    approval:client::Approval,now:u64,log:Seq<query::Query>,at:Seq<Row>)
    requires origin::approved::<A,N>(a,expected,wire,nonce,approval,now,log),
        p.joined(log),faithful(a,p,at),root_seen(a,p,at,log),
    ensures result::<A,N,O>(a,p,at,log,*nonce,approval),
{
    let base=first(p);let t=observed(a,at);
    let pos=positions(t,base,log.len());let rows=lift(a,at,base,log);
    let calls=owner::checks(log);let report=calls.last();let checked=pos.last();
    approved_owner::<A,N,O>(a,p,expected,wire,nonce,approval,now,log,at,Seq::empty());
    assert(rows+Seq::empty() =~= rows);
    let (e,v,ps)=choose|e:cose::Envelope,v:doc::ParsedClaims,ps:Seq<path::Profile>|
        #[trigger] origin::occurrence::<A,N>(a,expected,wire,nonce,approval,now,log,e,v,ps);
    preserves(a,p,at,log);
    assert forall|i:int| 0<=i<rows.len() implies {
        let r=#[trigger] rows[i];let s=at[i];
        &&& r.starts==s.starts && r.note==s.note
        &&& (r.event==s.event || ((r.event is Verify) && (s.event is Verify)))
    } by {assert((rows[i].event is Verify)==(at[i].event is Verify));}
    assert(same_records(rows,at));
    law::monitor_projection(a,id(),owner::events(rows));
    if owner::unbacked::<Seq<u8>,A,N>(rows,id(),report,checked) {
        located(a,p,at,log,log.len()-1);
        assert(checked==pos[log.len()-1]);
        prior_reports(rows,at,checked,id()(report.key),report.message);
        assert forall|j:int| j<checked implies !#[trigger] owner::explains::<Seq<u8>,A,N>(at,id(),report,j) by {
            notes::<A,N>(rows,at,report,j);
        }
    }
    if exists|i:int| #[trigger] registry::enrollment_gap(id(),owner::events(rows),pos,calls,i) {
        let i=choose|i:int| #[trigger] registry::enrollment_gap(id(),owner::events(rows),pos,calls,i);
        delegated(rows,at,pos,calls,i);
    }
}
}

verus! {
/// Three identical completed verifications, including one before the current
/// call. Independent enrollment and signing rows separate their occurrences.
pub proof fn repeated(exchange:online::Exchange,signer:Seq<u8>,raw:Seq<u8>)
    ensures ({let v=port::event(exchange);
        let t=seq![v,law::Observation::Enroll(signer),v,law::Observation::Sign(signer,raw),v];
        &&& positions(t,1,2)==seq![2int,4int]
        &&& ord::position(t,0)==0 && t[0]==t[2] && t[2]==t[4]
    })
{
    let v=port::event(exchange);
    let t=seq![v,law::Observation::Enroll(signer),v,law::Observation::Sign(signer,raw),v];
    let a=seq![v];let b=a.push(law::Observation::Enroll(signer));let c=b.push(v);
    let d=c.push(law::Observation::Sign(signer,raw));
    assert(t =~= d.push(v));
    assert(a.drop_last() =~= Seq::empty());
    assert(b.drop_last() =~= a);assert(c.drop_last() =~= b);assert(d.drop_last() =~= c);
    assert(t.drop_last() =~= d);
    assert(t.take(0) =~= Seq::empty());assert(t.take(2) =~= b);assert(t.take(4) =~= d);
    reveal_with_fuel(port::verifications,6);
    assert(ord::rank(t,0)==0 && ord::rank(t,2)==1 && ord::rank(t,4)==2);
    ord::unique(t,0,0);ord::unique(t,1,2);ord::unique(t,2,4);
    assert(positions(t,1,2) =~= seq![2int,4int]);
}
}
