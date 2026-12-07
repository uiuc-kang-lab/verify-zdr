use vstd::prelude::*;
use crate::{attestation_acceptance as att, attestation_document as doc, attestation_parser as cose,
    attestation_path as path, client, nitro_client::{Attested, Authority, Initiator}, policy,
    receipt_gate as gate, signed_fields, signed_origin as signed, signing_registry as reg,
    offer_verifier_queries as source, offer_signing_history::{self as history, Check}, signed_certificate_subject as subject};
verus! {

// Epoch starts between registry operations are kept in order before the next operation.
// Notes describe observed signing operations; enrollment and verification need no note.
pub struct Row<K> {
    pub starts:Seq<gate::Epoch>,
    pub event:reg::Event<K>,
    pub note:Option<signed::Signing>,
}
pub open spec fn events<K>(rows:Seq<Row<K>>)->Seq<reg::Event<K>> {
    rows.map(|_:int,row:Row<K>| row.event)
}
pub open spec fn epochs<K>(rows:Seq<Row<K>>,through:int)->Seq<gate::Epoch>
    decreases through,
{
    if through<=0 || through>rows.len() {Seq::empty()}
    else {epochs(rows,through-1)+rows[through-1].starts}
}
proof fn epoch_prefix<K>(rows:Seq<Row<K>>,early:int,late:int)
    requires 0<=early<=late<=rows.len(),
    ensures epochs(rows,early).len()<=epochs(rows,late).len(),
        forall|i:int| 0<=i<epochs(rows,early).len() ==> #[trigger] epochs(rows,late)[i]==epochs(rows,early)[i],
    decreases late-early,
{
    if early<late {
        epoch_prefix(rows,early,late-1);
        assert forall|i:int| 0<=i<epochs(rows,early).len() implies #[trigger] epochs(rows,late)[i]==epochs(rows,early)[i] by {
            assert(epochs(rows,late-1)[i]==epochs(rows,early)[i]);
        }
    }
}
pub open spec fn explains<K,A:Authority,N:Initiator>(rows:Seq<Row<K>>,id:spec_fn(Seq<u8>)->K,
    c:Check, signing:int)->bool {
    &&& 0<=signing<rows.len() && rows[signing].event==reg::Event::Sign(id(c.key),c.message)
    &&& match rows[signing].note {
        None => false,
        Some(note) => id(note.leaf)==id(c.key) && note.input==c.message
            && signed::provisioned::<A,N>(note,epochs(rows,signing+1)),
    }
}
pub open spec fn unbacked<K,A:Authority,N:Initiator>(rows:Seq<Row<K>>,id:spec_fn(Seq<u8>)->K,c:Check,checked:int)->bool {
    &&& 0<=checked<rows.len() && rows[checked].event==reg::Event::Verify(c)
    &&& reg::issued(events(rows),checked,id(c.key),c.message)
    &&& !(exists|j:int| j<checked && #[trigger] explains::<K,A,N>(rows,id,c,j))
}

// Any one faithful note before verification suffices, even with repeated
// signatures and multiple encodings of the same mathematical signer.
pub proof fn prior_epoch<K,A:Authority,N:Initiator>(rows:Seq<Row<K>>,id:spec_fn(Seq<u8>)->K,
    c:Check,j:int,decision:int,payload:Seq<u8>,claims:doc::ParsedClaims,a:client::Approval)
    requires explains::<K,A,N>(rows,id,c,j), j<decision<=rows.len(), c.message==signed::tbs(payload),
        att::parsed(payload,claims), a.claims.measurement@==A::sha256(att::measurement_bytes(claims.pcrs))@,
        a.claims.binding@==claims.report_data@,
    ensures !gate::unissued(|b| N::digest(b),epochs(rows,decision),a),
{
    let note=rows[j].note.unwrap();
    signed::tbs_payload(note.payload,payload);
    let past=epochs(rows,j+1);
    let ep=past[note.epoch as int];
    let decoded=choose|v:doc::ParsedClaims| att::parsed(note.payload,v)
        && ep.measurement==A::sha256(att::measurement_bytes(v.pcrs))@
        && v.report_data==N::digest(gate::binding(|b| N::digest(b),ep.challenge,ep.key,ep.deployment));
    signed_fields::determinate(payload,decoded,claims);
    epoch_prefix(rows,j+1,decision);
    assert(gate::issued(|b| N::digest(b),epochs(rows,decision)[note.epoch as int],a));
}
pub open spec fn checks(log:Seq<source::Query>)->Seq<Check> {
    log.map(|_:int,r:source::Query| r.check)
}
pub open spec fn ownership<K,A:Authority,N:Initiator>(p:&A,id:spec_fn(Seq<u8>)->K,rows:Seq<Row<K>>,pos:Seq<int>,
    log:Seq<source::Query>,decision:int,nonce:[u8;32],a:client::Approval)->bool {
    let es=events(rows);
    let reached=checks(log);
    let sessions=epochs(rows,decision);
    ||| gate::good_owner(sessions,nonce,a)
    ||| gate::bad_binding(|b| N::digest(b),sessions,nonce,a)
    ||| gate::reused_key(sessions,nonce,a)
    ||| unbacked::<K,A,N>(rows,id,reached.last(),pos.last())
    ||| exists|i:int| #[trigger] reg::enrollment_gap(id,es,pos,reached,i)
    ||| reg::run(p,id,es).missing
}
proof fn epoch_extension<K>(rows:Seq<Row<K>>,extra:Seq<Row<K>>,n:int)
    requires 0<=n<=rows.len(),
    ensures epochs(rows,n)==epochs(rows+extra,n),
    decreases n,
{
    if n>0 {epoch_extension(rows,extra,n-1);assert((rows+extra)[n-1]==rows[n-1]);}
}
pub proof fn stable_signing_evidence<K,A:Authority,N:Initiator>(rows:Seq<Row<K>>,extra:Seq<Row<K>>,
    id:spec_fn(Seq<u8>)->K,c:Check,checked:int)
    requires 0<=checked<rows.len(),
    ensures unbacked::<K,A,N>(rows,id,c,checked)==unbacked::<K,A,N>(rows+extra,id,c,checked),
{
    let extended=rows+extra;
    assert forall|j:int| 0<=j<checked implies #[trigger] explains::<K,A,N>(rows,id,c,j)
        ==explains::<K,A,N>(extended,id,c,j) by {
        epoch_extension(rows,extra,j+1);
        assert(rows[j]==extended[j]);
    }
    assert forall|j:int| 0<=j<=checked implies events(rows)[j]==events(extended)[j] by {
        assert(rows[j]==extended[j]);
    }
    assert(reg::issued(events(rows),checked,id(c.key),c.message)==reg::issued(events(extended),checked,id(c.key),c.message));
    assert(rows[checked].event==extended[checked].event);
    if exists|j:int| j<checked && #[trigger] explains::<K,A,N>(rows,id,c,j) {
        let j=choose|j:int| j<checked && #[trigger] explains::<K,A,N>(rows,id,c,j);
        assert(0<=j && explains::<K,A,N>(extended,id,c,j));
    }
    if exists|j:int| j<checked && #[trigger] explains::<K,A,N>(extended,id,c,j) {
        let j=choose|j:int| j<checked && #[trigger] explains::<K,A,N>(extended,id,c,j);
        assert(0<=j && explains::<K,A,N>(rows,id,c,j));
    }
}
proof fn position_bound(pos:Seq<int>,i:int)
    requires 0<=i<pos.len(), forall|j:int| 0<=j<pos.len()-1 ==> #[trigger] pos[j]<pos[j+1],
    ensures pos[i]<=pos.last(),
    decreases pos.len() as int-i,
{
    if i<pos.len()-1 {position_bound(pos,i+1);}
}
pub proof fn before_decision<K>(rows:Seq<Row<K>>,id:spec_fn(Seq<u8>)->K,calls:Seq<Check>,pos:Seq<int>,decision:int)
    requires calls.len()>0,reg::embedded(events(rows),pos,calls),reg::enrolled(events(rows),pos[0],id(calls[0].key)),
        0<=pos.last()<decision<=rows.len(),
    ensures reg::embedded(events(rows.take(decision)),pos,calls),reg::enrolled(events(rows.take(decision)),pos[0],id(calls[0].key)),
{
    let short=rows.take(decision);
    assert forall|i:int| 0<=i<calls.len() implies 0<=#[trigger] pos[i]<events(short).len() && events(short)[pos[i]]==reg::Event::Verify(calls[i]) by {
        position_bound(pos,i);
        assert(rows[pos[i]]==short[pos[i]]);
    }
    let j=choose|j:int| 0<=j<pos[0] && #[trigger] events(rows)[j]==reg::Event::Enroll(id(calls[0].key));
    position_bound(pos,0);
    assert(rows[j]==short[j]);
    assert(events(short)[j]==reg::Event::Enroll(id(calls[0].key)));
}

pub proof fn owner_from_source<K,A:Authority,N:Initiator>(p:&A,id:spec_fn(Seq<u8>)->K,
    rows:Seq<Row<K>>,pos:Seq<int>,decision:int,expected:policy::Policy,wire:Seq<u8>,nonce:&[u8;32],a:client::Approval,
    log:Seq<source::Query>,e:cose::Envelope,v:doc::ParsedClaims,ps:Seq<path::Profile>)
    requires client::approval_matches::<Attested<A,N>>(expected,wire,nonce,a),
        source::attempt(p,A::trust_root(),wire.skip(176),log,true),
        source::identified(p,A::trust_root(),wire.skip(176),log,true,e,v,ps),
        a.claims.measurement@==A::sha256(att::measurement_bytes(v.pcrs))@ && a.claims.binding@==v.report_data@,
        reg::embedded(events(rows),pos,checks(log)),reg::enrolled(events(rows),pos[0],id(checks(log)[0].key)),
        0<=pos.last()<decision<=rows.len(),
    ensures ownership::<K,A,N>(p,id,rows,pos,log,decision,*nonce,a),
{
    let es=events(rows);
    let cs=source::certs(v);
    let calls=checks(log);
    source::successful_history(p,A::trust_root(),wire.skip(176),log,e,v,ps);
    assert forall|i:int| 0<=i<calls.len() implies #[trigger] history::checked(p,calls[i]) by {
        assert(source::actual(p,log[i]) && log[i].answer);
    }
    assert forall|i:int| 0<=i<calls.len()-1 implies #[trigger] subject::subject_key(calls[i].message)==calls[i+1].key by {
        assert(path::certificate_profile(cs[i+1],ps[i+1]));
        subject::signed_subject(cs[i+1],ps[i+1]);
    }
    reg::report_trace::from_checks(p,id,es,pos,calls);
    if !reg::accounted(id,es,pos,calls,calls.len() as int) {return;}
    let last=calls.len() as int-1;
    let c=calls[last];
    assert(reg::issued(es,pos[last],id(c.key),c.message));
    assert(es[pos[last]]==reg::Event::Verify(c));
    if !unbacked::<K,A,N>(rows,id,c,pos[last]) {
        let j=choose|j:int| j<pos[last] && #[trigger] explains::<K,A,N>(rows,id,c,j);
        assert(e.protected@==signed::protected());
        assert(log[last]==source::final_query(p,e,v,ps));
        prior_epoch::<K,A,N>(rows,id,c,j,decision,e.payload@,v,a);
        gate::approval_owner::<Attested<A,N>>(expected,wire,*nonce,a,epochs(rows,decision));
        assert((|b:Seq<u8>| N::digest(b)) =~= (|b:Seq<u8>| <Attested<A,N> as client::Primitives>::digest(b)));
    }
}

pub proof fn owner_from_approval<K,A:Authority,N:Initiator>(p:&A,id:spec_fn(Seq<u8>)->K,
    rows:Seq<Row<K>>,pos:Seq<int>,decision:int,expected:policy::Policy,wire:Seq<u8>,nonce:&[u8;32],a:client::Approval,
    now:u64,log:Seq<source::Query>)
    requires crate::client_approval_query_origin::approved::<A,N>(p,expected,wire,nonce,a,now,log),
        reg::embedded(events(rows),pos,checks(log)), reg::enrolled(events(rows),pos[0],id(checks(log)[0].key)),
        0<=pos.last()<decision<=rows.len(),
    ensures ownership::<K,A,N>(p,id,rows,pos,log,decision,*nonce,a),
        ownership::<K,A,N>(p,id,rows.take(decision),pos,log,decision,*nonce,a),
{
    let (e,v,ps)=choose|e:cose::Envelope,v:doc::ParsedClaims,ps:Seq<path::Profile>|
        #[trigger] crate::client_approval_query_origin::occurrence::<A,N>(p,expected,wire,nonce,a,now,log,e,v,ps);
    source::successful_history(p,A::trust_root(),wire.skip(176),log,e,v,ps);
    owner_from_source::<K,A,N>(p,id,rows,pos,decision,expected,wire,nonce,a,log,e,v,ps);
    before_decision(rows,id,checks(log),pos,decision);
    owner_from_source::<K,A,N>(p,id,rows.take(decision),pos,decision,expected,wire,nonce,a,log,e,v,ps);
}

// A signing entry can be real while the underlying device epoch is unknown.
// Even a later entry declaring that epoch is too late for the earlier note.
pub proof fn later_epoch<K,A:Authority,N:Initiator>(p:&A,id:spec_fn(Seq<u8>)->K,c:Check,
    payload:Seq<u8>,ep:gate::Epoch)
    ensures ({
        let k=id(c.key);
        let note=signed::Signing{leaf:c.key,input:c.message,payload,epoch:0};
        let rows=seq![
            Row{starts:Seq::empty(),event:reg::Event::Enroll(k),note:None},
            Row{starts:Seq::empty(),event:reg::Event::Sign(k,c.message),note:Some(note)},
            Row{starts:seq![ep],event:reg::Event::Verify(c),note:None}];
        unbacked::<K,A,N>(rows,id,c,2) && !reg::run(p,id,events(rows)).missing
    }),
{
    let k=id(c.key);
    let note=signed::Signing{leaf:c.key,input:c.message,payload,epoch:0};
    let rows=seq![
        Row{starts:Seq::empty(),event:reg::Event::Enroll(k),note:None},
        Row{starts:Seq::empty(),event:reg::Event::Sign(k,c.message),note:Some(note)},
        Row{starts:seq![ep],event:reg::Event::Verify(c),note:None}];
    let es=events(rows);
    assert(epochs(rows,2).len()==0) by { reveal_with_fuel(epochs,3); }
    assert(es[1]==reg::Event::Sign(k,c.message));
    assert forall|j:int| j<2 implies !#[trigger] explains::<K,A,N>(rows,id,c,j) by {
        if 0<=j<2 {if j==0 {} else {assert(j==1);}}
    }
    assert(reg::issued(es,2,k,c.message));
    assert(!reg::registry_bad(p,id,es)) by {
        assert forall|j:int| !#[trigger] reg::missing_at(p,id,es,j) by {
            if 0<=j<3 { if j==0 {} else if j==1 {} else {assert(j==2);} }
        }
    }
    reg::table_correspondence(p,id,es);
}

}
