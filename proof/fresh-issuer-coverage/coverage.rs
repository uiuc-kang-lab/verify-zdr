use vstd::prelude::*;
use confined_boundary::{attestation_acceptance as att,attestation_document as doc,
    attestation_parser as cose,binding_monitor as mon,finite_oracle as dist,nitro_client::{Authority,Initiator},
    receipt_gate as gate,signed_fields,signed_origin as origin};
use crate::{issuer::*,setup};
verus! {

pub struct Row {pub test:setup::Trial, pub returned:Seq<Return>,pub at_draw:Seq<IssueEvent>,pub at_test:Seq<IssueEvent>}
pub struct Group {pub before:Seq<Issuance>,pub rows:dist::Law<Row>,pub atom_cap:nat}

pub open spec fn issued_rows(x:Row)->Seq<Issuance> {
    x.returned.map(|_:int,r:Return|r.issue)
}
pub open spec fn tests(xs:dist::Law<Row>)->dist::Law<setup::Trial> {
    xs.map(|_:int,p:(Row,nat)|(p.0.test,p.1))
}
pub open spec fn prefix(a:Seq<IssueEvent>,b:Seq<IssueEvent>)->bool {
    a.len()<=b.len() && b.take(a.len() as int)==a
}
pub open spec fn timed(draw:Seq<IssueEvent>,rs:Seq<Return>,end:Seq<IssueEvent>)->bool {
    &&& prefix(draw,end)
    &&& forall|j:int| 0<=j<rs.len() ==> prefix(draw,(#[trigger] rs[j]).before) && prefix(rs[j].after,end)
}
pub open spec fn admissible<I:Issuer,A:Authority,N:Initiator>(p:Seq<Issuance>,x:Row)->bool {
    let h=p+issued_rows(x);
    &&& setup::valid::<A,N>(x.test)
    &&& x.test.epochs==epochs(h)
    &&& x.test.archive.signs==signs(h)
    &&& timed(x.at_draw,x.returned,x.at_test)
    &&& forall|j:int| 0<=j<x.returned.len() ==> #[trigger] x.returned[j].observed::<I,A>()
}
pub open spec fn valid_group<I:Issuer,A:Authority,N:Initiator>(g:Group)->bool {
    &&& setup::maximum_atom(tests(g.rows),g.atom_cap)
    &&& forall|i:int| 0<=i<g.rows.len() ==> #[trigger] admissible::<I,A,N>(g.before,g.rows[i].0)
}

// The same successful return must account for both the verifier's actual
// signer/input and the challenge/key/deployment/measurement in its approval.
pub open spec fn same_signed_input(n:Note,raw:mon::Raw)->bool {
    n.leaf==raw.leaf && origin::tbs(n.payload)==raw.input
}
pub proof fn checked_signed_input(n:Note,raw:mon::Raw)
    requires same_signed_input(n,raw),
    ensures n.leaf==raw.leaf,origin::tbs(n.payload)==raw.input,
{}
pub open spec fn bound<I:Issuer,A:Authority>(r:Return,t:setup::Trial)->bool {
    match (r.issue.note,t.approval) {
        (Some(n),Some((a,audit))) => r.observed::<I,A>()
            && same_signed_input(n,audit.raw)
            && gate::owner(r.issue.epoch(),t.nonce,a),
        _=>false,
    }
}
pub open spec fn fresh<I:Issuer,A:Authority>(x:Row)->bool {
    exists|j:int| 0<=j<x.returned.len() && #[trigger] bound::<I,A>(x.returned[j],x.test)
}

pub proof fn bound_witness<I:Issuer,A:Authority,N:Initiator>(p:Seq<Issuance>,x:Row)->(j:int)
    requires admissible::<I,A,N>(p,x),fresh::<I,A>(x),
    ensures 0<=j<x.returned.len(), x.test.approval is Some,
        ({
            let r=x.returned[j]; let o=r.issue.offered; let a=x.test.approval.unwrap().0;
            let raw=x.test.approval.unwrap().1.raw; let n=r.issue.note.unwrap();
            &&& r.issue.note is Some && o.valid::<I>() && authenticated_note::<A>(o,n)
            &&& r.after==r.before+issued_events(o.claim,Some(o.bytes@.skip(176)))
            &&& prefix(x.at_draw,r.before) && prefix(r.after,x.at_test)
            &&& raw.leaf==n.leaf && raw.input==origin::tbs(n.payload)
            &&& gate::owner(r.issue.epoch(),x.test.nonce,a)
        }),
{
    choose|j:int| 0<=j<x.returned.len() && #[trigger] bound::<I,A>(x.returned[j],x.test)
}

// When the restricted issuer and client use the same deployment and binding
// hashes, the authorized claim carries the verifier's exact signed report data.
pub proof fn report_data_binding<I:Issuer,A:Authority,N:Initiator>(p:Seq<Issuance>,x:Row)->(j:int)
    requires admissible::<I,A,N>(p,x),fresh::<I,A>(x),
        forall|b:Seq<u8>| #[trigger] I::digest(b)==N::digest(b),
    ensures 0<=j<x.returned.len(),bound::<I,A>(x.returned[j],x.test),
        x.returned[j].issue.offered.claim.binding@==x.test.approval.unwrap().0.claims.binding@,
{
    let j=bound_witness::<I,A,N>(p,x);let r=x.returned[j];let c=r.issue.offered.claim;
    let a=x.test.approval.unwrap().0;
    let ep=r.issue.epoch();
    assert(gate::owner(ep,x.test.nonce,a));assert(ep.deployment==c.deployment);
    assert forall|i:int| 0<=i<4 implies (#[trigger] ep.deployment@[i])@==a.deployment@[i]@ by {}
    assert(c.challenge =~= x.test.nonce);assert(c.key =~= a.key);
    assert forall|i:int| 0<=i<4 implies (#[trigger] c.deployment@[i])==a.deployment@[i] by {
        assert(ep.deployment@[i]@==a.deployment@[i]@);
        assert(c.deployment@[i] =~= a.deployment@[i]);
    }
    assert(c.deployment =~= a.deployment);
    let dep=confined_boundary::preimage::deployment_input(&c.deployment);
    assert(I::digest(dep)==N::digest(dep));
    let input=confined_boundary::preimage::binding_input(&c.challenge,&c.key,&I::digest(dep));
    assert(I::digest(input)==N::digest(input));
    j
}

// Each signing row carries the original index of its authenticated payload,
// even when returned documents without an audit note are interleaved.
proof fn signing_index(h:Seq<Issuance>,s:origin::Signing)
    requires signs(h).contains(s),
    ensures s.epoch<h.len(), h[s.epoch as int].note is Some,
        h[s.epoch as int].note.unwrap().leaf==s.leaf,
        h[s.epoch as int].note.unwrap().payload==s.payload,
        s.input==origin::tbs(s.payload),
    decreases h.len(),
{
    if h.len()>0 {
        let b=h.drop_last();
        if signs(b).contains(s) {
            signing_index(b,s); assert(h[s.epoch as int]==b[s.epoch as int]);
        } else if h.last().note is Some {
            let k=choose|k:int| 0<=k<signs(h).len() && signs(h)[k]==s;
            if k<signs(b).len() {assert(signs(h)[k]==signs(b)[k]);assert(signs(b).contains(s));}
            assert(k==signs(b).len());
        }
    }
}

// Refine Owned and KeyReuse to the particular signing row selected by the
// monitor. Global existence of *some* owner would allow unrelated returns.
proof fn selected_signer<A:Authority,N:Initiator>(t:setup::Trial)->(s:origin::Signing)
    requires setup::valid::<A,N>(t),t.approval is Some,!setup::exception::<A,N>(t),
    ensures t.archive.signs.contains(s), s.epoch<t.epochs.len(),
        mon::matches(s,t.approval.unwrap().1.raw),
        gate::owner(t.epochs[s.epoch as int],t.nonce,t.approval.unwrap().0),
{
    let (a,audit)=t.approval.unwrap(); let ctx=setup::context(t,a); let arc=audit.archive;
    let raw=audit.raw; let reason=mon::select::<A,N>(ctx,audit);
    mon::classify::<A,N>(ctx,audit);
    assert(reason is Owned || reason is KeyReuse);
    assert(mon::prior(arc,raw));
    let i=choose|i:int| 0<=i<arc.signs.len() && arc.signs[i].leaf==raw.leaf && arc.signs[i].input==raw.input;
    let s=arc.signs[i]; let e=t.epochs[s.epoch as int];
    assert(origin::provisioned::<A,N>(s,t.epochs));
    let d=|b:Seq<u8>|N::digest(b);
    let x=gate::binding(d,t.nonce,a.key,a.deployment);
    let y=gate::binding(d,e.challenge,e.key,e.deployment);
    let f=confined_boundary::preimage::deployment_input(&a.deployment);
    let g=confined_boundary::preimage::deployment_input(&e.deployment);
    assert(x==y && f==g);
    gate::binding_fields(t.nonce,a.key,N::digest(f));gate::binding_fields(e.challenge,e.key,N::digest(g));
    gate::deployment_fields(a.deployment);gate::deployment_fields(e.deployment);
    assert forall|j:int| 0<=j<4 implies (#[trigger] e.deployment@[j])@==a.deployment@[j]@ by {
        assert(f.subrange(31+j*32,63+j*32)==g.subrange(31+j*32,63+j*32));
    }
    let (auth,now,env,v)=choose|auth:A,now:u64,env:cose::Envelope,v:doc::ParsedClaims|
        #[trigger] origin::verified::<A>(auth,now,audit.bytes,a.claims,env,v,raw.leaf)
        && origin::tbs(env.payload@)==raw.input && env.signature@==raw.signature;
    origin::tbs_payload(s.payload,env.payload@);
    let u=choose|u:doc::ParsedClaims| att::parsed(s.payload,u)
        && e.measurement==A::sha256(att::measurement_bytes(u.pcrs))@
        && u.report_data==N::digest(gate::binding(|z|N::digest(z),e.challenge,e.key,e.deployment));
    signed_fields::determinate(s.payload,u,v);
    s
}

pub proof fn accepted_origin<I:Issuer,A:Authority,N:Initiator>(p:Seq<Issuance>,x:Row)
    requires admissible::<I,A,N>(p,x), x.test.approval is Some,
    ensures setup::in_archive(epochs(p),x.test.nonce) || setup::exception::<A,N>(x.test)
        || fresh::<I,A>(x),
{
    if setup::exception::<A,N>(x.test) {return;}
    let t=x.test; let s=selected_signer::<A,N>(t); let h=p+issued_rows(x); let j=s.epoch as int;
    signing_index(h,s);
    assert(epochs(h)[j]==h[j].epoch());
    if j<p.len() {
        assert(h[j]==p[j]);assert(epochs(p)[j]==p[j].epoch());
        assert(setup::in_archive(epochs(p),t.nonce));
    } else {
        let k=j-p.len() as int;
        assert(h[j]==issued_rows(x)[k]);assert(issued_rows(x)[k]==x.returned[k].issue);
        assert(x.returned[k].observed::<I,A>());
        assert(bound::<I,A>(x.returned[k],t));
    }
}
}
