// Public offer acceptance as a test of an ideal attestation setup.
use vstd::prelude::*;
use confined_boundary::{attestation_document as doc,
    attestation_parser as cose, binding_monitor as mon, challenge_sampling as sample,
    client, finite_oracle as dist, nitro_client::{Attested,Authority,Initiator}, policy,
    receipt_attempts::ApprovalRecord, receipt_gate::{self,Epoch}, signed_origin as signed};

verus! {

pub struct Trial {
    pub nonce: [u8;32],
    pub epochs: Seq<Epoch>,
    pub archive: mon::Archive,
    pub offer: Seq<u8>,
    pub approval: Option<(client::Approval, mon::Audit)>,
}

pub open spec fn context(t: Trial, approval: client::Approval) -> ApprovalRecord {
    ApprovalRecord {challenge:t.nonce, approval, log:t.epochs}
}

pub open spec fn valid<A:Authority,N:Initiator>(t: Trial) -> bool {
    match t.approval {
        None => true,
        Some((approval,audit)) => audit.archive == t.archive
            && audit.bytes == t.offer.subrange(176,t.offer.len() as int)
            && mon::checked::<A,N>(context(t,approval),audit),
    }
}

proof fn observation<A:Authority,N:Initiator>(encoded:Seq<u8>, a:client::Approval,
    nonce:[u8;32], expected:policy::Policy, epochs:Seq<Epoch>, archive:mon::Archive)
    -> (audit:mon::Audit)
    requires client::approval_matches::<Attested<A,N>>(expected,encoded,&nonce,a),
    ensures audit.archive == archive, audit.bytes == encoded.subrange(176,encoded.len() as int),
        mon::checked::<A,N>(ApprovalRecord{challenge:nonce,approval:a,log:epochs},audit),
{
    let ev = encoded.subrange(176,encoded.len() as int);
    signed::authenticated_report::<A,N>(ev,a,archive.leaves,archive.signs,epochs);
    assert(exists|auth:A,now:u64,e:cose::Envelope,v:doc::ParsedClaims,k:Seq<u8>|
        #[trigger] signed::verified::<A>(auth,now,ev,a.claims,e,v,k));
    let (auth,now,e,v,k)=choose|auth:A,now:u64,e:cose::Envelope,v:doc::ParsedClaims,k:Seq<u8>|
        #[trigger] signed::verified::<A>(auth,now,ev,a.claims,e,v,k);
    let raw=mon::Raw{leaf:k,input:signed::tbs(e.payload@),signature:e.signature@};
    assert(signed::verified::<A>(auth,now,ev,a.claims,e,v,raw.leaf)
        && signed::tbs(e.payload@)==raw.input && e.signature@==raw.signature);
    assert(mon::from_client::<A>(ev,a,raw));
    mon::Audit{bytes:ev,raw,archive}
}

// A verifier under the fixed public policy, including its normal initiator
// setup. Its only visible output here is one bit of its own success state.
pub fn test_offer<A:Authority,N:Initiator>(p:&mut Attested<A,N>,expected:policy::Policy,
    nonce:&[u8;32],offer:&[u8],Ghost(epochs):Ghost<Seq<Epoch>>,Ghost(archive):Ghost<mon::Archive>)
    -> (out:(bool,Ghost<Trial>))
    ensures out.0 == (out.1@.approval is Some), valid::<A,N>(out.1@),
        out.1@.nonce==*nonce, out.1@.offer==offer@,
        out.1@.epochs==epochs, out.1@.archive==archive,
{
    let mut first=[0u8;48];
    let got=client::approve(p,expected,nonce,offer,&mut first);
    if let Some(accepted)=got {
        let ghost a=accepted.approval();
        proof {client::accepted_binding::<Attested<A,N>>(expected,offer@,nonce,accepted,first@);}
        let tracked_audit=Ghost(observation::<A,N>(offer@,a,*nonce,expected,epochs,archive));
        (true,Ghost(Trial{nonce:*nonce,offer:offer@,epochs,archive,approval:Some((a,tracked_audit@))}))
    } else {
        (false,Ghost(Trial{nonce:*nonce,offer:offer@,epochs,archive,approval:None}))
    }
}

pub open spec fn matched(t:Trial)->bool {
    exists|i:int| 0<=i<t.epochs.len() && #[trigger] t.epochs[i].challenge@ == t.nonce@
}

pub open spec fn exception<A:Authority,N:Initiator>(t:Trial) -> bool {
    match t.approval {
        None=>false,
        Some((a,audit))=> {
            let r=context(t,a);
            match mon::select::<A,N>(r,audit) {
                mon::Reason::Game(q)=>mon::wins::<A,N>(audit.archive,q),
                mon::Reason::Uncovered=>!audit.archive.leaves.contains(audit.raw.leaf),
                mon::Reason::Provisioning(i)=>i<audit.archive.signs.len()
                    && mon::matches(audit.archive.signs[i as int],audit.raw)
                    && !signed::provisioned::<A,N>(audit.archive.signs[i as int],t.epochs),
                _=>false,
            }
        }
    }
}

pub proof fn accepted_needs_setup<A:Authority,N:Initiator>(t:Trial)
    requires valid::<A,N>(t), t.approval is Some,
    ensures matched(t) || exception::<A,N>(t),
{
    let (a,audit)=t.approval.unwrap();
    let c=context(t,a);
    mon::classify::<A,N>(c,audit);
    match mon::select::<A,N>(c,audit) {
        mon::Reason::Owned=>{
            let i=choose|i:int| 0<=i<t.epochs.len() && #[trigger] receipt_gate::owner(t.epochs[i],t.nonce,a);
            assert(t.epochs[i].challenge@ == t.nonce@);
        },
        mon::Reason::KeyReuse=>{
            let i=choose|i:int| 0<=i<t.epochs.len() && #[trigger] receipt_gate::owner(t.epochs[i],t.nonce,a);
            assert(t.epochs[i].challenge@ == t.nonce@);
        },
        _=>{},
    }
}

pub open spec fn accepted(t:Trial)->nat {if t.approval is Some {1} else {0}}
pub open spec fn available<A:Authority,N:Initiator>(t:Trial)->nat {
    if matched(t) || exception::<A,N>(t) {1} else {0}
}
pub proof fn acceptance_mass<A:Authority,N:Initiator>(xs:dist::Law<Trial>)
    requires forall|i:int| 0<=i<xs.len() ==> #[trigger] valid::<A,N>(xs[i].0),
    ensures dist::expectation(xs,|t:Trial| accepted(t)) <= dist::expectation(xs,|t:Trial| available::<A,N>(t)),
    decreases xs.len(),
{
    if xs.len()>0 {
        let before=xs.drop_last();
        assert forall|i:int| 0<=i<before.len() implies #[trigger] valid::<A,N>(before[i].0) by {assert(before[i]==xs[i]);}
        acceptance_mass::<A,N>(before);
        let t=xs.last().0;
        if t.approval is Some {accepted_needs_setup::<A,N>(t);}
        assert(accepted(t)<=available::<A,N>(t));
        vstd::arithmetic::mul::lemma_mul_inequality(accepted(t) as int,available::<A,N>(t) as int,xs.last().1 as int);
        assert(xs.last().1*accepted(t)<=xs.last().1*available::<A,N>(t)) by(nonlinear_arith)
            requires accepted(t)*xs.last().1<=available::<A,N>(t)*xs.last().1;
    }
}

// Use the two population masses directly; the experiments may have different
// denominators. The rational error budget is eps_num / eps_den.
pub proof fn required_security_error<A:Authority,N:Initiator>(ideal:dist::Law<Trial>,
    real_total:nat,real_pass:nat,ideal_total:nat,eps_num:nat,eps_den:nat)
    requires 0<real_total, real_pass<=real_total, 0<ideal_total, 0<eps_den,
        ideal_total==dist::expectation(ideal,|_:Trial|1nat),
        forall|i:int| 0<=i<ideal.len() ==> #[trigger] valid::<A,N>(ideal[i].0),
        // Necessary one-sided consequence of the claimed two-sided guarantee.
        real_pass*ideal_total*eps_den <=
            dist::expectation(ideal,|t:Trial| accepted(t))*real_total*eps_den + eps_num*real_total*ideal_total,
    ensures real_pass*ideal_total*eps_den <=
            dist::expectation(ideal,|t:Trial| available::<A,N>(t))*real_total*eps_den + eps_num*real_total*ideal_total,
{
    acceptance_mass::<A,N>(ideal);
    let a=dist::expectation(ideal,|t:Trial| accepted(t)); let b=dist::expectation(ideal,|t:Trial| available::<A,N>(t));
    assert(a*real_total*eps_den<=b*real_total*eps_den) by(nonlinear_arith)
        requires a<=b, real_total>=0, eps_den>=0;
}

pub open spec fn in_archive(h:Seq<Epoch>,nonce:[u8;32])->bool {
    exists|i:int| 0<=i<h.len() && #[trigger] h[i].challenge@==nonce@
}
pub open spec fn hit(h:Seq<Epoch>,t:Trial)->nat {if in_archive(h,t.nonce) {1} else {0}}
pub open spec fn one(c:[u8;32],t:Trial)->nat {if c@==t.nonce@ {1} else {0}}
pub open spec fn atom_mass(xs:dist::Law<Trial>,c:[u8;32])->nat {
    dist::expectation(xs,|t:Trial| one(c,t))
}
pub open spec fn maximum_atom(xs:dist::Law<Trial>,cap:nat)->bool {
    forall|c:[u8;32]| #[trigger] atom_mass(xs,c)<=cap
}

// This is a union bound over the pre-challenge archive. No independence of the
// other fields in an execution, or of the archived entries, is needed.
pub proof fn archive_hit_mass(xs:dist::Law<Trial>,h:Seq<Epoch>,cap:nat)
    requires maximum_atom(xs,cap),
    ensures dist::expectation(xs,|t:Trial| hit(h,t))<=h.len()*cap,
    decreases h.len(),
{
    if h.len()==0 {
        assert forall|t:Trial| #[trigger] hit(h,t)==0 by {}
        dist::constant(xs,|t:Trial|hit(h,t),0);
    } else {
        let before=h.drop_last(); let c=h.last().challenge;
        archive_hit_mass(xs,before,cap);
        assert forall|t:Trial| #[trigger] hit(h,t)<=hit(before,t)+one(c,t) by {
            if in_archive(h,t.nonce) {
                let i=choose|i:int| 0<=i<h.len() && #[trigger] h[i].challenge@==t.nonce@;
                if i<before.len() {assert(before[i]==h[i]); assert(in_archive(before,t.nonce));}
            }
        }
        confined_boundary::online_distribution::expectation_bound(xs,|t:Trial|hit(h,t),
            |t:Trial|hit(before,t),|t:Trial|one(c,t));
        assert(atom_mass(xs,c)<=cap);
        assert(h.len()*cap==before.len()*cap+cap) by(nonlinear_arith) requires h.len()==before.len()+1;
    }
}

proof fn agree_on_rows<X>(xs:dist::Law<X>,f:spec_fn(X)->nat,g:spec_fn(X)->nat)
    requires forall|i:int| 0<=i<xs.len() ==> #[trigger] f(xs[i].0)==g(xs[i].0),
    ensures dist::expectation(xs,f)==dist::expectation(xs,g),
    decreases xs.len(),
{
    if xs.len()>0 {
        let b=xs.drop_last();
        assert forall|i:int| 0<=i<b.len() implies #[trigger] f(b[i].0)==g(b[i].0) by {assert(b[i]==xs[i]);}
        agree_on_rows(b,f,g);
    }
}

// Apart from archive hits, an accepted offer needs a concrete coverage,
// provisioning, signature-origin or binding-hash event from the verifier.
pub proof fn fixed_archive_mass<A:Authority,N:Initiator>(xs:dist::Law<Trial>,h:Seq<Epoch>,cap:nat)
    requires maximum_atom(xs,cap),
        forall|i:int| 0<=i<xs.len() ==> #[trigger] valid::<A,N>(xs[i].0) && xs[i].0.epochs==h,
    ensures dist::expectation(xs,|t:Trial|accepted(t)) <=
        h.len()*cap + dist::expectation(xs,|t:Trial| if exception::<A,N>(t) {1nat}else{0nat}),
{
    let bad=|t:Trial| if exception::<A,N>(t) {1nat}else{0nat};
    let only=|t:Trial| if valid::<A,N>(t) && t.epochs==h {accepted(t)} else {0nat};
    assert forall|i:int| 0<=i<xs.len() implies #[trigger] only(xs[i].0)==accepted(xs[i].0) by {assert(valid::<A,N>(xs[i].0));assert(xs[i].0.epochs==h);}
    agree_on_rows(xs,only,|t:Trial| accepted(t));
    assert forall|t:Trial| #[trigger] only(t)<=hit(h,t)+bad(t) by {
        if valid::<A,N>(t) && t.epochs==h && t.approval is Some {
            accepted_needs_setup::<A,N>(t);
        }
    }
    confined_boundary::online_distribution::expectation_bound(xs,only,|t:Trial|hit(h,t),bad);
    archive_hit_mass(xs,h,cap);
}

pub proof fn uniform_fresh_offer<A:Authority,N:Initiator>(xs:dist::Law<Trial>,h:Seq<Epoch>,cap:nat)
    requires maximum_atom(xs,cap), dist::weight(xs)==sample::space()*cap, 0<cap,
        forall|i:int| 0<=i<xs.len() ==> #[trigger] valid::<A,N>(xs[i].0) && xs[i].0.epochs==h,
    ensures dist::expectation(xs,|t:Trial|accepted(t))*sample::space() <=
            h.len()*dist::weight(xs)
                + dist::expectation(xs,|t:Trial| if exception::<A,N>(t) {1nat}else{0nat})*sample::space(),
{
    fixed_archive_mass::<A,N>(xs,h,cap);
    let a=dist::expectation(xs,|t:Trial|accepted(t));
    let e=dist::expectation(xs,|t:Trial|if exception::<A,N>(t) {1nat}else{0nat});
    let n=sample::space(); let m=h.len();
    assert(a*n<=m*dist::weight(xs)+e*n) by(nonlinear_arith)
        requires a<=m*cap+e, dist::weight(xs)==n*cap, n>=0;
}

pub open spec fn pass_mass(xs:dist::Law<Trial>)->nat {
    dist::expectation(xs,|t:Trial|accepted(t))
}
pub open spec fn distance(real_runs:dist::Law<Trial>,ideal:dist::Law<Trial>)->nat {
    let x=pass_mass(real_runs)*dist::weight(ideal);
    let y=pass_mass(ideal)*dist::weight(real_runs);
    if x>=y {(x-y) as nat} else {(y-x) as nat}
}

// These are independent experiments. Divide both sides by the product of
// their masses to obtain the probability lower bound for this one public bit.
pub proof fn observable_gap<A:Authority,N:Initiator>(real_runs:dist::Law<Trial>,
    ideal:dist::Law<Trial>,h:Seq<Epoch>,cap:nat)
    requires maximum_atom(ideal,cap),
        forall|i:int| 0<=i<ideal.len() ==> #[trigger] valid::<A,N>(ideal[i].0) && ideal[i].0.epochs==h,
    ensures pass_mass(real_runs)*dist::weight(ideal) <= distance(real_runs,ideal)
        + (h.len()*cap+dist::expectation(ideal,|t:Trial|if exception::<A,N>(t){1nat}else{0nat}))*dist::weight(real_runs),
{
    fixed_archive_mass::<A,N>(ideal,h,cap);
    let b=h.len()*cap+dist::expectation(ideal,|t:Trial|if exception::<A,N>(t){1nat}else{0nat});
    assert(pass_mass(ideal)*dist::weight(real_runs)<=b*dist::weight(real_runs)) by(nonlinear_arith)
        requires pass_mass(ideal)<=b, dist::weight(real_runs)>=0;
}

pub proof fn no_issuance_gap<A:Authority,N:Initiator>(real_runs:dist::Law<Trial>,ideal:dist::Law<Trial>)
    requires forall|i:int| 0<=i<ideal.len() ==> #[trigger] valid::<A,N>(ideal[i].0)
        && !matched(ideal[i].0) && !exception::<A,N>(ideal[i].0),
    ensures pass_mass(ideal)==0, distance(real_runs,ideal)==pass_mass(real_runs)*dist::weight(ideal),
{
    assert forall|i:int| 0<=i<ideal.len() implies #[trigger] accepted(ideal[i].0)==0 by {
        let t=ideal[i].0;
        assert(valid::<A,N>(t)); assert(!matched(t)); assert(!exception::<A,N>(t));
        if t.approval is Some {accepted_needs_setup::<A,N>(t);}
    }
    agree_on_rows(ideal,|t:Trial|accepted(t),|_:Trial|0nat);
    dist::constant(ideal,|_:Trial|0nat,0);
}
}
