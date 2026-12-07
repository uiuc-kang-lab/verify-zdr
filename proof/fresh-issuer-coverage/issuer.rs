// This module follows the original restricted form and audit scanner in the stage.
pub struct Return {
    pub before: Seq<IssueEvent>,
    pub after: Seq<IssueEvent>,
    pub issue: Issuance,
}

impl Return {
    pub open spec fn observed<I:Issuer,A:Authority>(self) -> bool {
        let o = self.issue.offered;
        &&& o.valid::<I>()
        &&& self.after == self.before + issued_events(o.claim, Some(o.bytes@.skip(176)))
        &&& match self.issue.note {
            None => true,
            Some(n) => authenticated_note::<A>(o,n),
        }
    }
}

// The report includes only the bytes the restricted issuer actually returned.
// Measurement is supplied by the monitoring setup; provisioning checks it
// against the PCRs in the signed payload.
pub fn issue_and_audit<I:Issuer,A:Authority,N:Initiator>(i:&mut I, auth:&A, context:usize,
    challenge:[u8;32],key:[u8;32],deployment:[[u8;32];4],request:u32,response:u32,
    Ghost(measurement):Ghost<Seq<u8>>) -> (out:(Formation,Ghost<Option<Return>>))
    requires 0<request<=offer::MAX_APPLICATION, 0<response<=offer::MAX_APPLICATION,
        deployment@[3]==I::digest(preimage::configuration_input(request,response)),
    ensures final(i).activity().len()>=old(i).activity().len(),
        final(i).activity().take(old(i).activity().len() as int)==old(i).activity(),
        match out.1@ {
        Some(r) => r.observed::<I,A>() && r.before==old(i).activity() && r.after==final(i).activity()
            && r.issue.measurement==measurement && out.0 is Offered
            && out.0->Offered_0==r.issue.offered && r.issue.offered.claim.challenge==challenge,
        None => !(out.0 is Offered),
    },
{
    let ghost before=i.activity();
    let out=form(i,context,challenge,key,deployment,request,response);
    proof { assert(i.activity().take(before.len() as int) =~= before); }
    match out {
        Formation::Offered(o) => {
            let note=scan::<I,A,N>(&o,auth);
            let ghost r=Return{before,after:i.activity(),issue:Issuance{offered:o,measurement,note:note@}};
            (Formation::Offered(o),Ghost(Some(r)))
        },
        x => (x,Ghost(None)),
    }
}
