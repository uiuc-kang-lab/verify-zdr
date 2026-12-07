#!/usr/bin/env python3
"""Verify the public offer's approval and signature queries are from the same call."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STAGER = runpy.run_path(str(HERE/'stage.py'))
BINDING = runpy.run_path(str(HERE/'binding.py'))
PARENT = 'proof/offer-verifier-queries/evidence.json'

CONTROLS = [
    ('different clock return','nitro_client','nitro_client','verify_claims_observed',
        '*time=Ghost(now);','*time=Ghost(0u64);'),
    ('attach the returned claims to empty evidence','nitro_client','nitro_client','verify_claims_at_observed',
        'origin::from_claims(a,root@,bytes@,now,final(log)@,c)',
        'origin::from_claims(a,root@,Seq::empty(),now,final(log)@,c)'),
    ('exchange PCR output for report data','client_approval_query_origin','attestation_acceptance','verify_observed',
        'out.measurement()==P::sha256(att::measurement_bytes(v.pcrs))','out.report_data()==P::sha256(att::measurement_bytes(v.pcrs))'),
    ('use the challenge as the responder key','client_approval_query_origin','client_approval_query_origin','bind_approval',
        '&&& v.report_data==N::digest(preimage::binding_input(nonce,&approval.key,','&&& v.report_data==N::digest(preimage::binding_input(nonce,nonce,'),
    ('receipt uses the wrong query history','client_approval_query_origin','offer_qualification','verify_decoded_observed',
        'approval,r.verification_time,log) && r.verification_time','approval,r.verification_time,Seq::empty()) && r.verification_time'),
]


def staged(work):
    lib, originals = STAGER['stage'](work)
    return lib, BINDING['check'](lib, originals)


def stage(work):
    """Return a #354-authenticated, source-erasure-checked crate for downstream replay."""
    return staged(work)[0]


def run(verus, work):
    lib, erased = staged(work)
    predecessor = json.loads((ROOT/PARENT).read_bytes())
    runner = runpy.run_path(str(ROOT/'proof/offer-qualification/check.py'))
    sha = runner['sha']
    for name, expected in predecessor['tools_sha256'].items():
        if sha(verus.parent/name)!=expected:
            raise ValueError('different verifier '+name)
    args = [verus,'--crate-type','lib','--num-threads','4','--rlimit','60','--triggers-mode','silent']
    count = runner['strict']([*args,'--no-cheating',lib],work)
    results = {}
    for label, changed, target, function, old, new in CONTROLS:
        file = lib.with_name(changed+'.rs')
        original = file.read_text()
        try:
            file.write_text(runner['once'](original,old,new))
            status, report = runner['capture']([*args,'--verify-only-module',target,'--verify-function','*'+function,lib],work,ok=False)
        finally:
            file.write_text(original)
        errors = sorted(set(re.findall(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$', report, re.M)))
        if (not status or not errors or target+'.rs:' not in report
                or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',report,re.M)
                or re.search(r'timeout|timed out|rlimit|resource limit|error\[E',report,re.I)):
            raise ValueError('unexpected mutation result for '+label+'\n'+report)
        results[label] = errors
    files = [HERE/file for file in ['check.py','stage.py','binding.py','overlays.py','origin.rs']]
    files += [ROOT/'proof/offer-verifier-queries/erasure.py',ROOT/'proof/offer-qualification/check.py',
        ROOT/'proof/offer-qualification/offer.rs', ROOT/'tee/nitro/examples/verify-public-offer/approval.rs']
    files += [ROOT/'tee/boundary/src'/file for file in ['attestation_acceptance.rs','attestation_path.rs','client.rs','nitro_client.rs']]
    changed = [*BINDING['FUNCTIONS'],'attestation_path','client_approval_query_origin','lib']
    return {
        'schema': 1, 'parents_sha256': {PARENT:STAGER['PREDECESSOR'], 'proof/offer-qualification/evidence.json':
            predecessor['parents_sha256']['proof/offer-qualification/evidence.json']},
        'inputs_sha256': {str(p.relative_to(ROOT)):sha(p) for p in files},
        'staged_modules_sha256': {name:sha(lib.with_name(name+'.rs')) for name in changed},
        'tools_sha256':predecessor['tools_sha256'], 'executable_erasure_sha256':erased,
        'strict_verus_obligations':count, 'semantic_controls':results,
        'source_entry':'client::approve_observed', 'qualified_entry':'offer_qualification::verify_decoded_observed',
        'theorems':['same_document','from_claims','occurrence','approved','bind_approval','qualified'],
        'client_sha256':predecessor['client_sha256'], 'evidence_offset':176, 'pinned_root_for_qualified_entry':True,
        'observes_one_successful_invocation':True, 'reuses_actual_verifier_result':True,
        'same_document_for_approved_claims_and_queries':True, 'qualified_entry_starts_after_policy_decoding':True,
    }


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    args=cli.parse_args()
    if args.verus is None:
        cli.error('source scripts/env.sh or choose --verus')
    with tempfile.TemporaryDirectory(prefix='client-approval-query-origin-') as work:
        print(json.dumps(run(args.verus.resolve(),Path(work)),indent=2,sort_keys=True))
