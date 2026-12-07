#!/usr/bin/env python3
"""Verify the online signer adapter and replay the archived public checks."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import sys
import tempfile

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
STAGER=runpy.run_path(str(HERE/'stage.py'))
BINDING=runpy.run_path(str(HERE/'binding.py'))
ROOTS={
    'proof/client-approval-query-origin/evidence.json':STAGER['PRIOR'],
    'proof/client-certificate-links/evidence.json':'c417ed2135c56a46c00cf7192adf2206b1fe99bdbcbc5467f240b19ab9b6f1bc',
    'proof/client-cose-signature/evidence.json':'9ed63a91859f261ac2909dbab3416c07b6a71b2e91be935c2f87758296321b31',
}
CONTROLS=[
    ('substitute signature for raw request','online_signing_adapter','send',
        'self.oracle.send_check_raw(&key,raw,sig);','self.oracle.send_check_raw(&key,sig,sig);'),
    ('replace the live answer','online_signing_adapter','submit',
        'self.oracle.receive_check_raw()','{self.oracle.receive_check_raw();true}'),
    ('charge only completed requests','online_signing_adapter','send',
        'if self.oracle.pending() is Some {1int} else {0int}', 'if self.oracle.pending() is Some {0int} else {0int}'),
    ('change the reached native verdict','online_signing_adapter','reached_decision',
        '(actual==(scalar::valid(sig) && p.signature_valid(point,digest,sig)))','(actual==(scalar::valid(sig) && !p.signature_valid(point,digest,sig)))'),
]

STRUCTURAL=[
    ('replace original certificate preimage','attestation_path','verify_link_online',
        '&cp.signature,bytes,raw,Ghost(false),log,port)', '&cp.signature,&cp.signature,raw,Ghost(false),log,port)'),
    ('send the payload without its COSE structure','attestation_acceptance','authenticate_signature_online',
        'signature,&bytes,raw,Ghost(true),log,port)', 'signature,payload,raw,Ghost(true),log,port)'),
]


def handoff_controls(lib):
    results={}
    for label,module,fn,old,new in STRUCTURAL:
        file=lib.with_name(module+'.rs')
        original=file.read_text()
        try:
            file.write_text(STAGER['once'](original,old,new))
            try:
                BINDING['check'](lib)
            except ValueError as error:
                if 'different executable body '+module+'::'+fn.removesuffix('_online') not in str(error):
                    raise
                results[label]=fn
            else:
                raise ValueError('incorrect raw handoff passed its source binding: '+label)
        finally:
            file.write_text(original)
    return results


def stage(work):
    lib=STAGER['stage'](work)
    BINDING['check'](lib)
    return lib


def run(verus,work):
    lib=stage(work)
    runner=runpy.run_path(str(ROOT/'proof/offer-qualification/check.py'))
    sha=runner['sha']
    for name,digest in ROOTS.items():
        if sha(ROOT/name)!=digest:
            raise ValueError('changed source or archive parent '+name)
    prior=json.loads((ROOT/'proof/client-approval-query-origin/evidence.json').read_bytes())
    for name,digest in prior['tools_sha256'].items():
        if sha(verus.parent/name)!=digest:
            raise ValueError('different verifier '+name)
    args=[verus,'--crate-type','lib','--num-threads','1','--rlimit','60','--triggers-mode','silent']
    count=runner['strict']([*args,'--no-cheating',lib],work)
    handoffs=handoff_controls(lib)
    controls={}
    for label,module,fn,old,new in CONTROLS:
        file=lib.with_name(module+'.rs')
        original=file.read_text()
        try:
            file.write_text(runner['once'](original,old,new))
            status,report=runner['capture']([*args,'--verify-only-module',module,'--verify-function','*'+fn,lib],work,ok=False)
        finally:
            file.write_text(original)
        errors=sorted(set(re.findall(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)$',report,re.M)))
        if (not status or not errors or module+'.rs:' not in report
                or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',report,re.M)
                or re.search(r'timeout|timed out|rlimit|resource limit|error\[E',report,re.I)):
            raise ValueError('unexpected control for '+label+'\n'+report)
        controls[label]=errors
    archive=runpy.run_path(str(HERE/'runtime.py'))['run'](work,lib)
    files=[HERE/name for name in ['check.py','stage.py','adapter.rs','scalars.rs','binding.py','runtime.py','archive.rs']]
    files.extend(ROOT/name for name in ['proof/client-approval-query-origin/check.py','proof/client-approval-query-origin/overlays.py',
        'proof/offer-verifier-queries/erasure.py','tee/nitro/src/verify.rs','tee/nitro/aws-root.der','tee/Cargo.lock',
        'tee/boundary/Cargo.toml','tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin'])
    modules=['online_signing_adapter','p384_signature',*BINDING['NAMES'],'lib']
    return {'schema':1,'parents_sha256':ROOTS,'inputs_sha256':{str(f.relative_to(ROOT)):sha(f) for f in files},
        'staged_modules_sha256':{name:sha(lib.with_name(name+'.rs')) for name in modules},
        'source_binding_sha256':BINDING['check'](lib),'strict_verus_obligations':count,
        'tools_sha256':prior['tools_sha256'],'verus_threads':1,'semantic_controls':controls,'source_handoff_controls':handoffs,'archive':archive,
        'source_entry':'client::approve_online','qualified_entry':'offer_qualification::verify_decoded_online',
        'theorems':['Port::send','Port::submit','dispatch_online','reached_decision','verify_online','prefix'],
        'callback_arguments':['normalized public key','original preimage','96-byte signature'],
        'charges_outstanding_request':True,'source_budget_calls':[16,17],'message_limits_bytes':[1024,16297],
        'pointwise_equivalence_requires_global_alignment':False,'full_caller_requires_alignment':True,
        'historical_archive_is_a_service_approval':False,'host_replay_is_selected_arm64_execution':False,
        'selected_parent_client_sha256':prior['client_sha256']}


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    args=cli.parse_args()
    if args.verus is None:cli.error('source scripts/env.sh or provide --verus')
    with tempfile.TemporaryDirectory(prefix='online-signing-adapter-') as tmp:
        print(json.dumps(run(args.verus.resolve(),Path(tmp)),indent=2,sort_keys=True))
