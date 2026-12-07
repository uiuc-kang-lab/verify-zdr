#!/usr/bin/env python3
"""Replay the original service with its sealed-response/receipt postcondition."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STAGE = runpy.run_path(str(HERE/'stage.py'))
BIND = runpy.run_path(str(HERE/'binding.py'))
RUN = runpy.run_path(str(ROOT/'proof/offer-qualification/check.py'))
sha = STAGE['sha']
CONTROLS = (
    ('lose the actual handler row','interrupted_service_evidence','reference',
     'after.calls()==before.calls().push((e.request.skip(9),e.produced,e.completion))', 'after.calls()==before.calls()'),
    ('promote a partial write into the whole frame','interrupted_service_evidence','actual_write',
     'ensures after==base+after.skip(base.len() as int), effects::prefix', 'ensures after==base+bytes, effects::prefix'),
    ('drop the first byte of the receipt prefix','interrupted_service_evidence','actual_read',
     'effects::frame_read(result,after.skip(base.len() as int),buffer,32),',
     'effects::frame_read(result,after.skip(base.len() as int+1),buffer,32),'),
    ('extract a sealed response after only the handshake','interrupted_service_response','response_attempt',
     'requires self.valid(),self.data().events.len()==3,','requires self.valid(),self.data().events.len()==2,'),
    ('treat a failed frame flush as success','effects','write_frame',
     'if !io.flush() { return Err(Error::Io); }', 'if !io.flush() { return Ok(()); }'),
    ('associate a different ciphertext digest with the handler response','effects','serve',
     'response:plaintext,response_cipher:ciphertext,receipt:P::digest(ciphertext)@}',
     'response:plaintext,response_cipher:ciphertext,receipt:P::digest(offer_bytes)@}'),
)


def stage(work):
    lib = STAGE['stage'](work)
    BIND['check'](lib)
    return lib


def parents(verus):
    p = STAGE['PARENT']/'evidence.json'
    if sha(p)!=STAGE['PARENT_SHA']:
        raise ValueError('different duplex parent')
    parent = json.loads(p.read_bytes())
    for name, digest in (parent['inputs_sha256'] | parent['parents_sha256']).items():
        if sha(ROOT/name)!=digest:
            raise ValueError('different parent input '+name)
    for name, digest in parent['tools_sha256'].items():
        if sha(verus.parent/name)!=digest:
            raise ValueError('different verifier '+name)
    return parent


def controls(verus, flags, lib, work):
    results = {}
    for label, module, function, before, after in CONTROLS:
        path = lib.with_name(module+'.rs')
        original = path.read_text()
        try:
            path.write_text(STAGE['once'](original,before,after))
            rc, log = RUN['capture']([verus,*flags,'--verify-only-module',module,'--verify-function','*'+function,lib],work,ok=False)
        finally:
            path.write_text(original)
        errors = set(re.findall(r'^error: (postcondition not satisfied|precondition not satisfied|assertion failed)$', log, re.M))
        if (not rc or not errors or not re.search(re.escape(path.name)+r':\d+:\d+',log)
                or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M)
                or re.search(r'timed out|timeout|rlimit|resource limit|error\[E',log,re.I)):
            raise ValueError('different rejection for '+label+'\n'+log)
        results[label] = {'function':module+'::'+function,'diagnostics':sorted(errors)}
    return results


def check(verus, work):
    parent = parents(verus)
    lib = stage(work)
    digest = BIND['check'](lib)
    if digest!=parent['service_erasure_sha256']:
        raise ValueError('different original executable service')
    flags = ['--crate-type','lib','--crate-name','confined_boundary','--num-threads','1','--rlimit','60','--triggers-mode','silent']
    count = RUN['strict']([verus,*flags,'--no-cheating',lib],work)
    rejected = controls(verus,flags,lib,work)
    sysroot = Path(subprocess.check_output(['rustc','--print','sysroot'],text=True).strip())
    erased = {'rustc':sha(sysroot/'bin/rustc'),'libvstd.rlib':sha(verus.parent/'libvstd.rlib')}
    if erased != {'rustc':'5073422953727c9427a76b7fce03aa9404da46315e5a1e4965389512a41e8db0',
                  'libvstd.rlib':'9a429a0f60ef6cbf459217d30f79a8b34be946cae6870c485f47d1ac4d387d2b'}:
        raise ValueError('different Rust compiler or erased vstd')
    host = runpy.run_path(str(HERE/'runtime.py'))['run'](verus,work/'host',lib)
    files = [p for p in HERE.iterdir() if p.suffix in ('.py','.md','.rs')]
    files += [ROOT/'proof/ideal-attestation/prelude_vectors.rs', ROOT/'tee/boundary/src/effects.rs',
              ROOT/'tee/boundary/src/server.rs', ROOT/'tee/boundary/src/offer.rs',
              ROOT/'proof/offer-verifier-queries/erasure.py']
    return {
        'schema':1, 'parents_sha256':{str((STAGE['PARENT']/'evidence.json').relative_to(ROOT)):STAGE['PARENT_SHA']},
        'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in files},
        'staged_modules_sha256':{str(p.relative_to(lib.parent)):sha(p) for p in sorted(lib.parent.rglob('*.rs'))},
        'strict_verus_obligations':count,'verus_threads':1,'crate_rlimit':60,'service_rlimit':180,'tools_sha256':parent['tools_sha256'],
        'erased_tools_sha256':erased,'service_erasure_sha256':digest,'semantic_controls':rejected,'runtime':host,
        'report_schema':{'producer':'effects::serve','unconditional_wrapper':'interrupted_service_response::serve',
            'return':'ServiceReturn::data','extraction':'ServiceReturn::response_attempt','condition':'third emission attempted',
            'states':['WriteStopped','ReadStopped','InvalidReceipt','Confirmed'],
            'actual_handler_relation':'sealed','actual_wire_relation':'attempted','events_and_deployment':'linked'},
        'reference_projection_is_actual_receipt_delivery':False,
        'native_hardware_run':False,'fixture_cryptographic_primitives':False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    parser.add_argument('--check',action='store_true')
    args = parser.parse_args()
    if not args.verus:
        parser.error('source scripts/env.sh or provide --verus')
    with tempfile.TemporaryDirectory(prefix='interrupted-service-response-') as tmp:
        result = check(args.verus.resolve(),Path(tmp))
    output = json.dumps(result,sort_keys=True,indent=2)+'\n'
    if args.check:
        if output!=(HERE/'evidence.json').read_text():
            raise ValueError('interrupted service evidence differs')
        print('matched interrupted service response evidence')
    else:
        print(output,end='')


if __name__=='__main__':
    main()
