"""Verify the concrete Producer behind the enrolled service's application port."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PORT = 'proof/transparent-issued-service/evidence.json'
MODEL = 'proof/model-decoder/application-result-evidence.json'
REPLAY = 'proof/receipt-interruption-replay/evidence.json'
CAUSAL = 'proof/causal-issued-application/evidence.json'
PARENTS = {
    PORT: 'aa2e299163954983ccd8f500c0807e94f8b43a250b10f53b4ae94eebc62fd623',
    MODEL: 'be7dffc8a8f734c1ba06d4d4ac9bf01a032fd5a54d9c8d7ce922205b03a4607c',
    REPLAY: '68a43cc75bd3e04eeea8cea93c93018b753e45a2bf6ffbc7f8c2d233dfd98f38',
    CAUSAL: 'b2c37a4a170fe15cf1b5a3e447f6532cc3d3c42b81d22cc797e7391622f43234',
}


def sha(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    loaded = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loaded)
    return loaded


def run(cmd, work):
    p = subprocess.run(cmd, cwd=work, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, env=os.environ | {'RUST_MIN_STACK':'67108864'})
    if p.returncode:
        raise ValueError(f'{cmd[0]} exit {p.returncode}: '+p.stdout[-14000:])
    return p.stdout


def verified(cmd, work):
    log = run(cmd, work)
    m = re.search(r'^verification results:: (\d+) verified, 0 errors$', log, re.M)
    if not m or 'partial verification' in log:
        raise ValueError(log)
    print(str(cmd[cmd.index('--crate-name')+1])+': '+m[0],file=sys.stderr,flush=True)
    return int(m[1])


def strengthen_extent(src):
    # Only specifications change. The actual response slice and invocation are
    # the parent's production statements, which the strengthened crate rechecks.
    def extend(file, old, new):
        path=src/file
        s=path.read_text()
        if s.count(old)!=1:
            raise ValueError('changed capacity contract '+file)
        path.write_text(s.replace(old,new))
    anchor='old(handler).calls().len() <= final(handler).calls().len() <= old(handler).calls().len() + 1,'
    extend('composition.rs',anchor,anchor+"""
        final(handler).calls().len() > old(handler).calls().len() ==>
            final(handler).calls().last().1.len() == maximum_response,""")
    anchor='&&& t.outgoing(self.response,self.record)'
    extend('bridge.rs',anchor,anchor+"""
        &&& self.after.calls().last().1.len()==self.live.limits().1""")


def setup(work, v):
    for rel, pin in PARENTS.items():
        if sha(ROOT/rel) != pin:
            raise ValueError('changed proof parent '+rel)
    model = json.loads((ROOT/MODEL).read_bytes())
    for path, want in model['inputs_sha256'].items():
        if sha(ROOT/path) != want:
            raise ValueError('changed model proof source '+path)
    causal = json.loads((ROOT/CAUSAL).read_bytes())
    stage = module('issued_service_stage', (ROOT/CAUSAL).with_name('stage.py'))
    b = stage.stage(ROOT,work,v)
    if {p.name:sha(p) for p in b.parent.glob('*.rs')} != causal['staged_sha256']:
        raise ValueError('changed verified participant or service port')
    strengthen_extent(b.parent)
    decoder = (ROOT/MODEL).parent
    sys.path.insert(0,str(decoder))
    from check_application_receipt import write_modules, MODULES
    inf = work/'model/src'
    prod = work/'producer'
    shutil.copytree(ROOT/'src',inf)
    shutil.copytree(ROOT/'models/tokenizer',work/'model/models/tokenizer')
    shutil.copytree(ROOT/'tee/producer/src',prod)
    write_modules(inf, MODULES)
    with (inf/'lib.rs').open('a') as f:
        f.write('\n#[cfg(verus_keep_ghost)] mod production {pub use crate::tokenizer::verified_decode::{width,continuation};}\n')
    write_modules(prod, ('application_record',))
    with (prod/'lib.rs').open('a') as f:
        f.write('\npub mod issued_model;\n')
    run(['bash',ROOT/'scripts/verify-stdlib.sh',work],work)
    return b,inf/'lib.rs',prod/'lib.rs'


def build_args(v, work, name, deps):
    cmd = [v,'--crate-name',name,'--crate-type','lib','--num-threads','1','--triggers-mode','silent',
           '--rlimit','50','-L',f'dependency={work}']
    for d in deps:
        cmd.extend(['--import',f'{d}={work}/{"std" if d=="tokenizer_std_specs" else d}.vir',
                    '--extern',f'{d}={work}/lib{d}.rlib'])
    if name == 'confined_inference':
        cmd.extend(['--cfg','feature="decoder"','--cfg','feature="tokenizer"'])
    return cmd


def compile_crate(v, work, name, deps, src):
    return verified([*build_args(v,work,name,deps),'--no-cheating','--compile','--export',
                     work/(name+'.vir'),'--out-dir',work,'-C','opt-level=2',src],work)


CONTROLS = {
    'wrong_plaintext_id': ('native_agreement','application_record::wire(c.live.channel().incoming(c.request).unwrap(),0,answer)',
                           'application_record::wire(c.live.channel().incoming(c.request).unwrap().skip(1),0,answer)'),
    'substitute_ciphertext': ('specialize','c.live.channel().outgoing(c.response,c.record)',
                              'c.live.channel().outgoing(c.request,c.record)'),
    'substitute_private_answer': ('private_native_agreement','d.record().skip(10)==answer,','d.record().skip(10)==answer.skip(1),'),
    'ignore_distinct_private_statuses': ('same_model_observation',' && x.delivered.status()==y.delivered.status()', ''),
    'omit_uncovered_weight': ('model_observer_bound','+if covered{0nat}else{p.weight}', '+0nat'),
    'discard_completion_status': ('native_agreement','&&& c.record[9]==0','&&& true'),
    'assume_matching_receipt_on_stop': ('run_model','closed.output().skip(p.output().len() as int),end==End::Matched))',
                                        'closed.output().skip(p.output().len() as int),true))'),
}


def controls(v, work, prod):
    path=prod.with_name('issued_model.rs')
    source=path.read_text()
    cmd=build_args(v,work,'confined_producer',['confined_boundary','confined_inference'])
    result={}
    for key,(fn,old,new) in CONTROLS.items():
        if source.count(old)!=1:
            raise ValueError('changed negative control '+key)
        path.write_text(source.replace(old,new))
        try:
            p=subprocess.run([*cmd,'--verify-only-module','issued_model','--verify-function','*'+fn,prod],
                             cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                             env=os.environ | {'RUST_MIN_STACK':'67108864'})
        finally:
            path.write_text(source)
        if (not p.returncode or not re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)',p.stdout,re.M)
                or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',p.stdout)
                or re.search(r'error\[E|resource limit|timed out|internal error',p.stdout,re.I)):
            raise ValueError(key+' failed to reject the claim: '+p.stdout[-3500:])
        print('rejected '+key,file=sys.stderr,flush=True)
        result[key]=fn
    return result


def report(work, v, weights, counts, negative, ordinary, stages):
    port=json.loads((ROOT/PORT).read_bytes())
    model=json.loads((ROOT/MODEL).read_bytes())
    causal=json.loads((ROOT/CAUSAL).read_bytes())
    if causal['images']!=port['images']:
        raise ValueError('different selected post-handshake participant')
    reference=json.loads((ROOT/REPLAY).read_bytes())
    fixture=check_model(weights)
    if counts['confined_inference']!=model['source_proof']['strict']['confined_inference']['verified']:
        raise ValueError('incomplete native model source verification')
    if (not reference['model_runs'] or any(row['client_answer']!=ordinary['successful_body']
            or row['handler']!='checked model producer' for row in reference['model_runs'])):
        raise ValueError('ordinary answer differs from independently recorded model sessions')
    if not all(port['images'][name]==model['images'][name]['elf_sha256'] for name in ('original','framed')):
        raise ValueError('different selected services')
    if fixture!=model['common_native_results']['model_fixture'] or reference['model']['sha256']!=fixture['sha256']:
        raise ValueError('different selected model')
    if port['tools_sha256']!=model['tools_sha256'] or any(sha(v.parent/k)!=h for k,h in port['tools_sha256'].items()):
        raise ValueError('different verifier, solver or standard library')
    rustc=Path(run(['rustup','which','rustc'],work).strip())
    if sha(rustc)!=port['rustc_sha256']:
        raise ValueError('different Rust compiler')
    runtime=module('issued_model_runtime', HERE/'runtime.py')
    paths=set([runtime.SOURCE,runtime.WORKSPACE,runtime.COINS,runtime.ADAPTER,'tee/Cargo.lock',
               'tee/nitro/src/config.rs','tee/nitro/src/protocol.rs','tee/boundary/src/composition.rs','tee/src/noise.rs',
               'tee/src/memory.rs','scripts/verify-stdlib.sh','proof/stdlib/src/lib.rs',
               'proof/receipt-interruption-replay/relay.rs','proof/transparent-issued-service/check.py',
               'proof/model-decoder/check_application_receipt.py','proof/model-decoder/check_application_source.py'])
    for base,pattern in [(ROOT/'src','*.rs'),(ROOT/'tee/producer/src','*.rs'),(ROOT/'models/tokenizer','*.bin'),
                         (ROOT/'tee/vendor/snow','*.rs'),(ROOT/'tee/vendor/snow','Cargo.toml'),(HERE,'*')]:
        paths.update(str(path.relative_to(ROOT)) for path in base.rglob(pattern)
                     if path.is_file() and path.name!='evidence.json' and '__pycache__' not in path.parts)
    return dict(schema='issued-model-handler-v1',images=port['images'],model=fixture,parents_sha256=PARENTS,
                inputs_sha256={name:sha(ROOT/name) for name in sorted(paths)},tools_sha256=port['tools_sha256'],
                rustc_sha256=port['rustc_sha256'],strict_no_cheating=counts,semantic_controls=negative,ordinary=ordinary,
                checked_stage_sha256={name:{p.name:sha(p) for p in sorted(entry.parent.glob('*.rs'))}
                                      for name,entry in stages.items()},
                scope={'entry':'confined_producer::issued_model::run_model','protected_entry':'transparent_driver::run',
                       'native_agreement':'same opened input, packed BF16 weights, captured model trace, workspace shape and successful status',
                       'private_delivery':'resume_model returns the same sealed result to the honest peer on reciprocal reached keys and first-use AEAD correctness',
                       'public_projection':'addressed stopped request prefix, forwarded request and flushed receipt',
                       'paired_bound':'any finite weighted supplied joint execution; uncovered mass includes status, key or schedule mismatch',
                       'real_and_ideal_marginal_laws_constructed':False,
                       'output_capacity':'proved from the real handler output slice and retained in the sealed call',
                       'receipt_outcomes':['matched','stopped before receipt','refused receipt'],
                       'ideal_responder_granted_by_v1':False,'physical_disposal_proved':False,
                       'whole_native_execution_proved':False,'native_hardware_attestations':0,'deployment_probability':None})


def check_model(weights):
    model=json.loads((ROOT/MODEL).read_bytes())['common_native_results']['model_fixture']
    if weights.stat().st_size!=model['bytes'] or sha(weights)!=model['sha256']:
        raise ValueError('different packed weights')
    return model


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--weights',required=True,type=Path)
    ap.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    args=ap.parse_args()
    v=args.verus.resolve()
    weights=args.weights.resolve()
    check_model(weights)
    with tempfile.TemporaryDirectory(prefix='issued-model-handler-') as tmp:
        work=Path(tmp)
        b,i,p=setup(work,v)
        shutil.copyfile(HERE/'model.rs',p.with_name('issued_model.rs'))
        counts={}
        for name,deps,src in [('confined_boundary',[],b),('confined_inference',['tokenizer_std_specs'],i),
                              ('confined_producer',['confined_boundary','confined_inference'],p)]:
            counts[name]=compile_crate(v,work,name,deps,src)
        negative=controls(v,work,p)
        ordinary=module('issued_model_runtime',HERE/'runtime.py').build(ROOT,work/'fixture',work,v,weights,run)
        stages=dict(boundary=b,inference=i,producer=p)
        print(json.dumps(report(work,v,weights,counts,negative,ordinary,stages),sort_keys=True,indent=2))


if __name__=='__main__':
    main()
