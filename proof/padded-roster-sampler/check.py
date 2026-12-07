"""Check the factorized roster sampler against the weighted application row law."""
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
PROOF=HERE.parent
ROOT=PROOF.parent
PORT=PROOF/'padded-simulator-port'
JOINT=PROOF/'padded-joint-schedule'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(exports,cache,work,focus):
    deps,inputs,assets=runpy.run_path(str(PORT/'check.py'))['stage'](exports,cache,work)
    receipts=[PROOF/'padded-simulator-port-bound/evidence.json',PROOF/'padded-trial-sampler/evidence.json']
    if not focus:receipts.append(PORT/'evidence.json')
    for path in receipts:
        for name,pin in json.loads(path.read_bytes())['inputs_sha256'].items():
            if sha(ROOT/name)!=pin:raise ValueError(name)
    src=work/'src';lib=src/'lib.rs'
    for path in [JOINT/'bound.rs',PROOF/'padded-simulator-port-bound/weighted.rs',PROOF/'padded-trial-sampler/sampler.rs',PROOF/'padded-trial-sampler/wide.rs',HERE/'factor.rs']:
        shutil.copyfile(path,src/path.name);inputs.append(path)
        with lib.open('a') as sink:sink.write(f'pub mod {path.stem};\n')
    inputs.extend([*receipts,HERE/'check.py',HERE/'vectors.rs',PROOF/'padded-packet-submission/evidence.json'])
    pins={str(p.relative_to(ROOT)):sha(p) for p in inputs}
    def verify(opts):
        return subprocess.run([os.environ['ZDR_VERUS'],'--crate-type','lib','--num-threads','1','--rlimit','40',
                               '--triggers-mode','silent',*deps,*opts,lib],cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=650)
    focused=['--verify-only-module','factor']
    if focus and 'QUALIFY_MODULE' in os.environ:
        focused=['--verify-only-module',os.environ['QUALIFY_MODULE']]
        if 'QUALIFY_FUNCTION' in os.environ:
            focused.extend(['--verify-function',os.environ['QUALIFY_FUNCTION']])
    good=verify(focused if focus else ['--no-cheating','--compile'])
    result=re.search(r'^verification results:: (\d+) verified, 0 errors',good.stdout,re.M)
    if good.returncode or not result:raise ValueError(good.stdout[-6500:])
    if focus:return int(result[1])
    toolkit=Path(os.environ['ZDR_VERUS']).resolve().parent
    rustc=subprocess.check_output(['rustup','which','rustc'],text=True).strip()
    cppins=json.loads((PROOF/'padded-packet-submission/evidence.json').read_bytes())
    if sha(Path(rustc))!=cppins['rustc_sha256'] or sha(toolkit/'libvstd.rlib')!=cppins['tools_sha256']['libvstd.rlib']:
        raise ValueError('native compiler or vstd identity')
    depdirs=[toolkit,cache,exports,work]
    search=[item for d in depdirs for item in ['-L',f'dependency={d}']]
    subprocess.run([rustc,'--edition=2021',*search,'--extern',f'sampled={work}/liblib.rlib',
                    '--extern',f'vstd={toolkit}/libvstd.rlib',HERE/'vectors.rs','-o',work/'vectors'],check=True)
    subprocess.run([work/'vectors'],check=True)
    mutations=[('drop_ticket_coordinate','local','Some(c*r::width(p)+key)','Some(c*r::width(p))'),
               ('skip_worker_weight','product_law','sampled(ws.drop_last(),fold(ws.last().law,f))','sampled(ws.drop_last(),f)'),
               ('reverse_coordinate_range','pick','Ghost(bounds)).is_none()','Ghost(bounds)).is_some()')]
    for label,fn,before,after in mutations:
        module='factor'
        file=src/(module+'.rs');original=file.read_text()
        if original.count(before)!=1:raise ValueError(label)
        file.write_text(original.replace(before,after))
        bad=verify(['--verify-only-module',module,'--verify-function',fn])
        if bad.returncode!=1 or not re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)',bad.stdout,re.M):
            raise ValueError(label+'\n'+bad.stdout[-5000:])
        file.write_text(original)
    if any(sha(ROOT/p)!=h for p,h in pins.items()) or any(sha(p)!=h for p,h in assets.items()):
        raise ValueError('inputs changed')
    return {'verified':int(result[1]),'rejected_changes':[v[0] for v in mutations],'inputs_sha256':pins}


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(sys.argv[1]),Path(sys.argv[2]),Path(tmp),'--focus' in sys.argv),indent=2,sort_keys=True))
