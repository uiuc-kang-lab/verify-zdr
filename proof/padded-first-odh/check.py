"""Verify the single target first-flight ODH tester against the shipped finite games."""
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

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
KDF=HERE.parent/'packet-hkdf-prf'
ODH=HERE.parent/'packet-odh-extract'

def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()

def stage(work):
    verifier=Path(os.environ['ZDR_VERUS']).resolve()
    receipts=[d/'evidence.json' for d in (KDF,ODH)]
    for receipt in receipts:
        evidence=json.loads(receipt.read_bytes())
        for f,h in evidence['inputs_sha256'].items():
            if digest(ROOT/f)!=h:raise ValueError(f)
    for f,h in evidence['strict']['tools_sha256'].items():
        if digest(verifier.parent/f)!=h:raise ValueError(f)
    files=[HERE/'check.py',HERE/'first.rs',HERE/'product.rs',*receipts]
    pins={str(p.relative_to(ROOT)):digest(p) for p in files}
    sys.path.insert(0,str(KDF))
    spec=importlib.util.spec_from_file_location('stage_kdf',KDF/'check.py')
    base=importlib.util.module_from_spec(spec);spec.loader.exec_module(base)
    base.stage(ROOT,work,base.a.verify_inputs(ROOT))
    flags=[str(verifier),'--no-cheating','--num-threads','1','--rlimit','40','--triggers-mode','silent','--crate-type','lib']
    def verify(args):
        p=subprocess.run([*flags,*args],cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=240)
        count=re.search(r'^verification results:: (\d+) verified, 0 errors',p.stdout,re.M)
        if p.returncode or not count:raise ValueError(p.stdout[-4500:])
        return int(count[1])
    source=verify(['--crate-name','hkdf_base','--compile','--export','base.vir','base.rs'])
    deps=['--extern',f'hkdf_base={work}/libhkdf_base.rlib','--import',f'hkdf_base={work}/base.vir']
    kdf=verify(['--crate-name','odh_hkdf','--compile','--export','hkdf.vir',*deps,'article.rs'])
    deps+=['-L',f'dependency={work}','--extern',f'odh_hkdf={work}/libodh_hkdf.rlib','--import',f'odh_hkdf={work}/hkdf.vir']
    for mod in ('experiment','probability','forwarding'):
        shutil.copyfile(ODH/(mod+'.rs'),work/(mod+'.rs'))
    native=(ROOT/'tee/boundary/src/noise_nk.rs').read_text()
    model=native[native.index('pub open spec fn protocol_model()'):native.index('pub fn nonzero(')]
    (work/'protocol.rs').write_text('use vstd::prelude::*; verus! {\n'+model+'}\n')
    shutil.copyfile(HERE/'product.rs',work/'product.rs')
    (work/'lib.rs').write_text('pub use odh_hkdf::{accounting,reduction}; pub use hkdf_base::{finite,noise,signed_expression}; pub mod experiment; pub mod probability; pub mod forwarding; pub mod first; pub mod protocol; pub mod product;\n')
    target=work/'first.rs'
    original=(HERE/'first.rs').read_text()
    target.write_text(original)
    return verify,flags,deps,source,kdf,pins

def replay(work):
    verify,flags,deps,source,kdf,pins=stage(work)
    target=work/'first.rs'
    original=target.read_text()
    count=verify([*deps,'--compile','lib.rs'])
    changes=[('duplicate_second_word','coordinates','words(encode(xs))==(xs[2],xs[3])','words(encode(xs))==(xs[2],xs[2])'),
       ('omit_hmac_term','reduction','+k::gap(p.votes(Game::ExpandReal(0)),p.votes(Game::ExpandRF(0)))','+0nat'),
       ('reverse_extract_arguments','noise','initial()@,z),crate::noise::hkdf_second','z,initial()@),crate::noise::hkdf_second')]
    changes=[(name,'first',method,before,after) for name,method,before,after in changes]
    changes.append(('drop_unused_tape_factor','product','grid','==unused()*separate(f)','==separate(f)'))
    for name,module,method,before,after in changes:
        target=work/(module+'.rs')
        original=(HERE/(module+'.rs')).read_text()
        if original.count(before)!=1:raise ValueError(name)
        target.write_text(original.replace(before,after))
        run=subprocess.run([*flags[:1],*flags[2:],*deps,'--verify-only-module',module,'--verify-function',method,'lib.rs'],
            cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=180)
        target.write_text(original)
        if run.returncode!=1 or not re.search(r'^error: (assertion failed|postcondition not satisfied)',run.stdout,re.M):
            raise ValueError(name+run.stdout[-3600:])
    if any(digest(ROOT/f)!=h for f,h in pins.items()):raise ValueError('input changed')
    return dict(verified={'source':source,'kdf':kdf,'joined':count},rejected_changes=[r[0] for r in changes],inputs_sha256=pins)
if __name__=='__main__':
    with tempfile.TemporaryDirectory() as w:
        print(json.dumps(replay(Path(w)),sort_keys=True,indent=2))
