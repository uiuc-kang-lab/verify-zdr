"""Verify private output release after the complete padded-ciphertext receipt."""
import hashlib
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
OPS=HERE.parent/'padded-channel-operations'
LOWER=HERE.parent/'padded-packet-submission/evidence.json'

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def check(exports,work):
    ops=json.loads((OPS/'evidence.json').read_bytes())
    lower=json.loads(LOWER.read_bytes())
    for name,value in ops['inputs_sha256'].items():
        if sha(ROOT/name)!=value: raise ValueError(name)
    verus=Path(os.environ['ZDR_VERUS']).resolve()
    for directory,pins in [(exports,lower['confined_boundary_exports']),(verus.parent,lower['tools_sha256'])]:
        for name,value in pins.items():
            if sha(directory/name)!=value: raise ValueError(name)
    src=work/'src'
    src.mkdir()
    codec=work/'padded-record'
    codec.mkdir()
    shutil.copyfile(HERE.parent/'padded-record/codec.rs',codec/'codec.rs')
    shutil.copyfile(OPS/'operations.rs',src/'operations.rs')
    article=src/'receipt.rs'
    original=(HERE/'receipt.rs').read_text()
    article.write_text(original)
    lib=src/'lib.rs'
    lib.write_text('pub mod operations;\npub mod receipt;\n')
    flags=[verus,'--crate-type','rlib','--extern',f'confined_boundary={exports}/libconfined_boundary.rlib',
           '--import',f'confined_boundary={exports}/confined_boundary.vir','--num-threads','1','--triggers-mode','silent']
    def run(extra):
        return subprocess.run([*flags,*extra,lib],cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=180)
    good=run(['--no-cheating','--compile'])
    count=re.search(r'^verification results:: (\d+) verified, 0 errors$',good.stdout,re.M)
    if good.returncode or not count: raise ValueError(good.stdout[-3000:])
    changes={'include_outer_header':('deliver','let digest=D::sha256(&wire[4..]);\n    if', 'let digest=D::sha256(wire);\n    if'),
             'retain_output_on_io_error':('deliver','clear(output);',''),
             'ignore_received_digest':('confirm','confined_boundary::same_digest(&received,&digest)','true')}
    for name,(function,old,new) in changes.items():
        if original.count(old)!=1: raise ValueError(name)
        article.write_text(original.replace(old,new))
        bad=run(['--verify-only-module','receipt','--verify-function',function])
        if bad.returncode!=1 or 'error: postcondition not satisfied' not in bad.stdout: raise ValueError(name+bad.stdout[-2000:])
    files=[HERE/'check.py',HERE/'receipt.rs',OPS/'evidence.json']
    return {'verified':int(count[1]),'rejected_changes':list(changes),
            'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in files}}

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),Path(tmp)),sort_keys=True,indent=2))
