"""Verify buffered padded send/open over the checked Noise transport."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
GEN=HERE.parent/'padded-packet-submission'
CODEC=HERE.parent/'padded-record/codec.rs'

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def replay(exports,work):
    prior=json.loads((GEN/'evidence.json').read_bytes())
    for f,h in prior['source_sha256'].items():
        if sha(ROOT/f)!=h: raise ValueError(f)
    for f,h in prior['confined_boundary_exports'].items():
        if sha(exports/f)!=h: raise ValueError(f)
    verifier=Path(os.environ['ZDR_VERUS']).resolve()
    for f,h in prior['tools_sha256'].items():
        if sha(verifier.parent/f)!=h: raise ValueError(f)
    rustc=Path(subprocess.check_output(['rustup','which','rustc'],text=True).strip())
    if sha(rustc)!=prior['rustc_sha256']: raise ValueError('different rustc')
    paths=[Path(__file__).resolve(),HERE/'operations.rs',GEN/'evidence.json',CODEC]
    pins={str(p.relative_to(ROOT)):sha(p) for p in paths}
    src=work/'src'
    src.mkdir()
    codec=work/'padded-record'
    codec.mkdir()
    shutil.copyfile(CODEC,codec/'codec.rs')
    lib=src/'lib.rs'
    lib.write_text('pub mod operations;\n')
    staged=src/'operations.rs'
    original=(HERE/'operations.rs').read_text()
    staged.write_text(original)
    flags=['--extern',f'confined_boundary={exports}/libconfined_boundary.rlib','--crate-type','rlib','--crate-name','padded_channel','--out-dir',str(work)]
    def verify(opts):
        return subprocess.run([verifier,'--import',f'confined_boundary={exports}/confined_boundary.vir','--num-threads','1','--triggers-mode','silent',*flags,*opts,lib],cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=180)
    good=verify(['--no-cheating','--compile'])
    count=re.search(r'^verification results:: (\d+) verified, 0 errors$',good.stdout,re.M)
    if good.returncode or not count: raise RuntimeError(good.stdout[-4200:])
    changes=[('omit_tag_in_send_header','send','offer::write_word(wire,0,(n+16) as u32);','offer::write_word(wire,0,n as u32);'),
             ('wrong_response_id','accepts','validate_response(m,id,','validate_response(m,&[0u8;8],'),
             ('retain_decrypted_scratch','open','let out=unpack(k,cap,scratch,dest);\n    clear(scratch);','let out=unpack(k,cap,scratch,dest);'),
             ('accept_noncanonical_fill','unpack','if b[i]!=0 {','if false {')]
    for name,fn,a,b in changes:
        if original.count(a)!=1: raise ValueError(name)
        staged.write_text(original.replace(a,b))
        bad=verify(['--verify-only-module','operations','--verify-function',fn])
        if bad.returncode!=1 or not re.search(r'^error: (assertion failed|postcondition not satisfied|invariant not satisfied at end of loop body)',bad.stdout,re.M) or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',bad.stdout):
            raise RuntimeError(name+'\n'+bad.stdout[-3000:])
    if any(sha(ROOT/k)!=v for k,v in pins.items()): raise ValueError('changed during proof')
    return dict(verified=int(count[1]),rejected_changes=[c[0] for c in changes],
        inputs_sha256=pins)
if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('exports',type=Path)
    with tempfile.TemporaryDirectory() as scratch:
        print(json.dumps(replay(cli.parse_args().exports.resolve(),Path(scratch)),indent=2,sort_keys=True))
