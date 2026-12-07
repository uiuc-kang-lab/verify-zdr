"""Verify the bounded executable prefix projection against the authenticated packet frame."""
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
    paths=[Path(__file__).resolve(),HERE/'projection.rs',HERE/'native.rs',GEN/'evidence.json']
    pins={str(p.relative_to(ROOT)):sha(p) for p in paths}
    src=work/'src'
    src.mkdir()
    lib=src/'lib.rs'
    lib.write_text('pub mod projection;\n')
    staged=src/'projection.rs'
    original=(HERE/'projection.rs').read_text()
    staged.write_text(original)
    flags=['--extern',f'confined_boundary={exports}/libconfined_boundary.rlib','--crate-type','rlib','--crate-name','padded_prefix','--out-dir',str(work)]
    def verify(opts):
        return subprocess.run([verifier,'--import',f'confined_boundary={exports}/confined_boundary.vir','--num-threads','1','--triggers-mode','silent',*flags,*opts,lib],cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=180)
    good=verify(['--no-cheating','--compile'])
    count=re.search(r'^verification results:: (\d+) verified, 0 errors$',good.stdout,re.M)
    if good.returncode or not count: raise RuntimeError(good.stdout[-4200:])
    native=src/'main.rs'
    shutil.copyfile(HERE/'native.rs',native)
    command=[str(verifier),'--import',f'confined_boundary={exports}/confined_boundary.vir','--extern',
             f'confined_boundary={exports}/libconfined_boundary.rlib','--compile','--no-cheating',
             '--edition=2021','-o',str(work/'native'),str(native)]
    subprocess.run(command,cwd=work,check=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    subprocess.run([work/'native'],cwd=work,check=True)
    changes=[('read_suffix','project','let prefix = &c[..cut-h];','let prefix = &c[c.len()-(cut-h)..];'),
             ('reverse_header','project','0 => (n >> 24) as u8,','0 => n as u8,'),
             ('skip_body_accounting','project','body += 1;','body += 2;'),
             ('skip_copy_accounting','project','body += 1;\n        copied += 1;','body += 1;')]
    for name,fn,a,b in changes:
        if original.count(a)!=1: raise ValueError(name)
        staged.write_text(original.replace(a,b))
        bad=verify(['--verify-only-module','projection','--verify-function',fn])
        if bad.returncode!=1 or not re.search(r'^error: (assertion failed|postcondition not satisfied|invariant not satisfied|possible arithmetic underflow/overflow)',bad.stdout,re.M) or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',bad.stdout):
            raise RuntimeError(name+'\n'+bad.stdout[-3000:])
    if any(sha(ROOT/k)!=v for k,v in pins.items()): raise ValueError('changed during proof')
    return dict(verified=int(count[1]),rejected_changes=[c[0] for c in changes],
        native_cases=28, inputs_sha256=pins)
if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('exports',type=Path)
    with tempfile.TemporaryDirectory() as scratch:
        print(json.dumps(replay(cli.parse_args().exports.resolve(),Path(scratch)),indent=2,sort_keys=True))
