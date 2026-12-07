"""Verify the approved padded client capability and its consumed receive phase."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
from stage import stage,BOUNDARY,PROFILE,OPS,CODEC,RECEIPT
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
    for receipt in [OPS/'evidence.json',PROFILE/'evidence.json',RECEIPT/'evidence.json']:
        evidence=json.loads(receipt.read_bytes())
        for f,h in evidence['inputs_sha256'].items():
            if sha(ROOT/f)!=h: raise ValueError(f)
    paths=[Path(__file__).resolve(),HERE/'stage.py',HERE/'approved.rs',GEN/'evidence.json',OPS/'evidence.json',
        PROFILE/'evidence.json',PROFILE/'stage.py',RECEIPT/'evidence.json',RECEIPT/'receipt.rs', *(BOUNDARY/(n+'.rs') for n in ['client','server','preimage'])]
    pins={str(p.relative_to(ROOT)):sha(p) for p in paths}
    lib=stage(work,client_extension=HERE/'approved.rs')
    staged=lib.parent/'client.rs'
    original=staged.read_text()
    flags=['--extern',f'confined_boundary={exports}/libconfined_boundary.rlib','--crate-type','rlib','--crate-name','padded_approved_client','--out-dir',str(work)]
    def verify(opts):
        return subprocess.run([verifier,'--import',f'confined_boundary={exports}/confined_boundary.vir','--num-threads','1','--triggers-mode','silent',*flags,*opts,lib],cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=180)
    good=verify(['--no-cheating','--compile'])
    count=re.search(r'^verification results:: (\d+) verified, 0 errors$',good.stdout,re.M)
    if good.returncode or not count: raise RuntimeError(good.stdout[-4200:])
    changes=[('fetch_with_another_id','PaddedAwaiting::deliver','(&mut ch,io,&self.id,self.response_cap','(&mut ch,io,&[0;8],self.response_cap'),
             ('release_without_receipt','PaddedAwaiting::deliver','crate::receipt::deliver::<P,I,D>(&mut ch,io,&self.id,self.response_cap,wire,scratch,dest)','padded_ops::open(&mut ch,&PaddedKind::Response(self.id),self.response_cap,wire,scratch,dest)'),
             ('retain_request_limit_for_response','Established::padded_send','response_cap:self.max_response','response_cap:self.max_request'),
             ('send_without_caller_id','Established::padded_send','original[1..9].copy_from_slice(id);','original[1..9].copy_from_slice(&[0u8;8]);')]
    for name,fn,a,b in changes:
        if original.count(a)!=1: raise ValueError(name)
        staged.write_text(original.replace(a,b))
        bad=verify(['--verify-only-module','client','--verify-function',fn])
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
