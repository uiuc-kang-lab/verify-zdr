"""Verify the public receipt generator and replay every archived two-client stopping prefix."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from fixtures import fixtures

HERE=Path(__file__).resolve().parent
FILES=('README.md','check.py','fixtures.py','receipt.rs','runner.rs')
TREE='proof/approval-statement-reuse/evidence.json'
SOURCE='proof/duplex-application-response/evidence.json'
SOCKET='proof/paired-socket-prefix-projection/evidence.json'
PINS={TREE:'e04c6322704cd44f613299eee578e4530b4b629105c6e624368345f48640c71a',
      SOURCE:'8052fd3fd2b0220f0528ba232f84d5d2c22f0b79efb301946cd574d2fceee6d2',
      SOCKET:'56314da51856af23fb5728507a51990b5bcaa215743d159c5924b2b3ec4a302e'}
CHANGES=(
    ('header_order','push','self.data[self.count+i]=input[i]','self.data[self.count+i]=0'),
    ('admit_short_ciphertext','start','if length<26 || length>61466','if length<25 || length>61466'),
    ('drop_public_byte','fragment','self.body.push(input[i]);','self.body.push(0);'),
    ('ignore_receipt_attempt','extend','if !attempted || self.body.len()!=self.expected','if self.body.len()!=self.expected'),
    ('hash_wrong_bytes','extend','D::sha256(&self.body)','D::sha256(&[])'),
    ('shift_public_cut','source_prefix','r.writes().subrange((base+from) as int,(base+to) as int)',
        'r.writes().subrange((base+from) as int,(base+from) as int)'),
)

def hashfile(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def run(args,work):
    return subprocess.run(args,cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=420)

def pinned_rustc():
    return Path(subprocess.check_output(['rustup','which','rustc'],text=True).strip())

def sources(root,v):
    assert all(hashfile(root/n)==h for n,h in PINS.items())
    original,application,socket=[json.loads((root/n).read_bytes()) for n in (TREE,SOURCE,SOCKET)]
    paths={str(p.relative_to(root)):hashfile(p) for p in (root/'tee/boundary/src').rglob('*.rs')}
    tree=hashlib.sha256(json.dumps(paths,separators=(',',':'),sort_keys=True).encode()).hexdigest()
    assert tree==original['production_boundary_tree_sha256']
    tools=application['tools_sha256']
    for name,h in tools.items():
        assert hashfile(v.parent/name)==h
    assert hashfile(pinned_rustc())==original['rustc_sha256']
    assert application['archive']['native_image_sha256']['client_sha256']==socket['native_client_sha256']
    return tree,application,socket

def stage(root,work):
    here=work/'src'
    shutil.copytree(root/'tee/boundary/src',here)
    lib=here/'lib.rs'
    with lib.open('a') as f:
        f.write('\npub mod online_receipt;\n')
    shutil.copyfile(HERE/'receipt.rs',here/'online_receipt.rs')
    return lib

def retained_hash_call(source):
    # Hash is a static primitive interface. Bind the arithmetic transition to
    # its actual call site, including the cache guard, in the checked source.
    assert source.count('D::sha256(')==1
    assert source.count('if target>4 && self.digest.is_none() {\n            self.digest=Some(D::sha256(&self.body));\n        }')==1

def controls(v,lib,work):
    source=lib.with_name('online_receipt.rs')
    text=source.read_text()
    out={}
    for name,fn,before,after in CHANGES:
        assert text.count(before)==1,name
        try:
            source.write_text(text.replace(before,after))
            r=run([*flags(v),'--verify-only-module','online_receipt','--verify-function','*'+fn,lib],work)
        finally:
            source.write_text(text)
        diag=re.search(r'^error: (assertion failed|postcondition not satisfied|invariant not satisfied[^\n]*|precondition not satisfied)',r.stdout,re.M)
        assert r.returncode and diag and 'online_receipt.rs:' in r.stdout and re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',r.stdout) and not re.search(r'error\[E|timed out|resource limit|internal error|no function',r.stdout,re.I),name+'\n'+r.stdout
        out[name]={'function':fn,'diagnostic':diag[1]}
    for name,mutated in [('repeat_digest',text.replace('self.offset=target;', 'let _=D::sha256(&self.body); self.offset=target;')),
                         ('erase_cache_guard',text.replace('target>4 && self.digest.is_none()','target>4'))]:
        try: retained_hash_call(mutated)
        except AssertionError: out[name]={'call_site_guard_rejected':True}
        else: raise ValueError(name)
    return out

def flags(v):
    return [v,'--crate-type','lib','--crate-name','confined_boundary','--num-threads','1','--rlimit','30','--triggers-mode','silent']

def report(root,v,tree,app,socket,n,runtime,negative):
    return {'schema':'public-response-receipt-v1','parents_sha256':PINS,
        'inputs_sha256':{'proof/public-response-receipt/'+n:hashfile(HERE/n) for n in FILES},
        'images':app['archive']['native_image_sha256'],'tools_sha256':app['tools_sha256'],
        'production_boundary_tree_sha256':tree,'strict_join':n,'runtime':runtime,'controls':negative,
        'scope':{'entry':'online_receipt::Capture::extend','correspondence':'online_receipt::source_prefix',
            'ciphertext_body_range':[26,61466],'receipt_frame_bytes':36,'header_only_calls':0,
            'hash_calls_per_retained_response':1,'first_possible_digest_octet':5,
            'requires_public_attempt_and_transfer_cut':True,'requires_same_connection_and_response_bytes':True,
            'deployment_probability':None,'live_attestation_checked':False}}

def main():
    if not __debug__:raise SystemExit('Python assertion checks must be enabled')
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--root',type=Path,default=HERE.parents[1])
    p.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'));p.add_argument('--check',action='store_true')
    a=p.parse_args()
    if not a.verus:p.error('source scripts/env.sh or supply --verus')
    root=a.root.resolve();v=a.verus.resolve()
    tree,app,socket=sources(root,v)
    with tempfile.TemporaryDirectory(prefix='public-receipt-') as path:
        work=Path(path);lib=stage(root,work);retained_hash_call(lib.with_name('online_receipt.rs').read_text())
        r=run([*flags(v),'--no-cheating','--compile','--out-dir',work,lib],work)
        m=re.search(r'^verification results:: (\d+) verified, 0 errors$',r.stdout,re.M)
        assert r.returncode==0 and m and 'partial verification' not in r.stdout,r.stdout
        exe=work/'receipt-replay'
        runtime_lib=work/'libreceipt_runtime.rlib'
        r=run([pinned_rustc(),'--edition=2021','--crate-name','receipt_runtime','--crate-type','lib',
               '--extern','vstd='+str(v.parent/'libvstd.rlib'),'-L','dependency='+str(v.parent),
               lib,'-o',runtime_lib],work)
        assert r.returncode==0,r.stdout
        r=run([pinned_rustc(),'--edition=2021','--extern','confined_boundary='+str(runtime_lib),
               '-L','dependency='+str(v.parent),HERE/'runner.rs','-o',exe],work)
        assert r.returncode==0,r.stdout
        result=report(root,v,tree,app,socket,int(m[1]),fixtures(exe,socket),controls(v,lib,work))
    wire=json.dumps(result,sort_keys=True,indent=2)+'\n'
    if a.check:assert (HERE/'evidence.json').read_text()==wire,'changed public receipt evidence'
    print(wire,end='')
if __name__=='__main__': main()
