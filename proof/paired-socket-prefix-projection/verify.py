"""Stage the frozen public watch, verify the new projection, and compile the live observer."""
from pathlib import Path
import re
import shutil
import subprocess

from native import pinned, require, sha

HERE=Path(__file__).resolve().parent
LIB='''use vstd::prelude::*;
mod finite_oracle;
use finite_oracle::{Law,expectation};
include!("stopped_public_observer.rs");
include!("projection.rs");
'''
STAGE=('tee/boundary/src/finite_oracle.rs','proof/ideal-attestation/stopped_public_observer.rs')
NEGATIVES=(
 ('finish_on_one_peer','offer','let end=x.kind==EOF && if x.lane {self.eof0}else{self.eof1};','let end=x.kind==EOF;'),
 ('turn_halfclose_into_peer_eof','offer','if x.kind==EOF {if x.lane','if x.kind==EOF || x.kind==HALF_CLOSE {if x.lane'),
 ('publish_peer_writes_as_reads','receipt','if x.kind==READ && x.lane==lane { data.extend','if (x.kind==READ || x.kind==WRITE) && x.lane==lane { data.extend'),
 ('include_prior_frame_byte','receipt','for j in 82..data.len()','for j in 81..data.len()'),
 ('release_on_unseen_body','release_guards','(early,data.len()==36)','(early,data.len()>=4)'),
 ('use_other_receipt','release_guards','let data=receipt(rows,true);','let data=receipt(rows,false);'),
)


def run(args,work,good=True):
    p=subprocess.run(args,cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=180)
    if good:
        require(p.returncode==0,p.stdout)
    return p


def compile_observer(root,work,verus,stop):
    for name in STAGE:
        pinned(root/name,stop['inputs_sha256'][name])
        shutil.copyfile(root/name,work/Path(name).name)
    shutil.copyfile(HERE/'projection.rs',work/'projection.rs')
    (work/'lib.rs').write_text(LIB)
    flags=[verus,'--crate-type','lib','--crate-name','peer_prefix','--edition','2021','--num-threads','1',
           '--rlimit','60','--triggers-mode','silent','--out-dir',work]
    log=run([*flags,'--no-cheating','--compile',work/'lib.rs'],work).stdout
    n=re.search(r'^verification results:: (\d+) verified, 0 errors$',log,re.M)
    require(n and 'partial verification' not in log,log)
    changes={}
    path=work/'projection.rs'
    src=path.read_text()
    for name,method,before,after in NEGATIVES:
        require(src.count(before)==1,name)
        path.write_text(src.replace(before,after))
        try:
            proc=run([*flags,'--verify-only-module','socket_prefix','--verify-function','*'+method,work/'lib.rs'],work,False)
        finally:
            path.write_text(src)
        m=re.search(r'^error: (assertion failed|(?:postcondition|precondition) not satisfied|invariant not satisfied[^\n]*)',proc.stdout,re.M)
        require(proc.returncode!=0 and m and 'projection.rs:' in proc.stdout and
                re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',proc.stdout)
                and not re.search(r'error\[E|timed out|resource limit|internal error',proc.stdout,re.I),name+'\n'+proc.stdout)
        changes[name]={'theorem':method,'diagnostic':m[1]}
    exe=work/'scan'
    run(['rustc','--edition=2021','--extern',f'peer_prefix={work}/libpeer_prefix.rlib',
         '-L',f'dependency={verus.parent}','-o',exe,HERE/'scan.rs'],work)
    return exe,int(n[1]),changes,{'lib.rs':sha(work/'lib.rs'),**{p:sha(root/p) for p in STAGE}}
