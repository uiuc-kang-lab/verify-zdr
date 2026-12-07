"""Verify the reached, observable raw request-header transfer and its continuation."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from native import replay
from runtime import exercise
from stage import CAUSAL, HERE, PARENTS, SOURCE, sha, stage

MUTATIONS={
    'shorten_first_offer':('header','write_return','&h.wire[start..]','&h.wire[start..start+1]'),
    'report_wrong_owner':('header','write_return','monitor.issue(h.owner,full.len())','monitor.issue(0,full.len())'),
    'report_future_progress':('header','write_return','monitor.returned(h.owner,step)','monitor.returned(h.owner,Step::Progress(full.len()))'),
    'retry_zero_as_interrupt':('header','write_return','Step::Failed|Step::Progress(0)=>(WriteResult::Failed,step)','Step::Failed=>(WriteResult::Failed,step)'),
    'rewind_checkpoint':('issued_experiment','returned_checkpoint','let k=h.returned_count();','let k=0;'),
    'forget_earlier_calls':('header_lockstep','tick','let ghost list=history.push(call@);','let ghost list=Seq::empty().push(call@);'),
}
COUNTS=re.compile(r'^verification results:: (\d+) verified, 0 errors$',re.M)
FAIL=re.compile(r'^error: (postcondition not satisfied|assertion failed|precondition not satisfied)',re.M)


def command(args,work):
    return subprocess.run(list(map(str,args)),cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)


def check(root,work,verus,client):
    entry=stage(root,work,verus)
    causal=json.loads((root/CAUSAL).read_bytes())
    source=json.loads((root/SOURCE).read_bytes())
    if causal['production_tree_sha256']!=source['production_boundary_tree_sha256']:
        raise ValueError('different production boundary source tree')
    for parent in [causal,source]:
        for path,digest in parent['inputs_sha256'].items():
            if sha(root/path)!=digest:
                raise ValueError('changed parent input '+path)
        if causal['tools_sha256']!=parent['tools_sha256'] or causal['rustc_sha256']!=parent['rustc_sha256']:
            raise ValueError('different parent proof toolchain')
    for name,digest in causal['tools_sha256'].items():
        if sha(verus.parent/name)!=digest:
            raise ValueError('changed proof tool '+name)
    rust=Path(subprocess.check_output(['rustup','which','rustc'],text=True).strip())
    if sha(rust)!=causal['rustc_sha256']:
        raise ValueError('different Rust compiler')
    native=replay(root,client)
    print(f"matched {native['cases']} native cuts",file=sys.stderr,flush=True)
    base=[verus,'--crate-name','confined_boundary','--crate-type','lib','--num-threads','1','--triggers-mode','silent','--rlimit','55']
    case=command([*base,'--no-cheating','--compile',entry],work)
    count=COUNTS.search(case.stdout)
    if case.returncode or not count or 'partial verification' in case.stdout:
        raise ValueError(case.stdout[-7000:])
    print(count.group(),file=sys.stderr,flush=True)
    normal=exercise(root,work/'fixture',work/'libconfined_boundary.rlib',verus)
    print(normal['summary'],file=sys.stderr,flush=True)
    controls={}
    for label,(module,fn,old,new) in MUTATIONS.items():
        path=entry.with_name(module+'.rs')
        text=path.read_text()
        if text.count(old)!=1:
            raise ValueError('changed control '+label)
        path.write_text(text.replace(old,new))
        try:
            bad=command([*base,'--verify-only-module',module,'--verify-function','*'+fn,entry],work)
        finally:
            path.write_text(text)
        if not bad.returncode or not FAIL.search(bad.stdout) or re.search(r'error\[E|resource limit|timed out|internal error',bad.stdout,re.I):
            raise ValueError(label+' did not fail its obligation\n'+bad.stdout[-3500:])
        controls[label]=module+'::'+fn
        print('rejected '+label,file=sys.stderr,flush=True)
    return {
        'schema':'issued-header-transfer/v1','source_revision':'933e73703aeeaf98eb89aea757964583dce63365',
        'parents_sha256':PARENTS,'images':causal['images'],'production_tree_sha256':causal['production_tree_sha256'],
        'tools_sha256':causal['tools_sha256'],'rustc_sha256':causal['rustc_sha256'],
        'inputs_sha256':{str(p.relative_to(root)):sha(p) for p in sorted(HERE.iterdir()) if p.suffix in {'.md','.py','.rs'}},
        'staged_sha256':{p.name:sha(p) for p in sorted(entry.parent.glob('*.rs'))},
        'strict_no_cheating':int(count[1]),'semantic_controls':controls,'ordinary':normal,'native_header':native,
        'scope':{'entry':'issued seal-ready ticket, owner-attributed encoder edge and reached request-header write head',
                 'step':'same raw writer, full remaining header, observed issue before call and return after call',
                 'progress':'append exactly the returned prefix; retry EINTR at the same offset; zero and failure terminate',
                 'continuation':'actual returned word and typed checkpoint passed to the original issued application',
                 'comparison':'common four-byte word, initial byte length, public feedback rule and finite horizon',
                 'observations':['returned raw calls including demand and accepted bytes','pending next demand','stop','horizon','failure','complete'],
                 'pending_observation':'external observation of an issue without a return; no assumption of eventual return',
                 'stream_ownership':'one affine session retains the original writer and monitor, including the terminal error handoff',
                 'production_time_law':None,'pending_peer_visible_bytes':None,'native_whole_execution':False,
                 'default_ideal_live_responder':None,'deployment_probability':None,'v1_epsilon':None}}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root',type=Path,default=HERE.parents[1])
    parser.add_argument('--verus',default=os.environ.get('ZDR_VERUS','verus'))
    parser.add_argument('--client',type=Path,required=True)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    v=Path(shutil.which(args.verus) or args.verus).resolve()
    with tempfile.TemporaryDirectory(prefix='issued-header-transfer-') as td:
        result=check(args.root.resolve(),Path(td),v,args.client.resolve())
    out=HERE/'evidence.json'
    if args.write:
        out.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    elif result!=json.loads(out.read_bytes()):
        raise ValueError('returned-header receipt differs')
    print(json.dumps({k:result[k] for k in ['strict_no_cheating','ordinary','native_header']},sort_keys=True))


if __name__=='__main__':
    main()
