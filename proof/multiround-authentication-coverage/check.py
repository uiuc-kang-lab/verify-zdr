#!/usr/bin/env python3
"""Check finite-horizon public reservation against the authentic one-cut semantics."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
ONE=HERE.parent/'online-authentication-coverage'
PIN='6631d6d6714f9bcd10592f67cb4b52a00b892910ae1ce4bc796b0c092d1ce989'
MUTANTS=(
    ('drop a potential competitor continuation','backward',
     '==> #[trigger] (t.active)(p.push((i,j)))','==> (#[trigger] (t.active)(p.push((i,j)))) || true'),
    ('price the current state without dominating the next public values','backward',
     '&& dual(n,m,gain,l(p),r(p))','&& true'),
    ('give the challenger an unmetered public transition','backward',
     'valid_plan(n,m,pi(p),(t.left)(p),(t.right)(p))','true'),
    ('discard the genuine terminal reward for an evaluated policy','backward',
     'if p.len()==t.horizon {\n        v(p)==(t.terminal)(p)\n    }else{\n        let n=(t.native)(p);let m=(t.game)(p);\n        valid_plan',
     'if p.len()==t.horizon {\n        true\n    }else{\n        let n=(t.native)(p);let m=(t.game)(p);\n        valid_plan'),
)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def replay(verus,work):
    previous=ONE/'evidence.json'
    if sha(previous)!=PIN:raise ValueError('different one-cut evidence')
    parent=json.loads(previous.read_bytes())
    for name,pin in (parent['inputs_sha256']|parent['parents_sha256']).items():
        if sha(ROOT/name)!=pin:raise ValueError('changed single-cut dependency '+name)
    for name,pin in parent['tools_sha256'].items():
        if sha(verus.parent/name)!=pin:raise ValueError('changed verifier '+name)
    public=runpy.run_path(str(ONE/'check.py'))
    _,_,game_hash=public['binding']()
    import check_dummy_game as cv
    source=' '.join(cv.generate().split())
    def public_output(site,port):
        pattern=rf'event {site}\(([^()]*)\); out\({port}, \(counter, ciphertext_data_send, packet_frame\(ciphertext_data_send\)\)\)'
        args=re.findall(pattern,source)
        if len(args)!=1 or len(args[0].split(', '))!=13 or args[0].split(', ')[11]!='ciphertext_data_send':
            raise ValueError('unbound public output '+site)
    public_output('sent_msg_initiator','c_N_init_send');public_output('sent_msg_responder','c_N_resp_send')
    native=HERE.parent/'attested-client-session/session.rs'
    words=' '.join(native.read_text().split())
    if words.count('rx_final==((rx+effects::frame(h.origin.offer))+effects::frame(start.transcript()[1]))+effects::frame(h.encrypted_response)')!=1:
        raise ValueError('different returned client response frame')
    coverage=HERE.parent/'application-authentication-coverage/coverage.rs'
    events=HERE.parent/'packet-authentication-origin/events.rs'
    shutil.copyfile(events,work/'packet_events.rs')
    (work/'coverage_transport.rs').write_bytes(coverage.read_bytes()+b'\n#[path="online.rs"] pub mod online;\n')
    original=ONE/'online.rs';shutil.copyfile(original,work/'online.rs')
    lib=work/'lib.rs';lib.write_text('pub mod coverage_transport; pub mod packet_events;\n')
    for name,pin in parent['staged_sha256'].items():
        if sha(work/name)!=pin:raise ValueError('different registered predecessor file '+name)
    with (work/'online.rs').open('a') as out:out.write('\n#[path="bellman.rs"] pub mod bellman;\n')
    article=work/'bellman.rs';shutil.copyfile(HERE/'bellman.rs',article);clean=article.read_text()
    command=[verus,'--crate-type','lib','--num-threads','1','--rlimit','60','--triggers-mode','silent']
    def execute(flags):
        result=subprocess.run([*command,*flags,lib],cwd=work,text=True,capture_output=True,timeout=360)
        return result.returncode,result.stdout+result.stderr
    rc,log=execute(['--no-cheating'])
    count=re.search(r'^verification results:: (\d+) verified, 0 errors\s*$',log,re.M)
    if rc or not count or 'partial verification' in log:raise ValueError('strict horizon proof failed\n'+log)
    results={}
    for title,fn,old,new in MUTANTS:
        if clean.count(old)!=1:raise ValueError('ambiguous control '+title)
        article.write_text(clean.replace(old,new))
        try:rc,log=execute(['--verify-only-module','coverage_transport::online::bellman','--verify-function','*'+fn])
        finally:article.write_text(clean)
        errors=sorted(set(re.findall(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)$',log,re.M)))
        if (not rc or not errors or 'bellman.rs:' not in log
                or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M)
                or re.search(r'error\[E|resource limit|rlimit|timeout|timed out|internal error',log,re.I)):
            raise ValueError('unexpected mutation '+title+'\n'+log)
        results[title]=errors
    files=[p for p in HERE.iterdir() if p.suffix in ('.md','.py','.rs')]+[native,coverage,events,original,ONE/'policy.py',ONE/'evaluate.py',
                       ONE/'examples.py',ONE/'check.py']
    return {'parents_sha256':{str(previous.relative_to(ROOT)):PIN},'tools_sha256':parent['tools_sha256'],
            'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in files},
            'strict_verus':int(count[1]),'staged_sha256':{p.name:sha(p) for p in sorted(work.glob('*.rs'))},
            'theorems':['monotone','backward'],'semantic_proof_controls':results,'game_sha256':game_hash,
            'finite_checks':runpy.run_path(str(HERE/'examples.py'))['exercise'](),
            'scope':{'full_game_cost_applications':1,'directional_cost_expressions':2,
                     'policy_inputs_public':True,'requires_fixed_prefix_marginals':True,
                     'requires_terminal_conditional_independence':True,'requires_completed_public_feedback':True,
                     'actions_control_external_game_feedback':False,'uniform_deployment_bound':False},
            'cost_scope':'both original full-law directional cost expressions and their shared failure intersection are used once in each reported terminal association bound; zero cryptographic charges at intermediate nodes',
            'public_interface':'one common finite schedule; empty, a previously public SendI/client request, or a previously public SendR/client response, optionally via a preannounced total readout over positive support',
            'availability':'every positive atom reaches each newly used field in the advertised order; all nominated native calls agree on the actual public token',
            'action_scope':'actions pair next native cohorts with observed game feedback; own-side conditional marginals are fixed at every paired prefix; action-dependent changes to the source or game transition law outside the supplied tree are external',
            'terminal_assumption':'hidden native/game completions independent given both terminal public histories',
            'online_policy_state':'two public prefixes, previously observed raw fields, fixed table and fresh independent uniform ticket',
            'size_scope':'explicit product of both public prefix trees; potentially exponential in horizon; no uniform polynomial-time deployment simulator claimed'}


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'));cli.add_argument('--check',action='store_true')
    args=cli.parse_args()
    if not args.verus:cli.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory(prefix='multiround-auth-') as tmp:result=replay(args.verus.resolve(),Path(tmp))
    text=json.dumps(result,sort_keys=True,indent=2)+'\n'
    if args.check and text!=(HERE/'evidence.json').read_text():raise ValueError('different finite-horizon evidence')
    print(text,end='')
