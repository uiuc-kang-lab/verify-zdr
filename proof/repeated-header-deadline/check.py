"""Check the repeated private-choice test against the pinned V1 experiment."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from stage import HEADER, HERE, HISTORY, PARENTS, sha, stage

MODULES = ['tail', 'online', 'experiment', 'comparison', 'watch']
MUTATIONS = {
    'ignore_ideal_release': ('online', 'stopped_inputs', ' && release(m,s,a,t[0])==release(m,z,b,u[0])', ''),
    'borrow_independent_simulator_tape': ('online', 'stopped_inputs', ' && t[0].1==u[0].1', ''),
    'reset_simulator_at_next_request': ('experiment', 'next', 'finish(m,start(m,s,plan,d,parent),arm(plan(d,parent),i%2==1))', 's'),
    'use_completed_history_for_deadline': ('online', 'exclusive',
        'j::host_history(run_phase(m,s,a.head).1),addr,m.show', 'j::host_history(finish(m,s,a).1),addr,m.show'),
    'reuse_reference_menu_child': ('comparison', 'same_state', 'prepare(w,host,p,z,tape,level,i/2,i%2==1)',
                                   'prepare(w,host,p,z,tape,level,i/2,false)'),
    'replace_first_mark': ('watch', 'mark', 'self.addr==addr && self.marked.is_none()', 'self.addr==addr'),
    'accept_foreign_connection': ('watch', 'push', 'if addr!=self.addr{return;}', 'if false{return;}'),
    'allow_two_covered_votes': ('tail', 'covered_threshold', '&&& !(l && h)', '&&& true'),
    'charge_only_one_unread_suffix': ('tail', 'tape_counts', 'else if !(p.safe)(level,i) {power_two(r)}',
                                       'else if !(p.safe)(level,i) {1}'),
}
COUNT = re.compile(r'^verification results:: (\d+) verified, 0 errors$', re.M)
LOGIC = re.compile(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied|invariant not satisfied)', re.M)


def verify(args, work):
    return subprocess.run(list(map(str, args)),cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)


def check(root, work, v):
    entry = stage(root, work, MODULES)
    parent = json.loads((root/HEADER).read_bytes())
    participant = json.loads((root/HISTORY).read_bytes())
    if any(parent[field] != participant[field] for field in ('tools_sha256','rustc_sha256','images')):
        raise ValueError('different original observer or toolchain')
    sources = {**parent['interfaces_sha256'], 'proof/issued-execution-history/portable.rs':
               participant['staged_sha256']['participant']['portable.rs']}
    for file in PARENTS:
        for path, digest in json.loads((root/file).read_bytes())['inputs_sha256'].items():
            if sha(root/path) != digest:
                raise ValueError('changed selected input ' + path)
    for path, digest in sources.items():
        if sha(root/path) != digest:
            raise ValueError('changed V1 selection ' + path)
    for name, digest in parent['tools_sha256'].items():
        if sha(v.parent/name) != digest:
            raise ValueError('changed verifier ' + name)
    rustc = Path(subprocess.check_output(['rustup','which','rustc'],text=True).strip())
    if sha(rustc) != parent['rustc_sha256']:
        raise ValueError('changed Rust toolchain')
    base = [v,'--crate-type','lib','--crate-name','repeated_header_deadline','--num-threads','1',
            '--rlimit','50','--triggers-mode','silent']
    good = verify([*base,'--no-cheating','--compile',entry],work)
    n = COUNT.search(good.stdout)
    if good.returncode or not n or 'partial verification' in good.stdout:
        raise ValueError(good.stdout[-6000:])
    print(n.group(),file=sys.stderr,flush=True)
    controls = {}
    for tag,(module,fn,old,new) in MUTATIONS.items():
        path = entry.with_name(module+'.rs')
        original = path.read_text()
        if original.count(old)!=1:
            raise ValueError('changed control '+tag)
        path.write_text(original.replace(old,new))
        try:
            bad = verify([*base,'--verify-only-module',module,'--verify-function','*'+fn,entry],work)
        finally:
            path.write_text(original)
        if not bad.returncode or not LOGIC.search(bad.stdout) or re.search(r'error\[E|resource limit|timed out|internal error',bad.stdout,re.I):
            raise ValueError(tag+' did not fail logically\n'+bad.stdout[-2000:])
        controls[tag]=module+'::'+fn
        print('rejected '+tag,file=sys.stderr,flush=True)
    from runtime import exercise
    ordinary = exercise(root,work/'recordings',v,work/'librepeated_header_deadline.rlib')
    scope = {
        'observer': 'shared addressed stream, first cut, original stopped header and final-length vote, then m of q',
        'environment': 'same protocol callbacks, host and public projection in both worlds, fresh private fair bit after each reached fork',
        'deadline': 'actual functionality release, public signal and simulator tape at every reached activation through the marked prefix',
        'probability': 'binomial-half upper tail plus mass at first live uncertified fork, capped at one',
        'execution': 'both state and private/public history continue through each original V1 phase and between registered requests',
        'work': 'four stored test bytes, saturating count, at most four addressed byte probes per input chunk',
        'conditional_fair_draws': True, 'deployment_escape_mass': None, 'deployment_approval_rate': None,
        'native_round_correspondence': None, 'all_simulator_coverage': None, 'v1_epsilon': None,
    }
    return {
        'schema':'repeated-header-deadline/v1','images':parent['images'],'parents_sha256':PARENTS,
        'interfaces_sha256':parent['interfaces_sha256'],'tools_sha256':parent['tools_sha256'],'rustc_sha256':parent['rustc_sha256'],
        'inputs_sha256':{**sources,**{str(f.relative_to(root)):sha(f) for f in sorted(HERE.iterdir()) if f.suffix in {'.md','.py','.rs'}}},
        'staged_sha256':{p.name:sha(p) for p in sorted(entry.parent.glob('*.rs'))},
        'strict_no_cheating':int(n[1]),'semantic_controls':controls,'ordinary':ordinary,'scope':scope,
    }


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--root',type=Path,default=HERE.parents[1])
    ap.add_argument('--verus',default=os.environ.get('ZDR_VERUS','verus'))
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    v=Path(shutil.which(args.verus) or args.verus).resolve()
    with tempfile.TemporaryDirectory(prefix='repeated-header-deadline-') as td:
        record=check(args.root.resolve(),Path(td),v)
    out=HERE/'evidence.json'
    if args.write:
        out.write_text(json.dumps(record,sort_keys=True,indent=2)+'\n')
    elif record!=json.loads(out.read_bytes()):
        raise ValueError('different repeated deadline receipt')
    print(json.dumps({k:record[k] for k in ('strict_no_cheating','semantic_controls','ordinary')},sort_keys=True))


if __name__=='__main__':
    main()
