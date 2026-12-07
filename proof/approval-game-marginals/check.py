#!/usr/bin/env python3
"""Replay the source observer, partial signing-game association and real approval floor."""
import argparse
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile

HERE=Path(__file__).resolve().parent
LEAF='proof/approval-game-marginals'
PRE='proof/approval-statement-reuse'
PARENTS={f'{PRE}/evidence.json':'e04c6322704cd44f613299eee578e4530b4b629105c6e624368345f48640c71a',
         f'{PRE}/resource_evidence.json':'8560940c1841d73d044bbfda3325485f3cbf5e5c3ee8afcdb445000d1de1c6a3'}
EXPERIMENT='assurance/security-experiment.md'
EXPERIMENT_HASH='33d9b9b5f6d37de523eea65d0c4211c25aa4d55a51ac637ca22d5b25b1d083a9'
MODULES=('watch','allocation','comparison')
CONTROLS=[
    ('invert_actual_approval_threshold','watch','attempt','        out\n','        !out\n'),
    ('forget_unmatched_selected_mass','allocation','decompose','((self.ideal)(i)*g-self.row(m,i)) as nat','0nat'),
    ('spend_game_tickets_twice','allocation','charge_once','#[trigger] s.column(n,j)<=(s.game)(j)*ideal_total',
     '#[trigger] s.column(n,j)<=(s.game)(j)*ideal_total+1'),
    ('accept_unrelated_game_prefix','comparison','matched_hit','&& g.calls.take(x.log.len() as int)==x.log',''),
    ('credit_wrong_replication_slot','comparison','matched_hit','g.slots.len()<=k.leaves && resources::indexed(g.calls,g.slots,k.issues)','g.slots.len()<=k.leaves'),
    ('omit_hash_backend_disagreement','comparison','matched_hit',' || advantage::hash_miss::<N>(p)',''),
    ('discard_repeat_charge','comparison','distinct_report','&& previous.contains(h.last().nonce)','&& false'),
    ('use_ideal_weight_for_game_loss','comparison','normalize','b*g<=u+l*i,l*d<=n*g','b*g<=u+l*i,l*d<=n*i'),
]

def load(path,name):
    spec=importlib.util.spec_from_file_location(name,path)
    obj=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj

def digest(p):
    return sha256(p.read_bytes()).hexdigest()

def frozen(root,verus):
    for name,expected in PARENTS.items():
        if digest(root/name)!=expected:raise ValueError('changed parent '+name)
    if digest(root/EXPERIMENT)!=EXPERIMENT_HASH:raise ValueError('changed v1 experiment')
    first=json.loads((root/f'{PRE}/evidence.json').read_text())
    slots=json.loads((root/f'{PRE}/resource_evidence.json').read_text())
    for group in (first['inputs_sha256'],slots['inputs_sha256'],first['parents_sha256']):
        for name,expected in group.items():
            if digest(root/name)!=expected:raise ValueError('changed source '+name)
    if (slots['parent_sha256']!=PARENTS[f'{PRE}/evidence.json'] or
            slots['parent_full_join']+slots['verified_extension']!=slots['strict_join_with_resources']):
        raise ValueError('inconsistent signing-slot source receipt')
    parent=load(root/f'{PRE}/check.py','original_approval_statement_checker')
    rustc=root/'.tools/rustup/toolchains/1.100.0-x86_64-unknown-linux-gnu/bin/rustc'
    inputs,_=parent.source_pins(root,verus,rustc)
    if inputs|parent.SOURCES!=first['inputs_sha256']:raise ValueError('different compiled approval source')
    return parent,first,slots

def stage(root,work,parent,first):
    lib=parent.stage(root,work)
    src=lib.parent
    for name,expected in first['staged_sha256'].items():
        if digest(src/name)!=expected:raise ValueError('different construction of '+name)
    shutil.copyfile(root/f'{PRE}/resources.rs',src/'resources.rs')
    probe=src/'probe.rs'
    text=probe.read_text()
    anchor='out.0==(nonces(final(self).entries()).len()>limit),'
    if text.count(anchor)!=1:raise ValueError('changed observer specification')
    probe.write_text(text.replace(anchor,anchor+'\n            nonces(final(self).entries())==observer::keys(previous.push(out.1@),|t:setup::Trial|observer::approved(t)),'))
    with lib.open('a') as f:
        f.write('pub mod resources;\n')
        for module in MODULES:
            shutil.copyfile(HERE/(module+'.rs'),src/(module+'.rs'))
            f.write('pub mod '+module+';\n')
    return lib

SCOPE={
    'source':'watch::Watch::attempt -> probe::Probe::observe -> setup::test_offer -> client::approve',
    'observer':'threshold of distinct approved nonces on the adversary-owned pre-submit client',
    'real_floor':'comparison::report_mass and comparison::mean_to_tail',
    'whole_game':'comparison::ideal_charge',
    'comparison':'comparison::public_approval_floor',
    'matrix':'allocation::charge_once',
    'ticket_unit':'one unit of 1/(ideal_total * whole_game_total)',
    'capacity':'Nleaf*Nissue+S with indexed chronological signing ordinals',
    'unpaid':'unassigned passing ideal mass plus assigned passing cells in the union of trace, capacity and reached backend exceptions',
    'cost':'one whole-run CryptoVerif loss on its separate game population',
    'real_population':'completed original Trial histories with bounded attempts; raw successful-call mass minus repeated-success mass',
    'ideal_population':'completed original Trial histories, optional source-probe capture',
    'game_population':'complete signing-game traces with indexed leaf histories and their own weights',
    'physical_marginals_measured':False,'v1_grants_online_issuer':False,'deployment_advantage':None,
}

def check(root,v):
    parent,first,slots=frozen(root,v)
    files=[m+'.rs' for m in MODULES]+['check.py','examples.py','README.md']
    local_inputs={f'{LEAF}/{name}':digest(HERE/name) for name in files}
    helper=parent.driver(root)
    example=load(HERE/'examples.py','hypothetical_approval_populations').run()
    with tempfile.TemporaryDirectory(prefix='approval-game-marginals-') as temp:
        work=Path(temp)
        lib=stage(root,work,parent,first)
        staged={name:digest(lib.parent/name) for name in ('lib.rs','probe.rs','resources.rs',*(m+'.rs' for m in MODULES))}
        flags=helper.cmd(v)
        count=helper.strict([*flags,'--no-cheating','--compile','--out-dir',work,lib],work)
        if count<=slots['strict_join_with_resources']:raise ValueError('missing joined application obligations')
        print(f'{count} complete strict obligations',file=sys.stderr,flush=True)
        controls={}
        for name,module,fn,old,new in CONTROLS:
            controls[name]=helper.rejected(lib,work,flags,(name,module,module,fn,old,new))
            print('rejected '+name,file=sys.stderr,flush=True)
    if local_inputs!={f'{LEAF}/{name}':digest(HERE/name) for name in files}:
        raise ValueError('article changed during replay')
    return {'schema':'approval-game-marginals/v1','parents_sha256':PARENTS,'inputs_sha256':local_inputs|{EXPERIMENT:EXPERIMENT_HASH},
        'staged_sha256':staged,'production_boundary_tree_sha256':first['production_boundary_tree_sha256'],
        'tools_sha256':first['tools_sha256'],'rustc_sha256':first['rustc_sha256'],
        'strict_join':count,'full_predecessor_join':slots['strict_join_with_resources'],
        'joint_loss_expression':first['cryptoverif']['bound'],'semantic_controls':controls,
        'scope':SCOPE,'calculations':example}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--root',type=Path,default=HERE.parents[1])
    p.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'),required='ZDR_VERUS' not in os.environ)
    p.add_argument('--check',action='store_true')
    args=p.parse_args()
    contents=json.dumps(check(args.root.resolve(),args.verus.resolve()),indent=2,sort_keys=True)+'\n'
    if args.check and contents!=(HERE/'evidence.json').read_text():raise ValueError('frozen receipt differs')
    sys.stdout.write(contents)

if __name__=='__main__':main()
