"""Check the single-approval experiment, its two continuations and their exact integer budgets."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile

import examples

HERE = Path(__file__).resolve().parent
LEAF = 'proof/single-challenge-fork'
PARENT = 'proof/approval-statement-reuse/evidence.json'
PIN = 'e04c6322704cd44f613299eee578e4530b4b629105c6e624368345f48640c71a'
EXPERIMENT = 'assurance/security-experiment.md'
EXPERIMENT_SHA = '33d9b9b5f6d37de523eea65d0c4211c25aa4d55a51ac637ca22d5b25b1d083a9'
MODULES = ('fork_mass','fork_source','fork_population','fork_game','fork_origin')
CONTROLS = (
    ('submit_identical_inputs','fork_source','compare','g.compare(&a.preimage,&b.preimage);','g.compare(&a.preimage,&a.preimage);'),
    ('erase_approved_result','fork_source','observe','let report=if yes','let report=if false'),
    ('double_credit_the_same_message','fork_mass','add_ticket',
     'covered(r,(m-1) as nat)+count(r,(m-1) as nat)','covered(r,(m-1) as nat)+2*count(r,(m-1) as nat)'),
    ('waive_unattributed_compare','fork_game','cell','run.is_none() || !matches','run.is_some() && !matches'),
    ('drop_prefix_ticket_weight','fork_game','cap','h.weight*budget::<N>(h.rows,h.rows,h.inventory,kernels.last())',
     'budget::<N>(h.rows,h.rows,h.inventory,kernels.last())'),
    ('erase_online_signing_interval','fork_origin','classify',
     'issued(b.run.calls,b.draw_cut,b.run.at,r)','issued(b.run.calls,b.draw_cut,b.draw_cut,r)'),
    ('use_unmatched_hash_reply','fork_source','loss',
     'h(x)==N::digest(x),h(y)==N::digest(y)','h(x)==N::digest(x)'),
)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def stage(root, work, verus, rustc):
    require(sha(root/PARENT)==PIN and sha(root/EXPERIMENT)==EXPERIMENT_SHA,'changed selected approval or V1 interface')
    previous=json.loads((root/PARENT).read_bytes())
    name='proof/approval-statement-reuse/check.py'
    require(sha(root/name)==previous['inputs_sha256'][name],'changed parent checker')
    spec=importlib.util.spec_from_file_location('original_approval_statement_checker',root/name)
    parent=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(parent)
    files, _=parent.source_pins(root,verus,rustc)
    require(all(previous['inputs_sha256'][p]==h for p,h in files.items()),'changed parent sources')
    entry=parent.stage(root,work)
    require(sha(entry)==previous['staged_sha256']['lib.rs'],'changed parent production crate')
    for name in ('setup.rs','observer.rs'):
        require(sha(entry.with_name(name))==previous['staged_sha256'][name],'changed '+name)
    with entry.open('a') as out:
        for module in MODULES:
            shutil.copyfile(HERE/(module+'.rs'),entry.with_name(module+'.rs'))
            out.write('pub mod '+module+';\n')
    return previous,parent,entry


def replay(root,work,verus,rustc):
    prev,parent,entry=stage(root,work,verus,rustc)
    helper=parent.driver(root)
    flags=helper.cmd(verus)
    checked=helper.strict([*flags,'--no-cheating','--compile','--out-dir',work,entry],work)
    require(checked>prev['strict_join'],'new proof obligations unaccounted')
    print(f'{checked} strict joined obligations',file=sys.stderr,flush=True)
    actual=parent.native(root,work,verus,rustc)
    require(actual==prev['native'],'historical AWS tuple differs from selected parent')
    rejected={}
    for label,module,target,old,new in CONTROLS:
        rejected[label]=helper.rejected(entry,work,flags,(label,module,module,target,old,new))
        print('rejected '+label,file=sys.stderr,flush=True)
    local=['README.md','check.py','examples.py',*(m+'.rs' for m in MODULES)]
    return {'schema':'single-challenge-fork/v1','parents_sha256':{PARENT:PIN},
            'inputs_sha256':{EXPERIMENT:EXPERIMENT_SHA,**{f'{LEAF}/{p}':sha(HERE/p) for p in local}},
            'tools_sha256':prev['tools_sha256'],'rustc_sha256':prev['rustc_sha256'],
            'production_boundary_tree_sha256':prev['production_boundary_tree_sha256'],
            'staged_entry_sha256':sha(entry),'strict_join':checked,'strict_parent':prev['strict_join'],
            'signing_game_model_sha256':prev['cryptoverif']['model_sha256'],'historical_original_report':actual,
            'semantic_controls':rejected,'examples':examples.run(),
            'scope':{'theorem':'fork_origin::excludes_class','quantifier':'one fixed real test and every eligible candidate satisfying the common certificate',
                     'original_honest_attempts':1,'independent_continuations_given_same_state':2,
                     'inventory':'prior opaque raw signing inputs; no archive challenge opening needed',
                     'mass_bound':'p^2 <= M*(kappa*p+eta)','single_denominator':'W*D','ordered_pair_denominator':'W*D^2',
                     'single_reached_verifications_per_approval':1,'paired_binding_comparisons_at_most':1,
                     'temporal_origin_buckets':['omitted preceding signing','post-draw pre-verification signing'],
                     'single_unmatched_origin_or_game_loss_charged':True,'pair_unmatched_comparison_or_game_loss_charged':True,
                     'physical_epoch_rewound':False,'ideal_issuer_granted_by_v1':False,
                     'all_permitted_simulators_covered':None,'deployment_approval_rate':None,
                     'single_and_fork_law_costs':None,'whole_application_epsilon':None}}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--root',type=Path,default=HERE.parents[1])
    p.add_argument('--verus',type=Path,required=True)
    p.add_argument('--rustc',type=Path,required=True)
    p.add_argument('--check',action='store_true')
    args=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='single-challenge-fork-') as tmp:
        result=replay(args.root.resolve(),Path(tmp),args.verus.resolve(),args.rustc.resolve())
    text=json.dumps(result,sort_keys=True,indent=2)+'\n'
    if args.check:
        require(text==(HERE/'evidence.json').read_text(),'frozen single-challenge-fork receipt differs')
    sys.stdout.write(text)


if __name__=='__main__':
    main()
