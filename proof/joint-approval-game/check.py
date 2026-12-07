"""Replay the stock two-continuation verification against one closed signing journal."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LEAF = 'proof/joint-approval-game'
FORK = 'proof/single-challenge-fork/evidence.json'
FRONTIER = 'proof/fixed-route-approval-frontier/evidence.json'
PARENTS = {FORK:'ea67a757be8328eaf91d4583c005ef59ccb37e9e1245d6009d464eddcc69385c',
           FRONTIER:'251df32df15b5856bcbff747f9cb5e9ccea163d55f4e45dc8abf90d7c5032f16'}
MODULES = ['joint_source','joint_charge','joint_ceiling','inventory','certificate']
FIXTURE_HELPER = 'proof/fresh-issuer-responder/vectors.rs'
EXPERIMENT = 'assurance/security-experiment.md'
MUTATIONS = [
    ('omit_right_verify','joint_source','emit','fork_origin::verify(port,b);','let _=b;'),
    ('repeat_first_challenge','joint_source','run','prior,b,right_tape,right,expected','prior,a,right_tape,right,expected'),
    ('drop_signing_record','inventory','capture','if is_report {','if false && is_report {'),
    ('admit_unenrolled_leaf','joint_charge','source_charge','game::tables(ctx.prior).keys.contains(r.leaf) && (w.verify)','(w.verify)'),
    ('omit_unmatched_primitive','joint_charge','source_charge','&& !pair::matches::<N>(r,x,y)','&& false && !pair::matches::<N>(r,x,y)'),
    ('double_spend_outside_cell','joint_charge','source_charge','(if fork_origin::outside(x,inv){1nat}else{0})','(if fork_origin::outside(x,inv){2nat}else{0})'),
    ('erase_second_draw_weight','joint_ceiling','right_count','if charge::price::<N>(x,y,inv,ctx){y.weight}else{0}',
     'if charge::price::<N>(x,y,inv,ctx){1nat}else{0}'),
    ('drop_neighbor_condition','certificate','minimum','u>i ==> 2*i-2*t+a+b*d>= -1','u>i ==> true'),
]
SCOPE = {
    'class_theorem':'certificate::separates_class','joint_cost_theorem':'joint_ceiling::ceiling',
    'public_observer':'one stock setup::test_offer before private Submit; absent or refusal votes zero',
    'executable_reduction':'joint_source::recorded','generator_inputs':['pre-draw public state','own challenge','own public-generator tape'],
    'prior_inventory':'report-tagged raw Sign messages from the reached Journal at the draw cut; no nonce openings',
    'maximum_extra_verify':2,'maximum_extra_compare':1,'postdraw_sign':0,'joint_game_losses_per_pair':1,
    'single_denominator':'W*D','pair_denominator':'W*D^2','disjoint_budget':'D*outside + charged_collision_pairs <= L',
    'public_copies':2,'physical_epoch_cloned':False,'known_deployment_game_loss':None,
    'all_v1_simulators_covered':None,'postchallenge_issuer_granted_by_v1':False,'actual_approval_probability':None,
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(alias,path):
    spec=importlib.util.spec_from_file_location(alias,path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def require(ok,why):
    if not ok:
        raise ValueError(why)


def stage(root,work,v,rustc):
    for name,digest in PARENTS.items():
        require(sha(root/name)==digest,'changed '+name)
    prev=json.loads((root/FORK).read_bytes())
    for name,digest in prev['inputs_sha256'].items():
        require(sha(root/name)==digest,'changed fork source '+name)
    forkpath=(root/FORK).parent
    sys.path.insert(0,str(forkpath))
    fork=load('single_approval_predecessor',forkpath/'check.py')
    _,parent,entry=fork.stage(root,work,v,rustc)
    require(sha(entry)==prev['staged_entry_sha256'],'changed predecessor production crate entry')
    with entry.open('a') as f:
        for name in MODULES:
            shutil.copyfile(HERE/(name+'.rs'),entry.with_name(name+'.rs'))
            f.write('pub mod '+name+';\n')
    return prev,parent,entry


def ordinary(root,work,verus,rustc,fixture):
    source=(root/FIXTURE_HELPER).read_text()
    primitives=source[source.index('fn digest('):source.index('type Log=')]
    main=work/'fixture.rs'
    main.write_text((HERE/'vectors.rs').read_text().replace('// PUBLIC_REFUSAL_PRIMITIVES',primitives))
    binary=work/'probe-ordinary'
    subprocess.run([rustc,'--edition=2021','--extern',f'confined_boundary={work}/libconfined_boundary.rlib',
                    '--extern',f'vstd={verus.parent}/libvstd.rlib','-L',f'dependency={work}',
                    '-L',f'dependency={verus.parent}','-o',binary,main],cwd=work,check=True)
    expected='9 completed or stopped public refusal pairs; two original inventory records'
    for _ in range(2):
        result=subprocess.check_output([binary,root/fixture],cwd=work,text=True).strip()
        require(result==expected,'unexpected ordinary journal result')
    return {'compiled_source_sha256':sha(main),'fixture_sha256':sha(root/fixture),'repetitions':2,
            'public_refusal_pairs':9,'captured_original_signed_message_copies':2,'minted_attestations':0,'external_connections':0}


def main():
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('--root',type=Path,default=HERE.parents[1])
    args.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'),required='ZDR_VERUS' not in os.environ)
    args.add_argument('--rustc',type=Path)
    args.add_argument('--check',action='store_true')
    a=args.parse_args()
    root=a.root.resolve();v=a.verus.resolve()
    rustc=(a.rustc or Path(subprocess.check_output(['rustup','which','rustc'],text=True).strip())).resolve()
    with tempfile.TemporaryDirectory(prefix='joint-approval-game-') as temp:
        work=Path(temp)
        previous,parent,entry=stage(root,work,v,rustc)
        helper=parent.driver(root)
        flags=[*helper.cmd(v)[:-1],'55']
        count=helper.strict([*flags,'--no-cheating','--compile','--out-dir',work,entry],work)
        require(count>previous['strict_join'],'missing joined obligations')
        print(f'{count} verified in full strict crate',file=sys.stderr,flush=True)
        original=parent.native(root,work,v,rustc)
        require(original==previous['historical_original_report'],'changed historical public fixture')
        fixture=ordinary(root,work,v,rustc,parent.FIXTURE)
        controls={}
        for label,module,target,old,new in MUTATIONS:
            controls[label]=helper.rejected(entry,work,flags,(label,module,module,target,old,new))
            print('rejected '+label,file=sys.stderr,flush=True)
        profiles=json.loads((root/FRONTIER).read_bytes())
        source={f'{LEAF}/{p.name}':sha(p) for p in HERE.iterdir() if p.suffix in {'.py','.rs','.md'}}
        source.update({n:sha(root/n) for n in [FIXTURE_HELPER,EXPERIMENT,parent.GAME]})
        result={'schema':'joint-approval-game/v1','parents_sha256':PARENTS,'inputs_sha256':source,
                'staged_sha256':{p.name:sha(p) for p in sorted(entry.parent.glob('*.rs'))},
                'strict_no_cheating':count,'strict_parent':previous['strict_join'],'scope':SCOPE,
                'reference_profiles':profiles['reference_profiles'],'images':profiles['images'],
                'tools_sha256':previous['tools_sha256'],'rustc_sha256':previous['rustc_sha256'],
                'historical_original_report':original,'ordinary':fixture,'semantic_controls':controls,
                'signing_game_model_sha256':previous['signing_game_model_sha256'],
                'examples':load('joint_approval_bounds',HERE/'bounds.py').examples()}
    output=json.dumps(result,sort_keys=True,indent=2)+'\n'
    if a.check:
        require(output==(HERE/'evidence.json').read_text(),'frozen receipt changed')
    print(output,end='')


if __name__=='__main__':
    main()
