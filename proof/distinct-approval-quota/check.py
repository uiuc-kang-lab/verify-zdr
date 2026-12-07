#!/usr/bin/env python3
"""Replay the public multi-attempt quota test, restricted issuer, and probability bound."""
import argparse
from fractions import Fraction
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LEAF = 'proof/distinct-approval-quota'
BASE = 'proof/fresh-responder-tickets'
RESPONDER = 'proof/fresh-issuer-responder'
PARENTS = {
    f'{BASE}/evidence.json': '245774025ea3a2d163710631ad534f25c3eb4f6488647fbd21f59f3c5c0ad2b0',
    f'{RESPONDER}/evidence.json': 'e263c15fe6a189e6685ce866e1e2c13501e4717f737e64c8214c90b650940c8b',
    'proof/fresh-issuer-coverage/evidence.json': '73d41be81097b387dff6f364ec74c70143f45e82701aea8bf35fcbe405254732',
}
MODULES = ('observer','quota','gate')
CONTROLS = [
    ('count_unapproved_challenge', 'observer', 'record', 'if !passed {return;}', 'if passed {return;}'),
    ('use_nonstrict_threshold', 'observer','over','self.seen.len()>limit','self.seen.len()>=limit'),
    ('attribute_to_wrong_origin', 'quota','event_at_cut','Some(e.claim.challenge),','Some(e.claim.key),'),
    ('erase_unmatched_allowance','quota','run_bound','if docs.len()>q || spare.len()>s','if docs.len()>q'),
    ('spend_past_issuer_cap','gate','issue','if charged && self.left==0 {None}',
     'if charged && self.left==0 {self.inner.issue(p.inner)}'),
    ('drop_positive_row_capacity','gate','eliminate_document_spill',
     '(#[trigger]ps[i]).1>0 ==> capped(ps[i].0,slot,q)', '(#[trigger]ps[i]).1>1 ==> capped(ps[i].0,slot,q)'),
    ('discard_ideal_denominator','quota','public_threshold_gap','excess(a*i,c*r)','excess(a*r,c*i)'),
]

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def load(path):
    spec = importlib.util.spec_from_file_location('joined_responder_driver', path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

def example():
    # These are public Boolean patterns only, each position has its own nonce.
    real = [((0,0),2),((1,1),2)]
    ideal = [((1,0),3),((0,1),3)]
    def probabilities(rows):
        total = sum(w for _,w in rows)
        marginal = [Fraction(sum(w*x[j] for x,w in rows),total) for j in (0,1)]
        tail = Fraction(sum(w for x,w in rows if sum(x)>1),total)
        return marginal,tail
    a,ra=probabilities(real)
    b,ib=probabilities(ideal)
    if a!=b or a!=[Fraction(1,2)]*2 or ra-ib!=Fraction(1,2):
        raise ValueError('joint approval example failed')
    return {'real_total':4,'ideal_total':6,'both_position_rates':['1/2','1/2'],
            'real_tail':str(ra),'ideal_tail':str(ib),'gap':str(ra-ib)}

def check(root, verus, rustc):
    inputs = {str(k):root/k for k in PARENTS}
    for name,want in PARENTS.items():
        if digest(root/name)!=want:
            raise ValueError(f'changed predecessor {name}')
        rec=json.loads((root/name).read_text())
        for key,pin in rec['inputs_sha256'].items():
            if digest(root/key)!=pin:
                raise ValueError(f'changed predecessor input {key}')
            inputs[key]=root/key
    responder=json.loads((root/f'{RESPONDER}/evidence.json').read_text())
    for key,pin in responder['tools_sha256'].items():
        if digest(verus.parent/key)!=pin: raise ValueError(f'changed verifier {key}')
    if digest(rustc)!=responder['rustc_sha256']:raise ValueError('changed native compiler')
    tree={str(p.relative_to(root)):digest(p) for p in sorted((root/'tee/boundary/src').glob('**/*.rs'))}
    if sha256(json.dumps(tree,sort_keys=True,separators=(',',':')).encode()).hexdigest()!=responder['production_boundary_tree_sha256']:
        raise ValueError('changed original boundary tree')
    local={f'{LEAF}/{name}': HERE/name for name in ('observer.rs','quota.rs','gate.rs','vectors.rs','check.py','README.md')}
    inputs.update(local)
    pins={name:digest(path) for name,path in inputs.items()}
    driver=load(root/f'{RESPONDER}/check.py')
    with tempfile.TemporaryDirectory(prefix='distinct-approval-') as temp:
        work=Path(temp); lib=driver.stage(root,work)
        for name,path in [('tickets',root/f'{BASE}/tickets.rs'),*((m,HERE/f'{m}.rs') for m in MODULES)]:
            shutil.copyfile(path,lib.parent/f'{name}.rs')
            with lib.open('a') as f:f.write(f'\npub mod {name};\n')
        flags=driver.cmd(verus)
        verified=driver.strict([*flags,'--no-cheating','--compile','--out-dir',work,lib],work)
        if verified<=json.loads((root/f'{BASE}/evidence.json').read_text())['strict_join']:
            raise ValueError('new obligations absent from full build')
        print(f'full joined verifier: {verified}',file=sys.stderr,flush=True)
        rc,log=driver.invocation([rustc,'--edition=2021','--extern',f'confined_boundary={work}/libconfined_boundary.rlib',
                    '--extern',f'vstd={verus.parent}/libvstd.rlib','-L',f'dependency={work}','-L',f'dependency={verus.parent}',
                    '-o',work/'vectors',HERE/'vectors.rs'],work)
        if rc:raise ValueError(log)
        rc,log=driver.invocation([work/'vectors'],work)
        if rc or log.strip()!='16384 observed prefixes; 12 issuer schedules':raise ValueError(log)
        controls={}
        for name,module,fn,old,new in CONTROLS:
            controls[name]=driver.rejected(lib,work,flags,(name,module,module,fn,old,new))
            print(f'rejected {name}',file=sys.stderr,flush=True)
    if pins!={name:digest(path) for name,path in inputs.items()}:
        raise ValueError('verification inputs changed during replay')
    return {'schema':'distinct-approval-quota/v1','parents_sha256':PARENTS,
            'inputs_sha256':{name:pins[name] for name in sorted(local)},
            'production_boundary_tree_sha256':responder['production_boundary_tree_sha256'],
            'tools_sha256':responder['tools_sha256'],'rustc_sha256':responder['rustc_sha256'],
            'strict_join':verified,'semantic_controls':controls,'example':example(),
            'native':{'public_prefix_checks':16384,'thresholds_per_prefix':5,'issuer_schedules':12,
                      'valid_attestations_measured':0},
            'scope':{'observer':'observer::Observer::observe -> setup::test_offer -> client::approve',
                     'ledger':'quota::event_at_cut','ownership':'tickets::ownership',
                     'candidate':'gate::Limited','concrete_budget':'gate::certify','concrete_bound':'gate::capped_gap','bound':'quota::public_threshold_gap',
                     'law':'separately weighted complete finite stopped trajectories',
                     'resource':'distinct challenge values of eligible post-cut document events',
                     'visible':'threshold of distinct approved challenges on the observer-owned client',
                     'issuer_granted_by_v1':False,'same_physical_ledger_proved':False,'deployment_rate':None}}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--root',type=Path,default=HERE.parents[1]);p.add_argument('--check',action='store_true')
    p.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'),required=not os.environ.get('ZDR_VERUS'))
    p.add_argument('--rustc',type=Path)
    args=p.parse_args();root=args.root.resolve()
    rustc=args.rustc or root/'.tools/rustup/toolchains/1.100.0-x86_64-unknown-linux-gnu/bin/rustc'
    out=json.dumps(check(root,args.verus.resolve(),rustc.resolve()),indent=2,sort_keys=True)+'\n'
    if args.check and out!=(HERE/'evidence.json').read_text():raise ValueError('receipt changed')
    sys.stdout.write(out)

if __name__=='__main__':
    main()
