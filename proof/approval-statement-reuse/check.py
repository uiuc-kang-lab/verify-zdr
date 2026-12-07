#!/usr/bin/env python3
"""Replay the distinct-challenge observer's chronological signature reduction."""
import argparse
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LEAF = 'proof/approval-statement-reuse'
QUOTA = 'proof/distinct-approval-quota/evidence.json'
CRYPTO = 'proof/ideal-attestation/issuer_offer_origin_evidence.json'
CALLBACK = 'proof/monitored-signing-callback/evidence.json'
SETUP = 'proof/ideal-attestation/setup.rs'
OBSERVER = 'proof/distinct-approval-quota/observer.rs'
GAME = 'proof/binding-monitor/monitor.cv'
FIXTURE = 'tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin'
DRIVER = 'proof/fresh-issuer-responder/check.py'
MODULES = ('extraction', 'probe', 'advantage')
PARENTS = {
    QUOTA:'9e8c2615287d81a7b710ec22266d90cdf6b22ad06b3ee0cd33d4cab3ef935378',
    CRYPTO:'8ab8ed53bc9f5cc85c3c293b156f00f5c4b37141d3d4672d77b71b74098271e9',
    CALLBACK:'3b17dd7d0c9a9e7c34da0d69d84e2633ef49e2a36fb77c914ba6f5c2dadf4198',
}
SOURCES = {
    SETUP:'6fcb03225cb14c7ed89a702dc253b18787d26d6a6ee6a334849024a116a3442d',
    OBSERVER:'eeb63cc3f77cfe45686dc7f61f309811a199179d816b399c39b0edb3680c7cf7',
    GAME:'e87d3eaa424b4a541ec23bf6ba3c9c2b98eb1fe3cd9b22ab280c7786930f2b27',
    FIXTURE:'c9f773ce17c720028abc33639bb4ba3e61077164bbfa410510e4b545d7d1ebfe',
    DRIVER:'defcd95777e9b7cbb6ffd885b022382b48469bc230843f551d254c04a7aac33c',
}
CONTROLS = [
    ('ignore_statement_identity', 'extraction', 'common_statement',
     'b.sound::<A,N>(y),a.message@==b.message@,','b.sound::<A,N>(y),'),
    ('substitute_signature_for_leaf', 'extraction', 'extract',
     'key.extend_from_slice(leaf(fields.certificate,Ghost(lp)))','key.extend_from_slice(e.signature)'),
    ('charge_repeated_challenge', 'probe', 'find',
     ' && !same_digest(&h.nonce,&r.nonce)',''),
    ('submit_signature_as_message', 'probe', 'observe',
     'g.verify(&r.key,&r.message,&r.signature)','g.verify(&r.key,&r.signature,&r.signature)'),
    ('credit_unenrolled_leaf', 'advantage', 'quota_or_alarm',
     't.keys.contains(r.leaf) && (p.verify)(r.leaf,r.input,r.signature)','(p.verify)(r.leaf,r.input,r.signature)'),
    ('omit_primitive_residual', 'advantage', 'quota_or_alarm',
     '!hash_miss::<N>(p),\n        !g::lost','\n        !g::lost'),
    ('use_ideal_scale_for_real', 'advantage', 'arithmetic',
     'u*r*den + num*r*i >= a*i*den','u*r*den + num*i*i >= a*i*den'),
]

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def pinned(root, items):
    for name, expected in items.items():
        if digest(root/name) != expected:
            raise ValueError(f'changed input {name}')

def driver(root):
    pinned(root, {DRIVER:SOURCES[DRIVER]})
    spec = importlib.util.spec_from_file_location('strict_responder_replay', root/DRIVER)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    return helper

def stage(root, work):
    src = work/'src'
    shutil.copytree(root/'tee/boundary/src', src)
    original = (root/SETUP).read_text()
    line = 'out.1@.epochs==epochs, out.1@.archive==archive,'
    extra = 'out.1@.approval is Some ==> client::approval_matches::<Attested<A,N>>(expected,offer@,nonce,out.1@.approval.unwrap().0),'
    if original.count(line) != 1:
        raise ValueError('changed public offer postcondition')
    (src/'setup.rs').write_text(original.replace(line, line+'\n        '+extra))
    shutil.copyfile(root/OBSERVER, src/'observer.rs')
    lib = src/'lib.rs'
    with lib.open('a') as f:
        f.write('\nextern crate self as confined_boundary;\npub mod setup;\npub mod observer;\n')
        for mod in MODULES:
            shutil.copyfile(HERE/(mod+'.rs'), src/(mod+'.rs'))
            f.write('pub mod '+mod+';\n')
    return lib

def source_pins(root, verus, rustc):
    pinned(root, PARENTS | SOURCES)
    predecessor = json.loads((root/QUOTA).read_text())
    tree = {str(p.relative_to(root)):digest(p) for p in (root/'tee/boundary/src').rglob('*.rs')}
    tree_hash = sha256(json.dumps(tree,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    if tree_hash != predecessor['production_boundary_tree_sha256']:
        raise ValueError('changed production boundary tree')
    for tool, path in ((verus.name,verus), ('rust_verify', verus.parent/'rust_verify'), ('z3',verus.parent/'z3'), ('vstd.vir',verus.parent/'vstd.vir')):
        if digest(path) != predecessor['tools_sha256'][tool]:
            raise ValueError('changed verifier '+tool)
    if digest(rustc) != predecessor['rustc_sha256']:
        raise ValueError('changed executable compiler')
    files = [m+'.rs' for m in MODULES] + ['vectors.rs','check.py','README.md']
    return {f'{LEAF}/{f}':digest(HERE/f) for f in files},predecessor

def cv(root, work):
    prior = json.loads((root/CRYPTO).read_text())['cryptoverif']
    tool = root/'.tools/formal/cryptoverif2.13/cryptoverif'
    lib = tool.parent/'default.cvl'
    if (digest(tool), digest(lib)) != (prior['tool_sha256'],prior['default_cvl_sha256']):
        raise ValueError('changed CryptoVerif tools')
    log = subprocess.check_output([tool,'-lib',lib.with_suffix(''),root/GAME],cwd=work,text=True,
                                  timeout=120,stderr=subprocess.STDOUT)
    results = re.findall(r'^RESULT Proved event\(loss\) ==> false up to probability (.+)$',log,re.M)
    times = dict(re.findall(r'^RESULT (time_\d+) = (.+)$',log,re.M))
    old = prior['joint_alarm']
    if (results != [old['bound']] or times != old['time_definitions'] or 'All queries proved.' not in log
            or 'RESULT Could not prove' in log):
        raise ValueError('changed whole-run probability bound')
    return {'query':'event(loss) ==> false','bound':results[0],'time_definitions':times,
            'tool_sha256':digest(tool),'library_sha256':digest(lib),'model_sha256':digest(root/GAME)}

def native(root, work, verus, rustc):
    args = [rustc,'--edition=2021','--extern',f'confined_boundary={work}/libconfined_boundary.rlib',
            '--extern',f'vstd={verus.parent}/libvstd.rlib','-L',f'dependency={work}',
            '-L',f'dependency={verus.parent}','-o',work/'vectors',HERE/'vectors.rs']
    subprocess.run(args,cwd=work,check=True,timeout=120)
    log = subprocess.check_output([work/'vectors',root/FIXTURE,work],text=True,timeout=30)
    if log.strip()!='5120 synthetic comparison prefixes':
        raise ValueError(log)
    reference = json.loads((root/CALLBACK).read_text())['archive']['archive_calls'][-1]
    leaf = (work/'leaf.sec1').read_bytes()
    if (len(leaf), leaf[0]) != (97,4):
        raise ValueError('unexpected original SEC1 encoding')
    canonical = bytes([2+(leaf[-1]&1)]) + leaf[1:49]
    message = (work/'sig-structure').read_bytes()
    signature = (work/'signature').read_bytes()
    h = lambda data: sha256(data).hexdigest()
    if (h(canonical),h(message),len(message),h(signature),len(signature)) != (
            reference['key'],reference['message'],reference['bytes'],reference['signature'],96):
        raise ValueError('reported bytes differ from archived callback')
    return {'fixture_sha256':digest(root/FIXTURE),'original_sec1_sha256':h(leaf),'canonical_sec1_sha256':h(canonical),
            'sig_structure_sha256':h(message),'sig_structure_bytes':len(message),'signature_sha256':h(signature),
            'signature_bytes':len(signature),'synthetic_comparison_prefixes':5120,'malformed_der_rejections':2,
            'selected_policy_approvals_measured':0}

SCOPE = {
    'public_observer':'observer::Observer distinct approved challenges before Submit',
    'production_entry':'probe::Probe::observe -> setup::test_offer -> client::approve',
    'extractor':'extraction::extract',
    'identity':'extraction::common_statement',
    'resource':'distinct prior report-tagged raw signed inputs across enrolled keys and all signings',
    'pathwise':'advantage::quota_or_alarm',
    'threshold':'advantage::single_game_floor',
    'game_cost':'one joint loss event per complete reduction, under a matched chronological game law',
    'verify_submissions':'one per successful completed approval, zero for rejections',
    'collision_submissions':'at most one over the entire probe lifetime, both inputs 161 bytes',
    'uncovered':'distinct nonces of successful approvals missing enrollment or reached verification agreement',
    'residual':'union of report-signing quota excess, uncovered quota excess, reached comparison hash mismatch',
    'compiled_physical_game_law':False,'issuer_granted_by_v1':False,'deployment_rate':None,
}

def result(root,verus,rustc,work,lib,count):
    pins,prior = source_pins(root,verus,rustc)
    helper = driver(root)
    native_evidence = native(root,work,verus,rustc)
    game = cv(root,work)
    controls = {}
    for name,module,fn,old,new in CONTROLS:
        controls[name] = helper.rejected(lib,work,helper.cmd(verus),(name,module,module,fn,old,new))
        print('rejected '+name,file=sys.stderr,flush=True)
    if source_pins(root,verus,rustc)[0] != pins:
        raise ValueError('article changed during replay')
    for module in MODULES:
        if digest(HERE/(module+'.rs')) != digest(lib.parent/(module+'.rs')):
            raise ValueError('different compiled stage for '+module)
    staged = {p.name:digest(p) for p in [lib,lib.parent/'setup.rs',lib.parent/'observer.rs']}
    return {'schema':'approval-statement-reuse/v1','parents_sha256':PARENTS,'inputs_sha256':SOURCES|pins,
            'production_boundary_tree_sha256':prior['production_boundary_tree_sha256'],
            'tools_sha256':prior['tools_sha256'],'rustc_sha256':digest(rustc),'strict_join':count,
            'staged_sha256':staged,'cryptoverif':game,'scope':SCOPE,'native':native_evidence,'semantic_controls':controls}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root',type=Path,default=HERE.parents[1])
    parser.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'),required='ZDR_VERUS' not in os.environ)
    parser.add_argument('--rustc',type=Path)
    parser.add_argument('--check',action='store_true')
    args = parser.parse_args()
    root=args.root.resolve()
    verus=args.verus.resolve()
    rustc=args.rustc or root/'.tools/rustup/toolchains/1.100.0-x86_64-unknown-linux-gnu/bin/rustc'
    initial,_=source_pins(root,verus,rustc)
    with tempfile.TemporaryDirectory(prefix='approval-statement-reuse-') as temp:
        work=Path(temp)
        lib=stage(root,work)
        helper=driver(root)
        count=helper.strict([*helper.cmd(verus),'--no-cheating','--compile','--out-dir',work,lib],work)
        print(f'{count} strict joined obligations verified',file=sys.stderr,flush=True)
        receipt=result(root,verus,rustc,work,lib,count)
    if initial != source_pins(root,verus,rustc)[0]:
        raise ValueError('stage inputs changed during replay')
    contents=json.dumps(receipt,indent=2,sort_keys=True)+'\n'
    if args.check and contents != (HERE/'evidence.json').read_text():
        raise ValueError('frozen receipt differs')
    sys.stdout.write(contents)

if __name__=='__main__':
    main()
