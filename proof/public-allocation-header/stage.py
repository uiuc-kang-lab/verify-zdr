"""Add a public header constructor to the unchanged verified transfer implementation."""
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil

HERE=Path(__file__).resolve().parent
HEADER='proof/issued-header-transfer/evidence.json'
NATIVE='proof/model-decoder/client_transport_handoff_evidence.json'
BANK='proof/returned-header-bank/evidence.json'
CAUSAL='proof/causal-issued-application/evidence.json'
ENCODER='proof/native-encoder-access/evidence.json'
PARENTS={ENCODER:'93fb75a9e53f41a6e8146fb5082c700e614bdb95921f9948042969c32b1d220d',
         HEADER:'5269699926d0ab1701cea0b04713cb5612076e6d03a5aa1f0235c1899ed4005c',
         NATIVE:'1f55bf4ac42b560198ce3973db94894b55b53d363f3caa9394830194d4d8c6dd',
         BANK:'d756b82018b0e7269bd34be6803e5701549bbfdc1541e5bb920277be0030d67c'}


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def module(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    item=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(item)
    return item


def stage(root,work,v):
    for path,digest in PARENTS.items():
        if sha(root/path)!=digest:
            raise ValueError('changed parent '+path)
    proof=json.loads((root/HEADER).read_bytes())
    entry=module('parent_header',(root/HEADER).with_name('stage.py')).stage(root,work,v)
    if {f.name:sha(f) for f in entry.parent.glob('*.rs')}!=proof['staged_sha256']:
        raise ValueError('changed transfer stage')
    with entry.with_name('header.rs').open('a') as out:
        out.write('\n'+(HERE/'header.rs').read_text())
    with entry.with_name('issued_experiment.rs').open('a') as out:
        out.write('\n'+(HERE/'cut.rs').read_text())
    with entry.with_name('header_lockstep.rs').open('a') as out:
        out.write('\n'+(HERE/'views.rs').read_text())
    # Use the same import relocation and the exact same resulting modules as
    # the concurrent bank. Both staged hashes include the routing extension.
    bank=json.loads((root/BANK).read_bytes())
    joint=(root/'proof/ideal-attestation/joint_environment.rs').read_text()
    joint=joint.replace('#[path = "../../tee/boundary/src/finite_oracle.rs"]\nmod finite_oracle;',
                        '#[path = "finite_oracle.rs"]\npub mod finite_oracle;')
    joint=joint.replace('pub mod joint_routing;', '#[path = "joint_routing.rs"] pub mod joint_routing;')
    entry.with_name('joint.rs').write_text(joint)
    shutil.copyfile(root/'proof/ideal-attestation/joint_routing.rs',entry.with_name('joint_routing.rs'))
    for name in ['joint.rs','joint_routing.rs','finite_oracle.rs']:
        if sha(entry.with_name(name))!=bank['staged_sha256'][name]:
            raise ValueError('different concurrent experiment module '+name)
    with entry.open('a') as out:
        out.write('\npub mod joint;pub mod layout_capture;pub mod public_layout;pub mod layout_deadline;\n')
    for src,dst in [('deadline.rs','layout_deadline.rs'),('public.rs','public_layout.rs'),('capture.rs','layout_capture.rs')]:
        shutil.copyfile(HERE/src,entry.with_name(dst))
    return entry
