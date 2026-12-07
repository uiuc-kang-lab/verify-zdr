"""Deterministic certificate contents and physical-source checks."""
import hashlib
import json
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
PARENTS = {
    'proof/ideal-attestation/dummy-client-evidence.json':
        '2e1c4d184486db3a3b67ab688ae29cabf51b4b243ddd9a3b3c11c12519f9e788',
    'proof/ideal-attestation/dummy-epoch-evidence.json':
        'dec4f8613445141cad3ff64ee0e63c622391efec8e29fafbd25e9f7406dd461e',
    'proof/ideal-attestation/ideal_private_completion_evidence.json':
        'abe0a8a3ce7312e1d4e8aebf29925ed482ce3244786643238d8c8db916e24a42',
}
SRC = 'a1f498b613e06506ae7b5ec694100de7141ed698'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def tree(root):
    return {p.relative_to(root).as_posix(): digest(p) for p in sorted(root.rglob('*.rs'))}


def guards(root, verus):
    actual = {key: digest(root/key) for key in PARENTS}
    if PARENTS != actual:
        raise ValueError('changed private completion or dummy-wire receipt')
    parent = json.loads((root/'proof/ideal-attestation/ideal_private_completion_evidence.json').read_bytes())
    tools = {name: digest(verus.parent/name) for name in parent['tools_sha256']}
    if tools != parent['tools_sha256']:
        raise ValueError('changed Verus toolchain')
    protocol = (root/'tee/nitro/src/protocol.rs').read_text()
    begin = protocol.index('pub fn request(\n')
    end = protocol.index('pub fn encode_request(',begin)
    request = protocol[begin:end]
    ordered = ['if body.len()>maximum_request as usize', 'SecretBuffer::new(body.len()+9)',
               'let mut encrypted=vec![0;body.len()+25];', 'effects::request::<_,_,ReceiptHash>']
    positions = [request.index(step) for step in ordered]
    if positions!=sorted(positions) or any(request.count(step)!=1 for step in ordered):
        raise ValueError('changed order of native-client Rust application operations')
    if 'bytes: Zeroizing::new(vec![0; len]),' not in (root/'tee/src/memory.rs').read_text():
        raise ValueError('changed requested initialized allocation')
    return tools


def make(root, v, work, counts, controls, runtime):
    parents = {key: digest(root/key) for key in PARENTS}
    linked = 'proof/issued-responder-flight/evidence.json'
    if digest(root/linked) != '16bbb4ec2ad9ea6a09304750da040f9c53c86f309eef48837571c1fb480c0bcf':
        raise ValueError('changed separately issued responder receipt')
    original = {p.relative_to(root).as_posix(): digest(p) for p in (root/'tee/boundary/src').rglob('*.rs')}
    original_sha = hashlib.sha256(json.dumps(original,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    if original_sha != json.loads((root/linked).read_bytes())['source_tree_sha256']:
        raise ValueError('different original boundary from the issued responder article')

    files = ['assurance/security-experiment.md','tee/nitro/src/protocol.rs','tee/src/memory.rs',
             'tee/nitro/src/config.rs','tee/boundary/src/offer.rs','tee/boundary/src/composition.rs',
             'tee/boundary/src/effects.rs','tee/boundary/src/noise_nk.rs','tee/Cargo.lock',
             'proof/ideal-attestation/dummy_epoch.rs.in','proof/ideal-attestation/dummy_client.rs.in',
             'proof/ideal-attestation/ideal_private_completion.rs','proof/ideal-attestation/check_ideal_private_completion.py',
             'proof/ideal-attestation/check_dummy_epoch.py','proof/ideal-attestation/check_dummy_client.py',
             'proof/ideal-attestation/dummy_epoch_vectors.rs','proof/ideal-attestation/joint_environment.rs',
             'proof/stdlib/src/lib.rs']
    inputs = {key: digest(root/key) for key in files}
    for path in sorted(HERE.glob('*')):
        if path.suffix in ('.py','.rs') or path.name=='README.md':
            inputs['proof/causal-ideal-submission/'+path.name] = digest(path)
    for path in sorted((root/'models/tokenizer').glob('*.bin')):
        inputs[path.relative_to(root).as_posix()] = digest(path)
    version = subprocess.check_output(['rustc','-V'],text=True).strip()
    sysroot = Path(subprocess.check_output(['rustc','--print','sysroot'],text=True).strip())
    compiler_sha = digest(sysroot/'bin/rustc')
    if compiler_sha != json.loads((root/linked).read_bytes())['rustc_sha256']:
        raise ValueError('different compiler from issued responder')

    header = {str(n): (n+25).to_bytes(4,'big').hex() for n in (8,232,61440)}
    if header != {'8':'00000021','232':'00000101','61440':'0000f019'}:
        raise ValueError('wire deadline vectors changed')
    return {
        'schema':'causal-ideal-submission/v1','source_revision': SRC,'parents_sha256':parents,
        'issued_responder_source_reference_sha256':digest(root/linked),'production_boundary_tree_sha256':original_sha,
        'inputs_sha256':inputs,'tools_sha256':guards(root,v),'rustc':version,'rustc_sha256':compiler_sha,'strict_verus':counts,
        'inference_source_sha256':tree(root/'src'),'staged_boundary_sha256':tree(work/'boundary/src'),
        'staged_producer_sha256':tree(work/'producer/src'),'semantic_controls':controls,'wire_fixture':runtime,
        'header_examples':header,
        'scope':{
            'profile':'approved honest client after Connect; registered dummy responder',
            'first_model_invocation':'Received::evaluate / original Owner::submit',
            'pre_model_application_opens_on_accepted_request':1,
            'pre_model_additional_application_seals_on_receiver':0,
            'callback_supplied_after_authenticated_request':True,
            'public_wire_length_reads_true_body':False,
            'response_length_auto_disclosed':False,
            'release_requires_client_and_peer_flush_and_matching_held_size':True,
            'public_request_length_source':'already published addressed request record allocation, body+9',
            'public_response_length_source':'already published addressed response record copy, body+10; or committed addressed response header, body+26',
            'body_lengths_at_third_byte_deadline':[8,232],
            'fair_independent_hidden_length_maximum_ideal_third_byte_pass':'1/2',
            'selected_trusted_client_allocation_publicly_visible':None,
            'relay_or_native_leakage_law':None,'ideal_same_issuer_or_protected_responder_access':None,
            'crypto_hybrid_advantage':None,'physical_model_replayed':False,'v1_epsilon':None,
        },
    }
