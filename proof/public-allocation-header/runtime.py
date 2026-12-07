"""Exercise the public writer, then hand the original encrypted packet to its owner."""
import hashlib
import json
import shutil
import subprocess
from stage import CAUSAL, HEADER, HERE, module


def run(command, work):
    result = subprocess.run(list(map(str,command)), cwd=work, capture_output=True, text=True)
    if result.returncode:
        raise ValueError((result.stdout + result.stderr)[-7000:])
    return result.stdout


def fixture_source(root):
    service = (root/'proof/transparent-issued-service/vectors.rs').read_text().split('const NONCE:')[0]
    issuer = (root/'proof/fresh-issuer-responder/vectors.rs').read_text()
    audit = issuer[issuer.index('struct Audit;'):issuer.index('struct Flight(')]
    narrow = issuer[issuer.index('struct Restricted{'):issuer.index('#[derive(Clone)]\nstruct Wire')]
    service = service.replace('// AUDIT_AND_RESTRICTED_ISSUER',audit+'type Log=Rc<RefCell<Vec<(u8,usize,u8)>>>;\n'+narrow)
    causal = (root/CAUSAL).with_name('vectors.rs').read_text()
    common = causal.split('#[derive(Clone,Copy,PartialEq)]')[0].replace('// BASE_TRANSPORT_AND_RESTRICTED_ISSUER',service)
    # Preserve the original honest source and responder through private submission.
    # The private wait and ciphertext remain in the harness until bind returns.
    setup = causal[causal.index('    let owner=19;'):causal.index('    let mut io=client_io;')]
    submit = 'let (private,wire,mut ready)=private_peer::submit('
    if setup.count(submit) != 1:
        raise ValueError('changed honest submission fixture')
    setup = setup.replace(submit, 'let (private,mut wire,_ready)=private_peer::submit(')
    transport = (root/HEADER).with_name('vectors.rs').read_text()
    transport = transport[:transport.index('fn run(bits:')]
    template = (HERE/'vectors.rs').read_text()
    return common + transport + template.replace('// PREPARE_AUTHENTICATED_TICKET', setup)


def exercise(root, work, library, verus):
    work.mkdir()
    samples = module('public_header_issuer_metadata',root/'proof/generated-responder-commit/samples.py')
    (work/'noise.rs').write_text(samples.metadata_adapter((root/'tee/src/noise.rs').read_text()))
    shutil.copyfile(root/'tee/src/memory.rs',work/'memory.rs')
    (work/'main.rs').write_text(fixture_source(root))
    snow = json.dumps(str(root/'tee/vendor/snow'))
    (work/'Cargo.toml').write_text(f'''[package]
name="public-header-vectors"
version="0.1.0"
edition="2021"
[[bin]]
name="public-header-vectors"
path="main.rs"
[dependencies]
snow={{path={snow},default-features=false,features=["default-resolver","use-chacha20poly1305","use-curve25519","use-sha2"]}}
zeroize="=1.8.2"
''')
    shutil.copyfile(root/'tee/Cargo.lock',work/'Cargo.lock')
    run(['cargo','metadata','--offline','--format-version=1'],work)
    resolved = samples.registry(work/'Cargo.lock')
    if not resolved or not resolved <= samples.registry(root/'tee/Cargo.lock'):
        raise ValueError('different Snow dependency set')
    target = work/'target'
    run(['cargo','rustc','--release','--locked','--offline','-j1','--target-dir',target,
         '--','-L',f'dependency={verus.parent}','--extern',f'vstd={verus.parent}/libvstd.rlib',
         '-L',f'dependency={library.parent}','--extern',f'confined_boundary={library}'],work)
    expected = {'deliveries':44,'stopped_before_bind':20,'stopped_after_bind':20,'terminal_returns':32,
                'rejected_binds':80,'suffix_returns':40,'short_writes':24,'interleaved_slots':2,'rejected_histories':6,
                'paired_deadlines':2}
    outputs = [json.loads(run([target/'release/public-header-vectors'],work)) for _ in range(2)]
    if outputs != [expected,expected]:
        raise ValueError(('changed allocation-header fixture matrix', outputs))
    return {'summary':expected,'repeats':2,'platform':'public-unit-fixture','nitro_attestations':0,
            'resolved_registry_sha256':hashlib.sha256(json.dumps(sorted(resolved),separators=(',',':')).encode()).hexdigest()}
