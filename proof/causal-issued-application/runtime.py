"""Compile the separated roles with the same pinned Snow implementation as the issued service."""
from pathlib import Path
import hashlib
import json
import shutil
import subprocess
from stage import HERE, module


def run(cmd,work):
    x=subprocess.run(list(map(str,cmd)),cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if x.returncode:
        raise ValueError(x.stdout[-5500:])
    return x.stdout


def exercise(root,work,library,v):
    work.mkdir(parents=True,exist_ok=True)
    samples=module('source_metadata_adapter',root/'proof/generated-responder-commit/samples.py')
    (work/'noise.rs').write_text(samples.metadata_adapter((root/'tee/src/noise.rs').read_text()))
    shutil.copyfile(root/'tee/src/memory.rs',work/'memory.rs')
    service=(root/'proof/transparent-issued-service/vectors.rs').read_text()
    pieces=service[:service.index('const NONCE:')]
    issuer=(root/'proof/fresh-issuer-responder/vectors.rs').read_text()
    audit=issuer[issuer.index('struct Audit;'):issuer.index('struct Flight(')]
    narrow=issuer[issuer.index('struct Restricted{'):issuer.index('#[derive(Clone)]\nstruct Wire')]
    base=pieces.replace('// AUDIT_AND_RESTRICTED_ISSUER',audit+'type Log=Rc<RefCell<Vec<(u8,usize,u8)>>>;\n'+narrow)
    source=(HERE/'vectors.rs').read_text().replace('// BASE_TRANSPORT_AND_RESTRICTED_ISSUER',base)
    (work/'main.rs').write_text(source)
    snow=json.dumps(str(root/'tee/vendor/snow'))
    (work/'Cargo.toml').write_text(f'''[package]
name="causal-issued-vectors"
version="0.1.0"
edition="2021"
[[bin]]
name="causal-issued-vectors"
path="main.rs"
[dependencies]
snow={{path={snow},default-features=false,features=["default-resolver","use-chacha20poly1305","use-curve25519","use-sha2"]}}
zeroize="=1.8.2"
''')
    shutil.copyfile(root/'tee/Cargo.lock',work/'Cargo.lock')
    run(['cargo','metadata','--offline','--format-version=1'],work)
    resolved=samples.registry(work/'Cargo.lock')
    if not resolved or not resolved<=samples.registry(root/'tee/Cargo.lock'):
        raise ValueError('changed crate dependency')
    run(['cargo','rustc','--release','--locked','--offline','-j1','--','-L',f'dependency={v.parent}',
         '--extern',f'vstd={v.parent}/libvstd.rlib','-L',f'dependency={library.parent}',
         '--extern',f'confined_boundary={library}'],work)
    expected='25 private deliveries; 25 stopped checkpoints; 1 short header; 1 mismatched read; 1 counted receipt with failed flush; 0 Nitro attestations'
    for _ in range(2):
        if run([work/'target/release/causal-issued-vectors'],work).strip()!=expected:
            raise ValueError('changed byte/policy matrix')
    return {'summary':expected,'chosen_bits':[0,1,255,256,8191],'cuts':[0,1,2,3,4],
            'repeats':2,'non_nitro_test_platform':'public-unit-fixture',
            'resolved_registry_sha256':hashlib.sha256(json.dumps(sorted(resolved),sort_keys=True,separators=(',',':')).encode()).hexdigest()}
