"""Build the ordinary Snow peer fixture with the admitted offline Rust dependencies."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess

HERE=Path(__file__).resolve().parent
INPUTS=['proof/fresh-issuer-responder/vectors.rs','proof/generated-responder-commit/samples.py',
        'tee/src/noise.rs','tee/src/memory.rs','tee/Cargo.lock','tee/vendor/snow/Cargo.toml']


def run(cmd,work):
    p=subprocess.run(cmd,cwd=work,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,timeout=600)
    if p.returncode:raise ValueError(p.stderr[-6000:])
    return p.stdout


def build(root,case,library,v):
    spec=importlib.util.spec_from_file_location('transparent_snow_metadata',root/INPUTS[1])
    helpers=importlib.util.module_from_spec(spec);spec.loader.exec_module(helpers)
    case.mkdir(exist_ok=True)
    (case/'noise.rs').write_text(helpers.metadata_adapter((root/'tee/src/noise.rs').read_text()))
    shutil.copyfile(root/'tee/src/memory.rs',case/'memory.rs')
    source=(root/INPUTS[0]).read_text()
    audit=source[source.index('struct Audit;'):source.index('struct Flight(')]
    restricted=source[source.index('struct Restricted{'):source.index('#[derive(Clone)]\nstruct Wire')]
    fixture=(HERE/'vectors.rs').read_text()
    (case/'main.rs').write_text(fixture.replace('// AUDIT_AND_RESTRICTED_ISSUER',
                                              audit+'type Log=Rc<RefCell<Vec<(u8,usize,u8)>>>;\n'+restricted))
    snow=json.dumps(str(root/'tee/vendor/snow'))
    (case/'Cargo.toml').write_text(f"""
[package]
name="transparent-issued-service"
version="0.1.0"
edition="2021"
[[bin]]
name="transparent-issued-service"
path="main.rs"
[dependencies]
snow={{path={snow},default-features=false,features=["default-resolver","use-chacha20poly1305","use-curve25519","use-sha2"]}}
zeroize="=1.8.2"
""")
    lock=root/'tee/Cargo.lock'
    shutil.copyfile(lock,case/'Cargo.lock')
    run(['cargo','metadata','--offline','--format-version=1'],case)
    resolved=helpers.registry(case/'Cargo.lock')
    if not resolved or not resolved<=helpers.registry(lock):raise ValueError('fixture dependency outside pinned lock')
    run(['cargo','rustc','--target-dir',case/'target','--release','--locked','--offline','-j1','--','-L',f'dependency={v.parent}',
         '--extern',f'vstd={v.parent}/libvstd.rlib','-L',f'dependency={library.parent}',
         '--extern',f'confined_boundary={library}'],case)
    exe=case/'target/release/transparent-issued-service'
    want='20 ordinary socket-free control cases; 2 complete receipt matches; 0 accepted attestations\n'
    for _ in range(2):
        if run([exe],case)!=want:raise ValueError('ordinary source comparison changed')
    vendor=root/'tee/vendor/snow'
    sources={str(p.relative_to(vendor)):hashlib.sha256(p.read_bytes()).hexdigest()
             for p in sorted(vendor.rglob('*')) if p.is_file() and p.suffix in {'.rs','.toml'}}
    digest=lambda x:hashlib.sha256(json.dumps(x,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    return {'vendor_rust_and_manifest_sha256':digest(sources),'resolved_registry_sha256':digest(sorted(resolved)),'owners':[3,42],'cases_per_owner':10,'repeat_runs':2,'receipt_matches_per_run':2,
         'verified_complete_client_answers_per_run':8,'accepted_attestations':0,'network_connections':0,
         'issuer_output':'invalid two-byte marker; rejected by production COSE parser',
         'ordinary_crypto':'production tee/src/noise.rs and pinned Snow, public test coins',
         'test_handler':'one fixed public request and response',
         'completed_receipt_client_bytes':153+len('public reference')}
