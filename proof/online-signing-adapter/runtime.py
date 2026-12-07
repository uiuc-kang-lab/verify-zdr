"""Compile the staged source and compare its live public calls with the archived evidence."""
import json
import os
from pathlib import Path
import shutil
import subprocess

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]


def run(work,lib):
    native=work/'runtime'
    b=native/'boundary'
    b.mkdir(parents=True)
    vstd=ROOT/'.tools/verus-source/source/vstd'
    cfg=(ROOT/'tee/boundary/Cargo.toml').read_text().replace('../../.tools/verus-source/source/vstd',str(vstd))
    (b/'Cargo.toml').write_text(cfg+'\n[lib]\npath='+json.dumps(str(lib))+'\n')
    manifest='''[package]
name="online-archive"
version="0.1.0"
edition="2021"
[[bin]]
name="online-archive"
path="archive.rs"
[dependencies]
confined-boundary={path="boundary"}
sha2="=0.10.9"
openssl="=0.10.82"
serde_json="1"
vstd={path=PATH,default-features=false}
'''
    (native/'Cargo.toml').write_text(manifest.replace('PATH',json.dumps(str(vstd))))
    code=(ROOT/'tee/nitro/src/verify.rs').read_text()
    a=code.index('impl attestation_path::Primitives for NativeVerifier')
    z=code.index('// Private root injection',a)
    bodies=code[a:z].replace('impl attestation_path::Primitives','impl path::Primitives').replace('impl checked::Primitives','impl accept::Primitives').strip()
    (native/'archive.rs').write_text((HERE/'archive.rs').read_text().replace('// ORIGINAL_NATIVE_HASH_AND_SIGNATURE',bodies))
    shutil.copyfile(ROOT/'tee/Cargo.lock',native/'Cargo.lock')
    subprocess.run(['cargo','metadata','--offline','--format-version=1'],cwd=native,check=True,stdout=subprocess.DEVNULL)
    # Require every resolved external package and revision to occur in the tracked lockfile.
    import tomllib
    def dependencies(file):
        return {(p['name'],p['version'],p.get('source'),p.get('checksum')) for p in
            tomllib.loads(file.read_text())['package'] if 'source' in p}
    if not dependencies(native/'Cargo.lock')<=dependencies(ROOT/'tee/Cargo.lock'):
        raise ValueError('runtime fixture resolved new external dependencies')
    env=dict(os.environ,CARGO_BUILD_JOBS='1',CARGO_INCREMENTAL='0',CARGO_PROFILE_DEV_DEBUG='0')
    build=subprocess.run(['cargo','build','--locked','--offline','--quiet'],cwd=native,env=env,capture_output=True,text=True)
    if build.returncode:
        raise ValueError('archive build failed\n'+build.stderr[-12000:])
    cmd=['cargo','run','--locked','--offline','--quiet','--',str(ROOT/'tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin'),str(ROOT/'tee/nitro/aws-root.der')]
    result=subprocess.run(cmd,cwd=native,env=env,check=True,capture_output=True,text=True)
    rows=json.loads(result.stdout)
    links=json.loads((ROOT/'proof/client-certificate-links/evidence.json').read_bytes())
    previous=links['archive']['cpus']['max']['links']
    expected=rows['archive_calls']
    if len(expected)!=5 or not all(r['answer'] for r in expected):
        raise ValueError('wrong positive archived call count')
    for row, old in zip(expected,previous):
        if row['message']!=old['child_tbs_sha256'] or row['bytes']!=old['tbs_bytes'] or row['signature']!=old['raw_signature_sha256']:
            raise ValueError('different original certificate query')
    archive=json.loads((ROOT/'proof/client-cose-signature/evidence.json').read_bytes())['single_process_immutable_aws']
    if (len(previous)!=4 or expected[4]['bytes']!=archive['original_sig_structure_bytes']
            or expected[4]['message']!=archive['sig_structure_sha256'] or expected[4]['signature']!=archive['verified_signature_sha256']):
        raise ValueError('different COSE signed bytes')
    return rows
