"""Run the checked delivery method with production Snow primitives and a fixture verifier."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

from check_delivery import HERE, sha
from stage_delivery import prepare

ROOT=HERE.parents[1]
PARENT=HERE.parent/'approved-issuer-transport'


def local(source,work):
    parent=json.loads((PARENT/'local-evidence.json').read_bytes())
    for name,pin in parent['inputs_sha256'].items():
        if sha(ROOT/name)!=pin:
            raise ValueError('different local transport input '+name)
    src=work/'boundary'
    prepare(source,src)
    shutil.copyfile(ROOT/'tee/boundary/src/noise_encoding.rs',src/'noise_encoding.rs')
    with (src/'lib.rs').open('a') as out:
        out.write('\npub mod noise_encoding;\n')
    tool=Path(os.environ['ZDR_VERUS']).parent
    subprocess.run(['rustc','--edition=2021','--crate-type','rlib','--crate-name','confined_boundary',
                    '--out-dir',work,'-L',f'dependency={tool}','--extern',f'vstd={tool}/libvstd.rlib',
                    src/'lib.rs'],cwd=work,check=True)
    for name in ('noise.rs','memory.rs'):
        shutil.copyfile(ROOT/'tee/src'/name,work/name)
    setup=(PARENT/'local.rs').read_text().split('fn main() {',1)[0]
    (work/'main.rs').write_text(setup+(HERE/'cases.rs.in').read_text())
    manifest=f"""[package]
name="approved-issuer-delivery"
version="0.1.0"
edition="2021"
[[bin]]
name="approved-issuer-delivery"
path="main.rs"
[dependencies]
zeroize="=1.8.2"
snow={{path={json.dumps(str(ROOT/'tee/vendor/snow'))},default-features=false,features=["default-resolver","use-getrandom","use-chacha20poly1305","use-curve25519","use-sha2"]}}
"""
    (work/'Cargo.toml').write_text(manifest)
    shutil.copyfile(ROOT/'tee/Cargo.lock',work/'Cargo.lock')
    subprocess.run(['cargo','metadata','--offline','--format-version=1'],cwd=work,check=True,stdout=subprocess.DEVNULL)
    def registry(path):
        return {(r['name'],r['version'],r['source'],r['checksum'])
                for r in tomllib.loads(path.read_text())['package'] if 'source' in r}
    resolved=registry(work/'Cargo.lock')
    if not resolved or not resolved.issubset(registry(ROOT/'tee/Cargo.lock')):
        raise ValueError('different crate inventory')
    cargo=subprocess.check_output(['cargo','rustc','--release','--locked','--offline','--quiet',
            '--message-format=json-render-diagnostics','--','-L',f'dependency={tool}','-L',f'dependency={work}',
            '--extern',f'confined_boundary={work}/libconfined_boundary.rlib'],cwd=work,text=True)
    binary,=[r['executable'] for line in cargo.splitlines() if (r:=json.loads(line)).get('executable')]
    result=subprocess.check_output([binary],text=True).strip()
    if result!='8 approved sessions; 8 handler calls; all client statuses and bodies matched':
        raise ValueError(result)
    return {'execution':result,'transport_local_sha256':sha(PARENT/'local-evidence.json'),
            'inputs_sha256':{n:sha(HERE/n) for n in ('application.rs.in','stage_delivery.py','cases.rs.in','local_delivery.py')},
            'fixture_lock_sha256':sha(work/'Cargo.lock')}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('registered_src',type=Path)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(local(args.registered_src,Path(work)),sort_keys=True,indent=2))
