"""Exercise the owned handshake and packet transitions with the ordinary Snow adapter."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

from stage import HERE, stage
from check import sha

ROOT = HERE.parents[1]


def run(registered, work):
    src = work / 'boundary'
    stage(registered, src)
    encoding = ROOT / 'tee/boundary/src/noise_encoding.rs'
    shutil.copyfile(encoding, src / encoding.name)
    with (src / 'lib.rs').open('a') as out:
        out.write('\npub mod noise_encoding;\n')
    tool = Path(os.environ['ZDR_VERUS']).parent
    subprocess.run(['rustc','--edition=2021','--crate-type','rlib','--crate-name','confined_boundary',
                    '--out-dir',work,'-L',f'dependency={tool}','--extern',f'vstd={tool}/libvstd.rlib',
                    src / 'lib.rs'],cwd=work,check=True)
    files = [ROOT / 'tee/src/noise.rs', ROOT / 'tee/src/memory.rs', HERE / 'local.rs']
    for p in files:
        shutil.copyfile(p, work / p.name)
    snow = ROOT / 'tee/vendor/snow'
    (work / 'Cargo.toml').write_text(f'''[package]
name="approved-issuer-local"
version="0.1.0"
edition="2021"
[[bin]]
name="approved-issuer-local"
path="local.rs"
[dependencies]
zeroize="=1.8.2"
snow={{path={json.dumps(str(snow))},default-features=false,features=["default-resolver","use-getrandom","use-chacha20poly1305","use-curve25519","use-sha2"]}}
''')
    shutil.copyfile(ROOT / 'tee/Cargo.lock', work / 'Cargo.lock')
    subprocess.run(['cargo','metadata','--offline','--format-version=1'],cwd=work,check=True,stdout=subprocess.DEVNULL)
    def registry(lock):
        return {(p['name'],p['version'],p['source'],p['checksum'])
                for p in tomllib.loads(lock.read_text())['package'] if 'source' in p}
    locked = registry(work / 'Cargo.lock')
    if not locked or not locked.issubset(registry(ROOT / 'tee/Cargo.lock')):
        raise ValueError('fixture resolved a crate outside the selected application lock')
    output = subprocess.check_output(['cargo','rustc','--release','--locked','--offline','--quiet',
              '--message-format=json-render-diagnostics','--','-L',f'dependency={tool}','-L',f'dependency={work}',
              '--extern',f'confined_boundary={work}/libconfined_boundary.rlib'],cwd=work,text=True)
    binary, = [r['executable'] for line in output.splitlines() if (r:=json.loads(line)).get('executable')]
    line = subprocess.check_output([binary],text=True).strip()
    if line != 'offer rejected; offer approved; original channels opened request and response; repeated send declined':
        raise ValueError('different functional run: ' + line)
    return {'execution':line,'proof_receipt_sha256':sha(HERE / 'evidence.json'),
            'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in [*files,encoding,ROOT / 'tee/Cargo.lock',HERE/'local.py']},
            'fixture_lock_sha256':sha(work / 'Cargo.lock')}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('registered_src',type=Path)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(run(args.registered_src,Path(work)),sort_keys=True,indent=2))
