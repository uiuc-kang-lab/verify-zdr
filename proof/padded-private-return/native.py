"""Exercise the verified functionality adapter on fresh locally signed Snow sessions."""
from pathlib import Path
import json
import os
import importlib.util
import shutil
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
formal_spec=importlib.util.spec_from_file_location("private_return_proof",HERE/"check.py")
formal=importlib.util.module_from_spec(formal_spec)
formal_spec.loader.exec_module(formal)
PROOF=HERE.parent
ROOT=PROOF.parent
shared=importlib.util.spec_from_file_location('session_stage',PROOF/'padded-session-replay/check.py')
stage=importlib.util.module_from_spec(shared)
shared.loader.exec_module(stage)


def run(work,example_name,peer_text,extra_modules,wanted_rows):
    if not example_name.isidentifier():raise ValueError(example_name)
    tee=stage.stage(work)
    src=tee/'boundary/src'
    shutil.copyfile(HERE/'private_return.rs',src/'private_return.rs')
    lib=src/'lib.rs'
    with lib.open('a') as f:f.write('\npub mod private_return;\n')
    formal.add_game(lib)
    # Cargo erases spec functions before resolving imports. Gate the two
    # proof-only names in the original kernel for this ordinary Rust build.
    original=PROOF/'ideal-attestation/joint_environment.rs'
    source=original.read_text()
    old='use finite_oracle::{expectation, weight, Law};'
    if source.count(old)!=1:raise ValueError('different finite-oracle import')
    kernel=src/'private_kernel.rs'
    kernel.write_text(source.replace(old,'#[cfg(verus_keep_ghost)]\nuse finite_oracle::{expectation, weight};\nuse finite_oracle::Law;')
        .replace('../../tee/boundary/src/finite_oracle.rs',str(ROOT/'tee/boundary/src/finite_oracle.rs')))
    shutil.copyfile(PROOF/'ideal-attestation/joint_routing.rs',src/'joint_routing.rs')
    lib.write_text(lib.read_text().replace(str(original),str(kernel)))
    for path in map(Path, extra_modules):
        if not path.stem.isidentifier() or (src/path.name).exists():raise ValueError(path)
        shutil.copyfile(path,src/path.name)
        with lib.open('a') as f:f.write(f'pub mod {path.stem};\n')
    dest=tee/'nitro/examples'
    dest.mkdir(exist_ok=True)
    base=(stage.FIX/'peer.rs').read_text().split('fn main(){')[0]
    (dest/(example_name+'.rs')).write_text(base+peer_text)
    proto=(ROOT/'tee/nitro/src/protocol.rs').read_text()
    start=proto.index("struct ReceiptHash;")
    (dest/'receipt_hash.in').write_text(proto[start:proto.index('\n}',start)+2])
    build=subprocess.check_output(['cargo','build','--offline','--locked','--release','--manifest-path',
        tee/'Cargo.toml','-p','confined-nitro','--example',example_name,'--no-default-features',
        '--features','snow/use-getrandom','--message-format=json-render-diagnostics'],
        cwd=work,env={**os.environ,'CARGO_BUILD_JOBS':'1'},text=True)
    exe,=[r['executable'] for line in build.splitlines() if (r:=json.loads(line)).get('executable')]
    stage.fixture.credentials(work)
    env={**os.environ,'FIXTURE_LEAF':str(work/'leaf'),'FIXTURE_ROOT':str(work/'root'),
         'ISSUER':str(stage.FIX/'issuer.py'),'VERIFY_ADAPTER':str(stage.fixture.AUTH/'issuer_offer_origin_fixture.py')}
    rows=subprocess.check_output([exe],env=env,text=True,timeout=120).splitlines()
    if rows!=wanted_rows:raise ValueError(rows)
    if formal.sha(src/'private_return.rs')!=formal.sha(HERE/'private_return.rs'):raise ValueError('changed staged adapter')
    return rows


def check(work):
    rows=run(work,'private_peer',(HERE/'peer.rs').read_text(),[],
             ['complete frame=61474 receipt=36 private=6','short frame=61474 receipt=35 private=0',
              'misaddressed frame=61474 receipt=0 private=0'])
    files=[HERE/'native.py',HERE/'peer.rs',HERE/'evidence.json',PROOF/'padded-session-replay/check.py',
           PROOF/'padded-session-replay/evidence.json',stage.FIX/'peer.rs',stage.FIX/'issuer.py',
           stage.fixture.AUTH/'issuer_offer_origin_fixture.py',ROOT/'tee/nitro/src/protocol.rs',ROOT/'tee/Cargo.lock']
    return dict(rows=rows,inputs_sha256={str(p.relative_to(ROOT)):formal.sha(p) for p in files})

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp)),indent=2,sort_keys=True))
