"""Build and exercise the verified Producer and issued port with ordinary Snow."""
import importlib.util
import json
import shutil
from pathlib import Path

HERE=Path(__file__).resolve().parent
SOURCE='proof/transparent-issued-service/vectors.rs'
WORKSPACE='tee/nitro/src/inference.rs'
COINS='proof/fresh-issuer-responder/vectors.rs'
ADAPTER='proof/generated-responder-commit/samples.py'
EXPECTED='''Success 3 175 20
Rejected 3 175 10
Cancelled 3 175 10
StopBeforeRequest 2 88 0
StopBeforeReceipt 3 139 20
ShortReceipt 3 174 20
'''


def build(root, w, libs, v, weights, run):
    w.mkdir(exist_ok=True)
    spec=importlib.util.spec_from_file_location('issue_fixture',root/ADAPTER)
    helpers=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helpers)
    (w/'noise.rs').write_text(helpers.metadata_adapter((root/'tee/src/noise.rs').read_text()))
    shutil.copyfile(root/'tee/src/memory.rs',w/'memory.rs')
    parent=(root/SOURCE).read_text().split('const NONCE:')[0]
    source=(root/COINS).read_text()
    audit=source[source.index('struct Audit;'):source.index('struct Flight(')]
    issuer=source[source.index('struct Restricted{'):source.index('#[derive(Clone)]\nstruct Wire')]
    common=parent.replace('// AUDIT_AND_RESTRICTED_ISSUER',audit+'type Log=Rc<RefCell<Vec<(u8,usize,u8)>>>;\n'+issuer)
    production=(root/WORKSPACE).read_text().split('/// Local harness entry')[0]
    (w/'workspace.rs').write_text(production)
    facade='''
extern crate self as confined_tee;
pub mod channel { #[derive(Debug)] pub enum ServiceError { Rejected, Cancelled, Failed } }
mod config {pub use confined_producer::{CONTEXT, MAX_NEW_TOKENS};}
mod workspace;
'''
    (w/'main.rs').write_text(common+facade+(HERE/'vectors.rs').read_text())
    (w/'Cargo.toml').write_text(f"""
[package]
name="issued-model-handler"
version="0.1.0"
edition="2021"
[[bin]]
name="issued-model-handler"
path="main.rs"
[dependencies]
snow={{path={json.dumps(str(root/'tee/vendor/snow'))},default-features=false,features=["default-resolver","use-chacha20poly1305","use-curve25519","use-sha2"]}}
zeroize="=1.8.2"
sha2="=0.10.9"
""")
    lock=root/'tee/Cargo.lock'
    shutil.copyfile(lock,w/'Cargo.lock')
    run(['cargo','metadata','--offline','--format-version=1'],w)
    resolved=helpers.registry(w/'Cargo.lock')
    if not resolved or not resolved<=helpers.registry(lock):
        raise ValueError('fixture dependencies outside release lock')
    rust=['-L',f'dependency={v.parent}','--extern',f'vstd={v.parent}/libvstd.rlib','-L',f'dependency={libs}']
    for name in ('confined_inference','confined_boundary','confined_producer'):
        rust+=['--extern',f'{name}={libs}/lib{name}.rlib']
    run(['cargo','rustc','--locked','--offline','--release','--target-dir',w/'target','-j1','--','-C','opt-level=1',*rust],w)
    stdout=run([w/'target/release/issued-model-handler',weights],w)
    if stdout!=EXPECTED:
        raise ValueError('different runtime result: '+stdout)
    return {'cases':stdout.splitlines(),'reference_prompt':'What is 2 + 2?','tokens':8,
            'successful_body':'2 + 2 = 4.','accepted_attestations':0,'network_connections':0,
            'model_loads':1,'fixture_opt_level':1,'production_workspace_allocations':1,'reference_crypto':'pinned Snow, public fixture coins'}
