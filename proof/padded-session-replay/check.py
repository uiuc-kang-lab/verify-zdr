"""Join approved and issued padded operations on one local authenticated connection."""
import importlib.util
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
PROOF=HERE.parent
ROOT=PROOF.parent
FIX=PROOF/'padded-profile-replay'
spec=importlib.util.spec_from_file_location('profile_replay',FIX/'check.py')
fixture=importlib.util.module_from_spec(spec)
spec.loader.exec_module(fixture)

def stage(work):
    for name in ['Cargo.toml','src','examples','.tools','models']:
        (work/name).symlink_to(ROOT/name)
    tee=work/'tee'
    shutil.copytree(ROOT/'tee',tee,ignore=shutil.ignore_patterns('target','.git','release'))
    src=tee/'boundary/src'
    pre=src/'preimage.rs'
    pre.write_text(fixture.stage_preimage(pre.read_text()))
    client=src/'client.rs'
    client.write_text(client.read_text()+'\n'+(PROOF/'padded-approved-session/approved.rs').read_text()+'\n'+(PROOF/'padded-client-read/client_read.rs').read_text())
    lib=src/'lib.rs'
    lib.write_text(lib.read_text()+'\nextern crate self as confined_boundary;\npub mod operations; pub mod issued; pub mod receipt; pub mod confirmed; pub mod fixed_read;\n')
    codec=tee/'boundary/padded-record/codec.rs'
    codec.parent.mkdir()
    codec.write_text((PROOF/'padded-record/codec.rs').read_text()+'\nuse alloc::vec::Vec;\n')
    for p in ['padded-channel-operations/operations.rs','padded-issued-session/issued.rs','padded-delivery-receipt/receipt.rs',
              'padded-confirmed-response/confirmed.rs']:
        shutil.copyfile(PROOF/p,src/Path(p).name)
    shutil.copyfile(PROOF/'padded-fixed-read/reader.rs',src/'fixed_read.rs')
    issued=src/'issued.rs'
    issued.write_text(issued.read_text()+'\n'+(PROOF/'padded-handler/handler.rs').read_text()+'\n'+(PROOF/'padded-server-read/service.rs').read_text())
    return tee

def build(work):
    tee=stage(work)
    examples=tee/'nitro/examples'
    examples.mkdir(exist_ok=True)
    fixture_code=(FIX/'peer.rs').read_text().split('fn main(){')[0]
    (examples/'session_peer.rs').write_text(fixture_code+(HERE/'peer.rs').read_text())
    protocol=(tee/'nitro/src/protocol.rs').read_text()
    adapter=protocol[protocol.index("struct StreamIo<"):protocol.index('// Compatibility adapter')]
    (examples/'stream_adapter.in').write_text('use confined_boundary::{effects, stream::{Raw, Step}};\n'+adapter)
    output=subprocess.check_output(['cargo','build','--offline','--locked','--release','--manifest-path',tee/'Cargo.toml',
        '-p','confined-nitro','--example','session_peer','--no-default-features','--features','snow/use-getrandom,service',
        '--message-format=json-render-diagnostics'],cwd=work,text=True,env={**os.environ,'CARGO_BUILD_JOBS':'1'})
    exe,=[r['executable'] for line in output.splitlines() if (r:=json.loads(line)).get('executable')]
    return exe

def source_pins(manifest):
    files=[HERE/'check.py',HERE/'peer.rs',PROOF/'padded-fixed-read/reader.rs',PROOF/'padded-client-read/client_read.rs',PROOF/'padded-server-read/service.rs',FIX/'peer.rs',FIX/'check.py',FIX/'issuer.py',fixture.AUTH/'issuer_offer_origin_fixture.py',
           ROOT/'tee/nitro/src/protocol.rs',ROOT/'tee/Cargo.lock',manifest,ROOT/'tee/nitro/src/inference.rs',ROOT/'tee/producer/src/lib.rs']
    for folder in ['padded-approved-session','padded-issued-session','padded-delivery-receipt','padded-channel-operations','padded-confirmed-response','padded-handler','padded-profile-binding','padded-profile-replay','padded-fixed-read','padded-client-read','padded-server-read']:
        evidence=PROOF/folder/'evidence.json'
        data=json.loads(evidence.read_bytes())
        for name,value in data.get('inputs_sha256',data.get('source_sha256')).items():
            if fixture.sha(ROOT/name)!=value: raise ValueError(name)
        files.append(evidence)
    return {str(p.relative_to(ROOT)):fixture.sha(p) for p in files}

def check(work):
    default=ROOT/'target/original-first-release/unsigned-inputs/image/model.bf16'
    weights=Path(os.environ.get('ZDR_WEIGHTS',default)).resolve()
    manifest=ROOT/'tee/nitro/local-validation.json'
    pins=source_pins(manifest)
    reference=json.loads(manifest.read_bytes())
    model_sha=reference['real_model_encrypted_session']['model_sha256']
    if not weights.is_file(): raise ValueError('provide the documented BF16 weights in ZDR_WEIGHTS')
    exe=build(work)
    fixture.credentials(work)
    env={**os.environ,'ZDR_WEIGHTS':str(weights),'MODEL_SHA256':model_sha,'TOKENIZER_SHA256':reference['tokenizer_sha256'],'ISSUER':str(FIX/'issuer.py'),'VERIFY_ADAPTER':str(fixture.AUTH/'issuer_offer_origin_fixture.py'),
         'FIXTURE_ROOT':str(work/'root'),'FIXTURE_LEAF':str(work/'leaf')}
    rows={}
    confirmed='issued_server request=16425 response=61474 receipt=36 confirmed'
    for scenario,expected,service in [
            ('success','authenticated_client request=16425 response=61474 receipt=36 answer=11',confirmed),
            ('model','authenticated_client request=16425 response=61474 receipt=36 answer=10',confirmed),
            ('cancelled','cancelled_client request=16425 response=61474 receipt=36 answer=0',confirmed),
            ('flush-error','flush_error_client request=16425 response=61474 output_cleared',confirmed),
            ('request-prefix','request_prefix_client sent=3 response=0','request_prefix_server received=3 handler_calls=0 response=0'),
            ('response-prefix','response_prefix_client received=61473 release=none','response_prefix_server sent=61473 receipt=0'),
            ('receipt-prefix','receipt_prefix_client received=61474 sent=35 release=none','receipt_prefix_server request=16425 response=61474 received_receipt=35 rejected')]:
        a,b=socket.socketpair()
        with a,b,subprocess.Popen([exe,'server',scenario],stdin=b,stdout=subprocess.PIPE,env=env,text=True) as server:
            b.close()
            with subprocess.Popen([exe,'client',scenario],stdin=a,stdout=subprocess.PIPE,env=env,text=True) as client:
                a.close()
                events=[client.communicate(timeout=620)[0].strip(),server.communicate(timeout=620)[0].strip()]
                if client.returncode or server.returncode: raise RuntimeError(events)
        if events!=[expected,service]: raise ValueError(events)
        rows[scenario]=events
    if source_pins(manifest)!=pins:
        raise ValueError("sources changed after staging the native peer")
    return {'model_sha256':model_sha,'events':rows,'source_sha256':pins}

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp)),sort_keys=True,indent=2))
