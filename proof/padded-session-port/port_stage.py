"""Verify one restricted port for all reached phases of a padded application row."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
JOINT = PROOF / 'padded-joint-schedule'


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def stage(boundary, roster, work):
    native_path = PROOF / "padded-cutoff-schedule/native.py"
    native = runpy.run_path(str(native_path))
    qualification = HERE / "roster-qualification.json"
    record = json.loads(qualification.read_bytes())
    for name, expected in record["inputs_sha256"].items():
        if digest(ROOT / name) != expected:
            raise ValueError(name)
    artifacts = {}
    for name, expected in record["roster_exports_sha256"].items():
        path = (boundary if "confined_boundary" in name else roster) / name
        if digest(path) != expected:
            raise ValueError(path)
        artifacts[path] = expected
    tool_receipt = PROOF / "packet-traffic-privacy/evidence.json"
    for name, expected in json.loads(tool_receipt.read_bytes())["strict"]["tools_sha256"].items():
        path = Path(os.environ["ZDR_VERUS"]).resolve().parent / name
        if digest(path) != expected:
            raise ValueError(path)
        artifacts[path] = expected
    deps = native["import_flags"](roster, boundary)
    lib, inputs = native["schedule_stage"](work)
    inputs.extend([qualification, native_path, tool_receipt, Path(__file__).resolve()])
    src = lib.parent
    modules = [
        PROOF / "padded-simulator-reader/rows.rs", JOINT / "population.rs",
        PROOF / "padded-simulator-offer/offer.rs", PROOF / "padded-simulator-dispatch/dispatch.rs",
        PROOF / "padded-simulator-port/port.rs",
    ]
    for path in modules:
        module='offer_buffer' if path.name=='offer.rs' else path.stem
        shutil.copyfile(path,src/(module+'.rs'))
        with lib.open('a') as out:out.write(f'pub mod {module};\n')
        inputs.append(path)
    lock=PROOF/'shared-responder-v2/late-private-qualified-exports.json'
    inputs.append(lock)
    for crate in ['issued_outputs','issued_inputs','query_driver','wire_origin','application_frame']:
        for name,flag in [(crate+'.vir','--import'),('lib'+crate+'.rlib','--extern')]:
            path=boundary/name
            if digest(path)!=json.loads(lock.read_bytes())[name]:raise ValueError(name)
            deps.extend([flag,f'{crate}={path}'])
            artifacts[path]=digest(path)
    relay=PROOF/'padded-simulator-offer/relay.rs'
    shutil.copyfile(relay,src/'offer_relay.rs');inputs.append(relay)
    with lib.open('a') as out:out.write('pub mod offer_relay;\n')
    offer_stage=PROOF/'padded-simulator-offer/check.py'
    inputs.extend(runpy.run_path(str(offer_stage))['stage_provider'](src))
    inputs.append(offer_stage)
    for name in ['client','nitro_client']:
        path=ROOT/'tee/boundary/src'/f'{name}.rs'
        shutil.copyfile(path,src/path.name)
        inputs.append(path)
    flights=PROOF/'padded-simulator-flights'
    for name,addition in [('server',flights/'valid.rs'),('client',PROOF/'issued-responder-flight/accepted.rs')]:
        with (src/(name+'.rs')).open('a') as out:out.write(addition.read_text())
        inputs.append(addition)
    for path in [flights/'flights.rs',flights/'network.rs',flights/'operands.rs',PROOF/'padded-simulator-traffic/slots.rs',
                 PROOF/'padded-simulator-traffic/generator.rs',PROOF/'padded-simulator-activation/activation.rs',
                 PROOF/'padded-channel-operations/operations.rs',PROOF/'padded-delivery-receipt/receipt.rs']:
        shutil.copyfile(path,src/path.name)
        with lib.open('a') as out:out.write('pub mod '+path.stem+';\n')
        inputs.append(path)
    (work/'padded-record').mkdir()
    codec=PROOF/'padded-record/codec.rs'
    shutil.copyfile(codec,work/'padded-record/codec.rs');inputs.append(codec)
    with (src/'activation.rs').open('a') as out:out.write((PROOF/'padded-simulator-port/accessor.rs').read_text())
    inputs.append(PROOF/'padded-simulator-port/accessor.rs')
    with lib.open('a') as out:
        out.write('extern crate alloc;pub use confined_boundary::{attestation_acceptance,offer,policy,same_digest,handshake,composition,records};pub mod provider;pub mod preimage;pub mod server;pub mod client;pub mod nitro_client;\n')
    return deps,inputs,artifacts
