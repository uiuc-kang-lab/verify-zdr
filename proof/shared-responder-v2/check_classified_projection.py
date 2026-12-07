#!/usr/bin/env python3
"""Link the V2 fixture's public projection to its recorded field model and prior native comparisons.

Run from the repository root with Python 3.11 or newer and the cached Dalek crate:
    python3 -B proof/shared-responder-v2/check_classified_projection.py
"""
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import tomllib

import check_classified_dispatch as dispatch
from check_issued_external import receipt

ROOT = dispatch.previous.joined.ROOT
CURVE = ROOT / "proof/public-key-sampling"
sys.path.insert(0, str(CURVE))
import provider_ladder as provider

DISPATCH = dispatch.HERE / "classified-dispatch-evidence.json"
PROVIDER = CURVE / "provider-ladder-evidence.json"
HISTORY = ROOT / "proof/noise-packets/flight-history-evidence.json"
PUBLIC = CURVE / "public-class-evidence.json"
QUALIFIED_TYPE = "curve25519_dalek::montgomery::MontgomeryPoint"
V2_IMPL = "impl issued_outputs::prior_membership::PublicProjection for Cofactor"
REFERENCE_IMPL = "impl PublicProjection for Cofactor"
sha = dispatch.previous.base.sha
once = dispatch.previous.joined.once


def digest(blob):
    return hashlib.sha256(blob).hexdigest()


def recorded(path, expected):
    if sha(path) != expected:
        raise ValueError(f"different archived {path.name}")
    data = json.loads(path.read_bytes())
    for name, value in data["input_sha256"].items():
        if sha(ROOT / name) != value:
            raise ValueError(f"different archived input {name}")
    return data


def project_call(source, header):
    return provider.compact(provider.body(provider.body(source, header), "fn project("))


def bind_call(source, reference):
    actual = project_call(source, V2_IMPL)
    prior = project_call(reference, REFERENCE_IMPL)
    if reference.count("use " + QUALIFIED_TYPE + ";") != 1 or not prior.startswith("MontgomeryPoint("):
        raise ValueError("different reference point constructor")
    if actual != prior.replace("MontgomeryPoint(", QUALIFIED_TYPE + "(", 1):
        raise ValueError("different V2 public projection call")
    return actual


def callback_bindings(fixture):
    root, predicted = fixture.split("mod predicted {")
    main_calls = {provider.compact(line) for line in provider.body(root, "fn main()").splitlines()}
    bindings = {}
    for app, scope, prefix in (("owned_application", root, ""), ("committed_application", predicted, "predicted::")):
        for case, receiver in (("protected_issuer_reply", "Driver"), ("live_mailbox_cases", "Release<'run>")):
            body = provider.compact(provider.body(scope, "pub fn " + case + "("))
            callback = provider.body(body, "impl<'run>live::Callback<'run,noise::Primitives>for" + receiver)
            namespace = "live_mailboxaslive;" if case == "protected_issuer_reply" else "{live_mailboxaslive,source_joinassource};"
            if ("use" + app + "::" + namespace not in body or callback.count("typeProjection=Cofactor;") != 1
                    or prefix + case + "(&d,&model);" not in main_calls):
                raise ValueError("different V2 callback selection for " + app + "::" + case)
            bindings[app + "::" + case] = "Cofactor"
    return bindings


def dependency():
    # Exercise the identical direct-dependency insertion used by the sealed native runner.
    with tempfile.TemporaryDirectory() as name:
        cargo = Path(name)
        manifest = cargo / "Cargo.toml"
        manifest.write_text('[dependencies]\nsha2="=0.10.9"\n')
        dispatch.callback.native_manifest(cargo)
        required = tomllib.loads(manifest.read_text())["dependencies"]["curve25519-dalek"]
    lock = tomllib.loads((ROOT / "tee/Cargo.lock").read_text())
    package, = (p for p in lock["package"] if p["name"] == "curve25519-dalek")
    if required != {"version": "=" + package["version"], "default-features": False}:
        raise ValueError("different V2 direct Dalek dependency")
    return {k: package[k] for k in ("name", "version", "source", "checksum")}


def replay():
    run = receipt(DISPATCH, "b86911b9680cf306bc5ec369c2aef80c94c18076d73314e6e6a11cfa18ca35be")
    proof = receipt(PROVIDER, "64598a0ec940c94263cce935877357fe73369348cba1656e0fb6689e16342cf8")
    history = recorded(HISTORY, proof["inputs_sha256"][str(HISTORY.relative_to(ROOT))])
    public = recorded(PUBLIC, history["public_class_receipt_sha256"])
    if digest(gzip.decompress((CURVE / "public-class-kernel.log.gz").read_bytes())) != public["raw_kernel_log_sha256"]:
        raise ValueError("different public class kernel log")
    # The provider checker validates nine recorded closed statements and its four negative controls.
    subprocess.run([sys.executable, "-B", CURVE / "check_provider_ladder.py", "--check-evidence"],
                   check=True, stdout=subprocess.DEVNULL)
    fixture = dispatch.fixture()
    fixture_hash = digest(fixture.encode())
    if fixture_hash != run["native_fixture_sha256"]:
        raise ValueError("different V2 executable fixture")
    reference = provider.PROJECTOR.read_text()
    call = bind_call(fixture, reference)
    bindings = callback_bindings(fixture)
    changed = once(fixture, "[true,false,false,false].into_iter()", "[true,false,false,true].into_iter()")
    try:
        bind_call(changed, reference)
    except ValueError as error:
        if str(error) != "different V2 public projection call":
            raise
    else:
        raise ValueError("changed V2 projection passed the field-program link")
    dep = dependency()
    if dep["name"] + "-" + dep["version"] != proof["crate"] or dep["checksum"] != proof["archive_sha256"]:
        raise ValueError("V2 and the qualified provider use different Dalek packages")
    return {
        "checker_sha256": sha(Path(__file__)),
        "receipt_sha256": {str(p.relative_to(ROOT)): sha(p) for p in (DISPATCH, PROVIDER, HISTORY, PUBLIC)},
        "v2_fixture_sha256": fixture_hash,
        "v2_projector_call": call,
        "v2_callback_bindings": bindings,
        "direct_dependency": dep,
        "extracted_field_model_sha256": proof["extracted_field_model_sha256"],
        "field_operations_per_projection": proof["operations_per_projection"]["total_field_operations"],
        "closed_statements_sha256": {n: proof["closed_statements_sha256"][n] for n in (
            "DALEK_PUBLIC_PROJECTION", "DALEK_PUBLIC_ROUTER_MEMBERSHIP")},
        "prior_flight_history_comparisons": history["runtime"],
        "rejected_change": "different last scalar bit in the generated V2 caller",
    }


if __name__ == "__main__":
    print(json.dumps(replay(), sort_keys=True, indent=2))
