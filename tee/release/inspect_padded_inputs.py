#!/usr/bin/env python3
"""Identify the unsigned padded ARM64 inputs and prepare the service's deployment manifest."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import struct
import tempfile

import gate

ROOT = gate.ROOT
BUILD = "proof/padded-arm64/evidence.json"
ARCHIVE = "assurance/evidence/reference-release-profiles.json"
PROFILE = "proof/padded-profile-binding/evidence.json"
ROUTED = "proof/padded-routed-replay/evidence.json"
PINS = {
    BUILD: "5e479bcdf726d388de851a4b79a927793e319e78e5e9b3ec584bcac09a4b0c54",
    ARCHIVE: "5d1c81ed66d7e10ca89c8a9acd3204c9602382bd30a6ffd80405838dd749735b",
    PROFILE: "822ef9a3e4892d94f8a470b73954e13028b191a1703d3d938be3301aed8f0aec",
    ROUTED: "71cde3b5b60fa323813b5869af142a4709e7514c0c2e427b9b74a5204a4997cf",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, ROOT / path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def receipt(name):
    raw = (ROOT / name).read_bytes()
    require(hashlib.sha256(raw).hexdigest() == PINS[name], f"different reference: {name}")
    data = json.loads(raw)
    for path, expected in data.get("inputs_sha256", data.get("source_sha256", {})).items():
        require(gate.digest(ROOT / path) == expected, f"different source: {path}")
    return data


def pretty(value):
    return (json.dumps(value, indent=2) + "\n").encode()


def manifest(artifacts, tokenizer):
    model = artifacts["model.bf16"]
    return dict(version=1, executable_sha256=artifacts["nitro-service"]["sha256"],
                model_sha256=model["sha256"], tokenizer_sha256=tokenizer, model_bytes=model["bytes"])


def check_image(image, artifacts, deployment):
    for name, path in [("nitro-service", image / "service"), ("model.bf16", image / "model.bf16")]:
        require(gate.record(path) == artifacts[name], f"different image component: {path.name}")
    encoded = pretty(deployment)
    require(gate.record(image / "deployment.json") == {
        "bytes": len(encoded), "sha256": hashlib.sha256(encoded).hexdigest()}, "different image deployment.json")
    for path, source in [("MODEL-LICENSE", "models/LICENSE-QWEN"), ("Dockerfile", "tee/nitro/deploy/Dockerfile")]:
        require(gate.record(image / path) == gate.record(ROOT / source), f"different image component: {path}")


def inspect(client, service, model, staged_protocol=None, image=None, development_inputs=None):
    build = receipt(BUILD)
    original = receipt(ARCHIVE)["qualification"]["profiles"]["original"]
    profile = receipt(PROFILE)
    routed = receipt(ROUTED)
    packager = module("padded_input_packager", "tee/nitro/deploy/package.py")
    tables = {f"{name}.bin": ROOT / "models/tokenizer" / f"{name}.bin" for name in gate.TOKENIZER_TABLES}
    files = [client, service, model, *tables.values()]
    def snapshot(path):
        st = path.stat()
        return st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns
    before = {p: snapshot(p) for p in files}
    require(build["target"] == "aarch64-unknown-linux-musl", "different candidate target")
    artifacts = {}
    for name, path, legacy in [("nitro-client", client, "client"), ("nitro-service", service, "service")]:
        actual = gate.record(path)
        require(actual == build["artifacts"][name] and actual != original[legacy], f"different padded {name} ELF")
        require(packager.check_static_elf(path) == "aarch64", f"expected static AArch64 {name}")
        artifacts[name] = actual
    actual_model = gate.record(model)
    require(actual_model == original["model"] == {"bytes": packager.MODEL_BYTES, "sha256": packager.MODEL_HASH}
            and routed["model_sha256"] == actual_model["sha256"], "different packed BF16 model")
    artifacts["model.bf16"] = actual_model
    records = {name: gate.record(path) for name, path in tables.items()}
    table_manifest = json.loads((ROOT / "models/tokenizer/manifest.json").read_bytes())
    require({name: r["sha256"] for name, r in records.items()} == table_manifest["files"], "different tokenizer table")
    tokenizer = gate.tokenizer_digest()
    require(tokenizer == original["tokenizer_sha256"] == routed["tokenizer_sha256"], "different ordered tokenizer digest")

    # Reuse the exact production-entry body installer without compiling or packaging.
    install_body = module("unsigned_padded_build", "proof/padded-arm64/build.py").install_body
    source = (ROOT / "tee/nitro/src/protocol.rs").read_text()
    for entry, fragment in [("request(", "request.in"), ("serve_model<", "service.in")]:
        source = install_body(source, entry, (ROOT / "proof/padded-arm64" / fragment).read_text())
    protocol = hashlib.sha256(source.encode()).hexdigest()
    require(protocol == build["staged_protocol_sha256"] == routed["arm_staged_protocol_sha256"]
            == routed["native_staged_protocol_sha256"], "different staged protocol")
    if staged_protocol is not None:
        require(gate.record(staged_protocol)["sha256"] == protocol, "staged protocol file does not match")

    caps = profile["documented_caps"]
    require(caps == [16392, 61440], "different service configuration caps")
    padded = module("unsigned_padded_domain", "proof/padded-profile-binding/stage.py").PADDED
    config = hashlib.sha256(padded.replace(r"\0", "\0").encode() + b"Noise_NK_25519_ChaChaPoly_SHA256"
                            + struct.pack(">II", *caps)).hexdigest()
    require(config == profile["configuration_sha256"]["padded"] and config != profile["configuration_sha256"]["legacy"],
            "different candidate configuration")
    deployment = manifest(artifacts, tokenizer)
    # This is the identity inside the signed offer; it differs from the digest of the JSON file.
    identity = hashlib.sha256(b"zdr-tee/deployment-identity/v1\0" + b"".join(bytes.fromhex(x) for x in
        [deployment["executable_sha256"], deployment["model_sha256"], tokenizer, config])).hexdigest()
    if development_inputs is not None:
        for key, relative in [("client", "nitro-client"), ("service", "image/service"), ("model", "image/model.bf16")]:
            require(gate.record(development_inputs / relative) == original[key],
                    f"development archive input mismatch: {relative}")
    if image is not None:
        check_image(image, artifacts, deployment)
    require(all(snapshot(p) == st for p, st in before.items()), "input changed during inspection")
    return {"kind": "unsigned-padded-input-inspection-v1", "profile": "padded-v1", "target": build["target"],
            "artifacts": artifacts, "manifest": deployment, "deployment_json_sha256": hashlib.sha256(pretty(deployment)).hexdigest(),
            "deployment_identity_sha256": identity, "tokenizer_sha256": tokenizer, "tokenizer_tables": records,
            "configuration_sha256": config, "documented_caps": caps, "staged_protocol_sha256": protocol,
            "development_input_files_checked": development_inputs is not None,
            "provided_protocol_checked": staged_protocol is not None, "image_input_layout_checked": image is not None,
            "archive_original": {k: original[k] for k in ("client", "service", "model", "tokenizer_sha256")},
            "receipts_sha256": dict(PINS),
            "inspector_source_sha256": {n: gate.digest(ROOT / n) for n in (
                "tee/release/inspect_padded_inputs.py", "tee/release/gate.py", "tee/nitro/deploy/package.py",
                "tee/nitro/src/config.rs", "tee/src/channel.rs", "tee/src/policy.rs", "models/tokenizer/manifest.json")}, "production_qualified": False, "operator_authorized": False}


def write_unsigned(output, result):
    # Publish the receipt last, and never replace a directory from an earlier run.
    with tempfile.TemporaryDirectory(dir=output.parent) as scratch:
        staging = Path(scratch)
        names = ("deployment.json", "input-inspection.json")
        for name, value in zip(names, (result["manifest"], result)):
            (staging / name).write_bytes(pretty(value))
        output.mkdir()
        moved = []
        try:
            for name in names:
                (staging / name).replace(output / name)
                moved.append(output / name)
        except OSError:
            for path in moved:
                path.unlink(missing_ok=True)
            output.rmdir()
            raise


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--client", type=Path, default=ROOT / "target/padded-arm64/nitro-client")
    p.add_argument("--service", type=Path, default=ROOT / "target/padded-arm64/nitro-service")
    p.add_argument("--model", type=Path, default=ROOT / ".tools/qwen3/weights.bf16")
    p.add_argument("--staged-protocol", type=Path, help="also compare an existing staged protocol.rs")
    p.add_argument("--image", type=Path, help="also check an existing image input directory in place")
    p.add_argument("--development-inputs", type=Path, help="also hash the archived original client, image/service and image/model.bf16")
    p.add_argument("--output", type=Path, help="new directory for the two small unsigned JSON files")
    a = p.parse_args()
    try:
        result = inspect(a.client, a.service, a.model, a.staged_protocol, a.image, a.development_inputs)
        if a.output:
            write_unsigned(a.output, result)
        else:
            print(pretty(result).decode(), end="")
    except (ValueError, OSError) as e:
        p.exit(1, f"{e}\n")


if __name__ == "__main__":
    main()
