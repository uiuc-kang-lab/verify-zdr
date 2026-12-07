"""Identify the measured x86 Nitro release and the client used in its signed session."""
import hashlib
import json
import sys

import successor_inputs as common
import gate

ROOT = common.ROOT
X86 = ROOT / "proof/padded-x86-nitro"
sys.path.insert(0, str(X86))
from replay_image import replay

REFERENCES = {
    "proof/padded-x86-nitro/image-evidence.json": "09cc0e9bb2123c8413ff9606318b5523f2299d94ae2c4e7a1625388f7228130a",
    "proof/padded-x86-nitro/session-evidence.json": "bff6326eba1acede96f69033e4425d31319babaf181810d93f858fa27507ead4",
    "proof/padded-x86-nitro/build-evidence.json": "6173673f516ce33eb480ae831fee784f3a0d9f39af494893d4ad9e5aef9cf914",
    common.CLIENT: common.REFERENCES[common.CLIENT],
}


def evidence(name):
    path = X86 / name
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != REFERENCES[str(path.relative_to(ROOT))]:
        raise ValueError("changed x86 proof reference " + name)
    return json.loads(raw)


def inspect(eif, client, relay, policy):
    image = evidence("image-evidence.json")
    build = evidence("build-evidence.json")
    session = evidence("session-evidence.json")
    if image["pcrs"] != session["launch_measurements"] or image["image_sha256"] != session["image_sha256"]:
        raise ValueError("x86 image differs from witnessed launch")

    actual_client = common.executable(client, common.reference(common.CLIENT)["client"], "client")
    summary = (X86 / "session/summary.json").read_bytes()
    if (hashlib.sha256(summary).hexdigest() != session["archive_sha256"]["summary.json"]
            or json.loads(summary)["client_sha256"] != actual_client["sha256"]):
        raise ValueError("client differs from the witnessed x86 session")
    actual_relay = gate.record(common.regular_file(relay))
    if actual_relay["sha256"] != build["native_relay_sha256"]:
        raise ValueError("relay differs from the selected x86 build")
    raw = common.read_bounded(policy, 675)
    if hashlib.sha256(raw).hexdigest() != session["approval"]["offer_receipt"]["policy_sha256"]:
        raise ValueError("policy differs from the witnessed x86 session")
    manifest = json.loads(raw)["manifest"]
    if not common.packaged_policy.matches(raw, manifest, image["pcrs"]):
        raise ValueError("policy differs from the witnessed x86 measurements")

    members = image["customer_files"]
    if (members["rootfs/service"]["sha256"] != manifest["executable_sha256"]
            or members["rootfs/model.bf16"] != {"bytes": manifest["model_bytes"], "sha256": manifest["model_sha256"]}):
        raise ValueError("x86 policy and selected payload disagree")
    payloads = {"image/" + name: members["rootfs/" + name] for name in common.eif_payloads.ARTIFACTS}
    description = {"Measurements": session["launch_measurements"], "IsSigned": False, "CheckCRC": True}
    measured = replay(common.regular_file(eif), description, payloads)
    if measured != image:
        raise ValueError("image differs from the witnessed x86 image")
    return {"eif": {"bytes": measured["image_bytes"], "sha256": measured["image_sha256"]},
            "client": actual_client, "relay": actual_relay, "policy": common.eif_payloads.record(raw),
            "manifest": manifest, "measured_image": measured}
