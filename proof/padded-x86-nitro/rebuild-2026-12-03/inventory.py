"""Check the selected Qwen release candidate and controller fixture against their receipts."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
PROOF = HERE.parents[1]
CONTROLLER = PROOF / "padded-v2-enrolled-controller/x86/evidence.json"


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def inventory(bundle, controller):
    fixed = runpy.run_path(str(PROOF / "padded-v2-fixed-profile/check.py"))["select"]()["artifacts"]
    image = json.loads((HERE / "image-replay.json").read_bytes())
    build = json.loads((HERE / "build.json").read_bytes())
    session = json.loads((HERE / "session-replay.json").read_bytes())["runs"][0]
    verifier = json.loads((HERE / "verifier-build.json").read_bytes())["verifier_sha256"]
    formal = json.loads(CONTROLLER.read_bytes())
    if (image["customer_files"]["rootfs/model.bf16"] != fixed["model"]
            or image["customer_files"]["rootfs/service"] != build["service"]
            or build["image"] != {"bytes": image["image_bytes"], "sha256": image["image_sha256"]}
            or image["image_sha256"] != fixed["image_sha256"]
            or session["image_sha256"] != image["image_sha256"]
            or session["launch_measurements"] != image["pcrs"] or fixed["pcrs"] != image["pcrs"]
            or session["approval"]["verifier_sha256"] != verifier
            or session["approval"]["offer_receipt"]["policy_sha256"] != fixed["policy_sha256"]):
        raise ValueError("build, image, profile or hardware replay identities disagree")
    expected = {
        "client-policy.json": fixed["policy_sha256"],
        "deployment.json": image["customer_files"]["rootfs/deployment.json"]["sha256"],
        "nitro-client": fixed["client_sha256"],
        "nitro-relay": fixed["relay_sha256"],
        "nitro-service": fixed["service_sha256"],
        "service.eif": fixed["image_sha256"],
        "verify-padded-offer": verifier,
    }
    for name, pin in expected.items():
        if digest(bundle / name) != pin:
            raise ValueError(f"release candidate artifact differs: {name}")
    manifest = json.loads((bundle / "deployment.json").read_bytes())
    if (manifest != json.loads((bundle / "client-policy.json").read_bytes())["manifest"]
            or manifest["executable_sha256"] != build["service"]["sha256"]
            or manifest["model_sha256"] != fixed["model"]["sha256"]
            or manifest["model_bytes"] != fixed["model"]["bytes"]
            or manifest["tokenizer_sha256"] != fixed["tokenizer_sha256"]):
        raise ValueError("policy, manifest and measured service or model disagree")
    fixture = {"libcontroller.rlib": formal["compiled_library_sha256"], "pipe-controller": formal["runtime_sha256"]}
    for name, pin in fixture.items():
        if digest(controller / name) != pin:
            raise ValueError(f"controller fixture differs from strict x86 build: {name}")
    return {"format": "fv-zdr/qwen-x86-candidate-inventory/v1", "artifacts_sha256": expected,
            "deployment_manifest": manifest, "pcrs": image["pcrs"], "controller_fixture_sha256": fixture,
            "controller_receipt_sha256": digest(CONTROLLER)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path)
    parser.add_argument("controller", type=Path)
    args = parser.parse_args()
    print(json.dumps(inventory(args.bundle, args.controller), indent=2, sort_keys=True))
