"""Rebuild the unsigned successor and verify every measured file."""
import argparse
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
spec = importlib.util.spec_from_file_location("assembly", ROOT / "proof/padded-arm64-eif/build.py")
assembly = importlib.util.module_from_spec(spec)
spec.loader.exec_module(assembly)
assembly.MANIFEST = HERE / "deployment.json"


def build(model, service, boot, output):
    previous = assembly.load(ROOT / "proof/padded-arm64-eif/deployment.json")
    runtime = assembly.load(ROOT / "proof/padded-cancellation-successor/runtime-evidence.json")
    selected = runtime["observed_elf"]
    if assembly.load(assembly.MANIFEST) != {**previous, "executable_sha256": selected["sha256"]}:
        raise ValueError("deployment identity mismatch")
    if assembly.record(service) != selected or assembly.record(model) != {
        "bytes": previous["model_bytes"], "sha256": previous["model_sha256"]
    }:
        raise ValueError("service or weights mismatch")
    components = {name: assembly.record(boot / file) for name, file in
                  (("kernel", "Image"), ("init", "init"), ("nsm.ko", "nsm.ko"))}
    components["cmdline"] = assembly.eif_payloads.record((boot / "cmdline").read_bytes().removesuffix(b"\n"))
    receipt = HERE / "evidence.json"
    if receipt.exists() and components != assembly.load(receipt)["verification"]["bootstrap_components"]:
        raise ValueError("bootstrap input mismatch")
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as scratch:
        scratch = Path(scratch)
        ramdisk = scratch / "bootstrap.cpio"
        with ramdisk.open("wb") as stream:
            for part in assembly.newc([("dev", 0o040755, b""), ("init", 0o100755, boot / "init"),
                                       ("nsm.ko", 0o100644, boot / "nsm.ko")]):
                assembly.copy_part(stream, part, None, True)
        image = scratch / "successor.eif"
        with image.open("w+b") as stream:
            assembly.assemble(stream, boot, ramdisk, service, model, True)
        cli = json.loads(subprocess.check_output(["nitro-cli", "describe-eif", "--eif-path", image]))
        if cli["IsSigned"] is not False or cli["CheckCRC"] is not True or cli["EifVersion"] != 4:
            raise ValueError("unsigned EIF v4 CRC verification failed")
        pcrs = {name: cli["Measurements"][name] for name in ("PCR0", "PCR1", "PCR2")}
        identity = assembly.record(image)
        files = {"image/service": selected, "image/model.bf16": assembly.record(model),
                 "image/MODEL-LICENSE": assembly.record(ROOT / "models/LICENSE-QWEN"),
                 "image/deployment.json": assembly.record(assembly.MANIFEST)}
        verified = assembly.eif.verify(image, identity, pcrs, False, payload_artifacts=files,
                                       bootstrap_profile=components)
        controls = [(dict(files, **{"image/service": runtime["selected_reference"]}), components,
                     "embedded length differs: rootfs/service"),
                    (files, assembly.load(assembly.BOOT)["components"], "embedded length differs: init")]
        for artifacts, bootstrap, reason in controls:
            try:
                assembly.eif.verify(image, identity, pcrs, False, payload_artifacts=artifacts,
                                    bootstrap_profile=bootstrap)
            except ValueError as exc:
                if str(exc) != reason:
                    raise
            else:
                raise ValueError("control passed: " + reason)
        evidence = {"unsigned_eif": identity, "verification": verified, "inventory": assembly.inventory(image),
                    "rejected": [reason for _, _, reason in controls]}
        if receipt.exists() and evidence != assembly.load(receipt):
            raise ValueError("successor measurements differ from receipt")
        image.replace(output)
        return evidence


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--boot", type=Path, default=Path("/usr/share/nitro_enclaves/blobs"))
    parser.add_argument("--service", type=Path, default=ROOT / "target/padded-cancellation-successor/nitro-service")
    args = parser.parse_args()
    print(json.dumps(build(args.model, args.service, args.boot, args.output), indent=2))
