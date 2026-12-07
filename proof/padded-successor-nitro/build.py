"""Build and independently measure the unsigned Linux 6.6.79 development EIF."""
import argparse
import json
from pathlib import Path
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "padded-successor-eif"
assembly = runpy.run_path(str(PREVIOUS / "build.py"))["assembly"]
MOUNTS = ("dev", "proc", "sys", "run", "tmp")


def archive(path, entries):
    with path.open("wb") as output:
        for part in assembly.newc(entries):
            assembly.copy_part(output, part, None, True)


def build(args):
    service = assembly.load(assembly.ROOT / "proof/padded-cancellation-successor/runtime-evidence.json")["observed_elf"]
    manifest = assembly.load(assembly.MANIFEST)
    model = {"bytes": manifest["model_bytes"], "sha256": manifest["model_sha256"]}
    if assembly.record(args.service) != service or assembly.record(args.model) != model:
        raise ValueError("service or model input mismatch")
    boot = args.boot
    components = {name: assembly.record(boot / filename) for name, filename in
                  (("kernel", "Image"), ("init", "init"), ("nsm.ko", "nsm.ko"))}
    cmdline = (boot / "cmdline").read_bytes().strip()
    components["cmdline"] = assembly.eif_payloads.record(cmdline)
    pinned = HERE / "evidence.json"
    if pinned.exists() and components != assembly.load(pinned)["verified"]["bootstrap_components"]:
        raise ValueError("boot components differ from selected AWS release")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.output.parent) as scratch:
        scratch = Path(scratch)
        bootstrap = scratch / "bootstrap.cpio"
        customer = scratch / "customer.cpio"
        image = scratch / "development.eif"
        dirs = [("rootfs", 0o040755, b""), *(("rootfs/" + name, 0o040755, b"") for name in MOUNTS)]
        files = {"service": args.service, "model.bf16": args.model,
                 "deployment.json": assembly.MANIFEST, "MODEL-LICENSE": assembly.ROOT / "models/LICENSE-QWEN"}
        archive(bootstrap, [("dev", 0o040755, b""), ("init", 0o100755, boot / "init"),
                            ("nsm.ko", 0o100644, boot / "nsm.ko")])
        archive(customer, [*dirs, *(("rootfs/" + name, 0o100755 if name == "service" else 0o100644, path)
                                    for name, path in files.items()),
                           ("cmd", 0o100644, assembly.eif_payloads.COMMAND), ("env", 0o100644, b"")])
        subprocess.run([args.builder, "--arch", "aarch64", "--kernel", boot / "Image", "--cmdline", cmdline.decode(),
                        "--ramdisk", bootstrap, "--ramdisk", customer, "--output", image,
                        "--name", "padded-arm64-successor", "--version", "development", "--build-time", "unspecified",
                        "--img-os", "Linux", "--img-kernel", "6.6.79"], check=True, stdout=subprocess.DEVNULL)
        cli = json.loads(subprocess.check_output(["nitro-cli", "describe-eif", "--eif-path", image]))
        if cli["IsSigned"] is not False or cli["CheckCRC"] is not True or cli["EifVersion"] != 4:
            raise ValueError("unsigned EIF v4 CRC verification failed")
        pcrs = {k: cli["Measurements"][k] for k in ("PCR0", "PCR1", "PCR2")}
        identity = assembly.record(image)
        verified = assembly.eif.verify(image, identity, pcrs, False, bootstrap_profile=components,
                                       payload_artifacts={"image/" + k: assembly.record(v) for k, v in files.items()})
        evidence = {"image": identity, "verified": verified, "customer_mount_points": list(MOUNTS)}
        if pinned.exists() and assembly.load(pinned) != evidence:
            raise ValueError("generated image differs from pinned measurements")
        image.replace(args.output)
        return evidence


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("builder", "boot", "service", "model", "output"):
        parser.add_argument(name, type=Path)
    print(json.dumps(build(parser.parse_args()), indent=2))
