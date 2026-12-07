"""Reproduce the enrolled x86 EIF and client policy with Python 3.11+, eif_build and nitro-cli.

The pinned eif_build 0.4.0 is an AArch64 Linux executable built from AWS
aws-nitro-enclaves-image-format revision 5bf1c75115160429a9e1a7575336f77e5808c79a.
The upstream bootstrap archive is enclaves-blobs.txz from aws-nitro-enclaves-sdk-bootstrap
v6.6.79. The payloads, complete rebuilt image, metadata and policy are checked against
the selected profile's measurement record. The two uncompressed working ramdisks and
image together need approximately 2.5 GB on the output filesystem.
"""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "padded-x86-nitro"))
from canonical_candidate_profile import SUPERVISED, SUPERVISED_IMAGES, supervised_evidence
from image import a, recipe
from replay_image import replay


def unpack_boot(archive_path, stage, enrollment):
    prefix = enrollment["packaging"]["bootstrap_prefix"]
    files = {"bzImage": "kernel", "cmdline": "cmdline", "init": "init", "nsm.ko": "nsm.ko"}
    seen = set()
    with tarfile.open(archive_path, "r|xz") as archive:
        for entry in archive:
            filename = entry.name.removeprefix(prefix)
            if entry.name != prefix + filename or filename not in files:
                continue
            expected = enrollment["bootstrap"][files[filename]]
            if filename in seen or not entry.isfile() or entry.size != expected["bytes"]:
                raise ValueError(f"invalid bootstrap entry {entry.name}")
            path = stage / filename
            with path.open("xb") as target:
                shutil.copyfileobj(archive.extractfile(entry), target)
            if a.record(path) != expected:
                raise ValueError(f"bootstrap digest differs for {filename}")
            seen.add(filename)
    if seen != set(files):
        raise ValueError(f"missing bootstrap entries: {sorted(set(files) - seen)}")


def build(service, model, bootstrap, builder, output, profile=SUPERVISED):
    evidence = supervised_evidence(profile)
    if a.record(builder)["sha256"] != evidence["builder_sha256"]:
        raise ValueError("builder differs from the enrolled eif_build executable")
    if output.exists():
        raise FileExistsError(output)
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as scratch:
        stage = Path(scratch)
        bundle = stage / "bundle"
        bundle.mkdir()
        manifest = bundle / "deployment.json"
        manifest.write_text(json.dumps(evidence["manifest"], indent=2) + "\n")
        files = {"service": service, "model.bf16": model, "deployment.json": manifest,
                 "MODEL-LICENSE": a.ROOT / "models/LICENSE-QWEN"}
        artifacts = {}
        for name, path in files.items():
            expected = evidence["image"]["customer_files"]["rootfs/" + name]
            if a.record(path) != expected:
                raise ValueError(f"customer input differs for {name}")
            artifacts["image/" + name] = expected

        unpack_boot(bootstrap, stage, evidence)
        boot = stage / "bootstrap.cpio"
        customer = stage / "customer.cpio"
        recipe["archive"](boot, [("dev", 0o040755, b""), ("init", 0o100755, stage / "init"),
                                 ("nsm.ko", 0o100644, stage / "nsm.ko")])
        dirs = [("rootfs", 0o040755, b""), *(("rootfs/" + k, 0o040755, b"") for k in recipe["MOUNTS"])]
        entries = [("rootfs/" + k, 0o100755 if k == "service" else 0o100644, v) for k, v in files.items()]
        recipe["archive"](customer, [*dirs, *entries, ("cmd", 0o100644, a.eif_payloads.COMMAND),
                                    ("env", 0o100644, b"")])
        metadata = evidence["metadata"]
        build_meta = metadata["build"]
        image = bundle / "service.eif"
        subprocess.run([builder, "--arch", "x86_64", "--kernel", stage / "bzImage", "--cmdline",
                        (stage / "cmdline").read_text().strip(), "--ramdisk", boot, "--ramdisk", customer,
                        "--output", image, "--name", metadata["name"], "--version", metadata["version"],
                        "--build-time", build_meta["BuildTime"], "--img-os", build_meta["OperatingSystem"],
                        "--img-kernel", build_meta["KernelVersion"]], check=True, stdout=subprocess.DEVNULL)
        described = json.loads(subprocess.check_output(["nitro-cli", "describe-eif", "--eif-path", image]))
        if (described["EifVersion"], described["ImageName"], described["ImageVersion"], described["Metadata"]) != (
                evidence["eif_version"], metadata["name"], metadata["version"], build_meta):
            raise ValueError("image metadata differs from enrollment")
        checked = replay(image, described, artifacts, evidence["bootstrap"])
        if checked != evidence["image"]:
            raise ValueError("complete image or its measured sections differ from enrollment")
        policy = {"manifest": evidence["manifest"], **{k.lower(): v for k, v in checked["pcrs"].items()}}
        policy_bytes = (json.dumps(policy, indent=2) + "\n").encode()
        if hashlib.sha256(policy_bytes).hexdigest() != evidence["policy_sha256"]:
            raise ValueError("client policy differs from enrollment")
        (bundle / "client-policy.json").write_bytes(policy_bytes)
        bundle.rename(output)
        return checked


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name, help_text in (
        ("service", "enrolled x86 nitro-service ELF"), ("model", "enrolled BF16 weights"),
        ("bootstrap", "AWS Nitro Enclaves SDK bootstrap v6.6.79 enclaves-blobs.txz"),
        ("builder", "pinned eif_build executable"), ("output", "new output directory"),
    ):
        parser.add_argument(name, type=Path, help=help_text)
    parser.add_argument("--candidate-profile", choices=tuple(SUPERVISED_IMAGES), default=SUPERVISED)
    args = parser.parse_args()
    print(json.dumps(build(args.service, args.model, args.bootstrap, args.builder.resolve(), args.output, args.candidate_profile), indent=2))
