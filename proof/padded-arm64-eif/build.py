"""Assemble and verify the unsigned development EIF using bounded-memory writes."""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import struct
import subprocess
import sys
import tempfile
import zlib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "tee/release"))
import eif_measurements as eif
import eif_payloads

BOOT = ROOT / "proof/eif-bootstrap-identity/evidence.json"
BUILD = ROOT / "proof/padded-arm64/evidence.json"
ARCHIVE = ROOT / "proof/padded-arm64/archive-comparison.json"
REFERENCE = ROOT / "proof/measured-reference-offers/evidence.json"
MANIFEST = HERE / "deployment.json"
CHUNK = 1024 * 1024


def load(path):
    return json.loads(path.read_bytes())


def record(path):
    with path.open("rb") as stream:
        digest = hashlib.sha256()
        for chunk in iter(lambda: stream.read(CHUNK), b""):
            digest.update(chunk)
        return {"bytes": os.fstat(stream.fileno()).st_size, "sha256": digest.hexdigest()}


def size(part):
    return part.stat().st_size if isinstance(part, Path) else len(part)


def newc(entries):
    """Scatter/gather newc archive; large file objects remain on disk."""
    parts = []
    offset = 0
    for ino, (name, mode, body) in enumerate([*entries, ("TRAILER!!!", 0, b"")], 1):
        path = name.encode() + b"\0"
        fields = (ino, mode, 0, 0, 1, 0, size(body), 0, 0, 0, 0, len(path), 0)
        header = b"070701" + b"".join(f"{value:08x}".encode() for value in fields) + path
        parts.extend([header, bytes(-len(header) % 4), body, bytes(-size(body) % 4)])
        offset += sum(map(size, parts[-4:]))
    return [*parts, bytes(-offset % 512)]


def copy_part(out, part, weights, stream_weights):
    if not isinstance(part, Path):
        out.write(part)
        return
    with part.open("rb") as src:
        if part == weights and not stream_weights:
            # Linux FICLONERANGE. The archive constructor aligns this complete BF16 payload.
            offset = out.tell()
            length = size(part)
            out.flush()
            fcntl.ioctl(out.fileno(), 0x4020940D, struct.pack("=qQQQ", src.fileno(), 0, length, offset))
            out.seek(offset + length)
        else:
            shutil.copyfileobj(src, out, CHUNK)


def assemble(out, boot, ramdisk, service, model, stream_weights):
    title = "padded-arm64-unsigned"
    meta = json.dumps({"ImageName": title, "ImageVersion": "padded-v1-development",
                       "BuildMetadata": {"BuildTime": "unspecified", "BuildTool": "padded-arm64-eif/build.py",
                                         "BuildToolVersion": "1", "OperatingSystem": "Linux", "KernelVersion": "4.14.256"},
                       "DockerInfo": None, "CustomMetadata": None}, separators=(",", ":")).encode()
    entries = [("rootfs", 0o040755, b""), ("rootfs/service", 0o100755, service),
               ("rootfs/model.bf16", 0o100644, model), ("rootfs/deployment.json", 0o100644, MANIFEST),
               ("rootfs/MODEL-LICENSE", 0o100644, ROOT / "models/LICENSE-QWEN"),
               ("cmd", 0o100644, eif_payloads.COMMAND), ("env", 0o100644, b"")]
    customer = newc(entries)
    kernel = boot / "Image"
    cmdline = (boot / "cmdline").read_bytes().removesuffix(b"\n")
    model_offset = (eif.HEADER_SIZE + 5 * eif.SECTION.size + sum(map(size, [kernel, cmdline, meta, ramdisk]))
                    + sum(map(size, customer[:customer.index(model)])))
    # Legal trailing JSON whitespace aligns model data without changing any measured section.
    meta += b" " * (-model_offset % 4096)
    sections = [(eif.KERNEL, [kernel]), (eif.CMDLINE, [cmdline]), (eif.METADATA, [meta]),
                (eif.RAMDISK, [ramdisk]), (eif.RAMDISK, customer)]
    offsets, lengths = [], []
    offset = eif.HEADER_SIZE
    for _, parts in sections:
        offsets.append(offset)
        lengths.append(sum(map(size, parts)))
        offset += eif.SECTION.size + lengths[-1]
    zeros = [0] * (32 - len(sections))
    header = (eif.HEADER_PREFIX.pack(b".eif", 4, 1, 1024 ** 3, 2, 0, len(sections))
              + eif.SECTION_TABLE.pack(*offsets, *zeros) + eif.SECTION_TABLE.pack(*lengths, *zeros)
              + eif.HEADER_END.pack(0, 0))
    out.write(header)
    for (tag, parts), length in zip(sections, lengths, strict=True):
        out.write(eif.SECTION.pack(tag, 0, length))
        for part in parts:
            copy_part(out, part, model, stream_weights)
    out.seek(eif.HEADER_SIZE)
    crc = zlib.crc32(header[:-4])
    while block := out.read(CHUNK):
        crc = zlib.crc32(block, crc)
    out.seek(eif.HEADER_SIZE - 4)
    out.write(struct.pack(">I", crc))
    out.flush()


def inventory(path):
    """List all newc entries on the already CRC-, digest- and structure-checked image."""
    archives = []
    with path.open("rb") as image:
        header = eif.read_exact(image, eif.HEADER_SIZE)
        count = eif.HEADER_PREFIX.unpack_from(header)[-1]
        for offset in eif.SECTION_TABLE.unpack_from(header, eif.HEADER_PREFIX.size)[:count]:
            image.seek(offset)
            tag, _, length = eif.SECTION.unpack(eif.read_exact(image, eif.SECTION.size))
            if tag != eif.RAMDISK:
                continue
            end = image.tell() + length
            entries = {}
            while image.tell() < end:
                raw = eif.read_exact(image, 110)
                fields = [int(raw[n:n + 8], 16) for n in range(6, 110, 8)]
                directory = stat.S_ISDIR(fields[1])
                name = eif_payloads.pathname(eif.read_exact(image, fields[11]), directory)
                if name == "TRAILER!!!":
                    break
                if name in entries:
                    raise ValueError("duplicate ramdisk entry: " + name)
                entries[name] = "directory" if directory else "file"
                image.seek((-(110 + fields[11]) % 4) + fields[6] + (-fields[6] % 4), 1)
            archives.append(entries)
    expected = [{"dev": "directory", "init": "file", "nsm.ko": "file"},
                {"rootfs": "directory", "cmd": "file", "env": "file",
                 **{"rootfs/" + name: "file" for name in eif_payloads.ARTIFACTS}}]
    if archives != expected:
        raise ValueError("unexpected ramdisk inventory")
    return archives


def check(path, service, model, ramdisk):
    manifest = load(MANIFEST)
    build = load(BUILD)["artifacts"]
    old = load(ARCHIVE)["development_inputs"]
    reference = load(REFERENCE)["profiles"]["original"]
    boot = load(BOOT)["components"]
    payload = {"image/service": record(service), "image/model.bf16": record(model),
               "image/MODEL-LICENSE": record(ROOT / "models/LICENSE-QWEN"), "image/deployment.json": record(MANIFEST)}
    if payload["image/service"] != build["nitro-service"] or payload["image/model.bf16"] != old["model"]:
        raise ValueError("source service or BF16 weights mismatch")
    expected = {"version": 1, "executable_sha256": build["nitro-service"]["sha256"],
                "model_sha256": old["model"]["sha256"], "tokenizer_sha256": reference["tokenizer_sha256"],
                "model_bytes": old["model"]["bytes"]}
    if manifest != expected:
        raise ValueError("deployment fields differ from selected inputs")
    cli = Path(shutil.which("nitro-cli")).resolve()
    raw = json.loads(subprocess.check_output([cli, "describe-eif", "--eif-path", path]))
    if raw["IsSigned"] is not False or raw["CheckCRC"] is not True or raw["EifVersion"] != 4:
        raise ValueError("CLI version, CRC, or signature check")
    pcrs = {k: raw["Measurements"][k] for k in ("PCR0", "PCR1", "PCR2")}
    image = record(path)
    measured = eif.verify(path, image, pcrs, False, payload_artifacts=payload, bootstrap_profile=boot)
    if pcrs["PCR1"] != reference["pcrs"]["PCR1"]:
        raise ValueError("archive bootstrap PCR mismatch")
    if measured["customer_ramdisk_files"]["env"] != eif_payloads.record(b""):
        raise ValueError("unexpected environment")
    controls = [
        ("original_service", {**payload, "image/service": old["service"]}, boot, "embedded length differs: rootfs/service"),
        ("wrong_bootstrap_module", payload, {**boot, "nsm.ko": {**boot["nsm.ko"], "sha256": "0" * 64}},
         "embedded digest differs: nsm.ko"),
    ]
    for label, files, profile, reason in controls:
        try:
            eif.verify(path, image, pcrs, False, payload_artifacts=files, bootstrap_profile=profile)
        except ValueError as exc:
            if str(exc) != reason:
                raise
        else:
            raise ValueError(label)
    parents = [Path(__file__).resolve(), BUILD, ARCHIVE, BOOT, REFERENCE, MANIFEST,
               ROOT / "models/LICENSE-QWEN", ROOT / "tee/release/eif_measurements.py", ROOT / "tee/release/eif_payloads.py"]
    return {"scope": "unsigned development ARM64 EIF", "file": image, "payload_artifacts": payload,
            "checked_payload_and_bootstrap": measured, "ramdisk_inventory": inventory(path),
            "bootstrap_ramdisk_input": record(ramdisk),
            "nitro_cli": {"binary": record(cli), "version": subprocess.check_output([cli, "--version"],text=True).strip(),
                          "description": raw}, "rejected_changes": [label for label, *_ in controls],
            "inputs_sha256": {str(p.relative_to(ROOT)): record(p)["sha256"] for p in parents},
            "production_qualified": False, "hardware_run": False}


def main():
    p = argparse.ArgumentParser()
    first = ROOT / "target/original-first-release"
    p.add_argument("output", type=Path)
    p.add_argument("--service", type=Path, default=ROOT / "target/padded-arm64/nitro-service")
    p.add_argument("--model", type=Path, default=first / "unsigned-inputs/image/model.bf16")
    p.add_argument("--boot", type=Path, default=first / "boot-aarch64")
    p.add_argument("--bootstrap-ramdisk", type=Path, default=first / "strict-image/ramdisk-1.cpio")
    p.add_argument("--stream-weights", action="store_true", help="copy bytes on filesystems without shared extents")
    p.add_argument("--check-only", action="store_true")
    args = p.parse_args()
    if args.check_only:
        evidence = check(args.output, args.service, args.model, args.bootstrap_ramdisk)
    else:
        if args.output.exists():
            raise FileExistsError(args.output)
        with tempfile.NamedTemporaryFile(dir=args.output.parent, suffix=".pending") as out:
            assemble(out, args.boot, args.bootstrap_ramdisk, args.service, args.model, args.stream_weights)
            evidence = check(Path(out.name), args.service, args.model, args.bootstrap_ramdisk)
            os.link(out.name, args.output)
    print(json.dumps(evidence, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
