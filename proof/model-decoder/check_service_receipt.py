#!/usr/bin/env python3
"""Check response-frame return, receipt read, hash arguments, full comparison and terminal branches."""
import argparse
from importlib.metadata import version
import json
from pathlib import Path
import sys

from check_decoder import IMAGES
from check_first_flight_client import HERE, ROOT, file_offset, sha
from service_receipt import verdict

INPUTS = {
    "proof/model-decoder/accepted-request-evidence.json": "096453ae6bbce6ec342ece31d189edbb659c1d11e7c627ea10a56cadab896ab9",
    "proof/model-decoder/response-frame-evidence.json": "1b13f95ea3a9165e6170e6e20d34285c2bfa49b545ba166ce2b8f5c3d928843d",
    "proof/model-decoder/first_flight_recv_evidence.json": "99915bea19b00228d4dae0b0e900f12070a746d35fda81b0ba1b8b31488f2f4b",
    "proof/owned-model-sha256/evidence.json": "c94cac093682d9ff88cac47937d4ad64f5b7aeba8bfa31fee9462348a22657d8",
    "proof/owned-model-sha256/layout.json": "ed907a8cccd887bedd53a73023a938ae1b5c7c224dc6d41bdb23eabbeea9eaba",
}
CASES = ("write_error", "read_error", "short", "match", "mismatch")
CONTROLS = (
    ("receive_at_wrong_stack_offset", 0xB05D5C, 0xD100C3A2, 0xD100A3A2, "match", "receipt read argument 2"),
    ("change_receipt_buffer_capacity", 0xB05D60, 0x52800403, 0x528003E3, "match", "receipt read argument 3"),
    ("hash_a_different_buffer", 0xB05D80, 0xAA1703E1, 0xAA1803E1, "short", "original sent response hash argument 1"),
    ("change_hashed_length", 0xB05D84, 0xAA1803E2, 0xAA1703E2, "match", "original sent response hash argument 2"),
    ("compare_at_length_31", 0xB05D8C, 0xF100827F, 0xF1007E7F, "match", "full receipt reaches comparison"),
    ("ignore_last_half_of_receipt", 0xB07F84, 0xA9412408, 0xA9412428, "mismatch", "all 32 receipt bytes determine comparison"),
    ("invert_digest_verdict", 0xB05DA0, 0x36000240, 0x37000240, "match", "receipt control endpoint"),
    ("change_protocol_error", 0xB05DE8, 0x52800080, 0x52800060, "short", "protocol error"),
)


def validate_inputs():
    records = {}
    for name, digest in INPUTS.items():
        raw = (ROOT / name).read_bytes()
        if sha(raw) != digest:
            raise ValueError(f"changed receipt dependency {name}")
        records[Path(name).name] = json.loads(raw)
    return records


def negative_controls(image):
    results = {}
    for name, pc, old, new, case, wanted in CONTROLS:
        offset = file_offset(image, pc)
        if image[offset:offset + 4] != old.to_bytes(4, "little"):
            raise ValueError(f"changed mutation site {name}")
        changed = image[:offset] + new.to_bytes(4, "little") + image[offset + 4:]
        try:
            verdict(changed, case)
        except ValueError as exc:
            if wanted not in str(exc):
                raise ValueError(f"{name} failed outside the intended obligation: {exc}") from exc
        else:
            raise ValueError(f"mutation survived: {name}")
        results[name] = {"pc": hex(pc), "failed_obligation": wanted}
    return results


def profile(path, name, want_hash, records):
    image = path.read_bytes()
    if sha(image) != want_hash:
        raise ValueError(f"wrong {name} service")
    outbound = records["response-frame-evidence.json"]["images"][name]
    incoming = records["first_flight_recv_evidence.json"]["images"][name]
    reader = next(r for r in records["accepted-request-evidence.json"]["images"] if r["elf_sha256"] == want_hash)
    if (outbound["elf_sha256"] != want_hash or incoming["elf_sha256"] != want_hash
            or incoming["classified_return"] != {"header": "0xb064a8", "body": "0xb06508"}):
        raise ValueError("incompatible remote stream cutpoints")
    cuts = reader["machine"]["obligations"]
    for cut in ("frame_entry", "framed_length", "framed_length_reject", "header_advance", "body_advance",
                "header_interrupted", "body_interrupted", "header_eof", "body_eof", "frame_returns_extent"):
        if [cuts[cut + "." + part] for part in ("reach", "guard", "effect")] != ["sat", "unsat", "unsat"]:
            raise ValueError("missing read-frame loop evidence " + cut)
    wrapper = records["layout.json"]["owned_digest"]
    pc = int(wrapper["pc"], 16)
    off = file_offset(image, pc)
    if pc != 0xB07E10 or sha(image[off:off + wrapper["bytes"]]) != wrapper["sha256"]:
        raise ValueError("different linked SHA routine")
    return {
        "elf_sha256": want_hash, "frame_machine_report_sha256": outbound["machine_report_sha256"],
        "linked_hash_sha256": wrapper["sha256"],
        "aligned_hash_statement_sha256": records["evidence.json"]["closed_theorems_sha256"]["OWNED_DIGEST_BLOCK_MESSAGE"],
        "cases": {case: verdict(image, case) for case in CASES}, "controls": negative_controls(image),
    }


def run(args):
    import service_receipt_vectors as vectors
    records = validate_inputs()
    results = {}
    for name, want_hash in zip(("original", "framed"), IMAGES, strict=True):
        path = getattr(args, name)
        result = profile(path, name, want_hash, records)
        result["native_replay"] = vectors.run(path, args.clang, args.lld, args.qemu)
        results[name] = result
    paths = {Path(m.__file__).resolve() for m in sys.modules.values()
             if getattr(m, "__file__", None) and Path(m.__file__).suffix == ".py"
             and Path(m.__file__).resolve().is_relative_to(ROOT)}
    paths.add(HERE.parent / "offer-wire/machine.py")
    paths.update(HERE.glob("service_receipt*.S"))
    return {"images": results, "predecessor_sha256": INPUTS, "triton": version("triton-library"),
            "source_sha256": {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in sorted(paths)}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("framed", type=Path)
    for key, value in (("clang", "clang"), ("lld", "ld.lld"), ("qemu", "qemu-aarch64")):
        parser.add_argument("--" + key, default=value)
    print(json.dumps(run(parser.parse_args()), indent=2, sort_keys=True))
