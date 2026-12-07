#!/usr/bin/env python3
"""Verify the native receipt digest wrapper at both endpoints for every admitted response extent."""
import argparse
import hashlib
from importlib.metadata import version
import json
from pathlib import Path

from first_flight_client import wire
from response_digest_machine import cut, IV, MINIMUM, MAXIMUM, SERVICE, CLIENT
from test_binding import file_offset

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OWNED = ROOT / "proof/owned-model-sha256"
NATIVE = ROOT / "experiments/static-sha256"
IMAGES = {"client": "4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38",
          "original": "dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d",
          "framed": "d6b843d19f7ae4f8f6916f1d28feacb4ad815dc154ac316f791209f418a0cded"}
RECORDS = {NATIVE / "noise-handshake-evidence.json": "552c6b4799f142fc9dac7f6a844f1fcf9686bd4990c617a8af8e5ed927b31225",
           OWNED / "evidence.json": "c94cac093682d9ff88cac47937d4ad64f5b7aeba8bfa31fee9462348a22657d8",
           OWNED / "layout.json": "ed907a8cccd887bedd53a73023a938ae1b5c7c224dc6d41bdb23eabbeea9eaba"}
THEOREMS = ("CANDIDATE_SHA256_COMPRESS_BLOCKS", "CANDIDATE_MEMCPY_BOUNDED_COPY",
            "CANDIDATE_MEMSET_BOUNDED_ZERO", "SHA256_MESSAGE_PADDED_RESULT", "SHA256_DIGEST_VALUE")
MUTANTS = (
    ("wrong_full_block_count", 0xB07E70, "82fe46d3", "82fe45d3", True, 0, "full_blocks argument 2"),
    ("wrong_suffix_base", 0xB07E90, "a102178b", "e10315aa", True, 36, "copy_suffix argument 1"),
    ("wrong_marker", 0xB07EB0, "0a108052", "2a108052", False, 41, "last_padding_block padded block"),
    ("wrong_tail_bit_count", 0xB07ED4, "090d16aa", "090916aa", True, 55, "last_padding_block padded block"),
    ("wrong_padding_branch", 0xB07F08, "88010054", "89010054", True, 56, "first_padding_block link"),
    ("wrong_two_block_length", 0xB07F20, "bf573fa9", "bf7f3fa9", True, 62, "last_padding_block padded block"),
    ("wrong_one_block_length", 0xB07F40, "f56b00f9", "ff6b00f9", False, 55, "last_padding_block padded block"),
    ("drop_digest_word_reversal", 0xB07F50, "0008206e", "1f2003d5", False, 45, "changed digest SIMD word reversal"),
)


def hash_bytes(data):
    return hashlib.sha256(data).hexdigest()


def prerequisites():
    for path, expected in RECORDS.items():
        if hash_bytes(path.read_bytes()) != expected:
            raise ValueError(f"changed reference proof or layout {path.name}")
    statements = json.loads((NATIVE / "noise-handshake-evidence.json").read_text())["all_statements_sha256"]
    wrapper = json.loads((OWNED / "evidence.json").read_text())["closed_theorems_sha256"]
    for name in THEOREMS:
        if name != "CANDIDATE_MEMCPY_BOUNDED_COPY" and wrapper[name] != statements[name]:
            raise ValueError(f"inconsistent native helper or reference theorem {name}")
    return {**{name: statements[name] for name in THEOREMS}, "OWNED_DIGEST_RETURN": wrapper["OWNED_DIGEST_RETURN"]}


def check_image(image, name):
    if hash_bytes(image) != IMAGES[name]:
        raise ValueError("wrong selected service image")
    linked = CLIENT if name == "client" else SERVICE
    machine = wire.Wire(image)
    layout = json.loads((OWNED / "layout.json").read_text())
    for key, pc in (("compress256", linked.compress), ("memcpy", linked.copy), ("memset", linked.clear)):
        row = layout[key]
        if hash_bytes(machine.static(pc, row["bytes"], 5)) != row["sha256"]:
            raise ValueError(f"changed native helper {key}")
    if machine.static(linked.iv, 32, 4) != IV:
        raise ValueError("changed native SHA standard IV")
    ret = linked.after_prefix + 228
    code_hash = hash_bytes(machine.static(linked.entry, ret + 4 - linked.entry, 5))
    expected_hash = ("6c76b918869767e68057efa4f28720609b65b5c14eb63e7310187ab5e709ccdc"
                     if name == "client" else layout["owned_digest"]["sha256"])
    if code_hash != expected_hash:
        raise ValueError("changed linked digest wrapper")
    ins = int.from_bytes(machine.static(linked.receipt_call, 4, 5), "little")
    delta = ins & ((1 << 26) - 1)
    if delta & (1 << 25):
        delta -= 1 << 26
    if ins >> 26 != 0b100101 or linked.receipt_call + 4 * delta != linked.entry:
        raise ValueError("receipt call does not branch with link to the certified digest")
    # Exhaustive finite case split. Each cut uses symbolic length (including
    # its quotient), suffix bytes and intermediate chaining words.
    partitions = sorted({(n >= 64, n % 64) for n in range(MINIMUM, MAXIMUM + 1)})
    report = {"entry": hex(linked.entry), "entry_bytes_sha256": code_hash, "elf_sha256": IMAGES[name],
              "return_instruction": hex(ret), "receipt_return": hex(linked.receipt_call + 4),
              "abi": dict(zip(("destination", "ciphertext", "length"), linked.abi, strict=True)),
              "length_partitions": [], "native_traces": {}, "semantic_controls": {}}
    for prefix, residue in partitions:
        row = cut(image, residue, prefix, linked)
        if any(row["unsat_batches"][solver] <= 0 for solver in ("Z3", "Bitwuzla")):
            raise ValueError("unverified native case")
        branch = ("with_prefix" if prefix else "no_prefix") + ("/one" if residue < 56 else "/two") + ("_skip_zero" if residue == 63 else "")
        trace = {k: row[k] for k in ("address_and_instruction_sha256", "calls", "instructions")}
        if report["native_traces"].setdefault(branch, trace) != trace:
            raise ValueError("inconsistent linked path for padding branch")
        report["length_partitions"].append([branch, residue, row["obligations"], row["unsat_batches"]["Z3"], row["unsat_batches"]["Bitwuzla"]])
    for label, address, old, new, prefix, residue, wanted in MUTANTS:
        address += linked.after_prefix - SERVICE.after_prefix
        offset = file_offset(image, address)
        if image[offset:offset + 4] != bytes.fromhex(old):
            raise ValueError("changed mutation site " + label)
        mutant = image[:offset] + bytes.fromhex(new) + image[offset + 4:]
        try:
            cut(mutant, residue, prefix, linked)
        except ValueError as exc:
            if wanted not in str(exc):
                raise ValueError(f"{label} produced a different failure: {exc}") from exc
        else:
            raise ValueError("surviving mutation " + label)
        report["semantic_controls"][label] = {"pc": hex(address), "required_diagnostic": wanted}
    return report


def run(original, framed, client):
    theorems = prerequisites()
    profiles = {name: check_image(path.read_bytes(), name) for name, path in (("original", original), ("framed", framed), ("client", client))}
    python_sources = [Path(__file__), HERE / "response_digest_machine.py", HERE / "first_flight_client.py",
                      ROOT / "proof/offer-wire/machine.py", ROOT / "proof/client-approval/approval.py",
                      ROOT / "proof/nsm-issuer/request_execution.py", ROOT / "proof/nsm-issuer/test_binding.py",
                      ROOT / "proof/client-approval/signature_range.py", ROOT / "proof/nsm-issuer/response_loops.py",
                      ROOT / "proof/nsm-issuer/wire_vectors.py", ROOT / "proof/native-wipe/check.py",
                      ROOT / "proof/native-wipe/elf.py", NATIVE / "check_integration.py",
                      NATIVE / "check_primitive_vectors.py", NATIVE / "prepare_reset.py"]
    hol_sources = [NATIVE / name for name in ("compress_blocks.ml", "compress_digest.ml", "memcpy_value.ml",
                                               "final_padding_value.ml", "sha256_stream_spec.ml", "result_bytes.ml")]
    paths = python_sources + hol_sources + [OWNED / "digest.ml", *RECORDS]
    return {"profiles": profiles, "input_lengths": {"min": MINIMUM, "max": MAXIMUM, "distinct": MAXIMUM + 1 - MINIMUM},
            "length_partition_columns": ["path", "residue_mod_64", "symbolic_obligations", "Z3_unsat_batches", "Bitwuzla_unsat_batches"],
            "imported_hol_statement_sha256": theorems, "triton": version("triton-library"),
            "inputs_sha256": {str(p.resolve().relative_to(ROOT)): hash_bytes(p.read_bytes()) for p in paths}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("framed", type=Path)
    parser.add_argument("client", type=Path)
    args = parser.parse_args()
    print(json.dumps(run(args.original, args.framed, args.client), sort_keys=True, indent=2))
