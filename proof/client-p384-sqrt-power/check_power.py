#!/usr/bin/env python3
"""Replay the selected original ELF's P-384 square-root exponent."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import capstone
import triton

from routes import E, HERE, P
from native_set import SET_WORD
from dispatch import CLIENT, REV
import replay
import power_vectors

ROOT = HERE.parents[1]
PINS = {
    "client-p384-compressed-set": "80b1f99889a93c54d54d1a5903c7ac082c7a912870db310f9a99353ae4a1f1e6",
    "client-p384-uncompressed-set": "9fcae6ed7053477daeeaa652edc1957c2e0b438b0e5886cedd9ef0a206610eca",
    "client-p384-field-inversion": "05fb49a60071a37f1a5f4b4dffe2964850c287f3f5e31ac3ccb04749e2051da1",
    "client-p384-mont-context": "1187a0d2e075fc4c37a4db40f4e008284625ffbc6c0afee11e246ea314f48fd5",
    "client-p384-mont-product": "d429f2a9ee1c44358ceb8289d22fceab5e8947ab767f852f69a14e79f4916d6e",
    "client-p384-mont-short": "ca542d62e29796e865a7e12801dc7bea69a54bc5147835d219c2b7b6a3577a09",
    "client-p384-mont-encode": "718e504c2013516498acbfb713b5283ab6bc61ed04cb75936824707c386c294f",
    "client-p384-mont-decode": "5be84afd0f56e5353c58c569e42238784ce991792289870c9907b102062eac57",
    "client-p384-wide-remainder": "711d7983da6dcf6754ddf7a38df0455e07b290dc1d0bf2ca6a0f4d662cdf173e",
    "client-p384-products": "00082bc1a42eea3adf00b4a12cac4eb3fb93ebed12aea43c8f47a5705daeb8d9",
    "client-p384-inverse-window": "bfcd6716eb518d782d101b9a1660bff13aa047e2dcae7430912eb046c73a542e",
}
NATIVE = (
    "BN_mod_sqrt",
    "BN_mod_exp",
    "BN_mod_exp_mont_word",
    "BN_mod_exp_mont",
    "bn_mod_exp_mont_fixed_top",
    "BN_CTX_get",
    "BN_get_flags",
    "BN_num_bits",
    "BN_is_bit_set",
    "bn_get_bits",
    "BN_set_word",
    "BN_MONT_CTX_new",
    "BN_MONT_CTX_set",
    "BN_MONT_CTX_free",
    "BN_from_montgomery",
    "BN_to_montgomery",
    "bn_to_mont_fixed_top",
    "bn_from_mont_fixed_top",
    "BN_mod_mul_montgomery",
    "bn_mul_mont_fixed_top",
    "bn_mul_mont",
    "BN_mul_word",
    "bn_mul_words",
    "BN_div",
    "bn_div_fixed_top",
    "bn_div_words",
    "BN_nnmod",
    "bn_correct_top",
    "bn_wexpand",
)


def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def parents():
    results = {}
    for name, expected in PINS.items():
        path = HERE.parent / name / "evidence.json"
        if digest(path) != expected:
            raise ValueError("different predecessor " + name)
        receipt = json.loads(path.read_bytes())
        if receipt["client_sha256"] != CLIENT or receipt.get("source_revision", REV) != REV:
            raise ValueError("predecessor selected another client")
        for key in ("inputs_sha256", "sources_sha256"):
            for relative, sha in receipt.get(key, {}).items():
                if digest(ROOT / relative) != sha:
                    raise ValueError("changed predecessor source " + relative)
        results[name] = receipt
    args = results["client-p384-compressed-set"]["field_interface"]
    field = results["client-p384-mont-context"]["contexts"]["field"]
    if (args["root_mod_exp_call"], int(args["root_exponent"], 16), int(args["prime"], 16)) != (
        "0x3ae2cc",
        E,
        P,
    ):
        raise ValueError("incompatible compressed-set call")
    if (
        int(field["modulus_hex"], 16),
        field["rr_top"],
        int(field["rr_hex"], 16),
        int(field["n0_hex"], 16),
    ) != (P, 6, (1 << 768) % P, (-pow(P, -1, 1 << 64)) % (1 << 64)):
        raise ValueError("incompatible dynamic Montgomery setup")
    return results


def tools(args, receipts):
    names = ("clang", "lld", "qemu")
    paths = {name: Path(shutil.which(str(getattr(args, name)))).resolve() for name in names}
    paths.update(
        {name: args.verus.parent / name for name in ("verus", "z3", "vstd.vir", "rust_verify")}
    )
    paths["triton"] = Path(triton.__file__).resolve()
    for lib in paths["triton"].with_name("triton_library.libs").iterdir():
        if lib.is_file():
            paths[lib.name] = lib
    hashes = {name: digest(path) for name, path in paths.items()}
    if hashes != receipts["client-p384-compressed-set"]["tools_sha256"]:
        raise ValueError("different solver, toolchain or native runner")
    hashes["capstone"] = digest(capstone._cs._name)
    if hashes["capstone"] != receipts["client-p384-wide-remainder"]["decoder_library_sha256"]:
        raise ValueError("different Capstone decoder")
    return hashes


def symbols(data, receipts):
    elf = replay.old.proof.native.elf
    rows = elf._symbol_locations(data)
    result = {}
    for name in sorted(set(NATIVE) | set(power_vectors.GUEST)):
        (row,) = [r for r in rows if r["symbol"] == name]
        address, size = row["address"], row["size"]
        sha = hashlib.sha256(elf._linked_data(data, address, size, 5)).hexdigest()
        for prior in receipts.values():
            record = prior.get("linked_symbols", {}).get(name)
            if isinstance(record, dict) and "sha256" in record:
                expected = record["sha256"]
            elif isinstance(record, list) and len(record) == 3:
                expected = record[2]
            else:
                continue
            if sha != expected:
                raise ValueError("different native predecessor body " + name)
        result[name] = dict(symbol=name, pc=hex(address), bytes=size, sha256=sha)
    if result["BN_set_word"]["pc"] != hex(SET_WORD):
        raise ValueError("different word materialization entry")
    return result


def verus(work, exe):
    source = (HERE / "relation.rs").read_text()

    def verify(article):
        (work / "relation.rs").write_text(article)
        proc = subprocess.run(
            [
                exe,
                "--no-cheating",
                "--rlimit",
                "50",
                "--num-threads",
                "1",
                "--triggers-mode",
                "silent",
                "--crate-type",
                "lib",
                "relation.rs",
            ],
            cwd=work,
            text=True,
            capture_output=True,
            timeout=90,
        )
        return proc.returncode, proc.stdout + proc.stderr

    rc, log = verify(source)
    positive = re.search(r"verification results:: (\d+) verified, 0 errors", log)
    if rc or not positive:
        raise ValueError(log)
    rejected = []
    for name, a, b in [
        (
            "lose the raw factor from the spill exponent",
            "encoded(base, i + j, radix, modulus)",
            "encoded(base, i, radix, modulus)",
        ),
        (
            "certify the opposite overflow decision",
            "(power(base, exponent) >= 18446744073709551616int) ==",
            "(power(base, exponent) < 18446744073709551616int) ==",
        ),
    ]:
        if source.count(a) != 1:
            raise ValueError("ambiguous semantic control " + name)
        rc, log = verify(source.replace(a, b))
        if (
            not rc
            or "error: postcondition not satisfied" not in log
            or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", log)
            or re.search("timed out|resource limit|error\\[E", log, re.I)
        ):
            raise ValueError(f"unrelated verifier result for {name}: {log}")
        rejected.append(name)
    return dict(positive=int(positive[1]), rejected=rejected)


def child(script, *args):
    command = [sys.executable, "-B", HERE / (script + ".py"), *args]
    proc = subprocess.run(command, capture_output=True, text=True, timeout=300)
    if proc.returncode:
        raise ValueError(f"{script} failed: {proc.stderr}")
    return json.loads(proc.stdout)


def run(args, work):
    if not __debug__ or digest(args.client) != CLIENT:
        raise ValueError("run with assertions on the selected client")
    receipts = parents()
    versions = tools(args, receipts)
    syms = symbols(args.client.read_bytes(), receipts)
    solver = args.verus.with_name("z3")
    formal = verus(work, args.verus)
    field_origin = child("field_origin", args.client)
    dispatch = child("routes", args.client)
    fixed = child("fixed", args.client)
    regular = child("sliding", args.client, solver)
    intervals = child("word_scan", args.client)
    wide = child("spill", args.client, solver)
    ctr = child("controls", args.client, solver)
    derived = receipts["client-p384-field-inversion"]["field_hol_theorems"]
    hol = [
        "FIELD_POWER_BOUND",
        "FIELD_POWER_ONE",
        "FIELD_POWER_STEP",
        "FIELD_POWER_DECODE",
        "FIELD_POWER_ZERO",
    ]
    if not set(hol) <= set(derived):
        raise ValueError("power-tag arithmetic article mismatch")
    arm = work / "arm"
    arm.mkdir()
    native = power_vectors.run(arm, args.client, args.clang, args.lld, args.qemu, syms, intervals)
    own = [p for p in HERE.iterdir() if p.suffix in {".py", ".rs", ".md", ".c"}]
    return dict(
        schema=1,
        source_revision=REV,
        client_sha256=CLIENT,
        parents_sha256={
            str((HERE.parent / k / "evidence.json").relative_to(ROOT)): v for k, v in PINS.items()
        },
        inputs_sha256={str(p.relative_to(ROOT)): digest(p) for p in own},
        tools_sha256=versions,
        linked_symbols=syms,
        field_prime=hex(P),
        sqrt_exponent=hex(E),
        call="0x3ae2cc",
        verified_hol_interfaces=hol,
        field_context_origin=field_origin,
        flag_dispatch_and_word_abi=dispatch,
        fixed_window=fixed,
        mont_dispatch_and_sliding_window=regular,
        word_intervals=intervals,
        seven_word_field_spill=wide,
        strict_verus=formal,
        native_controls=ctr,
        original_elf_vectors=native,
        scope=dict(
            reached_base_min=2,
            reached_base_max=hex(P - 1),
            normalized_input_widths=list(range(1, 7)),
            distinct_output=True,
            pooled_base_exponent_ct_bits_clear=True,
            all_generic_flag_bits_covered=True,
            zero_one_shortcuts_in_parent=True,
            successful_storage_and_helper_framing_required=True,
            ordinary_selected_field_context_required=True,
            concludes_modular_power=True,
        ),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    parser.add_argument(
        "--verus", type=Path, default=os.getenv("ZDR_VERUS"), required=not os.getenv("ZDR_VERUS")
    )
    for name in ("clang", "lld", "qemu"):
        parser.add_argument("--" + name, required=True)
    parser.add_argument("--tmpdir", type=Path, default=None)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    args.client = args.client.resolve()
    args.verus = args.verus.resolve()
    with tempfile.TemporaryDirectory(prefix="p384-sqrt-power-", dir=args.tmpdir) as scratch:
        receipt = run(args, Path(scratch))
    rendered = json.dumps(receipt, sort_keys=True, indent=2) + "\n"
    if args.check:
        if rendered != (HERE / "evidence.json").read_text():
            raise ValueError("different P-384 square-root exponent receipt")
        print("matched P-384 square-root exponent receipt")
    else:
        print(rendered, end="")


if __name__ == "__main__":
    main()
