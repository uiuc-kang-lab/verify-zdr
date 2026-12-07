#!/usr/bin/env python3
"""Offline AArch64 footprint check of response writing and the worker's receipt decision."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy
import struct
import subprocess

import capstone
from capstone import Cs, CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN
from errors import errors
from footprints import footprints, small_leaf
from routes import expect, need, sequence, traverse

HERE = Path(__file__).resolve().parent
PARENT = {
    "proof/retired-decoder-boundary/evidence.json": "eee1a521bf78279fdcf3c146a0a7f7535cc5f79e64fc7fc245f08f9a2ca8e035",
    "proof/model-decoder/accepted-request-evidence.json": "096453ae6bbce6ec342ece31d189edbb659c1d11e7c627ea10a56cadab896ab9",
    "proof/model-decoder/response-frame-evidence.json": "1b13f95ea3a9165e6170e6e20d34285c2bfa49b545ba166ce2b8f5c3d928843d",
    "proof/model-decoder/service_receipt_evidence.json": "29ac74ba5b2b616deb1e8693868eb4866f9eba6dee4ec11ca8d217d4fa4e5da5",
    "proof/model-decoder/response_digest_evidence.json": "924e20a68823777872e8d881a3bdb5b458c4996539fb43ce633e935b803edb55",
}
PHASES = {
    "write": "write_frame",
    "read": "read_frame",
    "digest": "sha256",
    "compare": "compare_32_bytes",
}


def sha(b):
    return hashlib.sha256(b).hexdigest()


def decode(b, p):
    dis = Cs(CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN)
    dis.detail = True
    result = {i.address - p: i for i in dis.disasm(b, p)}
    need(len(result) * 4 == len(b), "undecoded instruction")
    return result


def worker(c):
    sequence(
        c,
        "worker",
        0x28,
        ["bl #0xb06554", "mov w8, #0xff", "bics wzr, w8, w0", "b.eq #0xb05d50"],
    )
    sequence(c, "worker", 0, ["ldrb w0, [sp, #0x449]", "b #0xb05d38"])
    sequence(
        c,
        "worker",
        0x50,
        [
            "movi v0.2d, #0000000000000000",
            "ldr x1, [sp, #0x138]",
            "add x0, sp, #0x448",
            "sub x2, x29, #0x30",
            "mov w3, #0x20",
            "mov w4, #0x20",
            "stp q0, q0, [x29, #-0x30]",
            "bl #0xb06440",
            "ldrb w8, [sp, #0x448]",
            "cbnz w8, #0xb05d00",
            "ldr x19, [sp, #0x450]",
            "add x0, sp, #0x448",
            "mov x1, x23",
            "mov x2, x24",
            "bl #0xb07e10",
            "cmp x19, #0x20",
            "b.ne #0xb05de8",
            "sub x0, x29, #0x30",
            "add x1, sp, #0x448",
            "bl #0xb07f74",
            "tbz w0, #0, #0xb05de8",
        ],
    )
    expect(c, "worker", 0xE8, "mov w0, #4")
    expect(c, "worker", 0xEC, "b #0xb05d38")


def solver(solver_path, suffix, deep):
    lo, hi = suffix
    # z is entirely unconstrained initially. One step preserving z composes
    # by induction over any finite (including retrying) path.
    terms = {
        "direct_store": f"(>= start {deep})",
        "receipt_kernel_header": "(and (<= 0 i) (<= i 4) (<= 0 count) (<= count (- 4 i)) (= start (+ -84 i)) (= end (+ start count)))",
        "receipt_kernel_body": "(and (<= 0 i) (<= i limit) (<= limit 32) (<= 0 count) (<= count (- limit i)) (= start (+ 2032 i)) (= end (+ start count)))",
        "two_socket_result_slots": "(or (and (>= start -128) (<= end -112)) (and (>= start -112) (<= end -96)))",
        "worker_receipt_digest_or_frame_result": "(or (and (>= start 1096) (<= end 1128)) (and (>= start 2032) (<= end 2064)))",
        "sha_copy_or_padding": "(and (>= start -352) (<= end 0))",
        "external_tls_or_global": f"(or (<= end {lo}) (>= start {hi}))",
    }
    goals = {
        n: f"(=> (and old_region {d}) (= old_byte next_byte))" for n, d in terms.items()
    }
    goals["no_normal_successor_changes_arbitrary_old_byte"] = (
        f"(=> (and old_region (or {' '.join(terms.values())})) (= next_byte old_byte))"
    )
    goals["previous_zero_is_still_zero"] = (
        f"(=> (and old_region (= old_byte #x00) (or {' '.join(terms.values())})) (= next_byte #x00))"
    )
    goals["immediate_os_error_tag"] = (
        "(= (bvand (bvor (bvshl packed #x0000000000000020) #x0000000000000002) #x0000000000000003) #x0000000000000002)"
    )
    pre = f"""(set-logic ALL)
    (declare-const z Int)(declare-const start Int)(declare-const end Int)
    (declare-const i Int)(declare-const count Int)(declare-const limit Int)
    (declare-const old_byte (_ BitVec 8))(declare-const value (_ BitVec 8))(declare-const packed (_ BitVec 64))
    (define-fun old_region () Bool (and (<= {lo} z) (< z {hi})))
    (define-fun next_byte () (_ BitVec 8) (ite (and (<= start z) (< z end)) value old_byte))
    """
    queries = pre + "".join(
        f"(push)(assert (not {g}))(check-sat)(pop)\n" for g in goals.values()
    )
    # Without destination separation an alias is possible; an unconstrained
    # uncredited byte need never become zero. Neither SAT example is executed.
    witnesses = {
        "alias_without_separation": "(and old_region (= z start) (< z end) (distinct next_byte old_byte))",
        "unchanged_uncredited_byte": f"(and old_region (= z {lo}) (= old_byte #xff) (>= start {deep}) (= next_byte #xff))",
    }
    queries += "".join(
        f"(push)(assert {condition})(check-sat)(pop)\n"
        for condition in witnesses.values()
    )
    p = subprocess.run(
        [str(solver_path), "-in"],
        input=queries,
        text=True,
        capture_output=True,
        check=True,
    )
    need(
        p.stdout.split() == ["unsat"] * len(goals) + ["sat"] * len(witnesses),
        "unexpected solver answer",
    )
    return {
        "unsat_negations": list(goals),
        "sat_scope_controls": list(witnesses),
        "smtlib_sha256": sha(queries.encode()),
    }


def controls(c, raw, pc, data, allowed, edges, suffix):
    def mutant(name, k, replacement):
        b = raw[name]
        return {
            **c,
            name: decode(b[:k] + struct.pack("<I", replacement) + b[k + 4 :], pc[name]),
        }

    def changed_table(adr, n, flag):
        return struct.pack("<Q", 0xB0F620) if adr == 0xBAC298 else data(adr, n, flag)

    cases = [
        (
            "os_error_alternate_tag",
            lambda: errors(mutant("make_error", 0x1C, 0x52800028), data),
            "expected mov w8, #2",
        ),
        (
            "different_error_callback",
            lambda: errors(c, changed_table),
            "unbound OS error-kind dispatch",
        ),
        (
            "redirect_receive_syscall",
            lambda: footprints(
                mutant(
                    "recvfrom", 0x2C, int.from_bytes(raw["sendto"][0x2C:0x30], "little")
                )
            ),
            "expected mov x0, #0xcf",
        ),
        (
            "write_to_saved_hash_pointer",
            lambda: footprints(mutant("compress", 0x38, 0xF90003E8)),
            "SHA state-pointer slot overwritten",
        ),
        (
            "deeper_hash_private_frame",
            lambda: traverse(
                mutant("compress", 0, 0xD10A03FF),
                pc,
                "digest",
                edges,
                allowed,
                suffix[1],
            ),
            "direct stack store overlaps retired suffix",
        ),
        (
            "copy_one_byte_beyond_end",
            lambda: small_leaf(mutant("copy", 0x84, 0x390000AA), "copy", 1),
            "short memory leaf exceeds",
        ),
        (
            "shift_worker_receipt_destination",
            lambda: worker(mutant("worker", 0x5C, 0xD100E3A2)),
            "expected sub x2, x29, #0x30",
        ),
    ]
    out = {}
    for label, fn, message in cases:
        try:
            fn()
        except ValueError as exc:
            need(message in str(exc), f"{label} failed for a different reason: {exc}")
        else:
            raise ValueError(f"accepted incorrect {label}")
        out[label] = message
    return out


def certify(image, role, layout, segments, parents, z3):
    h = sha(image)
    base, read_parent, write_parent, receipt, digest = parents
    original = base["images"][role]
    prior = original["response_write_entry"]
    need(
        h
        == original["elf_sha256"]
        == write_parent["images"][role]["elf_sha256"]
        == receipt["images"][role]["elf_sha256"]
        == digest["profiles"][role]["elf_sha256"]
        and any(x["elf_sha256"] == h for x in read_parent["images"]),
        "predecessor image mismatch",
    )
    regions = list(segments(image))

    def data(p, n, flag):
        hits = [
            b[p - base : p - base + n]
            for base, f, b in regions
            if f == flag and base <= p and p + n <= base + len(b)
        ]
        need(len(hits) == 1, "unmapped selected ELF span")
        return hits[0]

    pc = {n: int(p, 16) for n, (p, _) in layout.items()}
    raw = {n: data(pc[n], size, 5) for n, (_, size) in layout.items()}
    c = {n: decode(b, pc[n]) for n, b in raw.items()}
    need(
        prior["write_entry"] == hex(pc["write"])
        and prior["worker_write_bl_pc"] == "0xb05d28",
        "wrong inherited cut",
    )
    need(
        sha(raw["digest"]) == digest["profiles"][role]["entry_bytes_sha256"],
        "unbound all-length SHA state",
    )
    shift = prior["serve_frame_bytes"]
    suffix = [x - shift for x in original["retired_interval"]]
    need(
        suffix == [-8840, -672] and prior["zero_lower_bound"] == 88,
        "different retired interval",
    )
    worker(c)
    error_edges, err = errors(c, data)
    allowed, memory_leaf = footprints(c)
    paths = {n: traverse(c, pc, n, error_edges, allowed, suffix[1]) for n in PHASES}
    need(
        all(
            paths[n]["traps"] == [["asm", "0x24"], ["cp_c", "0xa0"]]
            for n in ("read", "write")
        ),
        "socket trap missing",
    )
    need(
        all(len(p["root_returns"]) > 0 for p in paths.values()),
        "missing ordinary native return",
    )
    lowest = min(p["lowest_direct_store"] for p in paths.values())
    cases = receipt["images"][role]["cases"]
    cutpoints = {
        "write_return": "0xb05d2c",
        "read_return": "0xb05d70",
        "digest_return": "0xb05d8c",
        "short_receipt": "0xb05de8",
        "digest_mismatch": "0xb05de8",
        "digest_match": "0xb05da4",
        "write_or_read_error": "0xb05d38",
    }
    expected = {
        "write_error": ["write"],
        "read_error": ["write", "read"],
        "short": ["write", "read", "digest"],
        "match": list(PHASES),
        "mismatch": list(PHASES),
    }
    need(
        all(
            cases[k]["events"] == [PHASES[n] for n in event]
            for k, event in expected.items()
        ),
        "wrong verdict composition",
    )
    return {
        "elf_sha256": h,
        "retired_interval_worker_sp": suffix,
        "retired_bytes_preserved": suffix[1] - suffix[0],
        "zero_bytes_preserved": prior["zero_lower_bound"],
        "additional_zero_bytes_credited": 0,
        "post_seal_overwritten_lower_bound": prior["written_lower_bound"],
        "cutpoints": cutpoints,
        "direct_store_clearance_bytes": lowest - suffix[1],
        "ordinary_error": err,
        "stacks": paths,
        "short_leaf_instruction_counts": memory_leaf,
        "symbolic_memory": solver(z3, suffix, lowest),
        "semantic_controls": controls(c, raw, pc, data, allowed, error_edges, suffix),
        "code_sha256": {n: sha(b) for n, b in raw.items()},
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("original", type=Path)
    p.add_argument("framed", type=Path)
    p.add_argument("--z3", default="z3")
    p.add_argument("--source-root", type=Path, default=HERE.parents[1])
    p.add_argument("--write", action="store_true")
    a = p.parse_args()
    root = a.source_root.resolve()
    need(capstone.__version__ == "5.0.6", "different Capstone")
    ver = subprocess.check_output([a.z3, "--version"], text=True).strip()
    need(ver.startswith("Z3 version 4.16.0 "), "different Z3")
    parent = []
    for name, h in PARENT.items():
        b = (root / name).read_bytes()
        need(sha(b) == h, "parent receipt changed: " + name)
        parent.append(json.loads(b))
    sites = root / "proof/native-client-record-sites/sites.py"
    segs = runpy.run_path(str(sites))["segments"]
    layout = json.loads((HERE / "layout.json").read_text())
    out = {
        n: certify(p.read_bytes(), n, layout, segs, parent, a.z3)
        for n, p in [("original", a.original), ("framed", a.framed)]
    }
    result = {
        "schema": 1,
        "parents_sha256": PARENT,
        "support_sha256": {
            "proof/native-client-record-sites/sites.py": sha(sites.read_bytes())
        },
        "article_sha256": {
            n: sha((HERE / n).read_bytes())
            for n in (
                "check.py",
                "routes.py",
                "errors.py",
                "footprints.py",
                "layout.json",
            )
        },
        "tools": {"capstone": capstone.__version__, "z3": ver},
        "images": out,
        "scope": {
            "ordinary_kernel_buffer_effects": True,
            "externally_separate_worker_stack_tls_and_global": True,
            "receipt_origin_authenticated_here": False,
            "physical_zeroization": False,
            "includes_nonlocal_cancellation_handler": False,
            "includes_postdecision_owner_teardown": False,
            "reads_live_process_data": False,
        },
    }
    dest = HERE / "evidence.json"
    if a.write:
        dest.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    else:
        need(json.loads(dest.read_text()) == result, "receipt and replay differ")
    print(
        "Both service ELFs preserve all 8,168 entry bytes, including 88 known zero bytes, through ordinary write/read errors and receipt acceptance/rejection."
    )


if __name__ == "__main__":
    main()
