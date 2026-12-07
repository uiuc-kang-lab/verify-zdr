#!/usr/bin/env python3
"""Check the retired decoder storage footprint at native cleanup on both qualified images."""
import argparse
import importlib.metadata
import json
from pathlib import Path
import struct
import subprocess

import capstone

from boundaries import owner_routes, rank
from classes import enumerate_pages
from machine import REGIONS, decode, digest, footprint, max_depth, part, require, sequence
from origins import defined_inputs, restored_abi

HERE = Path(__file__).resolve().parent
PARENTS = {
    "proof/retired-decoder-response-write/evidence.json": "048d6cd2c4d834b075fe3d6f915eba290e6805d1489e06d2b232e743d5bb8668",
    "proof/application-lifetime-refinement/evidence.json": "ecc4a76a9845c1041669ad49457c2209ff76459df1efed77bc656081005066da",
    "proof/model-decoder/kv-lifetime-evidence.json": "d77332393137037dd2162d143efe792f6e28eba4df1fea56eb4747eb9d89c9d5",
    "proof/model-decoder/large-zero-evidence.json": "bd283374906c9be5985512dd377e5b6bc6bb156a1c21ee6ef70983142a771e84",
}
ARTICLES = ("check.py", "boundaries.py", "classes.py", "machine.py", "origins.py")


def symbolic(z3, span, depth):
    lo, hi = span
    def solve(label, declarations, hypotheses, counterexample, expected="unsat"):
        query = f"(set-logic ALL)\n{declarations}\n(assert {hypotheses})\n(check-sat)\n"
        query += f"(assert {counterexample})\n(check-sat)\n"
        result = subprocess.run([z3, "-in"], input=query, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, check=True, text=True)
        require(result.stdout.split() == ["sat", expected] and not result.stderr,
                "solver obligation " + label)
        return label
    integers = lambda names: "\n".join(f"(declare-const {v} Int)" for v in names.split())
    # Byte equality across any store follows by array extensionality and induction;
    # the native graph classifies the stack depth on all loops and calls.
    memory = integers("s k w") + "\n(declare-const before (Array Int (_ BitVec 8)))\n" + \
        "(declare-const byte (_ BitVec 8))"
    tracked = f"(and (<= (+ s {lo}) k) (< k (+ s {hi})))"
    unchanged = "(distinct (select (store before w byte) k) (select before k))"
    queries = [
        solve("direct_stack_store_preserves_arbitrary_byte", memory,
              f"(and {tracked} (<= (- s {depth}) w))", unchanged),
        solve("disjoint_live_owner_store_preserves_arbitrary_byte", memory,
              f"(and {tracked} (or (< w (+ s {lo})) (<= (+ s {hi}) w)))", unchanged),
        solve("one_recursive_frame_decreases_remaining_rank", integers("rank parent"),
              "(and (<= 0 rank) (< rank parent) (<= parent 48))",
              "(not (and (<= 1 (- 49 parent)) (< (- 49 parent) (- 49 rank))))"),
        solve("nested_child_is_physically_smaller", integers("child outer count"),
              "(and (< 0 child) (<= 1 count) (<= (+ 16 (* count child)) outer))",
              "(>= child outer)"),
        solve("unconstrained_reset_entry_admits_two_byte_values", integers("a b"),
              "(and (<= 0 a) (< a 256) (<= 0 b) (< b 256))",
              "(and (= a 0) (= b 1))", "sat"),
    ]
    return queries


def negatives(code, starts, table, image):
    """Mutate decoded proof inputs in memory, leaving binaries and other receipts intact."""
    def reject(name, action, expected):
        try:
            action()
        except ValueError as error:
            require(str(error) == expected, name + " failed at a different check: " + str(error))
            return name
        raise ValueError("accepted negative control " + name)

    def replace(name, pc, word):
        copy = dict(code[name])
        copy.update(decode(struct.pack("<I", word), pc))
        return copy

    def repack(pc, word):
        out = bytearray(image)
        pos = struct.unpack_from("<Q", image, 32)[0]
        width, count = struct.unpack_from("<HH", image, 54)
        for i in range(count):
            typ, flag, off, va, _, n, _, _ = struct.unpack_from("<IIQQQQQQ", image, pos + i*width)
            if typ == 1 and flag == 5 and va <= pc < va+n:
                struct.pack_into("<I", out, off + pc - va, word)
                return bytes(out)
        raise ValueError("unmapped control")

    wrong_table = list(table)
    wrong_table[12] = wrong_table[11]
    branch = struct.unpack("<I", part(image, 0xB0D380, 4))[0]
    wrong_path = repack(0xB0D380, branch ^ (1 << 24))
    restore = struct.unpack("<I", part(image, 0xB87398, 4))[0]
    wrong_lr = replace("group", 0xB87398, (restore & ~(31 << 10)) | (19 << 10))
    return [
        reject("reversed_service_result", lambda: owner_routes(wrong_path), "session route"),
        reject("unrestored_recursive_frame", lambda: footprint(
            "group", replace("group", 0xB87398, 0xD503201F), starts), "failed ABI stack restore"),
        reject("allocator_exports_stack_as_object", lambda: footprint(
            "group", replace("group", 0xB86F14, 0x910003F3), starts), "escaped stack address"),
        reject("missing_recursion_parent_lookup", lambda: rank(
            replace("group", 0xB8725C, 0xD503201F), starts, table), "parent metadata lookup"),
        reject("discarded_map_length_guard", lambda: rank(
            replace("group", 0xB870DC, 0xD503201F), starts, table), "map-length guard"),
        reject("wrong_native_parent_size_decision", lambda: enumerate_pages(
            repack(0xB8812C, 0x2A1F03E0), table), "wrong parent class"),
        reject("restored_wrong_return_register", lambda: restored_abi(
            "group", wrong_lr, starts), "unrestored call ABI in group"),
        reject("unordered_physical_size_classes", lambda: rank(
            code["group"], starts, wrong_table), "size-class ordering"),
    ]


def certify(role, image, parents, z3):
    h = digest(image)
    io, teardown, kv, zero = parents
    old = io["images"][role]
    worker = next(x for x in teardown["images"] if x["elf_sha256"] == h)
    require(h == old["elf_sha256"] == kv["both_images"][role]["fixture"]["elf_sha256"]
            and any(x["elf_sha256"] == h for x in zero["service_profiles"]), "image mismatch")
    require(old["retired_interval_worker_sp"] == [-8840, -672] and
            old["cutpoints"]["digest_match"] == "0xb05da4" and
            old["cutpoints"]["digest_mismatch"] == "0xb05de8" and
            old["cutpoints"]["write_or_read_error"] == "0xb05d38" and
            old["zero_bytes_preserved"] == 88, "wrong predecessor interval or decision")
    require(worker["workspace"] == kv["workspace"] and worker["reset"] == kv["reset"]
            and worker["workspace"]["deallocator_calls"] == 7 and
            worker["all_protocol_returns"]["return_pc"] == "0xb05bac",
            "wrong native cleanup contract")
    starts = {p: n for n, (p, _) in REGIONS.items()}
    raw = {n: part(image, p, size) for n, (p, size) in REGIONS.items()}
    code = {n: decode(data, REGIONS[n][0]) for n, data in raw.items()}
    for n, field in (("reset", "decoder_reset"), ("drop", "workspace_drop"), ("clear", "memset")):
        require(digest(raw[n]) == worker["symbols"][field], "different parent owner code")
    require(digest(raw["clear"]) == zero["memset_sha256"], "different bulk zero implementation")
    regions = {n: footprint(n, body, starts) for n, body in code.items()}
    for name, effect in regions.items():
        effect["indirect_stores_with_bound_inputs"] = defined_inputs(name, code[name], starts, effect)
        effect["abi_restored_normal_exits"] = restored_abi(name, code[name], starts)
    tbl = struct.unpack("<48H", part(image, 0xAD8F58, 96, 4))
    groups = rank(code["group"], starts, tbl)
    pages = enumerate_pages(image, tbl)
    for row in pages.values():
        row["stack_depth_bound"] = max_depth(regions, "drop", row["maximum_group_frames"])
    depth = max(max_depth(regions, entry, groups["max_simultaneous_group_frames"])
                for entry in ("reset", "drop"))
    span = [v - 0x880 for v in old["retired_interval_worker_sp"]]
    require(span == [-11016, -2848] and depth == 1648, "bad translated depth")
    require(regions["drop"]["calls"][-1][1:] == ("dealloc", 0) and
            len(regions["drop"]["calls"]) == 7 and regions["group"]["direct_min"] == -32,
            "workspace deallocation graph")
    svc = {"lock": [0xB8DA08, 0xB8DA24], "unlock": [0xB8DA94, 0xB8DAA8],
           "wait": [0xB8DD04, 0xB8DD18], "unmap": [0xB8995C]}
    require(all(data["syscalls"] == svc.get(n, []) for n, data in regions.items()),
            "unclassified kernel interface")
    for n, pc, regval in (("lock", 0xB8D9FC, "mov x8, #0x62"),
                          ("unlock", 0xB8DA88, "mov x8, #0x62"),
                          ("wait", 0xB8DCF8, "mov x8, #0x62"),
                          ("unmap", 0xB89958, "mov x8, #0xd7")):
        sequence(code[n], pc, [regval], "syscall selector")
    return {"elf_sha256": h, "arms": owner_routes(image), "allocator_rank": groups,
            "nested_allocator_pages": pages, "stack_depth_bound": depth,
            "retired_session_sp_interval": span, "preserved_reset_entry_bytes": span[1]-span[0],
            "stack_clearance_bytes": -span[1] - depth,
            "receipt_to_first_provider_lookup": {"before_pc": "0xb06398",
                "deepest_byte_below_protocol_sp": 80, "snapshot_preserved_bytes": 8168,
                "previous_zero_bytes": 88},
            "additional_zero_bytes": 0, "regions": regions,
            "code_sha256": {n: digest(data) for n, data in raw.items()},
            "symbolic_results": symbolic(z3, span, depth),
            "semantic_controls": negatives(code, starts, tbl, image)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("original", type=Path)
    p.add_argument("framed", type=Path)
    p.add_argument("--source-root", type=Path, default=HERE.parents[1])
    p.add_argument("--z3", default="z3")
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    version = subprocess.check_output([args.z3, "--version"], text=True).strip()
    tools = {"capstone": capstone.__version__, "z3": version,
             "triton": importlib.metadata.version("triton-library")}
    require(tools["triton"] == "1.0.0rc4" and tools["capstone"] == "5.0.6"
            and version.startswith("Z3 version 4.16.0 "), "toolchain mismatch")
    parents = []
    for name, pin in PARENTS.items():
        data = (args.source_root / name).read_bytes()
        require(digest(data) == pin, "wrong parent " + name)
        parents.append(json.loads(data))
    result = {"schema": 1, "parents_sha256": PARENTS, "tools": tools,
              "article_sha256": {n: digest((HERE/n).read_bytes()) for n in ARTICLES},
              "images": {role: certify(role, path.read_bytes(), parents, args.z3)
                         for role, path in [("original", args.original), ("framed", args.framed)]},
              "scope": {"ordinary_native_returns": True, "typed_allocator_arena_required": True,
                        "nested_group_geometry_required": True, "external_kernel_memory_semantics": True,
                        "receipt_bytes_identified_through_entire_teardown": False,
                        "includes_close_or_platform_disposal": False, "physical_erasure": False}}
    data = json.dumps(result, sort_keys=True, indent=2) + "\n"
    dest = HERE / "evidence.json"
    if args.write:
        dest.write_text(data)
    else:
        require(data == dest.read_text(), "canonical receipt differs")
    print("Both image profiles preserve the 8,168-byte reset-entry snapshot to connected-close entry.")


if __name__ == "__main__":
    main()
