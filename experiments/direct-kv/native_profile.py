"""Compare each previously checked numerical symbol and its PC-relative references."""

import hashlib
import json
import re
import struct
from capstone import CS_GRP_CALL, CS_GRP_JUMP
from capstone.arm64 import ARM64_OP_IMM

from check_decoder import HERE, integration
from check_primitive_vectors import loads
from kv_lifetime_machine import decoded


def canonical(name):
    return re.sub(r"Cs[0-9A-Za-z]+_", "Cs_", name)


def symbol_at(table, pc):
    return {
        (canonical(s["symbol"]), pc - s["address"])
        for s in table
        if s["address"] <= pc < s["address"] + s["size"]
    }


def catalog(data, old):
    table, _ = integration.native.elf.machine.symbols(data)
    hits = [s for s in table if canonical(s["symbol"]) == canonical(old["symbol"])]
    if len(hits) != 1:
        raise ValueError(f"missing or ambiguous {old['symbol']}")
    s = hits[0]
    pc = s["address"]
    n = s["size"]
    code = integration.native.elf._linked_data(data, pc, n, 5)
    entry = {
        "symbol": s["symbol"],
        "pc": hex(pc),
        "bytes": n,
        "sha256": hashlib.sha256(code).hexdigest(),
    }
    alias = sorted(
        t["symbol"] for t in table if t["address"] == pc and t["symbol"] != s["symbol"]
    )
    if alias:
        entry["aliases"] = alias
    return table, entry, code


def relative(code, entry):
    items = {}
    for i in decoded(code, entry).values():
        args = i.operands
        if i.group(CS_GRP_CALL) or i.group(CS_GRP_JUMP):
            if args[-1].type == ARM64_OP_IMM:
                items[i.address - entry] = (i.mnemonic, "branch", args[-1].imm)
            else:
                items[i.address - entry] = (i.mnemonic, "indirect", None)
        elif i.mnemonic in ("adr", "adrp") or (
            i.mnemonic in ("ldr", "ldrsw", "prfm")
            and len(args) > 1
            and args[1].type == ARM64_OP_IMM
        ):
            items[i.address - entry] = (i.mnemonic, "data", args[1].imm)
    return items


def location(data, address):
    def at(ptr, size):
        values = [
            blob[ptr - a : ptr - a + size]
            for a, _, blob, _ in loads(data)
            if a <= ptr and ptr + size <= a + len(blob)
        ]
        if len(values) != 1:
            raise ValueError("Rust panic location outside loaded image")
        return values[0]

    fileptr, length, line, column = struct.unpack("<QQII", at(address, 24))
    if not 0 < length <= 1024:
        raise ValueError("invalid Rust panic file name")
    return at(fileptr, length).decode("utf8"), line, column


def compare(elf_old, elf_new):
    old_data, new_data = elf_old.read_bytes(), elf_new.read_bytes()
    manifests = {}
    for file in (
        "embedding",
        "matvec",
        "attention",
        "norm-call",
        "norm-sqrt",
        "kv-lifetime",
    ):
        manifests.update(json.loads((HERE / (file + "-layout.json")).read_text()))
    manifests.update(json.loads((HERE / "layout.json").read_text()))
    manifests.update(json.loads(integration.LAYOUT.read_text()))
    results = {}
    for name in (
        "embedding",
        "norm",
        "sqrtf",
        "matvec",
        "silu",
        "attention",
        "memcpy",
        "memset",
        "decoder",
        "decoder_reset",
        "model_step",
    ):
        layout = manifests[name]
        a, old, x = catalog(old_data, layout)
        b, new, y = catalog(new_data, layout)
        if old["sha256"] != layout["sha256"] or old["pc"] != layout["pc"]:
            raise ValueError(f"wrong reference {name}")
        pc, pc2 = int(old["pc"], 16), int(new["pc"], 16)
        summary = {"old": old, "candidate": new, "identical_text": x == y}
        results[name] = summary
        if len(x) != len(y):
            summary["comparison"] = "different size; independent native proof required"
            continue
        rx, ry = relative(x, pc), relative(y, pc2)
        data_refs = []
        unresolved = []
        matched = 0
        indirect = 0
        for k in sorted(rx.keys() | ry.keys()):
            ax, ay = rx.get(k), ry.get(k)
            if not ax or not ay or ax[:2] != ay[:2]:
                unresolved.append(k)
                continue
            if ax[1] == "indirect":
                indirect += 1
            elif ax[1] == "data":
                data_refs.append(
                    {
                        "offset": k,
                        "operation": ax[0],
                        "old": hex(ax[2]),
                        "new": hex(ay[2]),
                    }
                )
            else:
                if (
                    pc <= ax[2] < pc + len(x)
                    and pc2 <= ay[2] < pc2 + len(y)
                    and ax[2] - pc == ay[2] - pc2
                ):
                    matched += 1
                elif symbol_at(a, ax[2]) & symbol_at(b, ay[2]):
                    matched += 1
                else:
                    unresolved.append(k)
        diff = [i for i in range(0, len(x), 4) if x[i : i + 4] != y[i : i + 4]]
        if name in ("embedding", "matvec", "silu"):
            # Every changed instruction is a direct branch or an ADR. Check the
            # logical target and the dereferenced Rust location, even when its
            # build-directory prefix moved between the two executable images.
            if unresolved or not set(diff) <= rx.keys():
                raise ValueError("changed nonreference instruction")
            for n in diff:
                op = rx[n][0]
                masks = {"adr": (3 << 29) | (0x7FFFF << 5), "bl": (1 << 26) - 1}
                left_word = struct.unpack_from("<I", x, n)[0]
                right_word = struct.unpack_from("<I", y, n)[0]
                if op not in masks or (left_word ^ right_word) & ~masks[op]:
                    raise ValueError("changed opcode or register at numerical site")
            for q in data_refs:
                n = q["offset"]
                left, right = (
                    location(old_data, int(q["old"], 16)),
                    location(new_data, int(q["new"], 16)),
                )
                source = "src/transformer.rs" if name == "silu" else "src/weights.rs"
                if not (
                    left[0].endswith("/" + source)
                    and right[0].endswith("/" + source)
                    and left[1:] == right[1:]
                ):
                    raise ValueError("changed source location")
                q["file"] = source
                q["line"] = left[1]
                q["column"] = left[2]
                if rx[n][0] != "adr" or ry[n][0] != "adr":
                    raise ValueError("unmatched relocation")
            summary["all_changed_words_are_references"] = True
        summary.update(
            {
                "differing_instruction_offsets": diff,
                "same_direct_target_symbols_or_local_offsets": matched,
                "indirect_calls_or_jumps": indirect,
                "data_reference_instructions": data_refs,
                "unmatched_control_or_reference_offsets": unresolved,
            }
        )
    # Bind the full source table into a uniquely selected mapped read-only segment.
    from check_heads import source_table

    table = source_table()
    where = []
    for data in (old_data, new_data):
        hits = []
        for address, flags, blob, _ in loads(data):
            if flags != 4:
                continue
            pos = blob.find(table)
            if pos >= 0:
                if blob.find(table, pos + 1) >= 0:
                    raise ValueError("duplicate rotary table")
                hits.append(hex(address + pos))
        if len(hits) != 1:
            raise ValueError("missing or ambiguous rotary table")
        where.append(hits[0])
    return {
        "images": [hashlib.sha256(x).hexdigest() for x in (old_data, new_data)],
        "symbols": results,
        "rotary_table": {
            "bytes": len(table),
            "sha256": hashlib.sha256(table).hexdigest(),
            "mapped_read_only_addresses": where,
        },
    }
