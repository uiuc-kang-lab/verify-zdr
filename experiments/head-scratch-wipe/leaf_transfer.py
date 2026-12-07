"""Check normal instruction correspondence on the two fixed numerical images."""

import json
import struct
from pathlib import Path

# This import installs the paths for the pinned decoder proof modules.
from check_writes import HERE, local, require

# isort: split
from capstone.arm64 import ARM64_OP_REG
from native_profile import catalog, location, relative, symbol_at

NAMES = (
    "sqrtf",
    "memset",
    "embedding",
    "matvec",
    "silu",
    "norm",
    "attention",
    "publish",
)


def matches_word(x, y, mask):
    return x & mask == y & mask


def compare_body(name, old_data, new_data, old, new, x, y, tx, ty):
    require(len(x) == len(y), "different leaf size")
    pc, pc2 = int(old["pc"], 16), int(new["pc"], 16)
    a, b = relative(x, pc), relative(y, pc2)
    require(a.keys() == b.keys(), "different relative instruction sites")
    ix, iy = local(x, pc), local(y, pc2)
    ni = len(x) // 4
    cold = []
    arithmetic = []
    calls = []
    returns = []
    local_branches = 0
    for k in range(0, len(x), 4):
        i, j = ix[k], iy[k]
        w, v = struct.unpack_from("<I", x, k)[0], struct.unpack_from("<I", y, k)[0]
        # Corresponding link values may differ physically. They only appear
        # in paired stack frame saves, restores, calls and ordinary returns.
        if any(
            a.type == ARM64_OP_REG and i.reg_name(a.reg) in ("lr", "x30", "w30")
            for a in i.operands
        ):
            require(
                i.mnemonic in ("stp", "ldp") and i.op_str.startswith("x29, x30, [sp"),
                "link escapes to numeric computation",
            )
        if i.mnemonic == "ret":
            require(
                j.mnemonic == "ret" and not i.operands and not j.operands,
                "different link return",
            )
            returns.append(k)
        if k not in a:
            require(w == v, "different ordinary instruction")
            continue
        op, category, target = a[k]
        other, kind, target2 = b[k]
        require((op, category) == (other, kind), "changed relative instruction class")
        require(category in ("branch", "data"), "unproved indirect transfer")
        if category == "data":
            require(
                op == "adr" and matches_word(w, v, 0x9F00001F),
                "different diagnostic register/opcode",
            )
            z = k + 4
            while (
                z < len(x)
                and z not in a
                and ix[z].mnemonic not in ("ret", "br", "blr", "svc", "brk", "eret")
            ):
                require(x[z : z + 4] == y[z : z + 4], "changed panic argument transfer")
                z += 4
            require(
                z in a and a[z][0] == "bl", "relocated data reaches ordinary execution"
            )
            panic = symbol_at(tx, a[z][2]) & symbol_at(ty, b[z][2])
            require(
                any(
                    off == 0 and ("panic_bounds_check" in n or "slice_index_fail" in n)
                    for n, off in panic
                ),
                "address is not confined to failure",
            )
            ox, oy = location(old_data, target), location(new_data, target2)
            require(Path(ox[0]).name == Path(oy[0]).name, "wrong failure data class")
            cold.append(k)
        elif pc <= target < pc + len(x):
            require(
                w == v and target - pc == target2 - pc2,
                "changed normal local transition",
            )
            local_branches += 1
        else:
            require(
                op in ("b", "bl") and matches_word(w, v, 0xFC000000),
                "different external link operation",
            )
            m = symbol_at(tx, target) & symbol_at(ty, target2)
            require(
                m and all(delta == 0 for _, delta in m), "different linked destination"
            )
            require(len(m) == 1, "ambiguous linked callee")
            n = next(iter(m))[0]
            if "panic_bounds_check" in n or "slice_index_fail" in n:
                calls.append([k, "failure"])
            else:
                require(
                    n.endswith("4sqrt5sqrtf"),
                    f"unproved ordinary external callee {name} {k:#x} {n}",
                )
                arithmetic.append(k)
    require(returns, "normal return missing")
    return {
        "instruction_words": ni,
        "corresponding_local_transfers": local_branches,
        "ordinary_sqrt_edges": arithmetic,
        "failure_only_addresses": cold,
        "failure_calls": calls,
        "ret": returns,
    }


def bind_leaves(old_elf, new_elf):
    from hashlib import sha256

    before = json.loads((HERE / "evidence.json").read_text())["text_inventory"]
    new = json.loads((HERE / "layout.json").read_text())
    ox, ny = old_elf.read_bytes(), new_elf.read_bytes()
    require(
        sha256(ox).hexdigest() == before["previous_elf"]
        and sha256(ny).hexdigest() == new["sha256"],
        "different leaf images",
    )
    answers = {}
    bound = {}
    for name in NAMES:
        a = before["symbols"][name]["previous"]
        b = new["entries"][name]
        tx, old, x = catalog(ox, a)
        ty, new_e, y = catalog(ny, b)
        require(
            all(old[k] == a[k] and new_e[k] == b[k] for k in ("pc", "bytes", "sha256")),
            "different bound leaf",
        )
        answers[name] = compare_body(name, ox, ny, old, new_e, x, y, tx, ty)
        bound[name] = (old, new_e, x, y, tx, ty)
    return answers, bound
