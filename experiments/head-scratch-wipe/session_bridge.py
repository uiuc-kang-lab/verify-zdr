"""Check caller/callee control flow and stack depth after the last decoder step."""

import hashlib
from pathlib import Path

from check_writes import ROOT, expect, integration, local, require

# isort: split
from capstone.arm64 import ARM64_OP_MEM, ARM64_OP_REG
from kv_lifetime_machine import register
from native_profile import location, relative, symbol_at
from session_lifetime import frame_register


def transfer(name, x, y, oldpc, pc, old, new, t1, t2):
    """Correspondence for scoped historical chat, generation and text write contracts."""
    a, b = relative(x, oldpc), relative(y, pc)
    require(
        len(x) == len(y) and a.keys() == b.keys(), "different relative instruction map"
    )
    ix, iy = local(x, oldpc), local(y, pc)
    pairs = {}
    failures = []
    calls = []
    for k in range(0, len(x), 4):
        i, j = ix[k], iy[k]
        w = int.from_bytes(i.bytes, "little")
        v = int.from_bytes(j.bytes, "little")
        if any(
            arg.type == ARM64_OP_REG and i.reg_name(arg.reg) in ("lr", "x30", "w30")
            for arg in i.operands
        ):
            require(
                i.mnemonic in ("stp", "ldp") and i.op_str.startswith("x29, x30, [sp"),
                "relocated link used outside its saved frame",
            )
        if k in pairs:
            continue
        if k not in a:
            require(w == v, f"changed ordinary {name} instruction {k:#x}")
            continue
        op, kind, target = a[k]
        other, cat, dest = b[k]
        require((op, kind) == (other, cat), "changed control/data class")
        if kind == "branch":
            if oldpc <= target < oldpc + len(x):
                require(
                    w == v and target - oldpc == dest - pc, "changed local execution"
                )
            else:
                m = symbol_at(t1, target) & symbol_at(t2, dest)
                if name == "cp_c" and k == 0x50 and op == "bl":
                    # The hand-written syscall trampoline has no sized ELF
                    # symbol. The body and both cancellation destinations are
                    # checked explicitly; the normal path is store-free.
                    oldasm = integration.native.elf._linked_data(old, target, 48, 5)
                    newasm = integration.native.elf._linked_data(new, dest, 48, 5)
                    require(
                        oldasm[:44] == newasm[:44],
                        "different normal supervisor trampoline",
                    )
                else:
                    require(
                        m and all(delta == 0 for _, delta in m) and op in ("b", "bl"),
                        "different external call",
                    )
                calls.append(k)
        elif op == "adrp":
            # Only the indexed, bounded vocabulary tables can take this path.
            require(
                name == "token_push"
                and k in (0xA4, 0xE8)
                and (w & 0x9F00001F) == (v & 0x9F00001F),
                "different vocabulary-base register",
            )
            file, n = (
                ("offsets.bin", 4 * 151670) if k == 0xA4 else ("bytes.bin", 976309)
            )
            rx = ix[k + 4]
            ry = iy[k + 4]
            for adr, add in ((i, rx), (j, ry)):
                require(
                    add.mnemonic == "add"
                    and all(
                        register(add, z) == register(adr, adr.operands[0])
                        for z in add.operands[:2]
                    )
                    and not add.operands[2].shift.value,
                    "bad table base construction",
                )
            off1 = target + rx.operands[2].imm
            off2 = dest + ry.operands[2].imm
            want = (ROOT / "models/tokenizer" / file).read_bytes()
            require(
                len(want) == n
                and integration.native.elf._linked_data(old, off1, n, 4) == want
                and integration.native.elf._linked_data(new, off2, n, 4) == want,
                "different vocabulary table",
            )
            pairs[k + 4] = (
                file,
                hex(off1),
                hex(off2),
                hashlib.sha256(want).hexdigest(),
            )
        elif op == "adr":
            require(
                w & 0x9F00001F == v & 0x9F00001F, "different diagnostic destination"
            )
            z = k + 4
            while z not in a and z < len(x):
                require(
                    ix[z].mnemonic not in ("ret", "svc", "blr", "br")
                    and x[z : z + 4] == y[z : z + 4],
                    "unexpected reachable diagnostic path",
                )
                z += 4
            require(
                z in a and a[z][0] in ("bl", "b"), "diagnostic escapes failure block"
            )
            targets = symbol_at(t1, a[z][2]) & symbol_at(t2, b[z][2])
            require(
                any(
                    delta == 0 and ("panic" in n or "slice_index_fail" in n)
                    for n, delta in targets
                ),
                "diagnostic address participates in normal stores",
            )
            require(
                Path(location(old, target)[0]).name
                == Path(location(new, dest)[0]).name,
                "different bounds-failure provenance",
            )
            failures.append(k)
        else:
            raise ValueError(f"unqualified {name} position-dependent {op}")
    return {
        "instruction_words": len(x) // 4,
        "external_targets_checked": len(calls),
        "failure_only_addresses": failures,
        "vocabulary_tables": list(pairs.values()),
    }


def syscall_slice(raw, e):
    c = int(e["cp_c"]["pc"], 16)
    ins = local(raw["cp_c"], c)
    # The assembly trampoline lacks a sized symbol. Bind its entry through
    # the real wrapper BL and descend into a bounded ELF text range.
    require(ins[0x50].mnemonic == "bl", "different syscall trampoline")
    return ins[0x50].operands[0].imm


def graph(raw, e, blob):
    pcs = {n: int(v["pc"], 16) for n, v in e.items()}
    start, gen = pcs["model_step"], pcs["generate"]
    cp = syscall_slice(raw, e)
    asm = integration.native.elf._linked_data(blob, cp, 48, 5)
    code = {n: local(b, pcs[n]) for n, b in raw.items()}
    code["cp_asm"] = local(asm, cp)
    pcs["cp_asm"] = cp
    bypc = {p: n for n, p in pcs.items()}
    require(len(bypc) == len(pcs), "duplicate graph entries")
    table, _ = integration.native.elf.machine.symbols(blob)
    # Normal returns exclude musl asynchronous cancellation, panics and nonlocal
    # exits. Their branch sites are recorded and checked against linked symbols.
    i = code["cp_asm"]
    for k, v in {
        0: "ldr w0, [x0]",
        4: f"cbnz w0, #{hex(cp + 44)}",
        8: "mov x8, x1",
        12: "mov x0, x2",
        16: "mov x1, x3",
        20: "mov x2, x4",
        24: "mov x3, x5",
        28: "mov x4, x6",
        32: "mov x5, x7",
        36: "svc #0",
        40: "ret",
    }.items():
        expect(i, k, v)
    require(
        i[44].mnemonic == "b"
        and any(
            "cancel" in n and off == 0
            for n, off in symbol_at(table, i[44].operands[0].imm)
        ),
        "unidentified nonreturning thread-cancel edge",
    )
    # The documented syscall precondition is a normal ppoll on the one pollfd.
    # No kernel or asynchronous agent may write other owned stack addresses.
    for k, v in {
        0x14: "add x0, sp, #8",
        0x18: "mov w1, #1",
        0x1C: "mov w2, wzr",
        0x2C: f"bl #{hex(pcs['poll'])}",
    }.items():
        expect(code["cancel"], k, v)
    for k, v in {
        0x2C: "add x3, sp, #0x10",
        0x50: "mov x1, x0",
        0x54: "mov x6, #0",
        0x58: "mov x5, #8",
        0x5C: "mov x4, #0",
        0x60: "mov x0, #0x49",
        0x64: f"bl #{hex(pcs['cp'])}",
        0x68: f"bl #{hex(pcs['sysret'])}",
    }.items():
        expect(code["poll"], k, v)
    # On the non-unwinding path the one indirect userspace store in the
    # syscall wrappers is errno in TLS. The pollfd and timeout are the
    # private stack arguments to Linux ppoll, with nfds=1, sigmask=NULL.
    for k, v in {
        0x1E8: "sub x0, x29, #8",
        0x1EC: "mov w1, #1",
        0x1F0: "mov w2, wzr",
        0x200: f"bl #{hex(pcs['poll'])}",
    }.items():
        expect(code["generate"], k, v)
    for k, v in {
        0x24: f"bl #{hex(pcs['errno'])}",
        0x28: "mov x1, x0",
        0x34: "str w19, [x1]",
    }.items():
        expect(code["sysret"], k, v)
    for k, v in {0: "mrs x0, tpidr_el0", 4: "sub x0, x0, #0xa4", 8: "ret"}.items():
        expect(code["errno"], k, v)
    for n in ("cancel", "poll", "cp", "cp_c", "cp_asm", "sysret", "errno"):
        writes = set()
        for k, z in code[n].items():
            if z.mnemonic.startswith("st"):
                mem = next(a for a in z.operands if a.type == ARM64_OP_MEM)
                if z.reg_name(mem.mem.base) not in ("fp", "x29", "sp"):
                    writes.add(k)
        require(
            writes == ({0x34} if n == "sysret" else set()), "unknown libc-owned store"
        )
    for name in ("cp", "cp_c", "sysret", "errno"):
        require(
            raw[name]
            and not any(z.mnemonic in ("blr", "br") for z in code[name].values()),
            "indirect syscall wrapper",
        )
    expect(code["cp_c"], 0xA0, "svc #0")
    for k, v in {
        0x84: "mov x0, x1",
        0x88: "mov x8, x19",
        0x8C: "mov x1, x2",
        0x90: "mov x2, x3",
        0x94: "mov x3, x4",
        0x98: "mov x4, x5",
        0x9C: "mov x5, x6",
    }.items():
        expect(code["cp_c"], k, v)
    for k in (0x22C, 0x2F4):
        expect(code["generate"], k, f"bl #{hex(start)}")
    expect(code["chat_bounded"], 0x364, f"bl #{hex(gen)}")
    # The public chat and generation entry frame sizes anchor the retired
    # interval relative to the public chat's incoming SP.
    expect(code["chat_bounded"], 0, "sub sp, sp, #0xd0")
    expect(code["generate"], 0, "sub sp, sp, #0xa0")
    roots = [("generate", 0x230, 0), ("generate", 0x2F8, 0), ("chat_bounded", 0x368, 0)]
    edges = set()
    ignored = set()
    visited = set()
    deep = {}
    system = set()
    next_steps = set()
    stack_writes = []

    def walk(name, k, delta, fp, return_delta):
        key = (name, k, delta, fp, return_delta)
        if key in visited:
            return
        require(
            k in code[name] and -400 <= delta <= 208,
            f"unsupported stack/frame edge {name} {k:#x} {delta}",
        )
        visited.add(key)
        z = code[name][k]
        op = z.mnemonic
        before = delta
        if frame_register(z, "sp"):
            if op in ("sub", "add"):
                require(z.op_str.startswith("sp, sp, #"), "unknown stack arithmetic")
                n = z.operands[2].imm
                delta += n if op == "add" else -n
            elif op in ("stp", "ldp"):
                a = z.operands[2]
                require(
                    z.writeback and z.reg_name(a.mem.base) == "sp",
                    "unmapped stack writeback",
                )
                delta += z.operands[-1].imm if len(z.operands) == 4 else a.mem.disp
            else:
                raise ValueError("unsupported SP change")
        if op.startswith("st"):
            m = next(arg for arg in z.operands if arg.type == ARM64_OP_MEM)
            reg = z.reg_name(m.mem.base)
            if reg in ("sp", "fp", "x29"):
                origin = before if reg == "sp" else fp
                require(
                    isinstance(origin, int) and not m.mem.index, "unbound stack write"
                )
                offset = origin + m.mem.disp
                require(offset >= -192, "post-step store reaches retired frame")
                stack_writes.append(offset)
        if frame_register(z, "fp"):
            if op == "mov" and z.op_str == "x29, sp":
                fp = delta
            elif op == "add" and z.op_str.startswith("x29, sp, #"):
                fp = delta + z.operands[2].imm
            elif op == "ldp":
                fp = None
            else:
                raise ValueError("unsupported FP assignment")
        deep[name] = min(deep.get(name, delta), delta)
        if op == "svc":
            require(
                (name, k) in (("cp_asm", 36), ("cp_c", 0xA0)),
                "unidentified supervisor call",
            )
            system.add((name, k))
        if op == "ret":
            require(delta == return_delta, "unrestored callee stack pointer")
            return
        if op in ("br", "blr"):
            raise ValueError("indirect normal terminal transfer")
        if (
            op == "b"
            or op == "bl"
            or op.startswith("b.")
            or op in ("cbz", "cbnz", "tbnz", "tbz")
        ):
            dest = z.operands[-1].imm
            if pcs[name] <= dest < pcs[name] + 4 * len(code[name]):
                walk(name, dest - pcs[name], delta, fp, return_delta)
            elif dest == start and name == "generate":
                next_steps.add(k)
                require(k in (0x22C, 0x2F4), "unrecognized next decoder invocation")
                return  # This path has another attempted step before chat returns.
            elif dest in bypc and bypc[dest] != "slice_fail":
                n = bypc[dest]
                edges.add((name, k, n, delta))
                if op in ("bl", "b"):
                    if op == "b":
                        require(delta == return_delta, "unrestored tail frame")
                    walk(n, 0, delta, None, delta)
                else:
                    raise ValueError("conditional external tail not proved")
            else:
                dst = symbol_at(table, dest)
                require(
                    any(
                        off == 0
                        and (
                            "panic" in n
                            or "slice_index_fail" in n
                            or (name in ("cp_asm", "cp_c") and "cancel" in n)
                        )
                        for n, off in dst
                    ),
                    f"unclassified external code {name} {k:#x} {dest:#x}",
                )
                ignored.add((name, k))
                if op in ("bl", "b"):
                    return
            if op == "b":
                return
        walk(name, k + 4, delta, fp, return_delta)

    for n, k, offset in roots:
        walk(
            n,
            k,
            offset,
            64 if n == "generate" else 112,
            160 if n == "generate" else 208,
        )
    reached = {(n, k, d) for n, k, d, _, _ in visited}
    require(
        ("generate", 0x148, 160) in reached and ("chat_bounded", 0x260, 208) in reached,
        "terminal caller RET not reached",
    )
    require(
        {n for n, _, _ in reached}
        == {
            "generate",
            "chat_bounded",
            "text_decode",
            "token_push",
            "max",
            "cancel",
            "poll",
            "cp",
            "cp_c",
            "cp_asm",
            "sysret",
            "errno",
            "decoder_reset",
            "memset",
        },
        "unaccounted terminal callee set",
    )
    require(
        set(system) == {("cp_c", 0xA0), ("cp_asm", 36)}
        and all(v >= -192 for v in deep.values()),
        "overdeep normal post-step frame",
    )
    return {
        "instruction_depth_states": len(visited),
        "lowest_direct_stack_write": min(stack_writes),
        "minimum_sp_relative_to_active_caller": deep,
        "excluded_following_step_offsets": [hex(k) for k in sorted(next_steps)],
        "normal_call_edges": len(edges),
        "failure_or_thread_cancel_sites": len(ignored),
        "syscall_trampoline_sha256": hashlib.sha256(asm).hexdigest(),
    }
