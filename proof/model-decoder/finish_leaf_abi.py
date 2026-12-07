"""Check the actual spill bands of the writer and split around their value contracts."""

from capstone.arm64 import ARM64_OP_MEM
from finish_byte_machine import A, FinishMachine, Opaque
from kv_lifetime_machine import register, require, width


def reg_name(ins, number):
    name = ins.reg_name(number)
    if name.startswith("w") and name[1:].isdigit():
        return "x" + name[1:]
    return {"fp": "x29", "lr": "x30"}.get(name, name)


def saved_frame(code, start, frame_size, scratch, setup, epilogue, ret, inputs):
    """Nested calls return normally and preserve caller stack slots and nonvolatiles.

    Execute the actual prologue and epilogue on symbolic nonvolatiles. Between
    them audit every direct store and every write to any address base. Reject
    computed branches, indexed stores, or a branch into setup/restore code.
    """
    machine = FinishMachine(0)
    initial = machine.x.copy()
    machine.put("x4", A("first"))
    machine.put("x5", 48)
    for reg, _, addr, _ in inputs:
        machine.put(reg, addr)
    for pc in range(start, setup, 4):
        require(
            machine.instruction(code[pc]) == pc + 4, "unexpected spill control flow"
        )
    require(
        machine.value("sp") == A("stack", -frame_size), "incorrect spill frame size"
    )
    spills = [(p.offset, b) for p, b in machine.bytes.items() if p.region == "stack"]
    require(
        all(-frame_size + scratch <= off < 0 for off, _ in spills),
        "spill outside save band",
    )
    saved_regs = {b.word for _, b in spills}
    bases = {"sp": (A("stack", -frame_size), scratch)}
    # These assignments precede the first call/branch. Until their execution
    # the verifier cannot use the destination as a store base.
    protected = {"sp", "x29", "x19", "x20"}
    allowed_setup = {"x29": f"x29, sp, #{scratch:#x}"}
    if machine.value("x29") == A("stack", -frame_size + scratch):
        del allowed_setup["x29"]
        bases["x29"] = (A("stack", -frame_size + scratch), 0)
    for reg, target, addr, extent in inputs:
        if machine.value(target) == addr:
            bases[target] = (addr, extent)
        else:
            allowed_setup[target] = f"{target}, {reg}"
    untouched = {f"x{i}" for i in range(19, 30) if initial[f"x{i}"] not in saved_regs}
    register_only_or_read = {
        "add",
        "addp",
        "adr",
        "adrp",
        "b",
        "b.eq",
        "b.ne",
        "bic",
        "bl",
        "blr",
        "cbnz",
        "cbz",
        "cmeq",
        "cmp",
        "csel",
        "ldp",
        "ldr",
        "ldur",
        "ldurb",
        "mov",
        "nop",
        "orr",
        "sub",
        "tbz",
        "tst",
        "umov",
    }
    stores = 0
    for pc in range(setup, epilogue, 4):
        ins = code[pc]
        op, args = ins.mnemonic, ins.operands
        require(
            op in register_only_or_read
            or op in ("stp", "str", "strb", "sturb", "stur"),
            "unknown instruction memory effect",
        )
        _, written = ins.regs_access()
        changed = {reg_name(ins, r) for r in written}
        require(not changed & untouched, "callee changed an unsaved nonvolatile")
        if changed & protected:
            (reg,) = changed & protected
            require(
                reg in allowed_setup
                and ins.op_str == allowed_setup.pop(reg)
                and op == ("add" if reg == "x29" else "mov"),
                "callee modified a frame base",
            )
            if reg == "x29":
                bases[reg] = (A("stack", -frame_size + scratch), 0)
            else:
                _, _, addr, size = next(
                    x for x in inputs if x[0] == register(ins, args[1])
                )
                bases[reg] = (addr, size)
        if op.startswith("st"):
            require(
                op in ("stp", "str", "strb", "sturb", "stur") and not ins.writeback,
                "unhandled callee body store",
            )
            (mem,) = [a.mem for a in args if a.type == ARM64_OP_MEM]
            base = reg_name(ins, mem.base)
            require(base in bases and not mem.index, "unbounded callee body store")
            where, extent = bases[base]
            size = (
                1
                if op in ("strb", "sturb")
                else width(register(ins, args[0])) * (2 if op == "stp" else 1)
            )
            offset = where.offset + mem.disp
            if where.region == "stack":
                require(
                    -frame_size <= offset and offset + size <= -frame_size + scratch,
                    "body store overwrites callee save band",
                )
            else:
                require(
                    0 <= offset and offset + size <= extent,
                    "body store escapes output region",
                )
            stores += 1
        if (
            op in ("bl", "blr")
            or op == "b"
            or op.startswith("b.")
            or op in ("cbz", "cbnz", "tbz", "tbnz")
        ):
            require(not allowed_setup, "control flow skips a frame base")
        require(op not in ("br", "ret"), "callee has an extra exit")
        if op == "b" or op.startswith("b.") or op in ("cbz", "cbnz", "tbz", "tbnz"):
            # The two assertion failures branch after their respective sole RET.
            target = args[-1].imm
            require(
                pc < target <= epilogue
                or (pc, target) in ((0xB070EC, 0xB073E8), (0xB06AF0, 0xB06E94)),
                "branch enters restore sequence",
            )
    require(not allowed_setup, "incomplete callee frame setup")
    for reg in [*range(19, 31)]:
        name = f"x{reg}"
        if initial[name] in saved_regs:
            machine.put(name, Opaque("body clobber " + name))
    for pc in range(epilogue, ret, 4):
        require(
            machine.instruction(code[pc]) == pc + 4, "unexpected restore control flow"
        )
    require(
        machine.instruction(code[ret]) == initial["x30"]
        and machine.value("sp") == A("stack")
        and all(machine.value(f"x{i}") == initial[f"x{i}"] for i in range(19, 31)),
        "callee original ABI restoration",
    )
    return {
        "body_store_instructions": stores,
        "frame_bytes": frame_size,
        "saved_band_bytes": frame_size - scratch,
    }


def check(code):
    return {
        "read_handshake": saved_frame(
            code,
            0xB06660,
            656,
            560,
            0xB066A0,
            0xB06E74,
            0xB06E90,
            (("x0", "x19", A("out"), 33), ("x2", "x20", A("state"), 64)),
        ),
        "write_handshake": saved_frame(
            code,
            0xB06EB8,
            400,
            304,
            0xB06ED4,
            0xB073C8,
            0xB073E4,
            (("x1", "x19", A("state"), 64), ("x4", "x20", A("out"), 48)),
        ),
        "split": saved_frame(
            code,
            0xB07528,
            272,
            192,
            0xB07540,
            0xB07764,
            0xB0777C,
            (("x2", "x19", A("state"), 64), ("x0", "x20", A("out"), 64)),
        ),
    }
