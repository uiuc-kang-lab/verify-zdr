"""Path-sensitive must-value proof for both ordinary service returns."""

from itertools import product

from accepted_socket_machine import (
    Address,
    analyze,
    def_sites,
    locate,
    name,
    operand,
    step,
    width,
)
from capstone.arm64 import ARM64_OP_MEM
from check_accepted_socket import BORROW, SOCKET, A, at
from kv_lifetime_machine import require

BOX = Address("allocated error box")
RETURN = "saved incoming LR"
RESET, WORKSPACE, CLOSE = 0xB3F660, 0xB0C41C, 0xB8FBCC
ARTIFACT, NSM, FREE = 0xB0C744, 0xB13D20, 0xB0F1D8
VTABLE, ERROR_DROP = 0xBABF30, 0xB0C794
ACCEPTED, EXECUTABLE = "accepted nonnegative fd", "executable fd"
FAILURE = "nonzero service error"
CELL = lambda offset: ("cell", offset)


def service_returns(code, session):
    """Locate all direct stores of unknown destination across the entire protocol."""
    stops = [pc for pc, i in code.items() if i.mnemonic == "ret"]
    require(stops == [0xB05BAC], "changed ordinary protocol return")
    # The accept-to-call proof establishes X24 at this earlier frontier.
    # Show that this saved register reaches the service, then its real return.
    require(
        def_sites(session, "x24", 0xB0D1D8, 0xB0D37C) == {None},
        "worker socket base overwritten",
    )
    at(session, 0xB0D37C, "bl", "#0xb05778")
    incoming = {
        "sp": A(0x880),
        "x0": SOCKET,
        "x30": 0xB0D380,
        **{f"x{r}": f"incoming x{r}" for r in range(19, 30)},
    }
    slots = {BORROW: 8, **{off: 8 for off in range(0x820, 0x880, 8)}}
    states, unknown, calls = analyze(code, min(code), stops[0], incoming, slots)
    end = states[stops[0]]
    require(
        end.get("sp") == incoming["sp"]
        and end.get("x30") == 0xB0D380
        and all(end.get(f"x{r}") == incoming[f"x{r}"] for r in range(19, 30)),
        "service did not return caller's stream base and frame",
    )
    stores = {
        0xB05AD0: "[x8]",
        0xB05AF4: "[x22, x9]",
        0xB05B1C: "[x8]",
        0xB05B40: "[x21, x9]",
    }
    require(unknown == stores.keys(), "changed unaffiliated protocol store set")
    for pc, dest in stores.items():
        at(code, pc, "strb", "wzr, " + dest)
    private = []
    for pc, state in states.items():
        ins = code[pc]
        op = ins.mnemonic
        if not op.startswith("st") or pc in stores:
            continue
        base = next(a for a in ins.operands if a.type == ARM64_OP_MEM).mem
        ptr = locate(state.get(name(ins.reg_name(base.base))), base.disp)
        elem = (
            1 if op.endswith("b") else 2 if op.endswith("h") else width(operand(ins, 0))
        )
        size = (2 if op == "stp" else 1) * elem
        require(
            not base.index
            and isinstance(ptr, Address)
            and ptr.owner == "stack"
            and 0 <= ptr.offset <= 0x880 - size,
            "protocol store outside its private frame",
        )
        private.append(pc)
    return {
        "preserved_abi": "SP, X19..X29, return PC 0xb0d380",
        "private_stack_store_sites": len(private),
        "return_pc": hex(stops[0]),
        "instructions_reaching_return": len(states),
        "calls_under_frame_contracts": len(calls),
        "zero_store_sites_requiring_owned_buffer_separation": [hex(p) for p in stores],
    }


def session_arm(code, vtable, success, selectors):
    # Abstract frame-relative addresses translate to every aligned, nonwrapping,
    # valid frame. Each selector represents any zero or positive allocation length.
    slots = {
        0x10298: 4,
        0x1C4: 4,
        0x40: 8,
        0x50: 8,
        0x58: 8,
        0x80: 8,
        0x88: 8,
        0x98: 8,
        0xA0: 8,
    }
    state = {
        "sp": A(0),
        "x24": A(0x10258),
        "x0": 0 if success else FAILURE,
        "x20": selectors[0],
        CELL(0x10298): ACCEPTED,
        CELL(0x1C4): EXECUTABLE,
        CELL(0x40): "flat ptr",
        CELL(0x50): selectors[3],
        CELL(0x58): "last ptr",
        CELL(0x80): selectors[1],
        CELL(0x88): "vec ptr 1",
        CELL(0x98): selectors[2],
        CELL(0xA0): "vec ptr 2",
    }
    saved_pairs = [(29, 30), (28, 27), (26, 25), (24, 23), (22, 21), (20, 19)]
    for i, pair in enumerate(saved_pairs):
        for j, reg in enumerate(pair):
            off = 0x324C0 + 16 * i + 8 * j
            slots[off] = 8
            state[CELL(off)] = RETURN if reg == 30 else f"original x{reg}"

    calls = {
        0xB0D38C: (0xB0C824, [8], "box"),
        0xB0D3FC: (RESET, [A(0x10350)], "reset"),
        0xB0D434: (RESET, [A(0x10350)], "reset"),
        0xB0D408: (WORKSPACE, [A(0x102A0)], "workspace"),
        0xB0D440: (WORKSPACE, [A(0x102A0)], "workspace"),
        0xB0D414: (CLOSE, [ACCEPTED], "stream close"),
        0xB0D448: (CLOSE, [ACCEPTED], "stream close"),
        0xB0D420: (ARTIFACT, [A(0x10258)], "artifact"),
        0xB0D454: (ARTIFACT, [A(0x10258)], "artifact"),
        0xB0CE14: (CLOSE, [EXECUTABLE], "file close"),
        0xB0D45C: (CLOSE, [EXECUTABLE], "file close"),
        0xB0D464: (0xB0C3BC, [A(0x68)], "manifest"),
        0xB0CE28: (FREE, ["flat ptr", selectors[0], 1], "free"),
        0xB0CE3C: (FREE, ["vec ptr 1", selectors[1], 1], "free"),
        0xB0CE50: (FREE, ["vec ptr 2", selectors[2], 1], "free"),
        0xB0CE64: (FREE, ["last ptr", selectors[3], 1], "free"),
        0xB0D478: (FREE, ["last ptr", selectors[3], 1], "free"),
        0xB0D480: (NSM, [A(0x48)], "nsm"),
        0xB0CE6C: (NSM, [A(0x48)], "nsm"),
        0xB0CE80: (ERROR_DROP, [BOX], "boxed error drop"),
        0xB0CE94: (FREE, [BOX, 8, 8], "error box free"),
    }
    # Full-width pointer/length tests are required for arbitrary address values.
    guard_regs = {
        0xB0D380: "x0",
        0xB0CE18: "x20",
        0xB0CE30: "x1",
        0xB0CE44: "x1",
        0xB0CE58: "x1",
        0xB0CE70: "x21",
        0xB0CE78: "x8",
        0xB0CE88: "x1",
        0xB0D46C: "x1",
    }
    at(code, 0xB0D384, "mov", "x23, x0")
    pc, path, sites, stores = 0xB0D380, [], [], []
    while True:
        ins = code[pc]
        op = ins.mnemonic
        require(pc not in sites, "unexpected worker cleanup cycle")
        sites.append(pc)
        if op == "ret":
            require(
                pc == 0xB0CEBC
                and state.get("x30") == RETURN
                and state.get("sp") == A(0x32520),
                "ordinary return frame",
            )
            require(state.get("x0") == int(success), "wrong ordinary session status")
            require(
                all(state.get(f"x{r}") == f"original x{r}" for r in range(19, 30)),
                "ordinary return saved registers",
            )
            break
        if op == "cbz":
            require(
                operand(ins, 0) == guard_regs.get(pc),
                "wrong cleanup branch guard width or register",
            )
            reg = name(operand(ins, 0))
            require(reg in state, "unknown cleanup branch guard")
            guard = state[reg]
            require(
                isinstance(guard, int) or guard in ("positive", FAILURE, BOX),
                "unclassified zero/nonzero branch guard",
            )
            if guard == 0:
                pc = operand(ins, 1)
                continue
        elif op == "b":
            pc = operand(ins, 0)
            continue
        elif op in ("bl", "blr"):
            require(pc in calls, "unexpected cleanup callee")
            target, args, label = calls[pc]
            dest = operand(ins, 0) if op == "bl" else state.get(name(operand(ins, 0)))
            require(dest == target, "wrong " + label + " target")
            require(
                all(state.get(f"x{i}") == v for i, v in enumerate(args)),
                "wrong " + label + " argument",
            )
            path.append(label)
            # Abstract exactly the allowed caller-visible effects. Returned x0 and
            # volatile registers become unknown, except a successful fresh allocation.
            step(ins, state, slots, set(), set(), False)
            if label == "box":
                state["x0"] = BOX
        elif op == "adr":
            state[name(operand(ins, 0))] = operand(ins, 1)
        elif op == "ldr" and pc in (0xB0CE74, 0xB0CE84, 0xB0CE8C):
            regs = {0xB0CE74: ("x8", 0), 0xB0CE84: ("x1", 8), 0xB0CE8C: ("x2", 16)}
            reg, off = regs[pc]
            at(
                code,
                pc,
                "ldr",
                f"{reg}, [x22"
                + (f", #{off:#x}]" if off == 16 else ", #8]" if off else "]"),
            )
            require(state.get("x22") == VTABLE, "changed boxed-error RELRO base")
            state[reg] = vtable[off // 8]
        elif op == "str":
            at(code, pc, "str", "x23, [x0]")
            require(
                state.get("x0") == BOX and state.get("x23") == FAILURE,
                "wrong error box store",
            )
            stores.append(pc)
        else:
            require(
                op in ("mov", "nop", "add", "ldr", "ldp"),
                "unsupported worker instruction",
            )
            step(ins, state, slots, set(), set(), False)
        pc += 4
    expected = ["reset", "workspace", "stream close", "artifact", "file close"]
    if success:
        expected += ["manifest"] + ["free"] * int(selectors[3] != 0) + ["nsm"]
    else:
        expected = ["box"] + expected + ["free"] * sum(v != 0 for v in selectors)
        expected += ["nsm", "boxed error drop", "error box free"]
    require(path == expected, "wrong cleanup order")
    require(stores == ([] if success else [0xB0D39C]), "unexpected session writes")
    return {"instructions": len(sites), "ordinary_status": int(success), "calls": path}


def all_paths(code, vtable):
    reports, events = {}, []
    for success in (True, False):
        bits = (
            [(0, 0, 0, b) for b in (0, "positive")]
            if success
            else product((0, "positive"), repeat=4)
        )
        rows = [session_arm(code, vtable, success, b) for b in bits]
        for row in rows:
            marks = []
            for callee in row["calls"]:
                if callee == "stream close":
                    marks.extend(["CloseAttempt", "CloseReturn"])
                else:
                    marks.append(
                        {"reset": "DecoderReset", "workspace": "WorkspaceDrop"}.get(
                            callee, "OwnerAction"
                        )
                    )
            events.append(marks + ["WorkerReturn"])
        reports["success" if success else "error"] = {
            "ordinary_guard_paths": len(rows),
            "max_instructions": max(r["instructions"] for r in rows),
            "mandatory_calls": rows[0]["calls"],
            "ordinary_status": rows[0]["ordinary_status"],
        }
    return reports, events
