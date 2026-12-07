"""Check the physical header invariant, publisher count and all layer successors."""

from capstone.arm64 import ARM64_OP_MEM
from check_large_zero import solve
from check_numerical import require
from rotary_machine import execute, profile, seed, stack
from head_path import Address


def suffix(code, pc, entries, publisher):
    # Positive guards and loop endpoints are established by the component
    # replays; this walk accounts for every instruction on both choices of a
    # counted backedge and both permitted layer exits.
    branches = {
        0x1274: [False],
        0x1280: [False],
        0x128C: [False],
        0x12A4: [False],
        0x12B8: [False, True],
        0x1314: [False],
        0x1360: [False, True],
        0x1368: [False],
        0x1370: [True],
        0x1454: [False],
        0x153C: [False, True],
        0x1554: [False, True],
    }
    expected = {
        0x1298: publisher,
        0x1308: "attention",
        0x1330: "matvec",
        0x144C: "norm",
        0x14A4: "matvec",
        0x14CC: "matvec",
        0x14E0: "silu",
        0x1508: "matvec",
    }
    bindings = {
        k: (int(entries[v]["pc"], 16) if isinstance(v, str) else v)
        for k, v in expected.items()
    }
    todo = [0x1258]
    seen = set()
    calls = {}
    stores = {}
    tested = set()
    exits = set()
    while todo:
        off = todo.pop()
        if off in (0x1E4, 0x1558):
            exits.add(off)
            continue
        if off in seen:
            continue
        require(0x1258 <= off < 0x1558, "unsupported normal path")
        seen.add(off)
        ins = code[pc + off]
        m = ins.mnemonic
        wrote = {ins.reg_name(r) for r in ins.regs_access()[1]}
        require(
            not wrote & {"sp", "x19", "w19", "x26", "w26", "x28", "w28"},
            "lost permanent header register",
        )
        if m == "bl":
            calls[off] = ins.operands[0].imm
        elif m == "b":
            todo.append(ins.operands[0].imm - pc)
            continue
        elif m.startswith("b.") or m in ("cbz", "cbnz", "tbz", "tbnz"):
            tested.add(off)
            require(off in branches, "unaccounted conditional branch")
            todo.extend(
                ins.operands[-1].imm - pc if b else off + 4 for b in branches[off]
            )
            continue
        elif m.startswith("st"):
            arg = next(a for a in ins.operands if a.type == ARM64_OP_MEM)
            rn = ins.reg_name(arg.mem.base)
            require(
                not arg.mem.index and not ins.writeback,
                "undischarged indexed suffix store",
            )
            if rn == "sp":
                count = 2 if m == "stp" else 1
                size = 8 if ins.reg_name(ins.operands[0].reg).startswith("x") else 4
                stores[off] = ("stack", arg.mem.disp, count * size)
            else:
                stores[off] = (
                    rn,
                    arg.mem.disp,
                    16 if ins.reg_name(ins.operands[0].reg).startswith("q") else 8,
                )
        todo.append(off + 4)
    require(
        calls == bindings and tested == set(branches) and exits == {0x1E4, 0x1558},
        "incomplete normal control graph",
    )
    outside = {k: v for k, v in stores.items() if v[0] != "stack"}
    require(
        outside
        == {
            0x12CC: ("x10", 0, 8),
            0x12D8: ("x19", 48, 8),
            0x1354: ("x8", 104, 16),
            0x1358: ("x8", 120, 16),
            0x1530: ("x8", 104, 16),
            0x1534: ("x8", 120, 16),
        },
        "unknown non-stack store on nominal suffix",
    )
    return {
        "instruction_sites": len(seen),
        "normal_calls": {hex(k): hex(v) for k, v in sorted(calls.items())},
        "stack_intervals": sorted(
            set((v[1], v[2]) for v in stores.values() if v[0] == "stack")
        ),
        "other_store_offsets": [hex(i) for i in sorted(outside)],
        "edges_to": [hex(i) for i in sorted(exits)],
    }


def publication_registers(instructions):
    # At entry LR/FP are physically saved and restored by the publisher
    # theorem. None of its instructions may write these outer live GPRs.
    for ins in instructions.values():
        written = {ins.reg_name(r) for r in ins.regs_access()[1]}
        require(
            all(
                "x" + str(i) not in written and "w" + str(i) not in written
                for i in range(19, 29)
            ),
            "publisher clobbers decoder register",
        )
    return len(instructions)


def join(elfcode, publisher_code, raw, e, publisher, solver):
    m = profile(e)
    graph = suffix(elfcode, m.STEP, e, publisher)
    rot, facts = execute(e, raw["model_step"], raw["norm"])
    require(all(facts.values()), "bad head exit")
    original = seed(m)
    cells = {a.offset + 16: v for a, v in original.slots.items()}
    # The index and format slots are renewed by every layer prologue.
    persistent = {n: v for n, v in cells.items() if n not in (184, 200)}
    require(
        all(rot.slots[stack(off), 8] == value for off, value in persistent.items()),
        "changed header slot in head path",
    )
    permanent = sorted(persistent) + list(range(816, 912, 8))
    for off, n in graph["stack_intervals"]:
        require(
            all(off + n <= k or k + 8 <= off for k in permanent),
            "suffix clobbers permanent header slot",
        )
    require(
        all(rot.slots[stack(k), 8] == v for k, v in [(184, Address("layer")), (200, 2)])
        and rot.slots[stack(164), 4] == 0,
        "missing layer-specific live fields",
    )
    # The head interpreter checks every store and permits only the transient
    # stack up to physical 800 and the query/key words. Its GPR writes also
    # stop before physical 288. The actual called RMS frame is below SP.
    require(
        max(k + 8 for k in cells) <= 264 and 800 <= min(range(816, 912, 8)),
        "caller save geometry",
    )
    d = """(set-logic QF_LIA)
(declare-const pos Int)(declare-const cap Int)(declare-const l Int)(declare-const t Int)(declare-const i Int)
(declare-const h Int)(declare-const lane Int)(declare-const j Int)(declare-const sp Int)(declare-const o Int)
(declare-const m Int)(declare-const c Int)(declare-const log Int)
(define-fun valid ((x Int)(n Int)) Bool (and (<= 0 x)(< (+ x n) 18446744073709551616)))
(define-fun sep ((x Int)(n Int)(y Int)(k Int)) Bool (or (<= (+ x n) y) (<= (+ y k) x)))
(define-fun span () Int (* 229376 cap))(define-fun allocated () Int (* 57344 cap))
(define-fun before () Int (* 2048 (+ (* 28 pos) l)))(define-fun after () Int (+ before 2048))
(define-fun rec () Int (* 2048 (+ (* 28 t) l)))(define-fun source () Int (+ (* (div h 2) 128) lane))
(assert (and (<= 0 pos)(< pos cap)(<= cap 2048)(<= 0 l)(< l 28)(<= 0 i)(< i 2048)(<= 0 j)(< j allocated)
 (<= 0 t)(<= t pos)(<= 0 h)(< h 16)(<= 0 lane)(< lane 128)(= (mod sp 16) 0)
 (valid (- sp 288) 1200)(valid o 69736)(valid m 1192099840)(valid c span)(valid log 607744)
 (sep (- sp 288) 1200 o 69736)(sep (- sp 288) 1200 c span)(sep (- sp 288) 1200 m 1192099840)(sep (- sp 288) 1200 log 607744)
 (sep o 69736 c span)(sep o 69736 m 1192099840)(sep o 69736 log 607744)(sep c span m 1192099840)(sep c span log 607744)(sep m 1192099840 log 607744)))
"""
    goals = {
        "publisher_capacity": "(and (< pos cap)(<= (+ before 2048) allocated)(<= allocated 117440512)(< 0 (+ o 16488)))",
        "after_qualifies_for_attention": "(and (= after (* 2048 (+ (* 28 pos) l 1)))(<= after allocated)(<= (+ rec source 1024 1) after))",
        "all_selected_rows_already_written": "(and (<= 0 source)(< source 1024)(<= 0 rec)(<= (+ rec source 1) after)(<= (+ rec 1024 source 1) after))",
        "prior_raw_words_untouched": "(=> (< j before)(distinct j (+ before i)))",
        "next_machine_cursor": "(and (=> (< l 27)(= after (* 2048 (+ (* 28 pos) (+ l 1)))))(=> (= l 27)(= after (* 57344 (+ pos 1)))))",
        "complete_public_call_append": "(= (- (* 57344 (+ pos 1)) (* 57344 pos)) 57344)",
        "current_record_key_and_value": "(=> (= t pos)(and (= (+ rec source) (+ before source))(= (+ rec 1024 source) (+ before 1024 source))(< source 1024)(< (+ before 1024 source) after)))",
        "callee_scratch_vs_header": "(and (sep (- sp 288) 288 sp 912)(sep (- sp 80) 80 sp 912)(sep (- sp 64) 64 sp 912)(sep (- sp 16) 16 sp 912))",
        "next_position_domain": "(and (<= (+ pos 1) cap)(<= (+ pos 1) 2048))",
    }
    for k in permanent:
        goals["persistent_" + str(k)] = (
            f"(and (sep (+ sp {k}) 8 (- sp 288) 288)(sep (+ sp {k}) 8 sp 8)(sep (+ sp {k}) 8 (+ sp 288) 512)(sep (+ sp {k}) 8 c span)(sep (+ sp {k}) 8 o 69736)(sep (+ sp {k}) 8 log 607744))"
        )
    ans = solve(
        solver,
        d
        + "(check-sat)\n"
        + "".join(
            f"(push)(assert (not {g}))(check-sat)(pop)\n" for g in goals.values()
        ),
    )
    require(ans == ["sat"] + ["unsat"] * len(goals), "bad actual header/cache ranges")
    return {
        "visited_suffix": graph,
        "preserved_header_and_original_saves": permanent,
        "publisher_callee_saved_scan": publication_registers(publisher_code),
        "cache_and_frame_invariants": list(goals),
        "head_entry_exit_verified": facts,
    }
