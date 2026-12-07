"""Execute the outlined helper on symbolic FP words and check every physical wipe."""

from functools import partial
from importlib.util import module_from_spec, spec_from_file_location
from types import SimpleNamespace

# This import installs the paths for the pinned decoder proof modules.
from check_writes import expect, local, require

# isort: split
from check_heads import result
from check_numerical import DECODER
from head_path import K_WEIGHT, KEY, MASK, Q_WEIGHT, QUERY, Address, substitute
from norm_body import Machine, NormLayout


def private_semantics(entries):
    spec = spec_from_file_location("outlined_head_path", DECODER / "head_path.py")
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    pc, norm, sqrt = [int(entries[k]["pc"], 16) for k in ("head", "norm", "sqrtf")]
    module.STEP = pc
    module.NORM = norm
    module.LINKS = [pc + 0x104] * 24
    module.Machine = partial(
        Machine, layout=NormLayout(norm, sqrt, norm + 0xDC, norm + 0x68, norm + 0x1A8)
    )
    return module


def execute(code, norm, entries):
    m = private_semantics(entries)
    helper = m.STEP
    ins = local(code, helper)
    sp = Address("stack", 240)
    scratch = sp.plus(32)

    # Shift only the interpreter's abstract stack origin. The physical
    # normalized destination remains active SP + 32 throughout this proof.
    class Outlined(m.Heads):
        def norm_call(self, pc):
            i = len(self.calls)
            base = QUERY + 512 * i
            weight = Q_WEIGHT if i < 16 else K_WEIGHT
            desc = Address("descriptor", weight)
            require(
                self.x[:5] == [Address("obj", base), 128, desc, scratch, 128]
                and self.x[30] == helper + 0x104,
                "different native RMSNorm arguments",
            )
            words = [self.load_word(self.x[0].plus(4 * j)) for j in range(128)]
            require(
                words == [self.t.make("projection", base + 4 * j) for j in range(128)],
                "input head already changed",
            )
            actual = substitute(self.template, self.norm_outputs, self.t, words, weight)
            for j, y in enumerate(actual):
                self.store_word(scratch.plus(4 * j), y)
            self.calls.append(pc)
            self.x[:19] = [None] * 19
            self.v = [[None] * 4 for _ in range(32)]
            self.c = self.z = None

    state = Outlined(
        SimpleNamespace(pc=helper + 0xA0, regs=[None] * 31, sp=sp, slots={}), code, norm
    )

    def window(start, end):
        require(state.pc == helper + start, "disconnected helper cut")
        m.BEGIN = state.pc
        m.END = helper + end
        state.run()

    wiped = []
    for start, width, weight in [(QUERY, 2048, Q_WEIGHT), (KEY, 1024, K_WEIGHT)]:
        # The position prologue is checked over all legal positions by the
        # code-bound prologue obligations. Only its proved normal form is
        # handed to the symbolic SIMD/scalar machine.
        state.x = [None] * 31
        state.x[0] = 0
        state.x[19] = width
        state.x[20] = Address("descriptor", weight)
        state.x[21] = Address("obj", start)
        state.x[23] = Address("index")
        state.x[24] = 262144
        state.x[25] = scratch
        state.x[26] = Address("rope")
        state.x[27] = Address("obj", start + 256)
        state.x[28] = Address("obj", start)
        state.x[29] = sp.plus(560)
        state.slots = {
            (sp.plus(8), 8): MASK - 59,
            (sp.plus(16), 8): 60,
            (sp.plus(24), 8): Address("rope", 4),
        }
        state.pc = helper + 0xA0
        state.v = [[None] * 4 for _ in range(32)]
        state.v[6] = [state.t.make("bits", 0)] * 4
        for h in range(width // 128):
            window(0xA0, 0xE8)
            expect(ins, 0xE8, f"b.hi #{hex(helper + 0x248)}")
            require(not (state.c and not state.z), "taken head bounds failure")
            state.pc += 4
            window(0xEC, 0x1C8)
            # STUR/LDUR are a matched physical spill/reload at FP-16.
            # Nothing may write between them except the spill itself.
            expect(ins, 0x1C8, "stur x25, [x29, #-0x10]")
            spill = state.x[29].plus(-16)
            state.slots[spill, 8] = state.x[25]
            expect(ins, 0x1CC, "sub x8, x29, #0x10")
            state.x[8] = spill
            state.pc = helper + 0x1D0
            window(0x1D0, 0x1DC)
            expect(ins, 0x1DC, "ldur x8, [x29, #-0x10]")
            state.x[8] = state.slots[state.x[29].plus(-16), 8]
            state.pc += 4
            window(0x1E0, 0x224)
            zero = state.t.make("bits", 0)
            require(
                all(state.load_word(scratch.plus(4 * j)) == zero for j in range(128)),
                "retired head scratch is not all zero",
            )
            wiped.append(h)
            expect(ins, 0x224, f"b.lo #{hex(helper + 0xA0)}")
            require((not state.c) == (h + 1 < width // 128), "wrong head successor")
            state.pc = helper + (0xA0 if not state.c else 0x228)
        require(
            state.pc == helper + 0x228 and state.x[0] == width, "helper exit mismatch"
        )
    checks = result(state)
    del checks["all_24_normal_returns"]
    checks["all_24_linked_norm_returns"] = state.calls == [helper + 0x100] * 24
    checks["all_24_scratch_zero_snapshots"] = len(wiped) == 24
    return state, checks


def prologue(ins, table, solver):
    from check_large_zero import solve

    for k, text in {
        0x34: "movi v6.2d, #0000000000000000",
        0x38: "mov x28, x0",
        0x40: "mov x20, x2",
        0x58: "add x27, x28, #0x100",
        0x5C: "mov x21, x28",
        0x50: "add x25, sp, #0x20",
        0x6C: f"adrp x9, #{hex(table & ~4095)}",
        0x70: f"add x9, x9, #{hex(table & 4095)}",
        0x78: "add x12, x9, x3, lsl #9",
        0x88: "mov x26, x12",
        0x98: "add x8, x12, #4",
        0x9C: "str x8, [sp, #0x18]",
    }.items():
        expect(ins, k, text)
    # Check all six real pairs, including the link and frame pointer.
    from capstone.arm64 import ARM64_OP_MEM

    saved = {}
    restored = {}
    for pc in (0, 4, 8, 12, 16, 20, 0x22C, 0x230, 0x234, 0x238, 0x23C, 0x240):
        i = ins[pc]
        args = i.operands
        require(
            args[2].type == ARM64_OP_MEM and i.reg_name(args[2].mem.base) == "sp",
            "save area",
        )
        off = 0 if pc in (0, 0x240) else args[2].mem.disp
        values = saved if pc < 24 else restored
        for j in (0, 1):
            values[off + 8 * j] = i.reg_name(args[j].reg)
    require(
        saved == restored
        and set(saved) == set(range(0, 96, 8))
        and len(set(saved.values())) == 12,
        "callee-saved return state",
    )
    require(
        {ins[k].mnemonic for k in (0, 4, 8, 12, 16, 20)} == {"stp"}
        and {ins[k].mnemonic for k in (0x22C, 0x230, 0x234, 0x238, 0x23C, 0x240)}
        == {"ldp"},
        "nontransfer in save/restore",
    )
    # Fully establish the finite control substitution carried across the
    # two linked helper calls, including the physical coefficient address.
    init = f"""(set-logic QF_BV)
(declare-const p (_ BitVec 64))(declare-const j (_ BitVec 64))
(assert (bvult p (_ bv2048 64)))(assert (bvule j (_ bv126 64)))
(define-fun idx () (_ BitVec 64) (bvshl p (_ bv7 64)))
(define-fun tab () (_ BitVec 64) (bvadd (_ bv{table} 64) (bvshl p (_ bv9 64))))
(define-fun hi () (_ BitVec 64) (ite (bvugt idx (_ bv262144 64)) idx (_ bv262144 64)))
(define-fun half () (_ BitVec 64) (bvlshr (bvsub hi idx) (_ bv1 64)))
(define-fun bound () (_ BitVec 64) (ite (bvult half (_ bv63 64)) half (_ bv63 64)))
(define-fun lim () (_ BitVec 64) (bvadd bound (_ bv1 64)))
(define-fun rem () (_ BitVec 64) (bvand lim (_ bv3 64)))
(define-fun take () (_ BitVec 64) (ite (= rem (_ bv0 64)) (_ bv4 64) rem))
"""
    props = {
        "upper": "(= hi (_ bv262144 64))",
        "index_lower": "(bvult idx hi)",
        "vector_rank": "(= (bvadd (bvnot bound) take) (bvneg (_ bv60 64)))",
        "scalar_start": "(= (bvsub lim take) (_ bv60 64))",
        "scalar_table_guard": "(= (bvlshr (bvadd idx j) (_ bv18 64)) (_ bv0 64))",
        "table_row_extent": f"(bvule (bvadd tab (_ bv512 64)) (_ bv{table + 1048576} 64))",
    }
    ans = solve(
        solver,
        init
        + "(check-sat)\n"
        + "".join(
            f"(push)(assert (not {g}))(check-sat)(pop)\n" for g in props.values()
        ),
    )
    require(ans == ["sat"] + ["unsat"] * len(props), "incorrect position/caller setup")
    return list(props)
