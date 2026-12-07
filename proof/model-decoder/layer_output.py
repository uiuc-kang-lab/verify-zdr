"""Physical carry through cache staging, attention, output projection, FFN and the layer edge."""

from check_kv import DECL as CACHE
from check_matvec import both, eq, footprints
from check_norm_call import WEIGHTS
from ffn_caller import DECL, caller
from head_path import END as HEADS_DONE
from kv_copy import MEMCPY, execute
from kv_cuts import ATTENTION, BEGIN, DONE, GUARD, LOOP, CacheCut
from matvec_caller import after_return
from matvec_machine import add, word_at
from norm_call_path import NORM, Address, Trace, equal
from output_projection import (
    ATTENTION_RETURN,
    NORM_RETURN,
    OUT,
    PROJECTED,
    discharge,
    output_suffix,
)
from transition import bv

PERSISTENT = (
    16,
    24,
    32,
    40,
    48,
    56,
    64,
    72,
    80,
    88,
    104,
    112,
    128,
    144,
    176,
    184,
    192,
    200,
    208,
    216,
    *range(8480, 8576, 8),
)
HOLD = (19, 20, 21, 23, 24, 25, 29)


def check_preappend(h, layer, template):
    """Accept the concrete symbolic head-return state for one physical layer."""
    a = lambda offset: Address("stack", offset)
    base = Address("model", WEIGHTS)
    # Heads uses the model-relative origin model + layer*LAYER_SIZE.
    slots = {
        104: 262144,
        144: Address("obj", PROJECTED),
        152: layer,
        224: 2,
        232: base.plus(2 * 4195328),
        240: 4194304,
        88: Address("obj", 40),
    }
    regs = {
        19: Address("obj"),
        20: base,
        22: a(272),
        23: 4200,
        24: 2,
        25: Address("obj", 8296),
        26: layer,
        27: 16488,
        29: a(8480),
    }
    if (
        not 0 <= layer < 28
        or h.pc != HEADS_DONE
        or h.sp != a(0)
        or any(h.slots.get((a(k), 8)) != v for k, v in slots.items())
        or h.slots.get((a(140), 4)) != 0
        or any(h.x[k] != v for k, v in regs.items())
        or h.x[21] != Address("index")
        or any(h.slots.get((a(k), 8)) != template.slots[a(k)] for k in PERSISTENT)
    ):
        raise ValueError(f"preappend state cannot feed layer {layer} output suffix")


def cache_carry(step, mc, solver):
    copy, count = execute(mc)
    if not all(copy.values()):
        raise ValueError("linked 4096-byte memcpy frame")
    cases = [
        ("key", BEGIN, {MEMCPY}, []),
        ("value", 0xB3EF54, {MEMCPY}, []),
        ("append_ready", GUARD, {LOOP}, [False] * 5),
        ("store", LOOP, {LOOP, DONE}, [False, False, False]),
        ("store_last", LOOP, {LOOP, DONE}, [False, False, True]),
        ("layer_lt_27", DONE, {ATTENTION}, [True]),
        ("layer_27", DONE, {ATTENTION}, [False]),
    ]
    groups = {}
    for label, pc, ends, cho in cases:
        c = CacheCut(step, pc)
        c.x[19] = "obj"
        c.go(ends, cho)
        claims = {
            "persistent_registers": str(
                not (set(HOLD) & c.written) and c.sp == "sp"
            ).lower()
        }
        pre = "true"
        if pc == DONE:
            # object+24 is the number of layers, SP+88 is the actual cached
            # position-counter pointer. SP and descriptor are disjoint.
            pre = both(
                eq(word_at("mem", add("obj", 24), 8), bv(28)),
                eq(word_at("mem", add("sp", 88), 8), add("obj", 40)),
            )
            expect = f"(distinct x26 {bv(27)})" if cho == [True] else eq("x26", bv(27))
            claims.update(
                {
                    "selected": eq(both(*c.guard), expect),
                    "x22": eq(c.x[22], bv(OUT)),
                    "lr": eq(c.x[30], bv(ATTENTION_RETURN)),
                    "callee": str(c.pc == ATTENTION).lower(),
                }
            )
            expected = (
                [(add("obj", 48), 8), ("sp", 8)]
                if cho == [True]
                else [(add("obj", 40), 8), (add("obj", 48), 8), ("sp", 8)]
            )
            claims["all_writes"] = footprints(c.stores, expected)
        groups[label] = discharge(CACHE + f"\n(assert {pre})", c.defs, claims, solver)
    return groups, count


def memory_frame(solver):
    domain = """(set-logic QF_LIA)
(declare-const sp Int)(declare-const obj Int)(declare-const model Int)(declare-const cache Int)(declare-const cap Int)(declare-const off Int)(declare-const l Int)(declare-const logits Int)
(define-fun sep ((a Int)(n Int)(b Int)(m Int)) Bool (or (<= (+ a n) b) (<= (+ b m) a)))
(define-fun ok ((a Int)(n Int)) Bool (and (<= 0 a) (< (+ a n) 18446744073709551616)))
(assert (and (<= 0 l) (< l 28) (<= 1 cap) (<= cap 2048) (= (mod sp 16) 0) (ok (- sp 304) 8880) (ok model 1192099840)
 (ok obj 69736) (ok cache (* 229376 cap)) (sep (- sp 304) 8880 obj 69736) (sep (- sp 304) 8880 model 1192099840)
 (sep (- sp 304) 8880 cache (* 229376 cap)) (sep obj 69736 model 1192099840)
 (sep obj 69736 cache (* 229376 cap)) (sep model 1192099840 cache (* 229376 cap))
 (ok logits 607744)
 (sep logits 607744 (- sp 304) 8880) (sep logits 607744 obj 69736) (sep logits 607744 cache (* 229376 cap)) ))
(define-fun base () Int (+ model 311164928 (* 31461888 l)))
(define-fun persists ((i Int)) Bool (or (and (<= 8 i) (< i 272)) (and (<= 8464 i) (< i 8576))))
(define-fun away ((a Int)(n Int)) Bool (sep (+ sp off) 1 a n))
"""
    # Each writable region follows from the physical callee/frame proofs.
    # The three descriptor writes of length eight are inside the KV scratch.
    regions = [
        ("(- sp 304)", 304),
        ("sp", 8),
        ("(+ sp 272)", 8192),
        ("obj", 69736),
        ("cache", "(* 229376 cap)"),
    ]
    g = {
        "any_live_stack_byte": f"(=> (persists off) (and {' '.join(f'(away {a} {n})' for a, n in regions)}))",
        "output_matrix_inside_model": "(and (<= model (+ base 8390656)) (<= (+ base 8390656 4194304) (+ model 1192099840)))",
        "norm_weights_inside_model": "(and (<= model (+ base 12585472)) (<= (+ base 12585472 2048) (+ model 1192099840)))",
        "actual_output_matrix_geometry": "(and (sep (+ obj 32872) 4096 (+ obj 24680) 8192) (sep (+ obj 32872) 4096 (+ base 8390656) 4194304) (sep (- sp 16) 16 (+ base 8390656) 4194304) (sep (- sp 16) 16 (+ obj 24680) 8192) (sep (- sp 16) 16 (+ sp 224) 24))",
        "actual_norm_geometry": "(and (sep (+ obj 104) 4096 (+ obj 4200) 4096) (sep (+ obj 4200) 4096 (+ base 12585472) 2048) (sep (- sp 64) 64 (+ sp 272) 24))",
    }
    # Refine the previous broad object bound to the physically writable ranges:
    # cache counters and the contiguous hidden/norm/attention/projection/FFN work.
    write_intervals = regions[:3] + [
        ("(+ obj 40)", 16),
        ("(+ obj 80)", 8),
        ("(+ obj 104)", 69632),
        ("cache", "(* 229376 cap)"),
    ]
    for key, p, n in [
        ("model", "model", 1192099840),
        ("logits", "logits", 607744),
        ("model_and_layer_count", "obj", 40),
        ("cache_shape_and_pointer", "(+ obj 56)", 24),
        ("cache_active_and_owner", "(+ obj 88)", 16),
    ]:
        g["preserved_" + key] = (
            "(and "
            + " ".join(f"(sep {a} {m} {p} {n})" for a, m in write_intervals)
            + ")"
        )
    for off, n in [*((i, 8) for i in PERSISTENT), (140, 4), (152, 8), (224, 24)]:
        g[f"persistent_{off}_{n}"] = (
            f"(=> (and (<= {off} off) (< off {off + n})) (persists off))"
        )
    return discharge(domain, [], g, solver)


def output_and_ffn(step, solver):
    s = Trace()
    b = Address("layerbase")
    s.pc = ATTENTION_RETURN
    s.sp = Address("stack")
    s.regs = [f"x{i}" for i in range(31)]
    s.regs[0] = 255
    s.regs[19] = Address("obj")
    s.regs[20] = b
    s.regs[22] = OUT
    s.regs[23] = 4200
    s.regs[24] = 2
    s.regs[25] = Address("obj", 8296)
    s.slots = {Address("stack", i): f"save{i}" for i in PERSISTENT}
    s.slots.update(
        {
            Address("stack", 88): Address("obj", 40),
            Address("stack", 144): Address("obj", PROJECTED),
            Address("stack", 152): "layer",
            Address("stack", 224): 2,
            Address("stack", 232): b.plus(2 * 4195328),
            Address("stack", 240): 4194304,
        }
    )
    old = dict(s.slots)
    v0 = s.regs[21], s.regs[25]
    props = output_suffix(step, s, b)
    props["before_ffn_norm"] = {
        "live_spills": str(
            all(
                old[Address("stack", i)] == s.slots[Address("stack", i)]
                for i in PERSISTENT
            )
        ).lower(),
        "live_registers": both(
            equal(s.regs[19], Address("obj")),
            equal(s.regs[20], b),
            equal(s.regs[21], v0[0]),
            equal(s.regs[24], 2),
            equal(s.regs[25], v0[1]),
            equal(s.regs[29], "x29"),
            equal(s.regs[30], NORM_RETURN),
        ),
    }
    after_return(s, NORM)
    props.update({"ffn_" + k: v for k, v in caller(step, s, b).items()})
    decl = DECL + "".join(f"(declare-const save{i} (_ BitVec 64))" for i in PERSISTENT)
    return {k: discharge(decl, [], g, solver) for k, g in props.items()}
