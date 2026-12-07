#!/usr/bin/env python3
"""Check every dynamic instruction of the first linked 1,024-word BF16 RMSNorm."""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import struct
import tempfile

from check_decoder import HERE, IMAGES, ROOT, integration
from check_large_zero import solve
from check_norm_call import run as first_norm_call
from check_norm_sqrt import verify as sqrt_proof
from norm_body import Address, FRAMED_LAYOUT, Machine, NORM, RETURN, Terms, WIDTH


def fp_laws(solver):
    definitions = (HERE / "norm_fp.smt2").read_text()
    laws = {}
    for name, op in (("add", "add"), ("mul", "mul"), ("div32", "div")):
        # Isolate exceptional and numeric cases; no division or multiplication
        # circuit is needed to show two copies of the same IEEE operation agree.
        actual = f"(canonical ({name} a b))"
        expected = f"(encode (fp.{op} RNE (value (canonical a)) (value (canonical b))))"
        laws[name + "_nan"] = f"(=> (or (nan a) (nan b)) (= {actual} {expected}))"
        laws[name + "_numeric"] = f"(=> (not (or (nan a) (nan b))) (= {actual} {expected}))"
    laws["multiply_order"] = "(= (canonical (mul a b)) (canonical (mul b a)))"
    laws["bf16_assembly"] = """(= (bvor (bvshl (bvand a #x000000ff) #x00000018)
                                         (bvshl (bvand b #x000000ff) #x00000010))
             (concat ((_ extract 7 0) a) ((_ extract 7 0) b) #x0000))"""
    laws["width_conversion"] = "(= (encode ((_ to_fp 8 24) RNE #x00000400)) #x44800000)"
    for name, goal in laws.items():
        # Normalize the two significand products after IEEE lowering. This
        # avoids a Boolean search to rediscover commutativity of integer MUL.
        check = (
            "(check-sat-using (then simplify fpa2bv "
            "(using-params simplify :som true :sort_sums true) smt))"
            if name == "multiply_order"
            else "(check-sat)"
        )
        if solve(solver, definitions + "\n(assert (not " + goal + "))\n" + check) != ["unsat"]:
            raise ValueError("floating-point or byte law failed: " + name)
    return list(laws)


def spec(t, width=WIDTH):
    """Independent serial reduction and per-lane output equations."""
    total = t.make("bits", 0)
    for i in range(width):
        x = t.make("input", i)
        total = t.make("add", total, t.make("mul", x, x))
    arg = t.make(
        "add",
        t.make(
            "div",
            total,
            t.make("bits", struct.unpack("<I", struct.pack("<f", width))[0]),
        ),
        t.make("bits", 0x358637BD),
    )
    scale = t.make("div", t.make("bits", 0x3F800000), t.make("sqrt_bits", arg))
    out = {}
    for i in range(width):
        w = t.make(
            "or",
            t.make("lsl", t.make("byte", 2 * i + 1), 24),
            t.make("lsl", t.make("byte", 2 * i), 16),
        )
        out[i] = t.make("mul", t.make("mul", scale, t.make("input", i)), w)
    return total, arg, out


def prove(code, width=WIDTH, return_pc=RETURN, layout=FRAMED_LAYOUT):
    t = Terms()
    state = Machine(code, t, width, return_pc, layout)
    steps = state.execute()
    total, arg, out = spec(t, width)
    checks = {
        "positive_zero_serial_fold": state.reduction == total,
        "regularized_argument": state.sqrt_argument == arg,
        "all_bf16_output_words": state.output == out,
        "sqrt_called_once": state.sqrt_calls == 1,
        "ordered_loop_counts": state.pcs[layout.reduction_loop] == width // 8 and state.pcs[layout.output_loop] == width,
        "original_return": state.pc == return_pc
        and state.x[30] == return_pc
        and state.sp == Address("stack", 64),
        "preserved_registers": state.x[19:30] == [f"incoming_x{i}" for i in range(19, 30)],
    }
    stack = Counter({("stack", n, 8): 1 for n in (0, 8, 16, 32, 40, 48, 56)})
    reads = stack + Counter({("descriptor", n, 8): 1 for n in (0, 8, 16)})
    reads.update({("input", 4 * i, 4): 2 for i in range(width)})
    reads.update({("weight", i, 1): 1 for i in range(2 * width)})
    writes = stack + Counter({("out", 4 * i, 4): 1 for i in range(width)})
    checks["complete_read_footprint"] = state.reads == reads
    checks["complete_write_footprint"] = state.writes == writes
    return checks, {
        "instructions_executed_in_norm": steps,
        "distinct_instructions": len(state.pcs),
        "reduction_iterations": state.pcs[layout.reduction_loop],
        "output_iterations": state.pcs[layout.output_loop],
    }


def full_trace_queries(code, solver, width=WIDTH, return_pc=RETURN, layout=FRAMED_LAYOUT):
    # Separate machine and specification node tables. An uninterpreted word sort
    # gives stronger wiring obligations than a particular FP arithmetic model.
    actual, model = Terms(), Terms()
    machine = Machine(code, actual, width, return_pc, layout)
    machine.execute()
    total, argument, output = spec(model, width)
    functions, leaves, constraints = set(), set(), []
    for prefix, graph in (("m", actual), ("s", model)):
        for idx, (kind, *args) in enumerate(graph.nodes):
            if kind in ("bits", "input", "byte"):
                expr = f"{kind}_{args[0]}"
                leaves.add(expr)
            else:
                operation = f"lsl{args[1]}" if kind == "lsl" else kind
                refs = args[:1] if kind == "lsl" else args
                if any(arg is None for arg in refs):
                    raise ValueError("uninitialized SIMD value")
                functions.add((operation, len(refs)))
                expr = f"({operation} " + " ".join(prefix + str(i) for i in refs) + ")"
            var = prefix + str(idx)
            constraints.append(f"(declare-const {var} Word)(assert (= {var} {expr}))")
    declarations = ["(set-logic QF_UF)", "(declare-sort Word 0)"]
    declarations += [f"(declare-const {v} Word)" for v in sorted(leaves)]
    declarations += [
        f"(declare-fun {op} ({' '.join(['Word'] * n)}) Word)" for op, n in sorted(functions)
    ]
    goals = {
        "ordered_reduction": f"(= m{machine.reduction} s{total})",
        "sqrt_argument": f"(= m{machine.sqrt_argument} s{argument})",
        "all_outputs": "(and "
        + " ".join(f"(= m{machine.output[i]} s{output[i]})" for i in range(width))
        + ")",
    }
    queries = [f"(push)(assert (not {g}))(check-sat)(pop)" for g in goals.values()]
    responses = solve(solver, "\n".join(declarations + constraints + queries))
    if responses != ["unsat"] * len(goals):
        raise ValueError(f"whole-trace dataflow counterexample: {responses}")
    return dict(zip(goals, responses))


def concrete_witness(code, claim, sample, width=WIDTH, layout=FRAMED_LAYOUT):
    from norm_reference import op, root, samples

    t = Terms()
    machine = Machine(code, t, width, layout=layout)
    machine.execute()
    if claim == "preserved_registers":
        return machine.x[19] != "incoming_x19"
    if isinstance(sample, int):
        xs = [0] * width
        xs[sample] = 0x3F800000
        ws = [0x3F80] * width
    else:
        xs, ws = next((xs, ws) for name, xs, ws in samples() if name == sample)
    total, arg, out = spec(t, width)
    values = []
    for kind, *children in t.nodes:
        a = children[0]
        if kind == "bits":
            value = a
        elif kind == "input":
            value = xs[a]
        elif kind == "byte":
            value = (ws[a // 2] >> (8 * (a % 2))) & 255
        elif kind == "lsl":
            value = (values[a] << children[1]) & 0xFFFFFFFF
        elif kind == "or":
            value = values[a] | values[children[1]]
        elif kind == "sqrt_bits":
            value = root(values[a])
        else:
            value = op(kind, values[a], values[children[1]], False)
        values.append(value)
    if claim == "positive_zero_serial_fold":
        return values[machine.reduction] != values[total]
    if claim == "regularized_argument":
        return values[machine.sqrt_argument] != values[arg]
    return any(values[machine.output[i]] != values[out[i]] for i in range(width))


def mutations(code):
    cases = [
        ("cross_vector_product", 0xB3A718, 0x6E22DC21, "positive_zero_serial_fold"),
        ("take_wrong_lane", 0xB3A720, 0x5E140423, "positive_zero_serial_fold"),
        ("drop_square", 0xB3A730, 0x1E242800, "positive_zero_serial_fold"),
        ("duplicate_final_square", 0xB3A750, 0x1E212800, "positive_zero_serial_fold"),
        ("wrong_epsilon", 0xB3A784, 0x5286F788, "regularized_argument"),
        ("multiply_for_variance", 0xB3A78C, 0x1E210800, "regularized_argument"),
        ("wrong_reciprocal", 0xB3A7A8, 0x1E211800, "all_bf16_output_words"),
        ("reuse_weight_low_byte", 0xB3A870, 0x3940010C, "all_bf16_output_words"),
        ("weight_shift_23", 0xB3A884, 0x5309218C, "all_bf16_output_words"),
        ("omit_weight_factor", 0xB3A890, 0x1E210821, "all_bf16_output_words"),
        ("write_scale", 0xB3A894, 0xBC0046A0, "all_bf16_output_words"),
        ("restore_x19_from_x20_slot", 0xB3A944, 0xA94353F3, "preserved_registers"),
    ]
    rejected = {}
    for name, pc, word, claim in cases:
        candidate = bytearray(code)
        struct.pack_into("<I", candidate, pc - NORM, word)
        checks, _ = prove(candidate)
        if checks[claim]:
            raise ValueError(f"mutation {name} survived {claim}")
        spikes = {
            "cross_vector_product": 0,
            "take_wrong_lane": 1,
            "drop_square": 1,
            "duplicate_final_square": 6,
        }
        sample = spikes.get(name, "signed_zero" if name == "wrong_epsilon" else "rounding")
        if not concrete_witness(candidate, claim, sample):
            raise ValueError(f"{name} lacked a numerical or register counterexample")
        rejected[name] = {
            "claim": claim,
            "witness": f"one at lane {sample}"
            if isinstance(sample, int)
            else sample
            if claim != "preserved_registers"
            else "original X19",
        }
    return rejected


def run(elf, solver, controls):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    if digest not in IMAGES:
        raise ValueError("unrecognized service ELF")
    caller = first_norm_call(elf, solver, False)
    layout = json.loads((HERE / "norm-call-layout.json").read_text())
    layout.update(json.loads((HERE / "norm-sqrt-layout.json").read_text()))
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        integration.bind_code(elf, work, digest, {key: layout[key] for key in ("norm", "sqrtf")})
        code = (work / "norm.bin").read_bytes()
        sqrt = sqrt_proof((work / "sqrtf.bin").read_bytes(), solver, controls)
    checks, counts = prove(code)
    if not all(checks.values()):
        raise ValueError(f"false native postcondition: {checks}")
    return {
        "elf_sha256": digest,
        "source_model_sha256": {
            str(path): hashlib.sha256((ROOT / path).read_bytes()).hexdigest()
            for path in ("src/transformer.rs", "src/native_float.rs", "src/sqrt.rs")
        },
        "norm_sha256": layout["norm"]["sha256"],
        "sqrt_sha256": layout["sqrtf"]["sha256"],
        "sqrt": sqrt,
        "checks": checks,
        "caller_obligations": sum(len(v) for v in caller["queries"].values()),
        "trace": counts,
        "z3_laws": fp_laws(solver),
        "whole_trace_queries": full_trace_queries(code, solver),
        "controls": mutations(code) if controls else {},
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3")
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.solver, a.controls), indent=2))
