"""Verify a fixed FP initializer in an offline specialized supervised worker ELF."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import tempfile

from check_cache import instructions
from check_div_value import check as division
from check_exp_value import check_body as exponential
from check_mailbox_float import initialization_controls
from check_public_lifetime_machine import retirement
from check_sqrt import output
from check_sqrt_value import check_body as square_root
from check_supervised_fp import explicit_writers
from check_supervised_selector import selector, mutation_control
from check_supervised_norm import check as rms_norm
from check_timed_poll import dominates
from compare_stack_wipe import relocations, symbols


def worker_guard(image, *, check_decode=False):
    names = symbols(image)
    slots = relocations(image)
    worker, = [name for name in names.values()
               if "28___rust_begin_short_backtraceNCNCINv" in name
               and "16supervised_model8exchange" in name]
    code = instructions(image, worker, "t")
    valid, = [pc for pc, name in names.items() if name.endswith("13nitro_service14fp_environment5valid")]
    initializer = initialization_controls(image, valid)
    direct_calls = [pc for pc, (_, asm) in code.items() if asm == f"call {initializer:x}"]
    if len(direct_calls) != 1:
        raise ValueError("worker must call the verified initializer directly")
    call, = direct_calls
    test, _ = code[call]
    branch, asm = code[test]
    if asm != "test %al,%al":
        raise ValueError("different initializer result test")
    success, asm = code[branch]
    cond = re.fullmatch(r"je ([0-9a-f]+)", asm)
    if not cond:
        raise ValueError("different initializer failure branch")
    failure = int(cond[1], 16)
    targets = []
    decoders = []
    for pc, (end, asm) in code.items():
        op, _, dest = asm.partition(" ")
        if op.startswith("j") and int(dest, 16) in (test, branch):
            raise ValueError("branch bypasses initializer result setup")
        operand = re.fullmatch(r"call \*(-?0x[0-9a-f]+)\(%rip\)", asm)
        if operand:
            callee = names.get(slots.get(end+int(operand[1], 16)), "")
            if callee.endswith("9v3_decode8generate"):
                targets.append(pc)
            if callee.endswith("7v3_wire14decode_request"):
                decoders.append(pc)
    generate, = targets
    if check_decode:
        decode, = decoders
        dominates(code, generate, (decode, code[decode][0]))
        targets.append(decode)
    for target in targets:
        for edge in ((call, test), (test, branch), (branch, success)):
            dominates(code, target, edge)
    # Ordinary intraprocedural CFG, with calls returning to their successor.
    # Check that failure cannot even retry initialization before generation.
    todo = [failure]
    seen = set()
    while todo:
        pc = todo.pop()
        if pc in seen:
            continue
        seen.add(pc)
        if pc in targets or pc in (call, test, branch):
            raise ValueError("failed initializer can reach evaluation or retry")
        end, asm = code[pc]
        op, _, args = asm.partition(" ")
        if op.startswith("j"):
            todo.append(int(args, 16))
        if op not in ("jmp", "ret", "ud2"):
            todo.append(end)
    return call, branch, valid, initializer, generate


def check(image, z3):
    call, branch, valid, initializer, generate = worker_guard(image)
    writers = explicit_writers(image, initializer)
    public_lifetime = retirement(image)
    selection = selector(image)
    selector_control = mutation_control(image)
    section, = [row.split() for row in output("objdump", "-h", image).splitlines()
                if row.split()[1:2] == [".text"]]
    bias = int(section[5], 16) - int(section[3], 16)
    data = image.read_bytes()
    mutations = [
        (call, b"\xe8"+(initializer-call-5).to_bytes(4, "little", signed=True),
         b"\xe8"+(valid-call-5).to_bytes(4, "little", signed=True),
         "worker must call the verified initializer directly"),
        (branch, b"\x0f\x84", b"\x0f\x85", "different initializer failure branch"),
    ]
    with tempfile.TemporaryDirectory() as directory:
        changed = Path(directory) / "service"
        for pc, old, new, diagnostic in mutations:
            loc = pc+bias
            if data[loc:loc+len(old)] != old:
                raise ValueError("different worker mutation site")
            changed.write_bytes(data[:loc]+new+data[loc+len(old):])
            try:
                worker_guard(changed)
            except ValueError as error:
                if str(error) != diagnostic:
                    raise
            else:
                raise ValueError("accepted altered initializer gate")
    division(image, z3)
    square_root(image, z3)
    widths = rms_norm(image, z3)
    symbol_rows = [line.split() for line in output("nm", image).splitlines()]
    candidates = [(suffix, kind) for suffix, kind in (("12native_float3exp", "T"), ("7v3_math3exp", "t"))
                  if any(row[1:2] == [kind] and row[-1].endswith(suffix) for row in symbol_rows)]
    if len(candidates) != 1:
        raise ValueError("expected one supported exponential implementation")
    exp = exponential(image, z3, *candidates[0])
    return dict(service_sha256=hashlib.sha256(data).hexdigest(), bytes=len(data),
                direct_call=hex(call), initializer=hex(initializer), generate_call=hex(generate),
                fp_writers=writers, rms_norm_widths=widths, exponential=exp, retirement=public_lifetime,
                selector_instructions=selection["instructions_through_ret"], rejected_selector_mutation=selector_control,
                rejected_readback_only=True, rejected_inverted_branch=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service", type=Path)
    cli.add_argument("z3", type=Path)
    cli.add_argument("--require-measured-service", action="store_true",
                     help="require the specialized offline image's service member")
    args = cli.parse_args()
    if args.require_measured_service:
        evidence = json.loads(Path(__file__).with_name("specialized-worker-300-image-evidence.json").read_text())
        identity = {"bytes": args.service.stat().st_size, "sha256": hashlib.sha256(args.service.read_bytes()).hexdigest()}
        if identity != evidence["service"] or identity != evidence["image"]["customer_files"]["rootfs/service"]:
            raise ValueError("different service from measured specialized image")
    result = check(args.service, args.z3)
    if args.require_measured_service and any(result[key] != value for key, value in evidence["worker_check"].items()):
        raise ValueError("specialized worker result differs from the recorded machine check")
    print(json.dumps(result, indent=2))
