"""Replay the scalar division, square root and exponential proofs on an enrolled service."""
import argparse
import json
from pathlib import Path
import re
import struct
import tempfile

from canonical_candidate_profile import PUBLIC_LIFETIME, SPECIALIZED_WORKER, SUPERVISED_IMAGES, check_supervised_service
from check_binary32_div import schedule
from check_cache import instructions
from check_mailbox_float import initialization_controls, check_masks
from check_div_value import check as division
from check_exp_value import check as exponential, check_body
from check_sqrt import check as sqrt_trace, output
from check_sqrt_value import check as square_root
from check_supervised_capture import checked_capture
from check_supervised_fp import initialization_argument, explicit_writers, mutation_controls
from check_supervised_norm import check as norm
from check_timed_poll import dominates
from check_worker_receive import checked_worker_receive
from check_wipe import block
from compare_stack_wipe import relocations, symbols


def worker_fp_guard(image):
    names = symbols(image)
    slots = relocations(image)
    worker, = [name for name in names.values()
               if "28___rust_begin_short_backtraceNCNCINv" in name
               and "16supervised_model8exchange" in name]
    code = instructions(image, worker, "t")
    entry = min(code)
    # Both enrolled closures use the same layout for the captured callback.
    success = block(code, entry + 0x88,
                    f"call *0x10(%r14)\ntest %al,%al\nje {entry + 0x227:x}")
    branch = entry + 0x8e
    targets = []
    for pc, (end, asm) in code.items():
        operand = re.fullmatch(r"call \*(-?0x[0-9a-f]+)\(%rip\)", asm)
        if operand:
            dest = slots.get(end + int(operand[1], 16))
            if names.get(dest, "").endswith("9v3_decode8generate"):
                targets.append(pc)
    target, = targets
    dominates(code, target, (branch, success))
    return hex(target)


def altered_multiplier(image, z3, profile):
    symbol, kind = ("7v3_math3exp", "t") if profile == PUBLIC_LIFETIME else ("12native_float3exp", "T")
    code = instructions(image, symbol, kind)
    end, instruction = code[min(code) + 0x75]
    match = re.fullmatch(r"movss (-?0x[0-9a-f]+)\(%rip\),%xmm2", instruction)
    if not match:
        raise ValueError("different exponential range multiplier load")
    address = end + int(match[1], 16)
    section, = [line.split() for line in output("objdump", "-h", image).splitlines()
                if line.split()[1:2] == [".rodata"]]
    size, base, file_offset = (int(section[i], 16) for i in (2, 3, 5))
    if not base <= address <= base + size - 4:
        raise ValueError("range multiplier outside read-only data")
    offset = file_offset + address - base
    data = bytearray(image.read_bytes())
    if data[offset:offset+4] != struct.pack("<f", 1.4426950408889634):
        raise ValueError("different original range multiplier")
    data[offset] ^= 1
    with tempfile.TemporaryDirectory() as temp:
        changed = Path(temp)/"changed-service"
        changed.write_bytes(data)
        try:
            check_body(changed, z3, symbol, kind)
        except ValueError as error:
            if str(error) != "different range multiplier":
                raise
            return
        raise ValueError("accepted a changed range multiplier")


def check(image, z3, profile):
    identity = check_supervised_service(image, profile)
    if profile == SPECIALIZED_WORKER:
        from check_specialized_initializer import check as specialized
        result = specialized(image, z3)
        altered_multiplier(image, z3, profile)
        return dict(result, service=identity, profile=profile, rejected_multiplier_mutation=True)
    readback = instructions(image, "13nitro_service14fp_environment5valid", "t")
    initializer = initialization_controls(image, min(readback))
    caller = initialization_argument(image, initializer)
    writers = explicit_writers(image, initializer)
    mutation_controls(image, initializer, caller, readback)
    capture = checked_capture(image)
    receive = checked_worker_receive(image)
    guarded_generate = worker_fp_guard(image)
    check_masks()
    division(image, z3)
    square_root(image, z3, profile)
    widths = norm(image, z3)
    trace = exponential(image, z3, profile)
    altered_multiplier(image, z3, profile)
    return dict(service=identity, profile=profile, division_instructions=schedule(image),
                fp_initializer=hex(initializer), serve_model_caller=caller, fp_writers=writers,
                guarded_generate=guarded_generate, worker_capture=capture, worker_receive=receive,
                bf16_norm_widths=widths,
                square_root=sqrt_trace(image), exponential=trace, rejected_multiplier_mutation=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service", type=Path)
    cli.add_argument("z3", type=Path)
    cli.add_argument("--candidate-profile", choices=tuple(SUPERVISED_IMAGES), required=True)
    args = cli.parse_args()
    print(json.dumps(check(args.service, args.z3, args.candidate_profile), indent=2))
