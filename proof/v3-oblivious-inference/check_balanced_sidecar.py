"""Check the optional gated recipient's counted write loop and its real Linux syscall results."""
import argparse
from pathlib import Path
import re

from check_addressed_exit import check_kernel, normalized
from check_sidecar_gate import check_caller_frame, check_closed_reader, check_frames
from check_sqrt import disassemble
from check_wipe import block

from addressed_reference import BALANCED_GATE


def check_caller(binary, caller, after):
    # delivery_call resolved the preceding call to the enrolled decoder.
    main = normalized(caller)
    check_caller_frame(binary, main, after, balanced=True)
    start, end, code = disassemble(binary, "26v3_addressed_balanced_gate14write_and_exit", kind_expected="t")
    body = normalized(code)
    caller_end = block(main, after, f"""cmp $0x101,%rax
jae {min(main)+0x14f:x}
xor %ecx,%ecx
test %dl,%dl
mov $0x41,%edx
cmove %ecx,%edx
lea 0x40(%rsp),%rdi
mov %rax,%rsi
call {start:x}""")
    loop = block(body, start, """mov %edx,%r8d
mov %rsi,%rdx
mov %rdi,%rsi""")
    after_retry = block(body, loop, f"""mov $0x1,%eax
mov $0x1,%edi
syscall
cmp $0xfffffffffffffffc,%rax
je {loop:x}""")
    # The flags from cmp rax,remaining select the supplied status on a full
    # write (including zero), 74 otherwise. The short route requires *both*
    # a signed positive return and an unsigned return below the remaining count.
    short = start+0x3f
    terminal = block(body, after_retry, f"""mov $0x4a,%edi
cmp %rdx,%rax
cmove %r8d,%edi
setb %cl
test %rax,%rax
setg %r11b
test %r11b,%cl
jne {short:x}""")
    after_exit = block(body, terminal, "mov $0xe7,%eax\nsyscall")
    if block(body, after_exit,"ud2") != short:
        raise ValueError("unexpected fallthrough from exit_group")
    after_short = block(body, short, f"add %rax,%rsi\nsub %rax,%rdx\njmp {loop:x}")
    if block(body, after_short, "ud2") != end:
        raise ValueError("unexpected instructions after the short-write back edge")

    def span(lo, hi):
        return sum(lo <= pc < hi for pc in body)

    prefix = sum(after <= pc < caller_end for pc in main) + span(start, loop)
    retry = span(loop, after_retry)
    partial = span(loop, terminal) + span(short, after_short)
    finished = span(loop, after_exit)
    proof = Path(__file__).with_name("sidecar_instruction_count.rs").read_text()
    declared = dict(re.findall(r"^pub const BALANCED_(\w+):u64=(\d+);$", proof, re.M))
    if (prefix, retry, partial, finished) != tuple(int(declared[name])
            for name in ("PREFIX", "INTERRUPTED", "SHORT", "TERMINAL")):
        raise ValueError(f"changed prefix/retry/short/terminal costs {(prefix, retry, partial, finished)}")


def check(binary):
    from check_reply_output import check as check_decoder
    from sidecar_writer_cost import DECODER_COST

    if check_decoder(binary) != DECODER_COST:
        raise ValueError("changed decoder instruction count")
    check_kernel(binary, receipt_gate=True)
    check_closed_reader(binary)
    check_frames(binary)
    print(f"{19 + 23 + DECODER_COST + 12 + 15:,} gate-to-exit user instructions on one terminal return")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary", type=Path)
    check(cli.parse_args().binary)
