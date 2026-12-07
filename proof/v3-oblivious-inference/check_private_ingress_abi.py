"""Verify the candidate's private slice pointer from authenticated dispatch to stdin write."""
import argparse
from hashlib import sha256
from pathlib import Path

from capstone import Cs, CS_ARCH_X86, CS_MODE_64
from check_recipient_completion_order import Routine, require
from check_recipient_slot_count import Image

ORIGIN = "1f883a0341538c7cadefc3ce3fa6dae339fd6270c97f9a775d714809626d96a1"


def preserved(image, decoder, body, first, stop, names):
    pending = [first]
    checked = set()
    while pending:
        pc = pending.pop()
        if pc in checked or pc == stop or not body.reaches(pc, stop):
            continue
        checked.add(pc)
        ins, = decoder.disasm(image.load(pc, 15, 5), pc, count=1)
        _, writes = ins.regs_access()
        require(names.isdisjoint(ins.reg_name(reg) for reg in writes),
                f"record address register overwritten at {pc:x}")
        if ins.mnemonic == "call":
            require("rbp" in names or "r13" in names, "call before saving caller-owned register")
        pending.extend(body.edges[pc])
    require(checked, "empty register-preservation interval")


def check(path):
    image = Image(path)
    require(sha256(image.data).hexdigest() == ORIGIN, "unexpected candidate")
    decoder = Cs(CS_ARCH_X86, CS_MODE_64)
    decoder.detail = True
    for entry, stop, sequence in [
        (0x1aadb0, 0x1aaf73, [(0x1aaf54, "mov", "0x70(%rsp),%rcx"),
         (0x1aaf69, "cmp", "$0x41,%r12"), (0x1aaf6d, "jne", "1aafd0 "),
         (0x1aaf6f, "lea", "0x9(%rcx),%rdi"), (0x1aaf73, "call", "1ad910 ")]),
        (0x1ad910, 0x1add00, [(0x1ad94e, "mov", "%rdi,%r13"), (0x1adcfd, "mov", "%r13,%rsi"),
         (0x1add00, "call", "1a6690 ")]),
        (0x1a6690, 0x1a7132, [(0x1a66ce, "mov", "%rsi,%rbp"), (0x1a712a, "mov", "$0x41,%edx"),
         (0x1a712f, "mov", "%rbp,%rsi"), (0x1a7132, "call", "1ae0e0 ")])]:
        body = Routine(path, entry, image.sizes[entry])
        require(body.reaches(entry, stop), "unreachable consumer")
        for pc, op, args in sequence:
            body.instruction(pc - entry, op, args)
            require(not body.reaches(entry, stop, pc), "bypass of private body forwarding")
        if entry == 0x1aadb0:
            require(not body.reaches(0x1aafd0, stop), "rejected width reaches delivery")
            preserved(image, decoder, body, 0x1aaf59, 0x1aaf6f, {"rcx","ecx","cx","ch","cl"})
        elif entry == 0x1ad910:
            preserved(image, decoder, body, entry, 0x1ad94e, {"rdi","edi","di","dil"})
            preserved(image, decoder, body, 0x1ad951, 0x1adcfd, {"r13","r13d","r13w","r13b"})
        else:
            preserved(image, decoder, body, entry, 0x1a66ce, {"rsi","esi","si","sil"})
            preserved(image, decoder, body, 0x1a66d1, 0x1a712f, {"rbp","ebp","bp","bpl"})


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("origin", type=Path)
    check(cli.parse_args().origin)
    print("65-byte authenticated body pointer forwarded unchanged to the stdin writer")
