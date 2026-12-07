"""Check the optimized standalone token transfer against the audited x86 body."""
import hashlib
from pathlib import Path
import re
import subprocess


def check(archive):
    symbols = subprocess.check_output(["nm", "-S", archive], text=True, stderr=subprocess.DEVNULL)
    (address, symbol), = re.findall(r"^([0-9a-f]+) [0-9a-f]+ [tT] (\S*16fixed_token_copy8transfer)$", symbols, re.M)
    disassembly = subprocess.check_output(["objdump", "-dw", "--disassemble=" + symbol, archive], text=True)
    raw = bytearray()
    lengths = {}
    for line in disassembly.splitlines():
        fields = line.split("\t")
        if len(fields) == 3:
            assert int(fields[0].strip().rstrip(":"), 16) == int(address, 16) + len(raw)
            offset = len(raw)
            raw.extend(bytes.fromhex(fields[1]))
            lengths[offset] = len(raw)-offset
    # The two JNE backedges follow INC and CMP 261. The first array
    # operand loads scratch[i]. The other two load and store output[i].
    # The remaining memory operands are stack slots and the credit debit.
    assert len(raw) == 114
    assert hashlib.sha256(raw).hexdigest() == "3bc7f2a684905f460aeb63f84735d7ff374c685687412d88d5a93d92de21047e"

    # Check the stopped-prefix formula against the decoded instruction
    # boundaries, including stops after the read but before its write.
    pc = accesses = steps = 0
    visits = {0x37: 0, 0x6b: 0}
    while pc < len(raw):
        steps += 1
        accesses += pc in (0x1b, 0x49, 0x5f)
        if steps <= 4:
            expected = 0
        elif steps < 3397:
            rounds, part = divmod(steps-4, 13)
            expected = rounds + (part >= 5)
        elif steps <= 3399:
            expected = 261
        elif steps < 7053:
            rounds, part = divmod(steps-3399, 14)
            expected = 261 + 2*rounds + (part >= 4) + (part >= 11)
        else:
            expected = 783
        assert accesses == expected
        if pc in visits:
            visits[pc] += 1
            if visits[pc] < 261:
                pc = 0x10 if pc == 0x37 else 0x40
                continue
        pc += lengths[pc]
    assert steps == 7056 and accesses == 783


def check_profile(path, checksum):
    from check_cache import instructions
    from check_composition_native import transfers
    from check_wipe import block
    from compare_response_decoder import Image
    image = Image(path, checksum)
    def code(suffix):
        name, = [n for n in image.functions if n.endswith(suffix)]
        return instructions(path, name, image.functions[name])

    check(path)
    transfer = min(code("16fixed_token_copy8transfer"))
    driver = code("14byte_tokenizer9encode_at")
    join = code("13byte_emission15encode_composed")
    e, j = min(driver), min(join)
    call = f"call {transfer:x}"
    assert transfers(driver,e,max(driver)+1).count(call)==2
    block(driver,e+0x171,f"mov $0x105,%esi\nmov %eax,%edx\nmov %r15,%r8\nmov %rbx,%r9\n{call}")
    block(driver,e+0x480,f"lea (%rdx,%r15,1),%r8\nmov %rcx,%rdi\nmov %r15,%rsi\nxor %edx,%edx\nmov %r9,%rcx\nmov %rbx,%r9\n{call}")
    block(join,j+0x29d,"movq $0x105,0x10(%rsp)")
    block(join,j+0x30f,f"call {e:x}\nadd $0x30,%rsp\ncmpq $0x0,0x10(%rsp)\nje {j+0x363:x}")
    block(join,j+0x340,f"mov $0x105,%esi\nmov $0x105,%r8d\nmov %r14,%rdi\nxor %edx,%edx\nmov %r13,%rcx\nmov %rbx,%r9\n{call}\ncmpq $0x0,0x10(%rsp)\njne {j+0x340:x}")


if __name__ == "__main__":
    import argparse
    from trusted_mailbox_epoch import FULL_OUTPUT_CLIENT, FULL_OUTPUT_ENCODER
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("--profile", choices=("client", "encoder"))
    args = parser.parse_args()
    if args.profile:
        check_profile(args.artifact, FULL_OUTPUT_CLIENT if args.profile == "client" else FULL_OUTPUT_ENCODER)
    else:
        check(args.artifact)
