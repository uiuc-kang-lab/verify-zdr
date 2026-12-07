"""Check the measured fixed input reader and final request masking instructions."""
import argparse
from pathlib import Path
import re
import subprocess

from canonical_candidate_profile import PRELOADED_RECIPIENT, supervised_evidence
from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_wipe import block
from compare_response_decoder import Image
from trusted_mailbox_epoch import preloaded_record


def check_mask(code, accept, *, begin=0x795a14, end=0x79602a, base="rsp", start=0x110):
    # Each stack byte starts with its own symbolic identity. The mask in
    # xmm0 occupies the low eight lanes following pshuflw. xmm1 has 16.
    length = 1052
    memory = list(range(start + length + 16))
    zero, mask = -1, -2
    selected = mask if accept else zero
    registers = {"%xmm0": [selected]*8 + [zero]*8, "%xmm1": [selected]*16}
    stores = []
    reads = []
    def offset(operand):
        match = re.fullmatch(rf"(?:0x([a-f0-9]+))?\(%{base}\)", operand)
        if not match:
            raise ValueError("nonconstant memory operand in request mask")
        return int(match[1] or "0", 16)

    pc = begin
    while pc != end:
        pc, asm = code[pc]
        op, operands = asm.split()
        source, dest = operands.split(",")
        if op == "pand":
            if source in registers:
                a = registers[source]
            else:
                at = offset(source)
                reads.extend(range(at, at+16))
                a = memory[at:at+16]
            b = registers[dest]
            if len(a) != 16 or len(b) != 16:
                raise ValueError("short SIMD operand")
            def intersect(x, y):
                if zero in (x, y):
                    return zero
                if mask in (x, y):
                    return y if x == mask else x
                raise ValueError("unexpected data-dependent mask")
            registers[dest] = list(map(intersect, a, b))
        else:
            width = {"movdqa": 16, "movdqu": 16, "movq": 8, "movd": 4}[op]
            if source.startswith("%"):
                at = offset(dest)
                stores.extend(range(at, at+width))
                memory[at:at+width] = registers[source][:width]
            else:
                at = offset(source)
                reads.extend(range(at, at+width))
                registers[dest] = memory[at:at+width] + [zero]*(16-width)
    addresses = list(range(start, start+length))
    if base in ("rbx", "rdi") and sorted(reads) != addresses:
        raise ValueError("request reads did not cover exactly the supplied buffer")
    if sorted(stores) != addresses or memory[start:start+length] != (addresses if accept else [zero]*length):
        raise ValueError("request stores did not cover and select exactly 1052 bytes")


def check(path, reference):
    pin = supervised_evidence(PRELOADED_RECIPIENT)["reference"]["sha256"]
    image = Image(path, pin)
    code = instructions(path, "22v3_preloaded_recipient12read_request", "t")
    block(code, 0x795777, "lea 0x30(%rsp),%rsi\nmov $0x41,%edx")
    for pc, suffix in ((0x795781,"4Read10read_exact"), (0x7959ac,"19prepare_padded_read"),
                       (0x7959ea,"14encode_request")):
        if not image.names[indirect_target(image,code[pc])].endswith(suffix):
            raise ValueError("different input, preparation or encoding call")
    block(code, 0x7958d7, "xor %r12d,%r12d")
    block(code, 0x7958e8, "mov 0x30(%rsp),%r14d")
    copies = []
    for offset in range(0, 64, 16):
        copies.extend((f"movups {0x31+offset:#x}(%rsp),%xmm0",
                       f"movups %xmm0,{0x91+offset:#x}(%rsp)"))
    block(code, 0x79593c, "\n".join(copies))
    block(code, 0x79598c, "cmp $0x41,%r14b\nsetb %bpl\ncmovae %r12d,%r14d\nmovzbl %r14b,%edx")
    block(code, 0x7959cd, "mov $0x0,%esi\ntest %r14b,%r14b\nsete %al\njne 7959de\nmov 0x10(%rsp),%esi\nand %al,%bpl")
    block(code, 0x7959f0, """neg %bpl
mov %bpl,0x18(%rsp)
lea 0x18(%rsp),%rax
movzbl 0x18(%rsp),%eax
movd %eax,%xmm0
punpcklbw %xmm0,%xmm0
pshuflw $0x0,%xmm0,%xmm0
pshufd $0x44,%xmm0,%xmm1""")
    for accept in (False, True):
        check_mask(code, accept)

    # A dropped final store leaves the rejected request partly initialized.
    end, _ = code[0x796021]
    changed = dict(code)
    changed[0x796021] = (end, "movd %xmm1,0x524(%rsp)")
    try:
        check_mask(changed, False)
    except ValueError:
        pass
    else:
        raise ValueError("accepted missing final mask store")

    check_envelopes(path, reference)


def check_envelopes(path, reference):
    def run(binary, data):
        return subprocess.run([binary,"encode-input"],input=data,capture_output=True,timeout=60)
    for prompt in (b"", b"hello", "Привет!".encode(), "각".encode()*21, b"a"*64,
                   b"a"*65, b"\xff", b"a\0b"):
        old = run(reference, prompt)
        old.check_returncode()
        for fill in (0, 255):
            record = bytearray(preloaded_record(prompt))
            if len(prompt)<64:
                record[1+len(prompt):] = bytes([fill])*(64-len(prompt))
            new = run(path, record)
            if new.returncode or new.stderr or len(new.stdout)!=1052 or new.stdout!=old.stdout:
                raise ValueError("different token envelope")
    prompt = "Привет!".encode()
    envelope = preloaded_record(prompt)
    with subprocess.Popen([path, "encode-input"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, bufsize=0) as proc:
        proc.stdin.write(envelope[:1])
        proc.stdin.write(envelope[1:])
        try:
            proc.wait(timeout=60)
        except subprocess.TimeoutExpired:
            proc.kill()
            raise
        if proc.returncode or proc.stdout.read()!=run(reference,prompt).stdout or proc.stderr.read():
            raise ValueError("helper failed to finish while the input owner retained its writer")
    for length in (66, 255):
        result = run(path,bytes([length])+bytes(range(64)))
        if result.returncode or result.stdout != bytes(1052):
            raise ValueError("out-of-range length accepted")
    short = run(path, bytes(64))
    if not short.returncode or short.stdout:
        raise ValueError("truncated input admitted")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("helper",type=Path)
    cli.add_argument("ordinary_helper",type=Path)
    args = cli.parse_args()
    check(args.helper,args.ordinary_helper)
    print("Checked input width, selection and 1052 masked output bytes for both outcomes")
