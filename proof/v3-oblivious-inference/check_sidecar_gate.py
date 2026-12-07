"""Check both source loads, mask lanes, destination stores and the call into the enrolled decoder."""
import argparse
from array import array
import fcntl
import os
from pathlib import Path
import select
import struct
import subprocess
import tempfile
import termios
import time

from addressed_reference import GATED_EXIT, REFUSED_EXIT_RECORD
from check_sqrt import disassemble
from check_wipe import block
from compare_response_decoder import Image


def check_caller_frame(binary, main, after, *, balanced=False):
    b = min(main)
    if balanced:
        from check_balanced_sidecar import BALANCED_GATE
        pin, caller = BALANCED_GATE, "26v3_addressed_balanced_gate"
    else:
        pin, caller = GATED_EXIT, "17v3_addressed_gate"
    image = Image(binary, pin)
    gate, end, code = disassemble(binary, caller+"13select_record", kind_expected="t")
    code = {pc:(next_pc, " ".join(asm.split("#")[0].split())) for pc,(next_pc,asm) in code.items()}
    # Compute the literal address from the end PC of the RIP-relative pandn.
    assert image.data(".rodata", code[gate+0x30][0]-0x1c0318, 16) == REFUSED_EXIT_RECORD
    assert block(code, gate, """cmpb $0x1,(%rsi)
sete %al
neg %al
mov %al,-0x1(%rsp)
lea -0x1(%rsp),%rax
movq 0x1(%rsi),%xmm0
movzbl -0x1(%rsp),%eax
movd %eax,%xmm1
punpcklbw %xmm1,%xmm1
pshuflw $0x0,%xmm1,%xmm1
pand %xmm1,%xmm0
movdqa %xmm1,%xmm2
pandn -0x1c0318(%rip),%xmm2
movq 0x9(%rsi),%xmm3
pand %xmm1,%xmm3
por %xmm0,%xmm2
movq %xmm2,(%rdi)
movq %xmm3,0x8(%rdi)
ret""") == end
    read_call = block(main,b+0x37,"lea 0x40(%rsp),%rdi\nlea 0x10(%rsp),%rsi\nmov $0x11,%edx")
    from check_bpe_tables_native import indirect_target
    end_read, operand = main[read_call]
    target = indirect_target(image, (end_read, operand.split(" #")[0]))
    assert image.names[target].endswith("4Read10read_exact") and "9StdinLock" in image.names[target]
    block(main, main[read_call][0],f"test %rax,%rax\njne {b+0x18b:x}")
    block(main,b+0x1a1,"mov $0xe7,%eax\nmov $0x4a,%edi\nsyscall")
    pos = block(main,b+0x84,f"lea 0x30(%rsp),%rbx\nlea 0x10(%rsp),%rsi\nmov %rbx,%rdi\ncall {gate:x}")
    start = pos
    pos = block(main,pos,"xorps %xmm0,%xmm0")
    for offset in range(0x130,0x30,-16):
        pos = block(main,pos,f"movaps %xmm0,{offset:#x}(%rsp)")
    pos = block(main,pos,"movq $0x0,0x8(%rsp)\nlea 0x8(%rsp),%rsi\nlea 0x40(%rsp),%rdx\nmov $0x100,%ecx\nmov %rbx,%rdi")
    # delivery_call resolved this very indirect call to decode_for_delivery.
    assert main[pos][0] == after and main[pos][1].startswith("call *")
    assert len(code) == 19 and sum(start <= pc < after for pc in main) == 23


def check_split(binary, frame, split, expected):
    with subprocess.Popen([binary], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, bufsize=0) as child:
        try:
            child.stdin.write(frame[:split])
            # A blocked Linux read on fd 0 after the prefix left the pipe
            # witnesses an incomplete application frame with the writer open.
            pending = array("i", [0])
            deadline = time.monotonic()+5
            while time.monotonic() < deadline:
                state = Path(f"/proc/{child.pid}/syscall").read_text().split()
                fcntl.ioctl(child.stdin, termios.FIONREAD, pending, True)
                if state[:2] == ["0", "0x0"] and pending[0] == 0:
                    break
                time.sleep(0.001)
            else:
                raise ValueError("incomplete sidecar frame did not block in read")
            if select.select([child.stdout], [], [], 0)[0]:
                raise ValueError("addressed output before the complete frame")
            output, error = child.communicate(input=frame[split:], timeout=15)
            if (child.returncode,output,error) != expected:
                raise ValueError("different result after completing the sidecar frame")
        finally:
            if child.poll() is None:
                child.kill()


def check_closed_reader(binary):
    # Both frames are admitted. Linux accepts a zero-width pipe write even
    # after the reader has gone away. A positive-width write returns EPIPE.
    for words, status, write in [
        ((1, 151643, 0), 0, 'write(1, "", 0) = 0'),
        ((2, 0, 1), 74, 'write(1, "!\\"", 2) = -1 EPIPE (Broken pipe)'),
    ]:
        read_fd, write_fd = os.pipe()
        os.close(read_fd)
        frame = b"\x01" + struct.pack(">4sIII", b"V3A1", *words)
        with os.fdopen(write_fd, "wb") as output, tempfile.TemporaryDirectory() as tmp:
            trace = Path(tmp) / "trace"
            child = subprocess.run(["strace", "-qq", "-o", trace, "-e", "trace=write,exit_group",
                                    binary], input=frame, stdout=output, stderr=subprocess.PIPE, timeout=15)
            rows = [" ".join(row.split()) for row in trace.read_text().splitlines()]
            if (child.returncode != status or child.stderr or
                    [row for row in rows if row.startswith("write(")] != [write] or
                    rows[-1:] != [f"exit_group({status}) = ?"]):
                raise ValueError(f"unexpected closed-reader result for {words}: {rows}")


def check(binary):
    from check_addressed_exit import check_slot_handoff
    from check_reply_output import check as decoder
    from sidecar_writer_cost import DECODER_COST
    if decoder(binary) != DECODER_COST:
        raise ValueError("changed protected decoder cost")
    check_slot_handoff(binary, gated=True)
    check_closed_reader(binary)
    check_frames(binary)


def check_frames(binary):
    sample = struct.pack(">4sIII", b"V3A1", 2, 0, 1)
    for bit in (0, 1, 2, 255):
        for record in (sample, REFUSED_EXIT_RECORD, bytes(16)):
            result = subprocess.run([binary], input=bytes([bit])+record, capture_output=True, timeout=15)
            yes = bit == 1 and record == sample
            assert (result.returncode, result.stdout, result.stderr) == ((0,b'!"',b"") if yes else (65,b"",b""))
    for bit, result in ((0,(65,b"",b"")), (1,(0,b'!"',b""))):
        for split in range(1,17):
            check_split(binary, bytes([bit])+sample, split, result)
    for n in (0, 1, 16):
        result = subprocess.run([binary], input=(b"\1"+sample)[:n], capture_output=True, timeout=15)
        assert (result.returncode,result.stdout,result.stderr) == (74,b"",b"")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary", type=Path)
    check(cli.parse_args().binary)
