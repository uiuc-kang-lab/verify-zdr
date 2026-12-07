"""Check the capped x86 mailbox worker's arithmetic controls in a local owned fixture."""
import argparse
import ctypes
import json
import os
from pathlib import Path
import re
import signal
import socket
import struct
import subprocess
import time

from addressed_reference import digest, WEIGHTS
from check_cache import instructions
from check_generation_value import fp_readback
from check_integer_worker import DISPATCH_SERVICE, Image
from check_timed_poll import dominates
from check_wipe import block
from mailbox_placement import FIXED_STACK_WORKER
from standby_worker import DISPATCH_WORKER


def initialization_controls(binary, readback_entry):
    fp_readback(binary, readback_entry)
    establish = instructions(binary, "13nitro_service14fp_environment9establish", "t")
    block(establish, min(establish), f"""push %rax
movl $0x1f80,0x4(%rsp)
movw $0x37f,0x2(%rsp)
lea 0x4(%rsp),%rax
lea 0x2(%rsp),%rcx
ldmxcsr (%rax)
fldcw (%rcx)
fnclex
call {readback_entry:x}
pop %rcx
ret""")
    return min(establish)


def service_controls(binary):
    image = Image(binary, DISPATCH_SERVICE)
    if initialization_controls(binary, 0x1cdd0) != 0x1ce10:
        raise ValueError("different floating-point initializer entry")
    session = instructions(binary, image.names[0x14d80], "t")
    block(session, 0x14dcb, "call 1ce10\ntest %al,%al\nje 14e76")
    block(session, 0x159c5, "call 1cdd0\ntest %al,%al\nje 15a52")
    block(session, 0x159f4, "call 14120")
    if "serve_model" not in image.names[0x14120]:
        raise ValueError("different protocol entry")
    for edge in ((0x14dd2, 0x14dd8), (0x159cc, 0x159d2)):
        dominates(session, 0x159f4, edge)
    print("service model entry requires successful FP initialization and a second valid readback")


def native(binary):
    image = Image(binary, FIXED_STACK_WORKER)
    text = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn", binary], text=True)
    # Inspect decoded instructions in every executable section, including
    # libc. Strip objdump prefix tokens before testing the mnemonic.
    current = None
    x87 = []
    for line in text.splitlines():
        symbol = re.fullmatch(r"[0-9a-f]+ <(.+)>:", line)
        if symbol:
            current = symbol[1]
        row = re.match(r"^\s*[0-9a-f]+:\s+(.*)", line)
        if not row:
            continue
        words = row[1].split()
        while words and words[0] in ("cs", "ds", "ss", "es", "fs", "gs", "data16", "addr32",
                                      "lock", "rep", "repz", "repnz", "bnd", "notrack", "rex.W"):
            words.pop(0)
        if not words or words[0] in ("(bad)", ".byte"):
            raise ValueError(f"incomplete decode in {current}")
        op = words[0]
        if (op in ("ldmxcsr", "vldmxcsr", "stmxcsr", "vstmxcsr", "rsm")
                or op.startswith(("fxrstor", "xrstor", "fxsave", "xsave"))):
            raise ValueError(f"MXCSR access or extended-state transfer in {current}")
        if op in ("fldcw", "fldenv", "frstor", "finit", "fninit", "fsave", "fnsave", "fstenv", "fnstenv"):
            x87.append((current,op))
    if x87 != [("fmt_fp", "fldcw")] * 4:
        raise ValueError("unexpected x87 control writer inventory")
    # Positively classify every mnemonic within the decoder symbols. Calls
    # describe an instruction site, not the behavior of the callee.
    integer = set("""adc add addq and bsr bswap call cmovae cmovb cmovbe cmove cmovl cmovne
        cmovp cmp cmpb cmpl cmpq dec div imul inc ja jae jb jbe je jmp jne jo lea mov movabs
        movb movl movq movslq movzbl mul neg negq nop nopl nopw not or pop push ret sar sbb
        setae seta setb sete setg setge setl setne seto sets shl shr sub test testb xor""".split())
    movement = set("movaps movd movdqu movss movups punpckhwd punpcklwd pxor shufps unpckhpd xorps".split())
    arithmetic = set("addps addss cvtsi2ss cvttss2si mulps mulss subps subss ucomiss".split())
    seen = set()
    for name, kind in image.functions.items():
        for _, asm in instructions(binary, name, kind).values():
            words = asm.split()
            while words[0] in ("data16", "cs"):
                words.pop(0)
            seen.add(words[0])
    if seen - integer - movement != arithmetic:
        raise ValueError("different inference arithmetic inventory")
    fmt = instructions(binary, "fmt_fp", "t")
    block(fmt, 0x5122c, "fldcw 0x4c(%rsp)\nfistpll 0x8(%rsp)\nfldcw 0x4e(%rsp)")
    block(fmt, 0x514ee, "fldcw 0x4c(%rsp)\nfistpl 0x8(%rsp)\nfldcw 0x4e(%rsp)")
    print(f"{len(image.functions)} inference symbols; no decoded MXCSR load/store or extended-state transfer")


def check_masks():
    # Intel MXCSR bits 0..5 accumulate status and bits 7..12 mask the
    # corresponding exceptions. Exhaust both inputs to one induction step.
    for prior in range(64):
        csr = 0x1f80 | prior
        for raised in range(64):
            masks = (csr >> 7) & 63
            if raised & ~masks or (csr | raised) & ~63 != 0x1f80:
                raise ValueError("SSE exception can trap or change the arithmetic mode")
    print("all 4096 sticky-status/exception combinations preserve controls and mask every SIMD FP trap")


def controls(child):
    # The caller owns this live fixture child. Read only the first 32 bytes
    # of NT_PRFPREG, before the x87 and SIMD register payloads.
    class Iovec(ctypes.Structure):
        _fields_ = [("base", ctypes.c_void_p), ("length", ctypes.c_size_t)]

    ptrace = ctypes.CDLL(None, use_errno=True).ptrace
    ptrace.argtypes = [ctypes.c_uint, ctypes.c_int, ctypes.c_void_p, ctypes.c_void_p]
    ptrace.restype = ctypes.c_long

    def request(op, addr=None, data=None):
        if ptrace(op, child.pid, addr, data) == -1:
            error = ctypes.get_errno()
            raise OSError(error, os.strerror(error))

    request(16)  # PTRACE_ATTACH
    _, status = os.waitpid(child.pid, os.WUNTRACED)
    if not os.WIFSTOPPED(status):
        raise ValueError("fixture worker exited during observation")
    try:
        if os.WSTOPSIG(status) != signal.SIGSTOP:
            raise ValueError("unexpected fixture stop")
        data = ctypes.create_string_buffer(32)
        iov = Iovec(ctypes.addressof(data), len(data))
        request(0x4204, 2, ctypes.byref(iov))
        if iov.length != 32:
            raise ValueError("short floating-point state header")
        cw, = struct.unpack_from("<H", data, 0)
        mxcsr, = struct.unpack_from("<I", data, 24)
        if cw != 0x37f or mxcsr & ~0x3f != 0x1f80:
            raise ValueError("different arithmetic controls")
        return dict(x87_control=cw, mxcsr_control=mxcsr & ~0x3f)
    finally:
        request(17)  # PTRACE_DETACH


def changed_parent(worker, weights):
    # Use libc's x86 FE_DOWNWARD value in this single-threaded test driver.
    # Restore the driver's mode even if the executable fails to start.
    math = ctypes.CDLL("libm.so.6")
    old = math.fegetround()
    if old < 0:
        raise ValueError("cannot read launcher rounding mode")
    local, peer = socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)
    with local, peer:
        try:
            if math.fesetround(0x400) != 0 or math.fegetround() != 0x400:
                raise ValueError("cannot set downward launcher rounding")
            child = subprocess.Popen([worker, weights], stdin=peer)
        finally:
            if math.fesetround(old) != 0:
                raise ValueError("cannot restore launcher rounding")
        with child:
            try:
                local.settimeout(60)
                if local.recv(2) != b"R":
                    raise ValueError("worker did not reserve")
                print("downward-rounding launcher, worker at readiness:", controls(child))
            finally:
                child.kill()


def exercise(worker, weights, encoder):
    if digest(weights) != WEIGHTS or digest(encoder) != DISPATCH_WORKER:
        raise ValueError("different Qwen weights or encoder")
    changed_parent(worker, weights)
    envelope = subprocess.check_output([encoder, "encode-input"], input="Привет!".encode())
    local, peer = socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)
    with local, peer, subprocess.Popen([worker, weights], stdin=peer) as child:
        try:
            local.settimeout(320)
            if local.recv(2) != b"R":
                raise ValueError("worker did not reserve")
            result = {"ready": controls(child)}
            if len(envelope) != 1052 or local.send(envelope) != 1052:
                raise ValueError("incomplete request")
            time.sleep(2)
            result["after_admission"] = controls(child)
            record = local.recv(17)
            if len(record) != 16 or subprocess.check_output([encoder, "open"], input=record) != "Прив".encode():
                raise ValueError("different Qwen record")
            result["after_record"] = controls(child)
            print(json.dumps(result))
        finally:
            child.kill()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker", type=Path)
    parser.add_argument("service", type=Path)
    parser.add_argument("--exercise", nargs=2, type=Path, metavar=("WEIGHTS", "ENCODER"))
    args = parser.parse_args()
    check_masks()
    service_controls(args.service)
    native(args.worker)
    if args.exercise:
        exercise(args.worker, *args.exercise)
