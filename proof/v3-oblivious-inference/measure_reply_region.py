"""Measure user instructions between two breakpoints in a fresh local reply reader."""
import argparse
import ctypes
import fcntl
import os
from pathlib import Path
import signal
import struct

from check_reply_parser import delivery_call
from check_sqrt import disassemble, output
from measure_paired_encoder import perf_event, read_count


libc = ctypes.CDLL(None, use_errno=True)
libc.ptrace.restype = ctypes.c_long


def trace(request, pid, address=0, data=0):
    ctypes.set_errno(0)
    result = libc.ptrace(request, pid, ctypes.c_void_p(address), ctypes.c_void_p(data))
    error = ctypes.get_errno()
    if error:
        raise OSError(error, "ptrace")
    return result


def wait_trap(pid):
    _, status = os.waitpid(pid, 0)
    if not os.WIFSTOPPED(status) or os.WSTOPSIG(status) != signal.SIGTRAP:
        raise RuntimeError(f"reader failed to stop at breakpoint ({status})")


def sites(binary, calibration):
    start, _, body = disassemble(binary, "7v3_wire19decode_for_delivery")
    stop = delivery_call(binary, start)
    if calibration:
        stop = list(body)[10]  # ten straight-line prologue instructions
        if any(asm.split()[0].startswith(("call", "j", "ret")) for _, asm in list(body.values())[:10]):
            raise ValueError("calibration crosses a control transfer")
    section, = [line.split() for line in output("objdump", "-h", binary).splitlines() if " .text " in line]
    offset = int(section[5], 16) - int(section[3], 16)
    return start + offset, stop + offset


def measure(binary, record, offsets, prefault):
    reader, writer = os.pipe()
    os.write(writer, struct.pack(">4I", 0x56334131, *record))
    os.close(writer)
    pid = os.fork()
    if pid == 0:
        try:
            os.dup2(reader, 0)
            os.close(reader)
            trace(0, 0)  # PTRACE_TRACEME
            os.execl(binary, binary, "open")
        finally:
            os._exit(127)
    os.close(reader)
    try:
        wait_trap(pid)
        maps = Path(f"/proc/{pid}/maps")
        row, = [line.split() for line in maps.read_text().splitlines()
                if str(binary) == line.split()[-1] and "r-xp" in line]
        base = int(row[0].split("-")[0], 16) - int(row[2], 16)
        start, stop = [base + offset for offset in offsets]
        if abs(stop-start) < 8:
            raise ValueError("overlapping breakpoint words")
        for address in (start, stop):
            word = trace(1, pid, address)  # PEEKTEXT
            trace(4, pid, address, (word & ~255) | 0xcc)  # POKETEXT, INT3
            if address == start:
                original = word
        trace(7, pid)  # CONT
        wait_trap(pid)
        registers = (ctypes.c_ulonglong * 27)()  # Linux x86-64 user_regs_struct
        trace(12, pid, 0, ctypes.addressof(registers))
        if registers[16] != start + 1:
            raise RuntimeError("missed reply entry")
        trace(4, pid, start, original)
        registers[16] -= 1
        trace(13, pid, 0, ctypes.addressof(registers))
        if prefault:
            with open(f"/proc/{pid}/mem", "rb", buffering=0) as memory:
                for mapping in maps.read_text().splitlines():
                    if mapping.split()[-1] in (str(binary), "[stack]"):
                        lo, hi = [int(x, 16) for x in mapping.split()[0].split("-")]
                        memory.seek(lo)
                        memory.read(hi-lo)
        with perf_event(pid, binary, None) as fd:
            fcntl.ioctl(fd, 0x2400, 0)  # PERF_EVENT_IOC_ENABLE
            trace(7, pid)
            wait_trap(pid)
            fcntl.ioctl(fd, 0x2401, 0)
            trace(12, pid, 0, ctypes.addressof(registers))
            if registers[16] != stop + 1:
                raise RuntimeError("missed reply return")
            return read_count(fd)[0]
    finally:
        try:
            os.kill(pid, signal.SIGKILL)
            os.waitpid(pid, 0)
        except ProcessLookupError:
            pass


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--prefault", action="store_true")
    parser.add_argument("--calibration", action="store_true")
    args = parser.parse_args()
    binary = args.binary.resolve()
    offsets = sites(binary, args.calibration)
    for record in [(0,0,0), (2,0,0), (1,151643,0), (2,56940,56940), (2,0,151669)]:
        print(record, measure(binary, record, offsets, args.prefault), flush=True)
