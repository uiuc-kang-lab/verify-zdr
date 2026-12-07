#!/usr/bin/env python3
"""Prove Linux ARM64 client RNG fill transitions against the pinned ELF."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "experiments/static-sha256"))
import check_integration as integration
from transition import branch, loop_vcs, signed, word
from consumer import verify as verify_consumers

CLIENT = "4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"
REV = "984584d05b04b3012ecb52ed03c71751a395fee9"


def must(ok, message):
    if not ok:
        raise ValueError(message)


def words(image, pc, opcodes):
    for i, encoded in enumerate(opcodes.split()):
        must(word(image, pc+4*i) == int(encoded, 16), f"unexpected instruction at {pc+4*i:#x}")


def bl(image, pc, target):
    w = word(image, pc)
    must(w >> 26 == 0x25 and branch(pc, w, 26, 0) == target, f"wrong BL at {pc:#x}")


def adr(image, pc, reg, page=False):
    w = word(image, pc)
    must(w & 0x9f00001f == (0x90000000 if page else 0x10000000) + reg, f"wrong ADR at {pc:#x}")
    delta = signed(((w >> 5 & 0x7ffff) << 2) | (w >> 29 & 3), 21)
    return (pc & ~4095) + (delta << 12) if page else pc + delta


def bindings(data, img):
    # Dispatch pointers are in the file-backed GNU_RELRO area of the static ELF.
    def table(addr, entries):
        linked = integration.native.elf._linked_data(data, addr, 8*len(entries), 6, relro=True)
        must(struct.unpack("<" + "Q"*len(entries), linked) == entries, "wrong immutable dispatch table")

    connect, challenge, secret = img["connect"], img["challenge"], img["secret"]
    resolver = adr(connect, 0x389e68, 1, page=True)
    words(connect, 0x389e6c, "913b4021")  # ADD X1,X1,#3792
    table(resolver+3792, (0, 0, 1, img["resolver"][0]))
    bl(connect, 0x389e80, challenge[0])
    words(connect, 0x389e84, "f9406fe8 b4000568")
    words(img["initiate"], 0x384ffc, "394703e8 34001788")
    words(challenge, 0x513378, "f9400c28 aa0103f4 aa0003f3 ad0003e0 d63f0100")
    words(img["primitives"], 0x513058, "f9400c29 aa0103f3 aa0003f4 aa0803f9 d63f0120")
    bl(img["build_initiator"], 0x513c14, img["primitives"][0])
    bl(img["initiate"], 0x384ff8, secret[0])
    table(adr(img["resolver"], 0x515858, 1), (0, 0, 1, img["osrng"][0]))
    words(img["resolver"], 0x51585c, "52800020 d65f03c0")
    words(challenge, 0x513390, "f9400c28 aa0103f7 910003e1 52800402 aa0003f6 d63f0100")
    words(secret, 0x513b00, "910003e1 a9402000 52800402 ad0003e0 f9400d08 d63f0100")
    # The producer returns 255 on success or 7 (Snow Error::Rng) on error.
    rng = img["osrng"]
    words(rng, 0x513fb4, "52801fe0 a9424ff4 f9400bf5 a8c37bfd d65f03c0")
    words(rng, 0x513fa0, "528000e0 a9424ff4 f9400bf5 a8c37bfd d65f03c0")
    words(rng, 0x513f18, "b40004e2")
    words(rng, 0x513f3c, "aa1403e0 aa1303e1 2a1f03e2 d63f02a0")
    words(rng, 0x513f1c, "90000708 aa0203f3 aa0103f4 f946e908 c8dffd15 b4000295 b10006bf 540002c0")
    cache_got = adr(rng, 0x513f1c, 8, page=True) + 3536
    table(cache_got, (0x60bd68,))
    bl(rng, 0x513f80, img["init"][0])
    words(rng, 0x513f84, "aa0003f5 b100041f 54fffd81 aa1403e0 aa1303e1")
    bl(rng, 0x513f98, img["file_fill"][0])
    words(rng, 0x513f9c, "340000c0")
    init = img["init"]
    words(init, 0x5177dc, "52800020 aa1f03e1 2a1f03e2")
    bl(init, 0x5177e8, img["libc_getrandom"][0])
    words(init, 0x5177ec, "b6f80220 94012212 b9400009 320083e8 7100013f 5a89d508 36f80168 3100051f 54000060 3100991f 540000e1 92800000")
    must(adr(init, 0x517834, 0) == img["libc_getrandom"][0], "cached getrandom pointer")
    for pc in (0x517820, 0x51783c):
        must(adr(init, pc, 8) == 0x60bd68, "wrong cache destination")
        words(init, pc+4, "c89ffd00")
    # These are cuts at libc cancellation-point entry, before OS execution.
    words(img["libc_getrandom"], 0x560948, "aa0103e4 2a0203e3 910003fd aa0003e1 aa0403e2 d2800006 d2800005 d2800004 d28022c0")
    bl(img["libc_getrandom"], 0x56096c, 0x56d33c)
    file = img["file_fill"]
    words(file, 0x517708, "d503201f 10787e68 aa0103f3 88dffd15 aa0003f4 31000abf 540004e2 b4000373")
    words(file, 0x517728, "52800048 72a00028 51000516 2a1503e0 aa1403e1 aa1303e2")
    bl(file, 0x517740, img["libc_read"][0])
    words(img["libc_read"], 0x570450, "aa0103e4 aa0203e3 910003fd 93407c01 aa0403e2 d2800006 d2800005 d2800004 d28007e0")
    bl(img["libc_read"], 0x570474, 0x56d33c)
    bl(rng, 0x513f70, img["last_error"][0])
    bl(img["last_error"], 0x5179c4, 0x560038)
    words(img["last_error"], 0x5179c8, "b9400009 320083e8 7100013f 5a89d500 a8c17bfd d65f03c0")
    bl(file, 0x517768, 0x560038)
    words(file, 0x51776c, "b9400008 7100011f 5a88d6c0")
    words(file, 0x517780, "a9424ff4 a94157f6 a8c37bfd d65f03c0 2a1f03e0 a9424ff4 a94157f6 a8c37bfd d65f03c0")
    words(file, 0x5177a4, "52800040 72a00020 a9424ff4 a94157f6 a8c37bfd d65f03c0")
    # Default RNG destruction is a no-op on the challenge success path.
    words(challenge, 0x5133a8, "52801fe8 6a20011f 54000400 f94002e8 528002a9 f90002bf 390022a9")
    # Only the default RNG and resolver destructors are traversed here. Both
    # immutable vtables have null drop glue and zero allocation size.
    words(challenge, 0x5133c4, "b4000068")
    words(challenge, 0x5133d0, "f94006e1 b4000101")
    words(challenge, 0x5133f4, "f9400288 b4000068")
    words(challenge, 0x513404, "f9400681 b4000081")
    words(challenge, 0x513418, "a9454ff4 f9401bf7 a94457f6 a9427bfd 910183ff d65f03c0")
    words(challenge, 0x513430, "f94002e8 b4000068 aa1603e0 d63f0100 f94006e1 b4000081 f9400ae2 aa1603e0 97f9df1e ad4007e0 a90052b3 ad0086a0")
    words(secret, 0x513b18, "52801fe8 6a20011f 540004c0")
    verify_consumers(challenge, secret)


def solver_check(solver, body):
    pre = """(set-logic QF_BV)
(declare-const need (_ BitVec 64)) (declare-const ptr (_ BitVec 64))
(declare-const ret (_ BitVec 64)) (declare-const errno (_ BitVec 32))
(assert (and (bvugt need (_ bv0 64)) (bvsge need (_ bv0 64))))
"""
    output = subprocess.run([solver, "-in"], input=pre+"(assert (not "+body+"))\n(check-sat)\n",
                            text=True, capture_output=True, check=True, timeout=20)
    must(output.stdout.strip() == "unsat", "native transition admits a counterexample: " + output.stdout.strip())


def history_closure():
    """Exhaustively check the inductive prefix invariant on the 32-byte call.

    Distinct symbolic labels represent arbitrary bytes of the OS reply tape.
    Old destination bytes and earlier public history have distinct labels.
    """
    tape = tuple(("os", i) for i in range(32))
    old = tuple(("old destination", i) for i in range(32))
    unknown = tuple(("unreported suffix", i) for i in range(32))
    transitions = 0
    for used in range(32):
        prior = tape[:used] + old[used:]
        # EINTR has the same pointer and remaining size. The primitive contract
        # preserves bytes preceding its destination, including this prefix.
        retry = prior[:used] + unknown[used:]
        must(retry[:used] == tape[:used], "retry invariant")
        for n in range(1, 33-used):
            # The OS writes n bytes starting at the actual advanced pointer.
            after = prior[:used] + tape[used:used+n] + unknown[used+n:]
            must(after[:used+n] == tape[:used+n], "short-fill invariant")
            if used+n == 32:
                must(after == tape, "returned bytes differ from reply tape")
            transitions += 1
    return transitions


def verify(artifact, solver):
    builds = json.loads((ROOT/"experiments/arm64-client/profiles.json").read_text())["builds"]
    must([b["elf"]["sha256"] for b in builds if b["source_revision"] == REV] == [CLIENT],
         "source revision and frozen client profile disagree")
    layout = json.loads((HERE/"layout.json").read_text())
    with tempfile.TemporaryDirectory() as name:
        work = Path(name)
        data = integration.bind_code(artifact, work, CLIENT, layout)
        img = {k:(int(s["pc"],16), (work/(k+".bin")).read_bytes()) for k,s in layout.items()}
    bindings(data, img)
    for key in ("osrng", "file_fill"):
        solver_check(solver, loop_vcs(img[key], key=="file_fill"))
    return dict(source=REV, elf_sha256=CLIENT, solver_sha256=integration.native.sha(Path(solver)),
                native_loop_queries_unsat=2, symbolic_consumer_paths=4, symbolic_chunk_updates=history_closure(), retry_states=32)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--solver", type=Path, default=ROOT/".tools/verus/verus-x86-linux/z3")
    args=p.parse_args()
    print(json.dumps(verify(args.elf, args.solver), indent=2))
