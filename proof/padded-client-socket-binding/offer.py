"""Trace the exact offer buffer into the retained ARM64 evidence verifier."""
import argparse
import json
from pathlib import Path
import runpy
import struct
import subprocess

HERE = Path(__file__).resolve().parent
sock = runpy.run_path(str(HERE / "check.py"))


def check_bytes(raw):
    def function(base, size):
        [code] = [raw[offset + base - start:offset + base - start + size]
                  for start, _, offset, length, flags in sock["elf_segments"](raw)
                  if flags == 5 and start <= base <= start + length - size]
        return sock["Function"](code, base, size)

    def block(f, pc, instructions):
        for line in instructions.strip().splitlines():
            f.word(pc, line.strip())
            pc += 4

    h = function(*sock["RANGES"]["handshake"])
    block(h, 0x3a0560, """
        mov w0, #0x40b0
        mov w1, #1
        bl #0x3a2864
        cbz x0, #0x3a0b90
        movi v0.2s, #0x20, lsl #24
        mov x20, x0
    """)
    block(h, 0x3a0618, """
        mov x22, xzr
        mov w23, #4
        add x24, sp, #0x128
        str wzr, [sp, #0x128]
        b #0x3a063c
        cmp x0, #1
        b.ne #0x3a0b1c
        cmp x22, #4
        b.hs #0x3a0664
        add x1, x24, x22
        sub x2, x23, x22
        mov x0, x21
        bl #0x56e3b4
        bl #0x3a6614
        cbnz x0, #0x3a062c
        cbz x1, #0x3a0b1c
        add x22, x1, x22
        cmp x22, #4
        b.lo #0x3a063c
    """)
    reader = function(*sock["RANGES"]["reader"])
    block(reader, 0x39b100, """
        ldr x21, [x0]
        mov x19, x2
        mov x20, x1
        mov x22, xzr
        b #0x39b124
        cmp x0, #1
        b.ne #0x39b168
        cmp x22, x19
        b.hs #0x39b14c
        add x1, x20, x22
        sub x2, x19, x22
        mov x0, x21
        bl #0x56e3b4
        bl #0x3a6614
        cbnz x0, #0x39b114
        cbz x1, #0x39b168
        add x22, x1, x22
        cmp x22, x19
        b.lo #0x39b124
        mov w0, #1
    """)
    reader.word(0x39b0ec,"cbz x2, #0x39b160")
    reader.word(0x39b168,"mov w0, wzr")
    block(h, 0x3a0664, """
        ldr w8, [sp, #0x128]
        mov w9, #-0x40b0
        rev w21, w8
        mov w8, #-0x40b1
        add w8, w21, w8
        cmp w8, w9
        b.hs #0x3a06a0
        mov w0, #4
        b #0x3a0b20
    """)
    block(h, 0x3a06a0, """
        add x0, sp, #0xe8
        mov x1, x20
        mov x2, x21
        bl #0x39b0ec
        tbz w0, #0, #0x3a0b1c
        movi v0.2d, #0000000000000000
        add x8, sp, #0xc80
        mov x0, x20
        mov x1, x21
        stp q0, q0, [sp, #0x100]
        str q0, [sp, #0xf0]
        bl #0x55ca94
        ldr x23, [sp, #0xc80]
        cbz x23, #0x3a0680
    """)
    h.word(0x3a0764, "ldr x24, [sp, #0xc88]")
    block(h, 0x3a0a04, """
        mov x1, x23
        mov x2, x24
        bl #0x39abf0
    """)
    for pc, register, origin in [
        (0x3a0574,"x0",0x3a0568), (0x3a066c,"x8",0x3a0664),
        (0x3a06a4,"x20",0x3a0574), (0x3a06bc,"x20",0x3a0574),
        (0x3a06a8,"x21",0x3a066c), (0x3a06c0,"x21",0x3a066c),
        (0x3a06ac,"x1",0x3a06a4), (0x3a06ac,"x2",0x3a06a8),
        (0x3a06cc,"x0",0x3a06bc), (0x3a06cc,"x1",0x3a06c0),
        (0x3a06cc,"x8",0x3a06b8), (0x3a06b0,"x0",0x3a06ac),
        (0x3a0a04,"x23",0x3a06d0), (0x3a0a08,"x24",0x3a0764),
        (0x3a0a0c,"x1",0x3a0a04), (0x3a0a0c,"x2",0x3a0a08)]:
        h.use(pc, register, origin)
    for pc in (0x3a06b8, 0x3a06d0, 0x3a0764):
        h.use(pc, "sp", 0x3a04e4)
    for pc in (0x3a067c, 0x3a06ac, 0x3a06b4, 0x3a06cc, 0x3a06d8, 0x3a0764):
        h.dominates(pc, 0x3a0a0c)

    # Exclude stores into the saved slice before loading its length.
    footprint = h.slot(0x3a06d0, [0x3a0764], 0xc80, 16, 0x3a04e4, 0x3a04e0, 0xe30)
    d = function(0x55ca94, 0xe8)
    block(d, 0x55caf8, """
        str xzr, [x8]
        ret
    """)
    # Capstone marks the first CMP operand as written. CMP only sets flags.
    d.word(0x55caec,"cmp x1, x11")
    d.word(0x55cb24,"add x9, x0, #0xb0")
    d.word(0x55cb28,"sub x10, x1, #0xb0")
    d.word(0x55cb38,"stp x9, x10, [x8]")
    for pc, r, src in [(0x55cb24,"x0","entry"),(0x55caec,"x1","entry"),(0x55cb28,"x1",0x55caec),
                        (0x55cb38,"x8","entry"),(0x55cb38,"x9",0x55cb24),(0x55cb38,"x10",0x55cb28)]:
        d.use(pc,r,src)
    d.dominates(0x55cb38,0x55cb78)
    # All remaining stores before success return target stack scratch or
    # decoded fixed fields at output offsets >= 0x10.
    after = [i for pc,i in sorted(d.code.items()) if 0x55cb38 < pc <= 0x55cb78 and i.mnemonic.startswith("st")]
    stores = [i.op_str for i in after]
    if stores != ["q0, q2, [sp, #0x40]", "q0, q1, [sp, #0x60]", "q0, q1, [x8, #0x90]",
                  "w9, w10, [x8, #0xb0]", "q0, q2, [x8, #0x50]", "q0, q1, [x8, #0x30]",
                  "q0, q2, [x8, #0x70]"]:
        raise ValueError("changed decoder output stores")
    v = function(0x39abf0, 0x398)
    v.word(0x39ac18,"mov x21, x2")
    v.word(0x39ac1c,"mov x22, x1")
    block(v, 0x39ac34, """
        add x8, sp, #0x160
        mov x0, x22
        mov x1, x21
        bl #0x55e5f8
    """)
    for pc, r, origin in [(0x39ac18,"x2","entry"), (0x39ac1c,"x1","entry"),
                          (0x39ac38,"x22",0x39ac1c), (0x39ac3c,"x21",0x39ac18),
                          (0x39ac40,"x0",0x39ac38), (0x39ac40,"x1",0x39ac3c)]:
        v.use(pc,r,origin)
    return dict(caller_checks=h.obligations, decoder_checks=d.obligations,
                verifier_checks=v.obligations, slice_storage=footprint)


def arithmetic(solver):
    # Compare the unsigned modular header guard with the buffer size and
    # establish the induction step for both decoded TCP progress loops.
    queries = """(set-logic QF_BV)
(declare-const n (_ BitVec 32))
(push)
(assert (distinct (bvuge (bvsub n #x000040b1) #xffffbf50)
                  (and (distinct n #x00000000) (bvule n #x000040b0))))
(check-sat)
(pop)
(declare-const limit (_ BitVec 64))
(declare-const pos (_ BitVec 64))
(declare-const amount (_ BitVec 64))
(assert (bvult pos limit))
(assert (distinct amount (_ bv0 64)))
(assert (bvule amount (bvsub limit pos)))
(define-fun next () (_ BitVec 64) (bvadd pos amount))
(assert (not (and (bvugt next pos) (bvule next limit)
                  (= (bvuge next limit) (= next limit)))))
(check-sat)
"""
    result = subprocess.check_output([solver,"-in"], input=queries, text=True).splitlines()
    if result != ["unsat", "unsat"]:
        raise ValueError("unproved read length or offset arithmetic")
    return result


def check(path, solver):
    raw = path.read_bytes()
    runpy.run_path(str(sock["RESTORE"]))["check_client"](raw)
    result = check_bytes(raw)
    controls = []
    for pc, replacement in [(0x3a06bc,0xaa1503e0), (0x55cb24,0x9102c409), (0x3a0a08,0xaa1703e2),
                            (0x39ac38,0xaa1503e0)]:
        [offset] = [fileoff+pc-base for base,_,fileoff,length,flags in sock["elf_segments"](raw)
                    if flags==5 and base<=pc<=base+length-4]
        changed = bytearray(raw)
        struct.pack_into("<I", changed, offset, replacement)
        try:
            check_bytes(bytes(changed))
        except ValueError as exc:
            if f"changed instruction at {pc:#x}" not in str(exc):
                raise
            controls.append(hex(pc))
        else:
            raise ValueError("accepted modified operand")
    return dict(**result, arithmetic=arithmetic(solver), controls=controls, client_sha256=sock["digest"](path),
                checker_sha256=sock["digest"](Path(__file__)), flow_checker_sha256=sock["digest"](HERE/"check.py"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    parser.add_argument("--solver", type=Path, default=sock["ROOT"]/".tools/verus/verus-x86-linux/z3")
    args = parser.parse_args()
    print(json.dumps(check(args.client, args.solver), indent=2, sort_keys=True))
