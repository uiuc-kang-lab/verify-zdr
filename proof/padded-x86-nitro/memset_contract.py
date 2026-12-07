"""Check the linked x86 memset on valid Rust slices with the SysV direction flag."""
import argparse
import ctypes
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

from triton import EXCEPTION, Instruction
from chacha_block import HERE, Machine, OUTPUT, STACK, equal
from chacha_bulk import reg, set_reg
from memcpy_contract import FLAGS, symbolic, instruction
from sha256_digest import store

ENTRY, REPEAT, DONE = 0xa807a, 0xa8121, 0xa8124
CLOBBERS = FLAGS | {"rip", "rax", "rdi", "rcx", "rdx", "r8", "edx"}


class Fill:
    def __init__(self, raw, alignment=None):
        self.m = Machine(raw)
        m = self.m
        self.dest = symbolic(m, 64, OUTPUT) if alignment is None else m.a.concat(
            [symbolic(m, 60, OUTPUT >> 4), m.a.bv(alignment, 4)])
        value = symbolic(m, 64)
        self.byte = m.a.extract(7, 0, value)
        set_reg(m, "rsi", value)
        set_reg(m, "rdi", self.dest)
        m.setreg("df", 0)
        self.pc = ENTRY

    def step(self):
        m = self.m
        pc = self.pc
        m.setreg("rip", pc)
        ins = Instruction(pc, m.raw[pc:pc+15])
        if m.cpu.processing(ins) != EXCEPTION.NO_FAULT:
            raise ValueError(f"unsupported instruction at {pc:#x}")
        effects = [r for r, _ in ins.getWrittenRegisters()] + ins.getUndefinedRegisters()
        if any(r.getName() not in CLOBBERS for r in effects) or ins.getLoadAccess():
            raise ValueError(f"unexpected fill effect at {pc:#x}")
        stores = ins.getStoreAccess()
        if len(stores) > 1:
            raise ValueError("unexpected number of stores")
        if stores:
            cell, value = stores[0]
            width = cell.getSize()
            expected = self.byte if width == 1 else m.a.concat([self.byte]*width)
            equal(m, [value], [expected], "fill byte")
            return cell
        return None

    def finish(self, ret_pc):
        m = self.m
        equal(m, [reg(m,"rax")], [self.dest], "returned address")
        m.setreg("rsp", STACK)
        target = symbolic(m,64)
        store(m,STACK,target)
        actual = instruction(m, ret_pc, {"rsp"}, returning=True)
        equal(m, [actual,reg(m,"rsp")], [target,m.a.bv(STACK+8,64)], "fill return")


def short(raw, length):
    f = Fill(raw)
    m = f.m
    m.setreg("rdx", length)
    covered = set()
    for _ in range(64):
        if f.pc == 0xa8109:
            break
        if not ENTRY <= f.pc < 0xa8109:
            raise ValueError("short fill control")
        cell = f.step()
        if cell:
            offset = cell.getAddress()-OUTPUT
            equal(m, [cell.getLeaAst()], [f.dest+offset], "short fill address")
            covered.update(range(offset,offset+cell.getSize()))
        f.pc = m.fixed(reg(m,"rip"))
    else:
        raise ValueError("short fill instruction bound")
    if covered != set(range(length)):
        raise ValueError("short fill coverage")
    f.finish(f.pc)


def large(raw, alignment):
    f = Fill(raw, alignment)
    m, a = f.m, f.m.a
    candidate = a.zx(1,symbolic(m,63,256))
    n = a.ite(a.bvult(candidate,a.bv(127,64)),a.bv(127,64),candidate)
    set_reg(m,"rdx",n)
    offsets = [n-8] + ([a.bv(0,64),a.bv(8,64)] if alignment else [])
    for _ in range(32):
        if f.pc == REPEAT:
            break
        if not ENTRY <= f.pc < 0xa813e:
            raise ValueError("long fill control")
        cell = f.step()
        if cell:
            if not offsets or cell.getSize() != 8:
                raise ValueError("long fill store")
            equal(m,[cell.getLeaAst()],[f.dest+offsets.pop(0)],"long fill address")
        f.pc = m.fixed(reg(m,"rip"))
    else:
        raise ValueError("long fill instruction bound")
    if offsets:
        raise ValueError("missing head or tail store")
    head = (-alignment) % 16
    count = reg(m,"rcx")
    end = head+8*count
    equal(m, [reg(m,k) for k in ("rdi","r8","rax","rcx")],
          [f.dest+head,f.dest,a.concat([f.byte]*8),a.bvlshr(n-head,a.bv(3,64))],
          "long fill loop entry")
    # The optional two head words cover [0,head). The final word covers
    # [n-8,n). The bulk interval [head,end) joins the two without a gap.
    m.require(a.land([a.bvuge(n,a.bv(16,64)),a.bvule(end,n),a.bvuge(end,n-8),
                      a.bvugt(count,a.bv(0,64)),a.bvule(count,a.bv((1<<60)-1,64))]),
              "long fill coverage")


def iteration(raw):
    f = Fill(raw)
    m, a = f.m, f.m.a
    count = a.zx(4,symbolic(m,60))+1
    set_reg(m,"rcx",count)
    set_reg(m,"rax",a.concat([f.byte]*8))
    saved = symbolic(m,64)
    set_reg(m,"r8",saved)
    f.pc = REPEAT
    cell = f.step()
    if cell is None or cell.getSize() != 8:
        raise ValueError("word store missing")
    equal(m,[cell.getLeaAst(),reg(m,"rdi"),reg(m,"rcx"),reg(m,"rip"),reg(m,"rax"),reg(m,"r8")],
          [f.dest,f.dest+8,count-1,a.ite(count==1,a.bv(DONE,64),a.bv(REPEAT,64)),
           a.concat([f.byte]*8),saved],"fill induction step")
    f.pc = DONE
    f.dest = saved
    if f.step() is not None:
        raise ValueError("unexpected suffix store")
    f.finish(m.fixed(reg(m,"rip")))


def native(raw):
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        asm = root/"fill.S"
        library = root/"fill.so"
        asm.write_text(".text\n.globl measured_fill\nmeasured_fill:\n.byte "+
                       ",".join(str(b) for b in raw[ENTRY:0xa813e])+
                       "\n.section .note.GNU-stack,\"\",@progbits\n")
        subprocess.run(["cc","-shared","-nostdlib",asm,"-o",library],check=True)
        fill = ctypes.CDLL(str(library)).measured_fill
        fill.argtypes = [ctypes.c_void_p,ctypes.c_int,ctypes.c_size_t]
        fill.restype = ctypes.c_void_p
        cases = 0
        for length in (*range(145),255,256,257,4095,4096,4097,16405,61454):
            for offset in range(16,32):
                buf = ctypes.create_string_buffer(b"\xa5"*(length+64))
                dest = ctypes.addressof(buf)+offset
                value = (0,0x12bc,-2)[cases%3]
                expected = buf.raw[:offset]+bytes([value & 255])*length+buf.raw[offset+length:]
                if fill(dest,value,length) != dest or buf.raw != expected:
                    raise ValueError("native fill or guard bytes differ")
                cases += 1
        return cases


def check(service):
    raw = service.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    receipt = json.loads((HERE/"image-evidence.json").read_bytes())
    if digest != receipt["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured service")
    relocs = subprocess.check_output(["readelf","-rW",service],text=True)
    if not re.search(r"^0*9b1490\s+\w+\s+R_X86_64_RELATIVE\s+a807a$",relocs,re.M):
        raise ValueError("different memset relocation")
    for n in range(127):
        short(raw,n)
    for alignment in range(16):
        large(raw,alignment)
    iteration(raw)
    rejected = []
    for site, old, new, probe, diagnostic in (
        (0xa809d,0xff,0xfe,lambda data: short(data,2),"short fill coverage"),
        (0xa8117,0xf8,0xf9,lambda data: large(data,0),"long fill address"),
    ):
        if raw[site] != old:
            raise ValueError("different mutation origin")
        try:
            probe(raw[:site]+bytes([new])+raw[site+1:])
        except ValueError as error:
            if diagnostic not in str(error):
                raise
        else:
            raise ValueError("accepted changed memset")
        rejected.append(hex(site))
    sources = ("memset_contract.py","memcpy_contract.py","chacha_block.py","chacha_bulk.py",
               "entropy.py","sha256_digest.py","image-evidence.json")
    return dict(service_sha256=digest,entry=hex(ENTRY),short_lengths=127,long_alignments=16,
                word_loop_induction=True,native_cases=native(raw),rejected_mutations=rejected,
                inputs_sha256={name:hashlib.sha256((HERE/name).read_bytes()).hexdigest() for name in sources})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    print(json.dumps(check(parser.parse_args().service),indent=2))
