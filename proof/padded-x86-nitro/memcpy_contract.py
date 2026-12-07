"""Verify the measured x86 memcpy for disjoint valid slices and SysV DF=0."""
import argparse
import ctypes
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

from triton import EXCEPTION, Instruction, MemoryAccess
from chacha_block import HERE, Machine, STACK, OUTPUT, STATE, equal
from chacha_bulk import reg, set_reg

ENTRY, WORD, TAIL, RET = 0xa8023, 0xa8047, 0xa804a, 0xa8054
FLAGS = {"cf","pf","af","zf","sf","of"}


def symbolic(m,bits,value=0):
    var = m.cpu.newSymbolicVariable(bits)
    ast = m.a.variable(var)
    m.cpu.setConcreteVariableValue(var,value)
    return ast


def state(raw,alignment=None):
    m = Machine(raw)
    m.setreg("df",0)
    source = symbolic(m,64,STATE)
    dest = (symbolic(m,64,OUTPUT) if alignment is None else
            m.a.concat([symbolic(m,61,OUTPUT>>3),m.a.bv(alignment,3)]))
    set_reg(m,"rsi",source)
    set_reg(m,"rdi",dest)
    return m,source,dest


def instruction(m,pc,allowed,copy=None,returning=False):
    m.setreg("rip",pc)
    ins = Instruction(pc,m.raw[pc:pc+15])
    if copy:
        source,dest,width = copy
        value = m.a.variable(m.cpu.symbolizeMemory(MemoryAccess(source.evaluate(),width)))
    if m.cpu.processing(ins)!=EXCEPTION.NO_FAULT:
        raise ValueError("unsupported memcpy instruction")
    written = {r.getName() for r,_ in ins.getWrittenRegisters()} | {r.getName() for r in ins.getUndefinedRegisters()}
    if written - ({"rip"} | allowed):
        raise ValueError(f"unexpected register effect at {pc:#x}")
    loads,stores = ins.getLoadAccess(),ins.getStoreAccess()
    if copy:
        if len(loads)!=1 or len(stores)!=1:
            raise ValueError("wrong number of copy accesses")
        read,write = loads[0][0],stores[0][0]
        if read.getSize()!=width or write.getSize()!=width:
            raise ValueError("wrong copy width")
        equal(m,[read.getLeaAst(),write.getLeaAst(),m.mem(write.getAddress(),width)],
              [source,dest,value],"copy addresses and value")
    elif returning:
        if len(loads)!=1 or stores or loads[0][0].getSize()!=8 or loads[0][0].getAddress()!=STACK:
            raise ValueError("unexpected return access")
    elif loads or stores:
        raise ValueError("unexpected memory access")
    return reg(m,"rip")


def advance(m,pc,next_pc,allowed,copy=None):
    actual = instruction(m,pc,allowed,copy)
    equal(m,[actual],[m.a.bv(next_pc,64)],"memcpy control")


def prefix(raw,alignment,large):
    m,source,dest = state(raw,alignment)
    n = symbolic(m,63)
    n = m.a.zx(1,m.a.ite(m.a.bvuge(n,m.a.bv(8,63)),n,m.a.bv(8,63))) if large else m.a.zx(61,symbolic(m,3))
    set_reg(m,"rdx",n)
    advance(m,ENTRY,0xa8026,{"rax"})
    advance(m,0xa8026,0xa802a,FLAGS)
    advance(m,0xa802a,0xa802c if large else 0xa8040,set())
    head = (-alignment)%8 if large else 0
    if large:
        advance(m,0xa802c,0xa8032,FLAGS)
        advance(m,0xa8032,0xa8034 if head else 0xa8040,set())
    for i in range(head):
        advance(m,0xa8034,0xa8035,{"rsi","rdi"},(source+i,dest+i,1))
        advance(m,0xa8035,0xa8038,{"rdx"} | FLAGS)
        advance(m,0xa8038,0xa803e,FLAGS)
        advance(m,0xa803e,0xa8034 if i+1<head else 0xa8040,set())
    advance(m,0xa8040,0xa8043,{"rcx"})
    advance(m,0xa8043,WORD,{"rcx"} | FLAGS)
    q = reg(m,"rcx")
    rest = n-head
    tail = rest & 7
    equal(m,[reg(m,r) for r in ("rax","rsi","rdi","rdx","rcx")],
          [dest,source+head,dest+head,rest,m.a.bvlshr(rest,m.a.bv(3,64))],"word loop entry")
    m.require(m.a.land([m.a.bvule(m.a.bv(head,64),n),m.a.bvule(q,m.a.bv((1<<60)-1,64)),
                        head+8*q+tail==n]),"copy partition")


def word(raw,positive):
    m,source,dest = state(raw)
    # The induction hypothesis has copied the prefix up to these arbitrary
    # cursors. At most floor(isize::MAX/8) words can remain.
    count = m.a.zx(4,symbolic(m,60))+1 if positive else m.a.bv(0,64)
    set_reg(m,"rcx",count)
    pc = instruction(m,WORD,{"rcx","rsi","rdi"},(source,dest,8) if positive else None)
    left = count-1 if positive else count
    distance = 8 if positive else 0
    equal(m,[pc,reg(m,"rcx"),reg(m,"rsi"),reg(m,"rdi")],
          [m.a.ite(left==0,m.a.bv(TAIL,64),m.a.bv(WORD,64)),left,source+distance,dest+distance],
          "word loop step")


def suffix(raw,count):
    m,source,dest = state(raw)
    set_reg(m,"rdx",m.a.concat([symbolic(m,61),m.a.bv(count,3)]))
    advance(m,TAIL,0xa804d,{"edx","rdx"} | FLAGS)
    advance(m,0xa804d,0xa804f if count else RET,set())
    for i in range(count):
        advance(m,0xa804f,0xa8050,{"rsi","rdi"},(source+i,dest+i,1))
        advance(m,0xa8050,0xa8052,{"edx","rdx"} | FLAGS)
        advance(m,0xa8052,0xa804f if i+1<count else RET,set())
    equal(m,[reg(m,"rsi"),reg(m,"rdi")],[source+count,dest+count],"tail cursors")
    m.setreg("rsp",STACK)
    target = m.a.variable(m.cpu.symbolizeMemory(MemoryAccess(STACK,8)))
    pc = instruction(m,RET,{"rsp"},returning=True)
    equal(m,[pc,reg(m,"rsp")],[target,m.a.bv(STACK+8,64)],"copy return")


def check(raw):
    for alignment in range(8):
        for large in (False,True):
            prefix(raw,alignment,large)
    for positive in (False,True):
        word(raw,positive)
    for count in range(8):
        suffix(raw,count)


def native(raw):
    # Load exactly the relocation-free routine already checked above into a
    # native executable mapping provided by the system dynamic loader.
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        asm = root/"copy.S"
        asm.write_text(".text\n.globl measured_copy\nmeasured_copy:\n.byte "+
                       ",".join(str(b) for b in raw[ENTRY:RET+1])+"\n.section .note.GNU-stack,\"\",@progbits\n")
        library = root/"copy.so"
        subprocess.run(["cc","-shared","-nostdlib",str(asm),"-o",str(library)],check=True)
        copy = ctypes.CDLL(str(library)).measured_copy
        copy.argtypes = [ctypes.c_void_p,ctypes.c_void_p,ctypes.c_size_t]
        copy.restype = ctypes.c_void_p
        source = ctypes.create_string_buffer(bytes((i*37+11)%256 for i in range(320)))
        destination = ctypes.create_string_buffer(320)
        cases = 0
        for src in range(8):
            for dst in range(8,16):
                for size in (*range(25),63,64,65,255):
                    ctypes.memset(destination,0xa5,320)
                    address = ctypes.addressof(destination)+dst
                    result = copy(address,ctypes.addressof(source)+src,size)
                    expected = b"\xa5"*dst+source.raw[src:src+size]+b"\xa5"*(320-dst-size)
                    if result!=address or destination.raw!=expected:
                        raise ValueError("native copy or guard bytes differ")
                    cases += 1
        return cases


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    path = parser.parse_args().service
    raw = path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if digest!=json.loads((HERE/"image-evidence.json").read_bytes())["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured service")
    reloc = subprocess.check_output(["readelf","-rW",path],text=True)
    if not re.search(r"^0*9b1ec8\s+\w+\s+R_X86_64_RELATIVE\s+a8023$",reloc,re.M):
        raise ValueError("different Snow memcpy relocation")
    check(raw)
    rejected = []
    for addr,old,new,reason in ((0xa8029,8,9,"memcpy control"),(0xa8046,3,2,"word loop entry"),
                                (0xa804c,7,3,"memcpy control")):
        changed = bytearray(raw)
        if changed[addr]!=old:
            raise ValueError("incorrect mutation site")
        changed[addr]=new
        try:
            check(bytes(changed))
        except ValueError as exc:
            if not str(exc).startswith(reason):
                raise
        else:
            raise ValueError("accepted changed memcpy")
        rejected.append(hex(addr))
    sources = ("memcpy_contract.py","chacha_bulk.py","chacha_block.py","entropy.py")
    print(json.dumps(dict(service_sha256=digest,relocation="0x9b1ec8",entry=hex(ENTRY),
          native_cases=native(raw),prefix_cases=16,word_loop_induction=True,tail_cases=8,rejected_mutations=rejected,
          inputs_sha256={s:hashlib.sha256((HERE/s).read_bytes()).hexdigest() for s in sources}),indent=2))
