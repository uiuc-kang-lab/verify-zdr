"""Check the origin of the TCP operand in the retained client's linked call graph."""
import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import runpy
import struct
import subprocess
from functools import lru_cache

import capstone

from capstone import Cs, CS_ARCH_ARM64, CS_MODE_ARM
from capstone.arm64 import ARM64_OP_IMM, ARM64_OP_MEM, ARM64_OP_REG

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RESTORE = HERE.parent / "padded-client-successor/restore.py"
LOADER = HERE.parent / "padded-cancellation-observer/machine.py"
IO = HERE.parent / "padded-cancellation-successor/io-evidence.json"
# The range is the entire ELF symbol in each case.
RANGES = {"connector":(0x5800a8,0x1cc), "cli":(0x39a05c,0xb58), "handshake":(0x3a04c8,0x940), "request":(0x3a0e08,0xabc),
          "delivery":(0x3999fc,0x1d8), "reader":(0x39b0ec,0x90), "write_all":(0x39b17c,0x90),
          "framer":(0x39f35c,0x10c), "tcp_read":(0x56e3b4,0x94), "tcp_write":(0x56e448,0x8c)}


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def reg(name):
    return "x"+name[1:] if name.startswith("w") and name[1:].isdigit() else name


class Function:
    def __init__(self, raw, base, size):
        self.base = base
        engine = Cs(CS_ARCH_ARM64, CS_MODE_ARM)
        engine.detail = True
        self.code = {ins.address:ins for ins in engine.disasm(raw,base)}
        if set(self.code) != set(range(base,base+size,4)):
            raise ValueError("incomplete ARM64 decoding")
        self.pred = defaultdict(set)
        self.sites = set()
        todo = [base]
        while todo:
            pc = todo.pop()
            if pc in self.sites:
                continue
            self.sites.add(pc)
            ins = self.code[pc]
            m = ins.mnemonic
            if m == "br":
                raise ValueError("unresolved indirect branch")
            if m=="b" or m.startswith("b.") or m in ("tbz","tbnz","cbz","cbnz"):
                target = ins.operands[-1]
                if target.type != ARM64_OP_IMM:
                    raise ValueError("unexpected branch target")
                edges = [target.imm] if m=="b" else [pc+4,target.imm]
            elif m in ("ret","brk","udf") or (m=="bl" and ins.operands[0].imm in (0x57cfe8,0x5ab504,0x5ab51c,0x5af9d4)):
                edges = []
            else:
                edges = [pc+4]
            for dest in edges:
                if dest in self.code:
                    self.pred[dest].add(pc)
                    todo.append(dest)
                elif m not in ("b","bl"):
                    raise ValueError("unexpected symbol exit")
        self.obligations = 0

    @lru_cache(maxsize=None)
    def definitions(self, at, register):
        # Must consider every incoming edge, including loop backedges. A call
        # kills each caller-saved register and preserves x19..x29 and SP.
        todo, seen, out = [at], set(), set()
        while todo:
            pc = todo.pop()
            if pc in seen:
                continue
            seen.add(pc)
            if pc == self.base:
                out.add("entry")
            for parent in self.pred[pc]:
                ins = self.code[parent]
                writes = {reg(ins.reg_name(x)) for x in ins.regs_access()[1]}
                if ins.mnemonic in ("bl","blr"):
                    writes.update("x"+str(n) for n in [*range(19),30])
                if register in writes:
                    out.add(parent)
                else:
                    todo.append(parent)
        return out

    def word(self, pc, text):
        i = self.code[pc]
        if pc not in self.sites or (i.mnemonic+" "+i.op_str).strip()!=text:
            raise ValueError(f"changed instruction at {pc:#x}, expected {text}")

    def use(self, pc, register, origin):
        if self.definitions(pc,register)!={origin}:
            raise ValueError(f"unexpected reaching definition for {register} at {pc:#x}: {self.definitions(pc,register)}")
        self.obligations+=1

    def pointer(self, call, target, arg, define, operation, source, origin):
        self.word(call, f"bl #{target:#x}")
        self.word(define, operation)
        self.use(call,arg,define)
        self.use(define,source,origin)

    def dominates(self, start, end):
        if start not in self.sites or end not in self.sites:
            raise ValueError("unreachable endpoint")
        todo, seen = [end], set()
        while todo:
            pc=todo.pop()
            if pc==start or pc in seen:
                continue
            if pc==self.base:
                raise ValueError("socket slot initialization bypass")
            seen.add(pc)
            todo.extend(self.pred[pc])
        self.obligations+=1

    def slot(self, save, ends, offset, width, alloc, fp, frame_size):
        """Check all frame-relative stores along any path from save to a use."""
        self.word(alloc,f"sub sp, sp, #{frame_size:#x}")
        self.word(fp,"mov x29, sp")
        self.use(alloc,"sp",self.base)
        self.use(fp,"sp",self.base)
        def addr(pc,r,trail):
            if (pc,r) in trail:
                return None
            origins=self.definitions(pc,r)
            if r=="sp" and origins=={alloc}:
                return 0
            if r=="x29" and origins=={fp}:
                return frame_size
            if len(origins)!=1 or "entry" in origins:
                return None
            origin=next(iter(origins))
            ins=self.code[origin]
            ops=ins.operands
            if ins.mnemonic not in ("mov","add","sub") or ops[1].type!=ARM64_OP_REG:
                return None
            if ins.mnemonic!="mov" and (ops[2].type!=ARM64_OP_IMM or ops[2].shift.value):
                return None
            value=addr(origin,ins.reg_name(ops[1].reg),trail|{(pc,r)})
            if value is None:
                return None
            return value if ins.mnemonic=="mov" else value+(1 if ins.mnemonic=="add" else -1)*ops[2].imm
        todo=list(ends)
        seen=set()
        indirect, calls, stores = [], [], 0
        while todo:
            pc=todo.pop()
            if pc==save or pc in seen:
                continue
            seen.add(pc)
            ins=self.code[pc]
            if ins.mnemonic.startswith("st"):
                mem=next(v for v in ins.operands if v.type==ARM64_OP_MEM)
                base=ins.reg_name(mem.mem.base)
                delta=addr(pc,base,set())
                if delta is None or mem.mem.index:
                    if base in ("sp","x29"):
                        raise ValueError("unresolved stack address")
                    indirect.append(hex(pc))
                else:
                    if ins.writeback or ins.mnemonic not in ("str","stp","stur","strb","strh","sturb","sturh"):
                        raise ValueError("unclassified frame store")
                    name=ins.reg_name(ins.operands[0].reg)
                    n={"q":16,"x":8,"d":8,"w":4,"s":4,"h":2,"b":1}[name[0]]
                    if ins.mnemonic.endswith("b"): n=1
                    if ins.mnemonic.endswith("h"): n=2
                    if ins.mnemonic=="stp": n*=2
                    a=delta+mem.mem.disp
                    if a<offset+width and offset<a+n:
                        raise ValueError("socket slot overwritten at "+hex(pc))
                    stores+=1
            if ins.mnemonic in ("bl","blr"):
                calls.append(hex(pc))
            todo.extend(self.pred[pc])
        return {"frame_relative_stores":stores,"other_store_sites":sorted(indirect),"ordinary_call_sites":sorted(calls)}


def inspect(raw):
    segments=list(runpy.run_path(str(LOADER))["loads"](raw))
    funcs={}
    for name,(base,size) in RANGES.items():
        [blob]=[data[base-start:base-start+size] for start,(flags,data,_) in segments if flags&1 and start<=base<=start+len(data)-size]
        funcs[name]=Function(blob,base,size)
    conn=funcs["connector"]
    conn.word(0x5800c4,"mov x19, x8")
    conn.use(0x5800c4,"x8","entry")
    for call,move in ((0x5800dc,0x5800f0),(0x58011c,0x580130)):
        conn.word(call,"bl #0x5a17dc")
        conn.word(move,"mov w20, w0")
        conn.use(move,"x0",call)
    conn.word(0x580160,"mov w0, w20")
    conn.word(0x580168,"bl #0x59de1c")
    conn.use(0x580168,"x0",0x580160)
    conn.word(0x58018c,"stp wzr, w20, [x19]")
    conn.use(0x58018c,"x19",0x5800c4)
    conn.dominates(0x580168,0x58018c)
    for use in (0x580160,0x58018c):
        if conn.definitions(use,"x20")!={0x5800f0,0x580130}:
            raise ValueError("connector lost descriptor")
    # Every ordinary return writes its own success/error discriminant.
    for ret,store in [(0x5801a0,0x58018c),(0x5801ec,0x5801d4),(0x58023c,0x580220)]:
        conn.dominates(store,ret)
        if store!=0x58018c:
            conn.word(store,"str w9, [x19]")
            conn.word(store-4 if store==0x580220 else store-8,"mov w9, #1")
            conn.use(store,"x9",store-4 if store==0x580220 else store-8)
            conn.use(store,"x19",0x5800c4)
    if {pc for pc in conn.sites if conn.code[pc].mnemonic=="ret"}!={0x5801a0,0x5801ec,0x58023c}:
        raise ValueError("unexpected connector return")
    cli=funcs["cli"]
    cli.word(0x39a818,"ldur w8, [x29, #-0x2c]")
    cli.word(0x39a828,"str w8, [sp, #0x19c]")
    cli.use(0x39a828,"x8",0x39a818)
    for call,target,define in [(0x39a898,0x3a04c8,0x39a888),(0x39aa40,0x3a0e08,0x39aa30)]:
        cli.pointer(call,target,"x0",define,"add x0, sp, #0x19c","sp",0x39a078)
        cli.dominates(0x39a828,call)
    cli.dominates(0x39a898,0x39aa40)
    cli.word(0x39a640,"bl #0x5800a8")
    cli.word(0x39a628,"sub x8, x29, #0x30")
    cli.use(0x39a640,"x8",0x39a628)
    cli.word(0x39a644,"ldur w8, [x29, #-0x30]")
    cli.word(0x39a648,"tbz w8, #0, #0x39a7c8")
    cli.use(0x39a648,"x8",0x39a644)
    if cli.pred[0x39a7c8]!={0x39a648}:
        raise ValueError("connector tag bypass")
    cli.dominates(0x39a640,0x39a644)
    cli.dominates(0x39a7c8,0x39a818)
    footprints={"cli":cli.slot(0x39a828,[0x39a898,0x39aa40],0x19c,4,0x39a078,0x39a074,0x460)}
    # Check each wrapped argument on its way to the actual TCP subroutine.
    for fn,copy,base,spdef,slot,save,edges in [
        ("handshake",0x3a04f0,"x21",0x3a04e4,0xe8,0x3a0584,[
            (0x3a06ac,0x39b0ec,0x3a06a0,"x0"),(0x3a0c74,0x39b17c,0x3a0c58,"x0"),
            (0x3a0c88,0x39b17c,0x3a0c7c,"x0"),(0x3a0cb0,0x39b0ec,0x3a0c94,"x0"),(0x3a0ce0,0x39b0ec,0x3a0cd4,"x0")]),
        ("request",0x3a0e30,"x26",0x3a0e24,0x1b8,0x3a0f88,[
            (0x3a13d8,0x39b0ec,0x3a13cc,"x0"),(0x3a1428,0x3999fc,0x3a1410,"x1")])]:
        f=funcs[fn]
        f.word(copy,f"mov {base}, x0")
        f.use(copy,"x0","entry")
        f.word(save,f"str {base}, [sp, #{slot:#x}]")
        f.use(save,base,copy)
        f.use(save,"sp",spdef)
        for call,target,define,arg in edges:
            f.pointer(call,target,arg,define,f"add {arg}, sp, #{slot:#x}","sp",spdef)
            f.dominates(save,call)
        direct = ([(0x3a05ac,0x56e448,0x3a05a8,copy),(0x3a05f8,0x56e448,0x3a05f4,0x3a05c8),
                   (0x3a0648,0x56e3b4,0x3a0644,0x3a0614)] if fn=="handshake" else
                  [(0x3a12dc,0x56e448,0x3a12d8,copy),(0x3a1324,0x56e448,0x3a131c,0x3a12f8)])
        for call,target,define,origin in direct:
            register = base if origin==copy or fn=="handshake" else "x19"
            f.pointer(call,target,"x0",define,f"mov x0, {register}",register,origin)
            if origin!=copy:
                f.word(origin,f"ldr {register}, [sp, #{slot:#x}]")
                f.use(origin,"sp",spdef)
                f.dominates(save,origin)
        ends=[call for call,_,_,_ in edges+direct]
        fp, frame_size = (0x3a04e0,0xe30) if fn=="handshake" else (0x3a0e20,0x6c0)
        footprints[fn]=f.slot(save,ends,slot,8,spdef,fp,frame_size)
    d=funcs["delivery"]
    d.word(0x399a38,"mov x23, x1")
    d.use(0x399a38,"x1","entry")
    d.pointer(0x399b5c,0x39f35c,"x0",0x399b50,"mov x0, x23","x23",0x399a38)
    for name,origin,edges in [
        ("reader",0x39b100,[(0x39b130,0x56e3b4)]),
        ("write_all",0x39b190,[(0x39b1c0,0x56e448)]),
        ("framer",0x39f394,[(0x39f3d0,0x56e448),(0x39f414,0x56e448)])]:
        f=funcs[name]
        f.word(origin,"ldr x21, [x0]")
        f.use(origin,"x0","entry")
        for call,target in edges:
            f.pointer(call,target,"x0",call-4,"mov x0, x21","x21",origin)
    for name,load,call,target in [("tcp_read",0x56e3c0,0x56e3c8,0x5a0354),("tcp_write",0x56e454,0x56e45c,0x5a1650)]:
        f=funcs[name]
        f.pointer(call,target,"x0",load,"ldr w0, [x0]","x0","entry")
    return {name:f.obligations for name,f in funcs.items()},footprints


def check(path):
    data=path.read_bytes()
    runpy.run_path(str(RESTORE))["check_client"](data)
    listing=subprocess.check_output(["nm","-nS",path],text=True).splitlines()
    syms={(int(fields[0],16),int(fields[1],16)) for line in listing if len(fields:=line.split())==4 and fields[2] in ("t","T")}
    if not set(RANGES.values())<=syms:
        raise ValueError("code range differs from linked symbol")
    counts,footprints=inspect(data)
    native=json.loads(IO.read_bytes())
    for name,pin in native["inputs_sha256"].items():
        if digest(ROOT/name)!=pin:
            raise ValueError("changed native proof input: "+name)
    checks=native["client_read"]["native_status"]["syscall_boundary"]
    controls=[]
    for pc,word,label in [(0x58018c,0x2900547f,"change returned socket operand"),(0x39aa30,0x910663e0,"select adjacent CLI socket word"),
                          (0x3a1410,0x9106c3e1,"pass adjacent receipt wrapper"),
                          (0x39b100,0xf9400415,"load second pointer from reader wrapper")]:
        [off]=[fileoff+pc-base for base,_,fileoff,length,flags in elf_segments(data) if flags==5 and base<=pc<=base+length-4]
        mutated=bytearray(data)
        struct.pack_into("<I",mutated,off,word)
        try:
            inspect(bytes(mutated))
        except ValueError as exc:
            if f"changed instruction at {pc:#x}" not in str(exc):
                raise
        else:
            raise ValueError("accepted "+label)
        controls.append(label)
    return dict(client_sha256=digest(path),capstone=capstone.__version__,obligations=counts,frame_checks=footprints,
                linux=checks,rejected=controls,inputs_sha256={str(p.relative_to(ROOT)):digest(p) for p in (Path(__file__).resolve(),LOADER,RESTORE,IO)})


def elf_segments(data):
    table=struct.unpack_from("<Q",data,32)[0]
    size,n=struct.unpack_from("<HH",data,54)
    for i in range(n):
        kind,flags,off,base,_,length,mem,_=struct.unpack_from("<II6Q",data,table+size*i)
        if kind==1:
            yield base,mem,off,length,flags

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client",type=Path)
    print(json.dumps(check(parser.parse_args().client),indent=2,sort_keys=True))
