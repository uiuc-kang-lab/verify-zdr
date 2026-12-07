"""Check the response reader's witnessed instructions and relocation targets in both clients."""
import argparse
from bisect import bisect_right
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import re
from struct import pack
from subprocess import check_output

from capstone import CS_ARCH_X86, CS_GRP_CALL, CS_GRP_JUMP, CS_GRP_RET, CS_MODE_64, Cs
from capstone.x86 import X86_OP_IMM, X86_OP_MEM, X86_REG_RIP
from check_genuine_entry import DIRECT_CLIENT, Image, require
from check_recipient_slot_count import substitute
from check_stack_response_wire import PIN
from check_worker_open_table import TABLE as OPEN, PINS as OPEN_PINS
from check_worker_transport_table import TABLE as TRANSPORT, PINS as TRANSPORT_PINS


def sequence(table, name):
    text = table.read_text().split(f"spec fn {name}(pc:u64)->Seq<int> {{",1)[1].split("_=>Seq::empty()",1)[0]
    by_index = {}
    for pc, visits in re.findall(r"0x([0-9a-f]+)=>seq!\[([0-9,]+)\]",text):
        for raw in visits.split(","):
            position = int(raw)
            require(position not in by_index, "repeated trace position")
            by_index[position] = int(pc, 16)
    return [by_index[i] for i in range(1,len(by_index)+1)]


def digest(pcs):
    return sha256(b"".join(pack("<Q",pc) for pc in pcs)).hexdigest()


class Binary:
    def __init__(self, path):
        self.image = Image(path)
        self.names = defaultdict(list)
        self.at = defaultdict(list)
        for addr,size,kind,name in re.findall(r"^(\w+) (\w+) ([tTwWirRdDbBvV]) (.*)$",
                check_output(["nm","-nSC",path],text=True),re.M):
            addr, size = int(addr,16), int(size,16)
            if size:
                self.at[addr].append((name,size,kind))
                self.names[name].append((addr,size,kind))
        self.raw = defaultdict(set)
        for addr,size,kind,name in re.findall(r"^(\w+) (\w+) ([tTwWirRdDbBvV]) (.*)$",
                check_output(["nm","-nS",path],text=True),re.M):
            self.raw[int(addr,16)].add(name)
        self.determined = {}
        self.starts = sorted(self.at)
        self.decoder = Cs(CS_ARCH_X86,CS_MODE_64)
        self.decoder.detail = True

    def instruction(self, pc):
        ins, = self.decoder.disasm(self.image.load(pc,15,5),pc,count=1)
        return ins

    def mapping(self, addr, other):
        i = bisect_right(self.starts,addr)-1
        if i < 0:
            return set()
        base = self.starts[i]
        if base in self.determined:
            return {self.determined[base]+addr-base}
        options = {dst for name,size,kind in self.at[base] if addr-base<size
                   for dst,width,k in other.names[name] if width==size and kind==k}
        exact = {dst for dst in options if self.raw[base] & other.raw[dst]}
        return {dst+addr-base for dst in (exact or options)}


def equivalent(left, right, old_pc, new_pc, cache):
    a,b = left.instruction(old_pc),right.instruction(new_pc)
    require((a.id,a.size)==(b.id,b.size), f"different opcode at {old_pc:x}/{new_pc:x}")
    lhs,rhs = bytearray(a.bytes),bytearray(b.bytes)
    for aa,bb in zip(a.operands,b.operands,strict=True):
        require(aa.type==bb.type, "different operand")
        if aa.type==X86_OP_IMM and (a.group(CS_GRP_CALL) or a.group(CS_GRP_JUMP)):
            require(bb.imm in left.mapping(aa.imm,right), f"different branch at {old_pc:x} -> {aa.imm:x}")
            i,n=a.imm_offset,a.imm_size
        elif aa.type==X86_OP_MEM and aa.mem.base==X86_REG_RIP:
            require(bb.mem.base==X86_REG_RIP, "lost relative address")
            before=old_pc+a.size+aa.mem.disp
            after=new_pc+b.size+bb.mem.disp
            resolve(left,right,before,after,aa.size,a.mnemonic,cache)
            i,n=a.disp_offset,4  # RIP-relative addressing always encodes disp32.
            require(i==b.disp_offset and int.from_bytes(a.bytes[i:i+n],"little",signed=True)==aa.mem.disp
                    and int.from_bytes(b.bytes[i:i+n],"little",signed=True)==bb.mem.disp, "bad relative encoding")
        else:
            continue
        lhs[i:i+n] = bytes(n)
        rhs[i:i+n] = bytes(n)
    require(lhs==rhs, f"changed instruction operands at {old_pc:x}/{new_pc:x}")


def resolve(left,right,old,new,width,op,cache):
    token=(old,new,width,op)
    if token in cache:
        return
    cache.add(token)
    for label in ("relative","irelative"):
        ls=getattr(left.image,label)
        rs=getattr(right.image,label)
        if old in ls or new in rs:
            require(old in ls and new in rs and rs[new] in left.mapping(ls[old],right),
                    f"different {label} relocation at {old:x}/{new:x}")
            return
    for image,addr in ((left,old),(right,new)):
        if not any(typ==1 and mode==4 and base<=addr<=base+size-width
                   for typ,mode,_,base,_,size,_,_ in image.image.loads):
            break
    else:
        require(left.image.load(old,width,4)==right.image.load(new,width,4),
                f"different immutable operand at {old:x}/{new:x}")
        return
    if new in left.mapping(old,right):
        return
    raise ValueError(f"unresolved {op} reference {old:x}/{new:x}")


def validate_edges(image, pcs):
    returns=[]
    indirect=set()
    for pc,nxt in zip(pcs,pcs[1:]):
        ins=image.instruction(pc)
        fall=pc+ins.size
        if ins.group(CS_GRP_CALL) or ins.group(CS_GRP_JUMP):
            if ins.group(CS_GRP_CALL):
                returns.append(fall)
            target=ins.operands[0]
            if target.type==X86_OP_IMM:
                targets={target.imm}
                if ins.group(CS_GRP_JUMP) and ins.mnemonic!="jmp":
                    targets.add(fall)
                require(nxt in targets,f"impossible call or branch at {pc:x}")
            elif target.type==X86_OP_MEM and target.mem.base==X86_REG_RIP:
                slot=fall+target.mem.disp
                if slot in image.image.relative:
                    require(image.image.relative[slot]==nxt,f"wrong GOT call at {pc:x}")
                else:
                    require(slot in image.image.irelative,f"unsupported indirect relocation at {pc:x}")
                    indirect.add((pc,nxt))
            else:
                indirect.add((pc,nxt))
        elif ins.group(CS_GRP_RET):
            require(returns and returns.pop()==nxt,f"unbalanced return at {pc:x}")
        else:
            require(nxt==fall,f"unmatched linear edge at {pc:x}")
    require(not returns and image.instruction(pcs[-1]).group(CS_GRP_RET),
            "response slice does not finish at its own return")
    return indirect


def check(old, candidate):
    left,right=Binary(old),Binary(candidate)
    require(sha256(left.image.data).hexdigest()==DIRECT_CLIENT and sha256(right.image.data).hexdigest()==PIN,
            "unexpected client images")
    read=sequence(TRANSPORT,"sites")[TRANSPORT_PINS[0][0]:]
    require(digest(read)==TRANSPORT_PINS[1][1],"different response-read path")
    begin=read.index(0xa80220)
    unique={}
    cache=set()
    for name,(n,h,_) in OPEN_PINS.items():
        opened=sequence(OPEN,name)
        require(len(opened)==n and digest(opened)==h,"different authenticated open path")
        pcs=read[begin:]+opened
        for index,pc in enumerate(pcs):
            if pc in unique:
                continue
            possible=left.mapping(pc,right)
            if len(possible)>1 and index:
                pred=pcs[index-1]
                before,after=left.instruction(pred),right.instruction(unique[pred])
                if before.group(CS_GRP_CALL) and before.operands[0].type==X86_OP_IMM and before.operands[0].imm==pc:
                    dest=after.operands[0].imm
                    require(dest in possible,"direct callee not among equivalent symbols")
                    base=left.starts[bisect_right(left.starts,pc)-1]
                    left.determined[base]=dest-(pc-base)
                    possible={dest}
            require(len(possible)==1,f"ambiguous or absent native mapping {pc:x} {possible}")
            [dest]=possible
            equivalent(left,right,pc,dest,cache)
            unique[pc]=dest
        mapped=[unique[p] for p in pcs]
        require(mapped[:len(read)-begin][0]==0xa7d510 and
                digest(mapped[:len(read)-begin])=="28efb7328af3e5b4d7d43779a4aaf1d115988288c1ae671da9942bd004a6d3ec",
                "mapped prefix differs from live candidate reader")
        targets=validate_edges(left,pcs)
        require({(unique[site],unique[target]) for site,target in targets}==validate_edges(right,mapped),
                "different unresolved dynamic edge set")
        expected=({"authentic":(8574,"635db0236e67ab9951304fb7a66b4c04c691005387770898871b2967a1bfc861"),
                   "rejected":(6836,"18f42fa05c14c93849b3c72d0c96cbeb495d3841ca45862c3dce358d69b31e44")})[name]
        require((len(mapped),digest(mapped))==expected,"different relocated trace")
        print(name,len(pcs),digest(mapped),len(targets),"dynamic/IFUNC edges")
    require((len(unique),len(cache))==(3489,88),"different relocation coverage")
    print(len(unique),"unique instructions;",len(cache),"relative operand checks")
    right.image.irelative[0xeadb18]=right.image.irelative[0xeadb20]
    try:
        equivalent(left,right,0xa80321,0xa7d611,set())
    except ValueError as error:
        require("different irelative relocation" in str(error),"unexpected resolver failure")
    else:
        raise ValueError("substituted fill resolver accepted as copy")
    right.image=substitute(right.image,0xa7a583,bytes.fromhex("4983c504"),bytes.fromhex("4983c505"))
    try:
        equivalent(left,right,0xa7e533,0xa7a583,set())
    except ValueError as error:
        require("changed instruction operands" in str(error),"unexpected input-offset failure")
    else:
        raise ValueError("changed cipher input offset accepted")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("old",type=Path)
    cli.add_argument("candidate",type=Path)
    args=cli.parse_args()
    check(args.old,args.candidate)
