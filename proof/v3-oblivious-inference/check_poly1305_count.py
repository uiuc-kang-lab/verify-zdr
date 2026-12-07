"""Transfer the AVX2 Poly1305 tag proof and audit the enrolled tag comparison.

Replay with the pinned Triton environment, binutils, and three ELF arguments:
the padded-x86-nitro baseline service, the v3 service and the v4 framed client.
The reduction uses the prior five-limb entry contract. The comparison starts
with a valid stack frame and a disjoint, readable supplied tag. Its count ends
at the branch on authentication. Neither count includes kernel instructions.
"""
import argparse
from copy import copy
import json
from pathlib import Path
import re
import struct
import subprocess
import sys

from addressed_reference import digest as sha
from canonical_candidate_profile import DIRECT_FRAME_RECIPIENT, supervised_evidence
from check_genuine_frame import DIRECT_CLIENT
from compare_stack_wipe import symbols

PRIOR = Path(__file__).resolve().parent.parent/"padded-x86-nitro"


def reduction(old, new, finalize):
    # The prior symbolic proof begins inside finalize with five 27-bit limbs.
    from poly1305_tag import START, END, CARRY
    pending = [(START, END, finalize+START-0x55cf0)]
    seen = set()

    def helper(a,b):
        if old.sizes[a] != new.sizes[b]:
            raise ValueError("different Poly1305 helper size")
        pending.append((a,a+old.sizes[a],b))

    def relative(pc, raw, asm):
        op, target = asm.split("#")
        target = int(target.split()[0],16)
        displacement = struct.pack("<i",target-pc-len(raw))
        if raw[-4:] != displacement:
            raise ValueError("invalid RIP-relative displacement")
        return op.strip(),target,raw[:-4]

    while pending:
        lo,hi,dest = pending.pop()
        if (lo,hi,dest) in seen:
            continue
        seen.add((lo,hi,dest))
        left = old.code(lo,hi)
        right = new.code(dest,dest+hi-lo)
        if len(left)!=len(right):
            raise ValueError("different reduction instructions")
        for (pc,raw,asm),(current,actual,other) in zip(left,right):
            if pc-lo!=current-dest or len(raw)!=len(actual):
                raise ValueError("different reduction instruction boundary")
            if "rip" in asm:
                op,a,prefix = relative(pc,raw,asm)
                other_op,b,other_prefix = relative(current,actual,other)
                if a==CARRY and op.startswith("lea "):
                    if other_op.startswith("mov "):
                        if other_prefix != prefix[:1]+b"\x8b"+prefix[2:]:
                            raise ValueError("different relocated carry register")
                        b = new.relative[b]
                    elif prefix!=other_prefix:
                        raise ValueError("different carry pointer")
                    helper(a,b)
                else:
                    width = re.search(r"(YMMWORD|DWORD) PTR \[rip",op)
                    if prefix!=other_prefix or not width or not op.startswith("v"):
                        raise ValueError("different reduction constant access")
                    n = 32 if width[1]=="YMMWORD" else 4
                    if old.load(a,n,4)!=new.load(b,n,4) or ("vmovdqa" in op and a%n!=b%n):
                        raise ValueError("different reduction constant or alignment")
            elif raw[0]==0xe8 and len(raw)==5:
                if actual[0]!=0xe8:
                    raise ValueError("different carry call")
                helper(pc+5+int.from_bytes(raw[1:],"little",signed=True),
                       current+5+int.from_bytes(actual[1:],"little",signed=True))
            elif raw!=actual or (asm.startswith("j") and not lo<=int(asm.split()[1],16)<hi):
                raise ValueError("different reduction code or uncovered branch")
    return len(seen)


class Executable:
    def __init__(self,image):
        self.image = image

    def __getitem__(self,key):
        return self.image.load(key.start,key.stop-key.start,5)


def cached_finalize_route(image,names,dispatch,finalize):
    outer, = [pc for pc,name in names.items() if "8Poly1305Nt" in name and name.endswith("UniversalHash8finalize")]
    # Select the specific UniversalHash implementation, among unrelated trait methods.
    detected, = [pc for pc,name in names.items() if "7backend10autodetect" in name and name.endswith("UniversalHash8finalize")]
    def got_call(pc,target):
        raw=image.load(pc,6,5)
        if raw[:2]!=b"\xff\x15" or image.relative[pc+6+int.from_bytes(raw[2:],"little",signed=True)]!=target:
            raise ValueError("different Poly1305 finalization call")
    entry=dispatch+0x591
    if image.load(entry-12,6,5)!=bytes.fromhex("4889e74c89f6"):
        raise ValueError("computed tag destination differs from comparison")
    got_call(entry-6,outer)
    call=outer+0x2c
    raw=image.load(call,5,5)
    if raw[0]!=0xe8 or call+5+int.from_bytes(raw[1:],"little",signed=True)!=detected:
        raise ValueError("different Poly1305 dispatch")
    cache, = [int(pc,16) for pc,name in re.findall(r"^(\w+) [dD] (\S+)$",
                   subprocess.check_output(["nm","-n",image.path],text=True),re.M)
              if "8poly13057backend10autodetect10avx2_cpuid7STORAGE" in name]
    addr=detected+0xe
    raw=image.load(addr,7,5)
    slot=addr+7+int.from_bytes(raw[3:],"little",signed=True)
    if (not (raw[:3]==b"\x48\x8d\x05" and slot==cache or
             raw[:3]==b"\x48\x8b\x05" and image.relative[slot]==cache)
            or image.load(addr+7,10,5)!=bytes.fromhex("0fb6003c01750e4889de")):
        raise ValueError("different AVX2 finalization selection")
    got_call(detected+0x1f,finalize)

def comparison(image, dispatch, black_box, *, mutation=None):
    from entropy import Machine
    from triton import Instruction, MemoryAccess, EXCEPTION
    # Bound the slice to the same detached decrypt routine as in the original
    # verify_tag_decision. Matching/mismatching tags may vary at any position.
    entry = dispatch+0x591
    decision = dispatch+0x758
    rows = image.code(decision,decision+2)
    if rows[0][1]!=b"\x74\x1c":
        raise ValueError("different final tag decision branch")
    m = Machine(Executable(image))
    stack, tag = 0x2000000,0x2100000
    for name in ("rax","rbx","rcx","rdx","rdi","rsi","rbp",*(f"r{i}" for i in range(8,16))):
        m.cpu.symbolizeRegister(getattr(m.r,name))
    m.setreg("rsp",stack)
    initialized=set(range(stack,stack+16)) | set(range(tag,tag+16)) | set(range(stack+0x38,stack+0x40))
    m.put(stack+0x38,8,tag)
    for slot,target in image.relative.items():
        if target==black_box:
            m.put(slot,8,target)
            initialized.update(range(slot,slot+8))
    computed = m.a.variable(m.cpu.symbolizeMemory(MemoryAccess(stack,16)))
    supplied = m.a.variable(m.cpu.symbolizeMemory(MemoryAccess(tag,16)))
    pc, count = entry, 0
    while count<400:
        if not (entry<=pc<=decision or black_box<=pc<black_box+image.sizes[black_box]):
            raise ValueError("tag comparison left its checked code")
        code = m.raw[pc:pc+15]
        if mutation is not None and mutation[0]==pc:
            n=mutation[1]
            code=code[:n]+bytes([code[n]^1])+code[n+1:]
        ins = Instruction(pc,code)
        m.setreg("rip",pc)
        if m.cpu.processing(ins)!=EXCEPTION.NO_FAULT:
            raise ValueError("unsupported comparison instruction")
        count+=1
        for writing,accesses in ((False,ins.getLoadAccess()),(True,ins.getStoreAccess())):
            for cell,_ in accesses:
                addr=cell.getAddress()
                if cell.getLeaAst() is not None:
                    m.fixed(cell.getLeaAst())
                span=range(addr,addr+cell.getSize())
                if writing:
                    if not (stack-64<=addr<=stack-cell.getSize() or (addr==stack+0x18 and cell.getSize()==1)):
                        raise ValueError(f"unexpected tag comparison store {pc:x} {addr:x} {cell.getSize()}")
                    initialized.update(span)
                elif not initialized.issuperset(span):
                    raise ValueError("unexpected tag comparison load")
        if pc==decision:
            match,mismatch=decision+2,decision+0x1e
            m.require(m.cpu.getRegisterAst(m.r.rip)==m.a.ite(computed==supplied,
                      m.a.bv(match,64),m.a.bv(mismatch,64)), "different authentication result")
            return count
        pc = m.get("rip")
    raise ValueError("tag decision did not finish")


def symbol(table,part):
    addr, = [pc for pc,name in table.items() if part in name]
    return addr


def check(prior_service, service, client):
    sys.path.insert(0,str(PRIOR))
    from native_poly1305 import Image
    receipt = json.loads((PRIOR/"poly1305-tag-evidence.json").read_bytes())
    if sha(prior_service)!=receipt["service_sha256"] or sha(service)!=supervised_evidence(DIRECT_FRAME_RECIPIENT)["service"]["sha256"] or sha(client)!=DIRECT_CLIENT:
        raise ValueError("different enrolled Poly1305 binary")
    if any(sha(PRIOR/name)!=digest for name,digest in receipt["inputs_sha256"].items()):
        raise ValueError("different prior Poly1305 proof")
    from poly1305_tag import check as prove_reduction
    count = prove_reduction(prior_service.read_bytes())
    if count!=receipt["instructions"]:
        raise ValueError("different prior reduction instruction count")
    baseline = Image(prior_service)
    report = {}
    for role,path in (("service",service),("client",client)):
        image = Image(path)
        names = symbols(path)
        finalize=symbol(names,"4avx2NtB2_5State8finalize")
        dispatch=symbol(names,"25decrypt_in_place_detached")
        black_box=symbol(names,"6subtle9black_boxh")
        cached_finalize_route(image,names,dispatch,finalize)
        regions = reduction(baseline,image,finalize)
        # Change the enrolled four-byte reduction constant after binary pinning.
        const_pc=finalize+0x56788-0x55cf0
        _,_,load = image.code(const_pc,const_pc+8)[0]
        address=int(load.split("#")[1].split()[0],16)
        changed=copy(image)
        changed.data=bytearray(image.data)
        changed.data[image.offset(address,4,4)]^=1
        try:
            reduction(baseline,changed,finalize)
        except ValueError as error:
            if str(error)!="different reduction constant or alignment":
                raise
        else:
            raise ValueError("accepted a changed reduction constant")
        tag_count = comparison(image,dispatch,black_box)
        # Ignore the high byte of the supplied tag by repeating byte 14.
        try:
            comparison(image,dispatch,black_box,mutation=(dispatch+0x733,3))
        except ValueError as error:
            if str(error)!="different authentication result":
                raise
        else:
            raise ValueError("accepted a repeated tag byte")
        report[role]=dict(sha256=sha(path),reduction_regions=regions,reduction_instructions=count,
                          tag_comparison_through_decision=tag_count)
    return dict(binaries=report, prior_service_sha256=receipt["service_sha256"],
                inputs_sha256={name:sha(path) for name,path in proof_inputs().items()})


def proof_inputs():
    local=Path(__file__).resolve()
    names=("poly1305-tag-evidence.json","poly1305_tag.py","poly1305_product.py","chacha_block.py",
           "entropy.py","native_poly1305.py","native_client_session.py")
    return {**{name:PRIOR/name for name in names},local.name:local,
            "compare_stack_wipe.py":local.with_name("compare_stack_wipe.py")}


def check_enrolled(path, role):
    """Bind the offline symbolic replay to the current architecture check's ELF."""
    evidence=json.loads(Path(__file__).with_name("poly1305-count-evidence.json").read_bytes())
    pin={"service":supervised_evidence(DIRECT_FRAME_RECIPIENT)["service"]["sha256"],"client":DIRECT_CLIENT}[role]
    if (evidence["inputs_sha256"]!={name:sha(source) for name,source in proof_inputs().items()}
            or sha(path)!=pin or evidence["binaries"][role]!=dict(sha256=pin,reduction_regions=8,
                reduction_instructions=1712,tag_comparison_through_decision=177)):
        raise ValueError("different enrolled Poly1305 instruction evidence")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for arg in ("prior_service","service","client"):
        parser.add_argument(arg,type=Path)
    args=parser.parse_args()
    print(json.dumps(check(args.prior_service,args.service,args.client),indent=2))
