"""Classify enrolled guest vDSO CLOCK_MONOTONIC paths in the initial time namespace."""
import argparse
import hashlib
import re
import struct
import subprocess
import tempfile
from pathlib import Path

from check_guest_sleep_remainder import ELF_SHA256, enrolled_elf, text_symbol
from check_packet_clock_kernel import instructions

START = 0x12ea000
LENGTH = 4952
VDSO = "51b02bff1fff7fc8ab3264ee8f82afc9aeab51c9cef39ba2cd373d55b354dae6"
SITES = (0xa0d, 0xaef)
# Each supported five-byte sequence is decoded below. Alternative patching
# can coalesce alignment NOPs. An unrecognized mapped sequence is rejected.
STAMPS = {
    "0f31909090": ("rdtsc","nop","nop","nop"),
    "0f310f1f00": ("rdtsc","nopl (%rax)"),
    "0faee80f31": ("lfence","rdtsc"),
    "0f01f96690": ("rdtscp","xchg %ax,%ax"),
    "0f01f99090": ("rdtscp","nop","nop"),
}


def extract(elf):
    if hashlib.sha256(elf).hexdigest()!=ELF_SHA256:
        raise ValueError("different guest kernel payload")
    # Both boot-time alternative patching and native exec use this same
    # descriptor. Translate its linked pointer through the kernel PT_LOAD.
    def file_at(address):
        count=struct.unpack_from("<H",elf,56)[0]
        for i in range(count):
            kind,flags,offset,va,_,size,_,_=struct.unpack_from("<II6Q",elf,64+56*i)
            if kind==1 and va<=address<va+size:
                return offset+address-va
        raise ValueError("unmapped kernel address")
    descriptor=0xffffffff81e01100
    pointer,mapped_size,alt,alt_size=struct.unpack_from("<4Q",elf,file_at(descriptor))
    assert (file_at(pointer),mapped_size,alt,alt_size)==(START,8192,0xdb9,0xb6)
    init=text_symbol(elf,78823,"init_vdso_image_64")
    apply=text_symbol(elf,78817,"init_vdso_image")
    setup=text_symbol(elf,56,"arch_setup_additional_pages")
    mapping=text_symbol(elf,48,"map_vdso")
    with tempfile.TemporaryDirectory() as tmp:
        kernel=Path(tmp)/"vmlinux"
        kernel.write_bytes(elf)
        assert instructions(kernel,init+5,init+0x14)==[
            f"mov ${descriptor:#x},%rdi","mov %rsp,%rbp",f"call {apply:#x}"]
        assert instructions(kernel,setup+0x7c,setup+0x8b)==[
            f"mov ${descriptor:#x},%rdi","mov %rax,%rsi",f"call {mapping:#x}"]
    image=elf[START:START+LENGTH]
    if hashlib.sha256(image).hexdigest()!=VDSO:
        raise ValueError("different embedded x86-64 vDSO")
    return image


def disassemble(path):
    asm=subprocess.check_output(["objdump","-dw",path],text=True)
    rows={}
    for line in asm.splitlines():
        fields=line.strip().split("\t")
        if len(fields)==3:
            pc=int(fields[0][:-1],16)
            rows[pc]=(pc+len(bytes.fromhex(fields[1]))," ".join(fields[2].split("#")[0].split(" <")[0].split()))
    return rows


def costs(rows):
    def span(a,b):
        start=a
        n=0
        while a<b:
            a=rows[a][0]
            n+=1
        if a!=b:
            raise ValueError(f"bad block boundary at {start:x}")
        return n

    # The musl caller supplies id 1; bit 1 is in 0x883. Mode 1 uses the
    # TSC, mode 2 uses pvclock. The special odd time-namespace sentinel
    # leaves the audited subgraph. Unsupported modes use syscall 228.
    controls={
        0xd10:"endbr64",0xd14:"jmp 9c0",0x9c1:"movslq %edi,%r9",
        0x9ce:"cmp $0xf,%r9d",0x9d2:"ja a91",0x9d8:"mov $0x1,%eax",
        0x9dd:"mov %r9d,%ecx",0x9e0:"lea -0x4967(%rip),%r10",0x9e7:"shl %cl,%eax",0x9e9:"mov %eax,%edx",
        0x9eb:"and $0x883,%edx",0x9f1:"je ab9",
        0x9f7:"mov (%r10),%edi",0x9fa:"test $0x1,%dil",0x9fe:"jne aa4",
        0xaa4:"cmpl $0x7fffffff,0x4(%r10)",0xaac:"je b8e",0xab2:"pause",0xab4:"jmp 9f7",
        0xa04:"mov 0x4(%r10),%eax",0xa08:"cmp $0x1,%eax",0xa0b:"jne a8c",
        0xa8c:"cmp $0x2,%eax",0xa8f:"je ad3",
        0xa38:"bt $0x3e,%rdx",0xa41:"jb a4a",0xa43:"imul %r11,%rcx",0xa47:"add %rcx,%rax",
        0xa52:"mov (%r10),%edx",0xa55:"cmp %edx,%edi",0xa57:"jne 9f7",
        0xa59:"shr %cl,%rax",0xa5c:"cmp $0x3b9ac9ff,%rax",0xa62:"jbe a7a",
        0xa66:"sub $0x3b9aca00,%rax",0xa6c:"add $0x1,%edx",0xa6f:"cmp $0x3b9ac9ff,%rax",
        0xa75:"ja a66",0xa7a:"mov %r8,(%rsi)",0xa7d:"mov %rax,0x8(%rsi)",0xa85:"xor %eax,%eax",
        0xad3:"mov -0x3ad9(%rip),%edx",0xad9:"lea -0x3ae0(%rip),%r8",
        0xae0:"and $0xfffffffe,%edx",0xae3:"mov %edx,%r11d",
        0xae6:"testb $0x1,-0x3ad0(%rip)",0xaed:"je a91",
        0xb36:"mov (%r8),%edx",0xb39:"cmp %edx,%r11d",0xb3c:"jne ae0",0xb47:"jmp a1e",
        0xa91:"mov $0xe4,%eax",0xa96:"mov %r9d,%edi",0xa99:"syscall",0xaa3:"ret",0xa8b:"ret",
    }
    for pc,asm in controls.items():
        if rows[pc][1]!=asm:
            raise ValueError(f"changed clock instruction at {pc:x}: {rows[pc][1]}")
    # No unaccounted branch/call/return in the supported subgraph.
    visited=[(0xd10,0xd19),(0x9c0,0xab9),(0xad3,0xb4c)]
    transfers={pc for pc,(_,op) in rows.items() if any(a<=pc<b for a,b in visited)
               and op.startswith(("j","call","ret","syscall"))}
    assert transfers=={pc for pc,op in controls.items() if op.startswith(("j","call","ret","syscall"))}
    first=span(0x9f7,0xa0d)
    pv=first+span(0xa8c,0xa91)+span(0xad3,0xae0)
    pv_pass=span(0xae0,0xaef)+span(0xaf4,0xb3e)
    delta=span(0xa1e,0xa43)+span(0xa4a,0xa59)
    return {
        "ENTRY":span(0xd10,0xd19)+span(0x9c0,0x9f7),
        "ODD":span(0x9f7,0xa04)+span(0xaa4,0xab9),
        "TSC":first+span(0xa12,0xa1e)+delta,
        "PV":pv+pv_pass+span(0xb3e,0xb4c)+delta,
        "PV_RETRY":pv_pass,
        "USE_DELTA":span(0xa43,0xa4a),
        "FINISH":span(0xa59,0xa64)+span(0xa7a,0xa8c),
        "CARRY_SETUP":span(0xa64,0xa66)+span(0xa77,0xa7a),
        "CARRY":span(0xa66,0xa77),
        "UNSUPPORTED":first+span(0xa8c,0xa91)+span(0xa91,0xaa4),
        "PV_DISABLED":pv+span(0xae0,0xaef)+span(0xa91,0xaa4),
    }


def walk(rows,decisions):
    """Follow decoded transfers. Require every provided outcome to be consumed."""
    pending={branch:list(edges) for branch,edges in decisions.items()}
    pc=0xd10
    n=0
    while True:
        nxt,op=rows[pc]
        n+=1
        if op=="ret":
            assert all(not edges for edges in pending.values())
            return n
        if op.startswith("j"):
            if op.startswith("jmp ") or pending[pc].pop(0):
                nxt=int(op.split()[1],16)
        pc=nxt


def exercise(rows,w,tsc,pv):
    clocks={0x9d2:[False],0x9f1:[False]}
    # Odd sequence, a complete discarded TSC sample with clamped delta,
    # and a stable second sample with two nanosecond normalization carries.
    normal={0x9fe:[True,False,False],0xaac:[False],0xa0b:[False,False],
            0xa41:[True,False],0xa57:[True,False],0xa62:[False],0xa75:[True,False]}
    assert walk(rows,clocks|normal)==(w["ENTRY"]+w["ODD"]+2*(w["TSC"]+tsc)+w["USE_DELTA"]
                                      +w["FINISH"]+w["CARRY_SETUP"]+2*w["CARRY"])
    # A pvclock version change followed by a stable read; the next example
    # loses stable-clock support after the same version change.
    base={0x9fe:[False],0xa0b:[True],0xa8f:[True]}
    stable={0xaed:[False,False],0xb3c:[True,False],0xa41:[False],0xa57:[False],0xa62:[True]}
    assert walk(rows,clocks|base|stable)==(w["ENTRY"]+w["PV"]+pv+w["PV_RETRY"]+pv
                                           +w["USE_DELTA"]+w["FINISH"])
    assert walk(rows,clocks|base|{0xaed:[False,True],0xb3c:[True]})==(
        w["ENTRY"]+w["PV_DISABLED"]+w["PV_RETRY"]+pv)
    assert walk(rows,clocks|{0x9fe:[False],0xa0b:[True],0xa8f:[False]})==w["ENTRY"]+w["UNSUPPORTED"]


def audit(image, mapped=None):
    with tempfile.TemporaryDirectory() as temp:
        path=Path(temp)/"vdso.so"
        path.write_bytes(image)
        syms=subprocess.check_output(["readelf","--dyn-syms","--wide",path],text=True)
        assert re.search(r"0000000000000d10\s+9 FUNC\s+GLOBAL\s+DEFAULT\s+11 __vdso_clock_gettime@@LINUX_2.6",syms)
        rows=disassemble(path)
        weights=costs(rows)
        proof=Path(__file__).with_name("guest_vdso_count.rs").read_text()
        declared={k:int(v) for k,v in re.findall(r"^pub const (\w+):u64=(\d+);",proof,re.M)}
        if weights!=declared:
            raise ValueError(f"guest vDSO weights differ from Verus: {weights}")
        # The kernel's real .altinstructions records for both read sites.
        alternatives={site:[] for site in SITES}
        for pos in range(0xdb9,0xe6f,14):
            src,dst,feature,width,length=struct.unpack_from("<iiIBB",image,pos)
            if pos+src in alternatives:
                alternatives[pos+src].append((feature,width,image[pos+4+dst:pos+4+dst+length].hex()))
        assert all(records==[(642,5,"0faee80f31"),(59,5,"0f01f9")] for records in alternatives.values())
        read_cost={key:int(v) for key,v in re.findall(r"ReadSite::(Two|Three|Four)=>(\d+)",proof)}
        assert read_cost=={"Two":2,"Three":3,"Four":4}
        for raw,expected in STAMPS.items():
            variant=bytearray(image)
            for site in SITES:
                variant[site:site+5]=bytes.fromhex(raw)
            path.write_bytes(variant)
            decoded=disassemble(path)
            for site in SITES:
                assert tuple(op for pc,(_,op) in sorted(decoded.items()) if site<=pc<site+5)==expected
            exercise(decoded,weights,len(expected),len(expected))
        # A timestamp retry branch is security-relevant even with digest checks bypassed.
        bad=dict(rows)
        bad[0xa57]=(rows[0xa57][0],"jne a59")
        try:
            costs(bad)
        except ValueError as e:
            assert "a57" in str(e)
        else:
            raise ValueError("accepted changed timestamp retry")
    if mapped is not None:
        known=bytearray(image)
        for site in SITES:
            raw=mapped[site:site+5]
            if raw.hex() not in STAMPS:
                raise ValueError(f"unclassified mapped timestamp bytes at {site:x}")
            known[site:site+5]=raw
        for a,b in ((0xd10,0xd19),(0x9c0,0xab9),(0xad3,0xb4c)):
            if mapped[a:b]!=known[a:b]:
                raise ValueError("different mapped monotonic clock instructions")
    return weights


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bzimage",type=Path)
    parser.add_argument("--mapped-vdso",type=Path)
    args=parser.parse_args()
    mapped=args.mapped_vdso.read_bytes() if args.mapped_vdso else None
    print(audit(extract(enrolled_elf(args.bzimage)),mapped))
    if mapped is not None:
        print("mapped TSC and pvclock timestamp instruction counts:",
              [len(STAMPS[mapped[site:site+5].hex()]) for site in SITES])
