"""Bound the real allocator calls constructing the ordinary service error."""
from types import FunctionType
import struct
from bisect import bisect_left

import triton

from machine import REGIONS, decode, digest, footprint, part, require, sequence, successors, text
from origins import restored_abi
from allocation_inputs import defined_inputs


MORE = {"malloc": (0xB88380, 1112), "slot": (0xB87A48, 2360), "meta": (0xB87750, 760),
        "map": (0xB897A8,184), "protect": (0xB89860,72)}


def checked_cuts(image, parent):
    # Size/alignment of the concrete Rust calls; replay Rust's original allocation
    # trampoline as ARM64. The guarded posix_memalign branch is unreachable.
    ctx = triton.TritonContext(triton.ARCH.AARCH64)
    pc0 = 0xB5AD3C
    raw = part(image, pc0, 84)
    for size, align in ((27,1), (24,8), (40,8), (8,8)):
        ctx.setConcreteRegisterValue(ctx.registers.x0, size)
        ctx.setConcreteRegisterValue(ctx.registers.x1, align)
        pc = pc0
        for _ in range(6):
            ins = triton.Instruction(pc, raw[pc-pc0:pc-pc0+4])
            require(ctx.processing(ins) == triton.EXCEPTION.NO_FAULT, "Rust allocator selector")
            pc = ctx.getConcreteRegisterValue(ctx.registers.pc)
        require(pc == 0xB86F00 and ctx.getConcreteRegisterValue(ctx.registers.x0) == size,
                "wrong small allocation or alignment")
    table = struct.unpack("<48H", part(image,0xAD8F58,96,4))
    from classes import enumerate_pages
    pages = enumerate_pages(image, table)
    require(pages.keys() == parent["nested_allocator_pages"].keys(), "allocator pages differ")
    for page, data in pages.items():
        for field,value in data.items():
            require(value == parent["nested_allocator_pages"][page][field], "different physical rank")
    return pages


def analyze(image, parent, no_new_group=False, override=None, counts=None):
    addresses = REGIONS | MORE
    starts = {p:n for n,(p,_) in addresses.items()}
    starts[0xB8D220] = "copy"
    codes = {n:decode(part(image,p,k),p) for n,(p,k) in MORE.items()}
    if override:
        for name, pc, replacement in override:
            codes[name] |= decode(struct.pack("<I",replacement),pc)
    # A real live mallocng arena already has an initialized secret/auxv. Spell
    # out the exact guard, which would otherwise give memcpy a local address.
    sequence(codes["meta"],0xB87758,["stp x19, x20, [sp, #0x10]", "adrp x20, #0xbc2000",
             "add x0, x20, #0x300", "ldr w0, [x0, #8]", "cbz w0, #0xb877ac"],
             "allocator-ready guard")
    sequence(codes["slot"],0xB8812C,["mov w0, w25","bl #0xb87a48"],"nested slot edge")
    sequence(codes["malloc"],0xB883BC,["add x19, x20, #3", "cmp x19, #0x9f",
             "lsr x19, x19, #4", "b.ls #0xb88440"],"small class computation")
    sequence(codes["malloc"],0xB884D0,["cbz x22, #0xb88674","ldr w1, [x22, #0x18]",
             "neg w2, w1","ands w2, w2, w1","b.eq #0xb88674"],"available slot test")
    sequence(codes["malloc"],0xB88674,["mov x1, x20", "mov w0, w19", "bl #0xb87a48"],
             "requested root class")
    def edges(code,i,targets):
        # All four positive, <= 40 requests have class 0,1,2, so no
        # large request, overflow/error or alternative class selection. The
        # lock branch is allowed in both directions.
        cuts = {0xB88394:0xB88398, 0xB883B8:0xB883BC, 0xB883C8:0xB88440,
                0xB88474:0xB884D0, 0xB87768:0xB8776C}
        if no_new_group:
            cuts |= {0xB884D0:0xB884D4,0xB884E0:0xB884E4}
        choices=successors(code,i,targets)
        if i.address in cuts:
            target=cuts[i.address]
            require(target in choices, "excluded real allocation edge")
            return [target]
        return choices
    # The number actually in X8 must agree with the memory effects used in
    # the kernel premise. Linux returns SVC in X0 and preserves X8, including
    # the two consecutive brk requests on the metadata-growth branch.
    os_targets = {"meta": {0xB87874:(0xB8786C,214), 0xB87900:(0xB878F8,214), 0xB87920:(0xB878F8,214)},
                  "map": {0xB897F4:(0xB897F0,222)}, "protect": {0xB89898:(0xB89874,226)}}
    for n,sites in os_targets.items():
        code = codes[n]
        rev = {p:set() for p in code}
        for pc,i in code.items():
            for q in edges(code,i,starts):
                rev[q].add(pc)
        for pc,(definition,number) in sites.items():
            sequence(code,definition,[f"mov x8, #{number:#x}"],"Linux syscall number")
            sequence(code,pc,["svc #0"],"Linux supervisor instruction")
            pending,seen,found = list(rev[pc]),set(),set()
            while pending:
                here = pending.pop()
                if here in seen:
                    continue
                seen.add(here)
                i = code[here]
                outputs = {i.reg_name(r) for r in i.regs_access()[1]}
                if i.mnemonic in ("cmp","cmn","ccmp","tst","svc"):
                    outputs = set()
                if i.mnemonic == "bl" or {"x8","w8"} & outputs:
                    found.add(here)
                elif here == min(code):
                    found.add(None)
                else:
                    pending.extend(rev[here])
            require(found == {definition}, "different reaching Linux syscall number")

    def with_edges(fn):
        return FunctionType(fn.__code__, fn.__globals__ | {"successors":edges},
                            fn.__name__,fn.__defaults__)
    regions = {}
    for n,c in codes.items():
        row = with_edges(footprint)(n,c,starts)
        row["abi_restored_normal_exits"] = with_edges(restored_abi)(n,c,starts)
        row["bound_indirect_stores"] = defined_inputs(n,c,starts,row,edges)
        regions[n]=row
    def depth(n,d):
        if n not in regions:
            require(n in parent["regions"], "unbound allocator leaf " + n)
            row = parent["regions"][n]
        else:
            row = regions[n]
        bound = -row["direct_min"]
        for pc,target,sp in row["calls"]:
            if n == target:
                require(n=="slot" and pc==0xB88130, "unknown recursive allocation")
                if d==1:
                    continue
                callee = depth(n,d-1)
            else:
                callee = depth(target,d)
            bound = max(bound,-sp+callee)
        return bound
    require([c for c in regions["slot"]["calls"] if c[1]=="slot"] == [(0xB88130,"slot",-96)],
            "allocator recursive frame")
    if no_new_group:
        require(not any(c[1]=="slot" for c in regions["malloc"]["calls"]), "unexpected slow allocation")
    else:
        require((0xB8867C,"slot",-80) in regions["malloc"]["calls"],"missing slow allocation")
    table = parent["allocator_rank"]["physical_stride_units"]
    amounts = {}
    for page, prior in parent["nested_allocator_pages"].items():
        heights = [1] * len(table)
        for child in range(len(table)-1, -1, -1):
            for count in (range(1,33) if counts is None else counts[child]):
                units = max(2,count) * table[child] + 1
                if 16*units <= int(page)//2:
                    container = bisect_left(table, units)
                    heights[child] = max(heights[child], 1+heights[container])
        require(max(heights) <= prior["maximum_group_frames"], "wrong native class roots")
        amounts[page] = {str(size):depth("malloc",heights[(size+3)//16])
                         for size in (27,24,40,8)}
    return (amounts,
            {n:{"states":v["states"],"direct_min":v["direct_min"],
                "abi_restored_normal_exits":v["abi_restored_normal_exits"],
                "calls":v["calls"], "syscalls":v["syscalls"],
                "indirect_data_stores":v["indirect"], "bound_indirect_stores":v["bound_indirect_stores"]} for n,v in regions.items()})
