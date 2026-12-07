"""Verify each recursive allocation chooses a bounded number of slots from the native class."""

import triton
from machine import decode, part, require, sequence, successors


def choices(image,slot,starts,table):
    # Prove applicability on every reached recursive call, including branches
    # which first searched the existing group list. BL returns via the checked ABI.
    first=min(slot)
    target=0xB88130
    graph={p:successors(slot,i,starts) for p,i in slot.items()}
    def reach(p,stop=None):
        pending,seen=[p],set()
        while pending:
            p=pending.pop()
            if p not in seen and p!=stop:
                seen.add(p)
                pending.extend(graph[p])
        return seen
    for p in (0xB87A54,0xB87A70,0xB87CD0,0xB87CD4,0xB87CD8,0xB87CF4,
              0xB87CF8,0xB87CFC,0xB87D7C,0xB87D8C,0xB87D98,0xB880AC,0xB8812C):
        require(target not in reach(first,p),"nested call bypassed count or class policy")
    # Check all reaching GP definitions of the group class, physical stride,
    # usage count and page size at their consumer. Other branches may return.
    rev={pc:set() for pc in graph}
    for p,dests in graph.items():
        for q in dests:
            rev[q].add(p)
    def defs(at,number):
        todo,seen=list(rev[at]),set()
        last=set()
        while todo:
            p=todo.pop()
            if p in seen:
                continue
            seen.add(p)
            i=slot[p]
            written={i.reg_name(v) for v in i.regs_access()[1]}
            if i.mnemonic in ("cmp","cmn","ccmp","tst"):
                written=set()
            if {f"x{number}",f"w{number}"} & written or (i.mnemonic=="bl" and number<19):
                last.add(p)
            elif p==first:
                last.add(None)
            else:
                todo.extend(rev[p])
        return last
    for at,reg,sources in ((0xB87CD0,23,{0xB87A54}),(0xB87CF4,21,{0xB87A70}),
                           (0xB87D04,23,{0xB87A54}),(0xB87D70,27,{0xB87CD4}),
                           (0xB87D84,4,{0xB87CF8}),(0xB87D8C,24,{0xB87CD8})):
        require(defs(at,reg)==sources,"unbound native allocation geometry input")
    sequence(slot,0xB87D00,["b.gt #0xb87d3c", "add x0, x23, x23, lsl #1","nop",
             "adr x1, #0xad8fe0","add x3, x1, x0","ldrb w20, [x1, x0]",
             "ubfiz x0, x20, #2, #8","cmp x0, x2","b.ls #0xb87d7c","ldrb w20, [x3, #1]",
             "ubfiz x0, x20, #2, #8","cmp x2, x0","b.hs #0xb87d7c","ldrb w20, [x3, #2]",
             "b #0xb87d7c"],"small allocation group policy")
    sequence(slot,0xB87D3C,["and w1, w21, #3","nop","adr x0, #0xad8fd8",
             "ldrb w20, [x0, w1, sxtw]","b #0xb87d54","asr w20, w20, #1",
             "tbnz w20, #0, #0xb87d64","lsl w0, w20, #2","cmp x2, w0, sxtw",
             "b.lo #0xb87d50","mov x1, #0xfffff","b #0xb87d70","asr w20, w20, #1",
             "smull x0, w27, w20","cmp x0, x1","b.hi #0xb87d6c"],
             "large allocation group policy")
    small=part(image,0xAD8FE0,27,4)
    first_counts=part(image,0xAD8FD8,4,4)
    require(all(1<=n<=32 for n in small+first_counts) and max(table)*16<=0xFFFFF,
            "slot count or stride outside induction")
    # Large-class divisions preserve positivity: even positive counts are >=2,
    # and product > 0xfffff implies count >=2 by the checked stride maximum.
    # At all three comparisons of unsigned usage the other operand is at most
    # 4*32. Thus every u64 greater than 128 gives exactly the choices for 129.
    ctx=triton.TritonContext(triton.ARCH.AARCH64)
    ctx.setConcreteMemoryAreaValue(0xAD8FD8,first_counts)
    ctx.setConcreteMemoryAreaValue(0xAD8FE0,small)
    r=ctx.registers
    result=[]
    for c,stride in enumerate(table):
        counts=set()
        for usage in range(130):
            for reg,v in ((r.w21,c),(r.x23,c),(r.w27,stride*16),(r.x2,usage)):
                ctx.setConcreteRegisterValue(reg,v)
            ins=triton.Instruction(0xB87CF4,bytes(slot[0xB87CF4].bytes))
            require(ctx.processing(ins)==triton.EXCEPTION.NO_FAULT,"class branch flag")
            pc=0xB87D00
            for _ in range(70):
                if pc==0xB87D7C:
                    break
                ins=triton.Instruction(pc,bytes(slot[pc].bytes))
                require(ctx.processing(ins)==triton.EXCEPTION.NO_FAULT,"native slot count")
                pc=ctx.getConcreteRegisterValue(r.pc)
            else:
                raise ValueError("group count did not terminate")
            val=ctx.getConcreteRegisterValue(r.w20)
            require(1<=val<=32,"selected invalid slot count")
            counts.add(val)
        result.append(sorted(counts))
    return result
