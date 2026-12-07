"""Control-flow and stack interval analysis from each original receipt decision."""
from functools import lru_cache
from capstone.arm64 import ARM64_OP_IMM, ARM64_OP_MEM, ARM64_OP_REG
from machine import decode, part, require, sequence, text

RANGES = {
    "protocol":(0xB05778, 0xAC0), "channel":(0xB06258,292), "provider":(0xB0637C,196),
    "rng":(0xB13720,8), "dh":(0xB41860,132), "sha":(0xB41940,452), "cipher":(0xB417DC,132),
    "nsm_exit":(0xB14290,296), "nix_close":(0xB39D88,48), "errno_enum":(0xB39C90,36),
    "close":(0xB8FBCC,68), "aio":(0xB85E74,60), "cp":(0xB8DAB0,4),
    "cp_c":(0xB8DE9C,184), "cp_asm":(0xB8E068,48),
    "failed":(0xB13848,20), "io_error":(0xB4F580,216), "custom":(0xB905FC,140),
    "tag_result":(0xB91A98,8), "box":(0xB0C824,60), "alloc_marker":(0xB0F1E4,4),
}
CALLS = {0xB0F1D8:"free", 0xB86B54:"sysret", 0xB86804:"errno", 0xB8D220:"copy27"}
DYNAMIC = {0xB063A0:0xB13720, 0xB063C8:0xB41860, 0xB0640C:0xB417DC}
REQUESTS = {0xB4F5AC:27,0xB4F5D0:24,0xB90634:40,0xB0C840:8}

# Each guard is discharged in bindings.py or by the stipulated ordinary entry.
# The two branches of the Rust close result remain possible.
FORCED = {
    0xB05B7C:0xB05B8C,  # consumed source Option::None
    0xB06398:0xB0639C, 0xB063A8:0xB063AC, 0xB063C0:0xB063C4,
    0xB063D0:0xB063D4, 0xB06404:0xB06408,0xB06414:0xB06418,
    0xB142BC:0xB143AC,0xB14338:0xB143AC, # actual stable log level zero
    0xB85E90:0xB85E94,  # no active AIO
    0xB8DECC:0xB8DF20,0xB8DEF8:0xB8DF40,0xB8E06C:0xB8E070,  # close, no pending cancellation
    0xB4F598:0xB4F59C,0xB4F5B0:0xB4F5B4,0xB4F5D4:0xB4F5D8,
    0xB90638:0xB9063C,0xB0C844:0xB0C848, # existing nonzero 27-byte message & ordinary allocation
}


def analyze(image, parent, malloc, changed=None):
    codes = {n:decode(part(image,p,z),p) for n,(p,z) in RANGES.items()}
    if changed:
        n,pc,word = changed
        codes[n].update(decode(word.to_bytes(4,'little'),pc))
    names = {p:n for n,(p,_) in RANGES.items()} | CALLS
    def analyze_one(name,first):
        code = codes[name]
        limit = 0x880 if name=="protocol" else 0
        todo=[(first,0,0x820 if name=="protocol" else None)]
        seen, edges, indirect, exits = set(), set(), set(), set()
        low=0
        while todo:
            pc,sp,fp = state=todo.pop()
            if state in seen:
                continue
            seen.add(state)
            require(pc in code and -256 <= sp <= limit,"invalid local frame or path")
            i=code[pc]
            op,args=i.mnemonic,i.operands
            mem=[a.mem for a in args if a.type==ARM64_OP_MEM]
            if mem:
                require(len(mem)==1,"multiple addresses")
                m=mem[0]
                base=i.reg_name(m.base)
                if base in ("sp","fp","x29"):
                    origin=sp if base=="sp" else fp
                    require(origin is not None and not m.index,"unresolved frame base")
                    pre=i.writeback and args[-1].type==ARM64_OP_MEM
                    post=i.writeback and args[-1].type==ARM64_OP_IMM
                    a=origin+m.disp
                    if pre:
                        require(base=="sp","frame-pointer writeback")
                        sp+=m.disp
                    if op.startswith("st"):
                        reg=i.reg_name(args[0].reg)
                        width=1 if op.endswith("b") else 2 if op.endswith("h") else (
                            16 if reg.startswith("q") else 4 if reg[0] in "ws" else 8)
                        width *= 2 if op=="stp" else 1
                        require(sp<=a and a+width<=limit,"direct store exceeds owning frame")
                        low=min(low,a)
                    if post:
                        require(base=="sp","frame-pointer restore")
                        sp+=args[-1].imm
                elif op.startswith("st"):
                    indirect.add(pc)
                else:
                    require(op.startswith("ld"),"unknown memory effect")
            if op in ("add","sub") and args[0].type==ARM64_OP_REG:
                if i.reg_name(args[0].reg)=="sp":
                    require(i.reg_name(args[1].reg)=="sp" and args[2].type==ARM64_OP_IMM,
                            "unexpected SP definition")
                    sp += args[2].imm if op=="add" else -args[2].imm
                if i.reg_name(args[0].reg) in ("fp","x29"):
                    require(op=="add" and i.reg_name(args[1].reg)=="sp","unexpected FP definition")
                    fp=sp+args[2].imm
            if text(i)=="mov x29, sp":
                fp=sp
            if op=="ret":
                require(sp==limit,"routine failed to restore SP")
                exits.add(pc)
                continue
            branch = op in ("b","bl","blr","cbz","cbnz","tbz","tbnz") or op.startswith("b.")
            if branch:
                target=DYNAMIC.get(pc) if op=="blr" else args[-1].imm
                require(target is not None,"unresolved indirect callback")
                if op in ("bl","blr") or (op=="b" and target not in code):
                    if target==0xB0F1D4:
                        require(pc in REQUESTS,"unclassified allocation")
                        dst="malloc"+str(REQUESTS[pc])
                    else:
                        require(target in names, f"unclassified call {pc:#x}->{target:#x}")
                        dst=names[target]
                    edges.add((pc,dst,sp))
                    if op=="b":
                        require(sp==limit,"tail retains private frame")
                        exits.add(pc)
                        continue
                    outgoing=[pc+4]
                else:
                    outgoing=[target] if op=="b" else [target,pc+4]
            else:
                require(op not in ("br","brk","dc","hvc","smc","eret"),"unexpected effect")
                outgoing=[pc+4]
            if pc in FORCED:
                require(FORCED[pc] in outgoing,"excluded native branch successor")
                outgoing=[FORCED[pc]]
            todo.extend((dest,sp,fp) for dest in outgoing)
        require(bool(exits),"unreachable ordinary exit")
        return {"direct_min":low, "calls":sorted(edges), "indirect":sorted(indirect),
                "states":len(seen), "exits":sorted(exits)}

    intervals={}
    for n,(p,_) in RANGES.items():
        if n!="protocol":
            intervals[n]=analyze_one(n,p)
    for n,pc in (("match",0xB05DA4),("short_or_mismatch",0xB05DE8),("frame_error",0xB05D38)):
        intervals[n]=analyze_one("protocol",pc)
    # Every non-frame write is to a specific typed object. Validate actual
    # consumers and their root addresses separately in bindings.py. The connected
    # session and its retired stack, heap, and TLS obey the frozen parent contract.
    allowed = {"channel":{0xB06270+4*i for i in range(64)},
               "dh":{0xB41860+4*i for i in range(32)},
               "sha":{0xB41940+4*i for i in range(112)},
               "cipher":{0xB417DC+4*i for i in range(32)},
               "io_error":{0xB4F5DC,0xB4F5E8},"custom":{0xB90648,0xB9064C}}
    for n in ("match","short_or_mismatch","frame_error"):
        allowed[n]={0xB05AD0,0xB05AF4,0xB05B1C,0xB05B40}
    for n,v in intervals.items():
        require(set(v["indirect"])==allowed.get(n,set()),f"unclassified non-frame write in {n}")

    def total(page,case):
        @lru_cache(None)
        def cost(n):
            if n.startswith("malloc"):
                return malloc[page][n[6:]]
            if n=="copy27":
                return 0
            if n=="free":
                return parent["nested_allocator_pages"][page]["stack_depth_bound"]-32
            if n in ("sysret","errno"):
                return 32 if n=="sysret" else 0
            row=intervals[n]
            return max([-row["direct_min"]]+[-sp+cost(t) for pc,t,sp in row["calls"]])
        if case=="match":
            return cost(case)
        return max(cost(case),cost("box")-0x880)
    return intervals,{p:{n:total(p,n) for n in ("match","short_or_mismatch","frame_error")} for p in malloc}
