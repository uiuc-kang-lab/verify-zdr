"""Explore the first service exchange, tracking the two nested result discriminants."""
from collections import deque
import runpy
import struct
from capstone import Cs, CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN
from capstone.arm64 import ARM64_OP_IMM

from observe import require, digest

WORK=0xb05c78
SERVE=0xb0e054
ADAPTER=0xb07f9c
OPEN=0xb41eac
SEAL=0xb42330
TABLE=0xbae4f8
IMAGES={"original":"dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d",
        "framed":"d6b843d19f7ae4f8f6916f1d28feacb4ad815dc154ac316f791209f418a0cded"}
# The worker slice ends at a real decision, before destruction. The two callees
# are their complete ELF functions. Three original panic entries do not return.
RANGES={"/worker_after_handshake":(WORK,0xb05df0-WORK),"composition::serve":(SERVE,980),"channel::open":(ADAPTER,324)}
RESULT_OPS={
    # Worker passes its actual private result storage to the service effect.
    0xb05cd0:("add","x8, sp, #0x448"),0xb05cf8:("ldrb","w8, [sp, #0x448]"),
    0xb05cfc:("cbz","w8, #0xb05d08"),
    # Same result cell across service -> Channel::open -> service -> worker.
    0xb0e104:("mov","x20, x8"),0xb07fbc:("mov","x19, x8"),
    0xb07fd4:("mov","w25, #1"),0xb08004:("ldp","x25, x27, [x22, #0x108]"),
    0xb08020:("add","x8, sp, #8"),0xb08058:("ldrb","w8, [sp, #8]"),
    0xb0805c:("tbz","w8, #0, #0xb0807c"),0xb08060:("mov","w25, #1"),
    0xb08090:("mov","w25, wzr"),0xb08098:("strb","w25, [x19]"),
    0xb0e114:("ldrb","w9, [x20]"),0xb0e118:("cbz","w9, #0xb0e158"),
    # The early failures write halfwords whose low byte is one. The opened
    # outer-record failure restores x8 to the very same x20 result base.
    0xb0e080:("mov","w10, #0x201"),0xb0e12c:("mov","w10, #1"),0xb0e134:("strh","w10, [x8]"),
    0xb0e160:("mov","x8, x20"),0xb0e1f4:("mov","w11, #0x201"),0xb0e1fc:("strh","w11, [x8]"),
    0xb0e39c:("mov","w8, #0x101"),0xb0e3a0:("strh","w8, [x20]"),
    0xb0e380:("cmp","x19, x25"),0xb0e388:("b.ne","#0xb0e3ec"),0xb0e390:("strb","wzr, [x20]"),
    # Both traffic keys use the same concrete trait table at the selected cut.
    0xb0801c:("ldr","x9, [x27, #0x30]"),0xb08044:("blr","x9"),
    0xb0e32c:("ldp","x22, x26, [x1, #0x108]"),0xb0e340:("ldr","x8, [x26, #0x28]"),
    0xb0e364:("blr","x8"),
}
INDIRECT={0xb08018,0xb08044,0xb08054,0xb0e33c,0xb0e364,0xb0e37c}
EVENTS={0xb08044:"open",0xb0e180:"typed",0xb0e2b8:"model",0xb0e2e8:"encode",
        0xb0e364:"seal",0xb0e38c:"seal_length_ok",0xb05d28:"write",0xb05d6c:"read_receipt",
        0xb05d88:"hash",0xb05d9c:"compare"}
ALLOWED_NEXT={
    "open":{None},"accepted":{"open"},"rejected":{"open"},"typed":{"accepted"},
    "model":{"typed"},"encode":{"typed","model"},"seal":{"encode"},
    "seal_length_ok":{"seal"},"write":{"seal_length_ok"},"read_receipt":{"write"},
    "hash":{"read_receipt"},"compare":{"hash"},
}
STOPS={0xb05da4:"gate_accept",0xb05dec:"gate_mismatch",0xb05d3c:"worker_error",0xb05e20:"bounds_panic"}


def target(ins):
    operand=ins.operands[-1]
    require(operand.type==ARM64_OP_IMM,"non-direct branch")
    return operand.imm


def graph(data,selected,root):
    require(digest(data)==selected,"different service image")
    helper=runpy.run_path(str(root/"proof/native-client-record-sites/sites.py"))
    code=helper["code"]
    decoder=Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN);decoder.detail=True
    body={}
    for start,size in RANGES.values():
        body.update({i.address:i for i in decoder.disasm(code(data,start,size),start)})
        require(all(a in body for a in range(start,start+size,4)),"missing decoded instruction")
    table=[blob[TABLE-base:TABLE-base+56] for base,flag,blob in helper["segments"](data) if base<=TABLE<TABLE+56<=base+len(blob)]
    require(len(table)==1 and struct.unpack_from("<3Q",table[0],32)==(0xb41e90,SEAL,OPEN),"different cipher table")
    for pc,want in RESULT_OPS.items():require((body[pc].mnemonic,body[pc].op_str)==want,f"different verified instruction {pc:x}")
    require({pc for pc,i in body.items() if i.mnemonic=="blr"}==INDIRECT,"other indirect call")
    calls={0xb05c8c:0xb06440,0xb05cf4:SERVE,0xb0e110:ADAPTER,0xb0e2b8:0xb0b57c,0xb0e2e8:0xb4c0b8,
           0xb05d28:0xb06554,0xb05d6c:0xb06440,0xb05d88:0xb07e10,0xb05d9c:0xb07f74}
    require(all(body[a].mnemonic=="bl" and target(body[a])==b for a,b in calls.items()),"different call site")
    # Verify the specific low byte passed to each nonzero halfword-store
    # summary. Predicates computing packet lengths/content remain arbitrary.
    # W25's value is interpreted below even across the reject/early merge.
    # Fixed producer/store tails are single-entry instruction sequences.
    tails={0xb0e134:{0xb0e12c,0xb0e080},0xb0e1fc:{0xb0e1f4},0xb0e3a0:{0xb0e39c}}
    classify_low_byte={0xb0e080:1,0xb0e12c:1,0xb0e1f4:1,0xb0e39c:1}
    def writes_reg(i,reg):
        # CMP/CCMP write only NZCV; Capstone 5 also lists an input on some aliases.
        if i.mnemonic in ("cmp","cmn","ccmp","ccmn","tst"):return False
        names={i.reg_name(n) for n in i.regs_access()[1]}
        return "x"+str(reg) in names or "w"+str(reg) in names

    def writers(lo,hi,reg):
        return {pc for pc in range(lo,hi,4) if writes_reg(body[pc],reg)}

    require(writers(0xb07fbc,0xb0809c,25)=={0xb07fd4,0xb08004,0xb08060,0xb08090},
            "unmodeled adapter result-byte producer")
    require(writers(0xb07fbc,0xb0809c,19)=={0xb07fbc},"adapter lost the caller's result base")
    require(writers(0xb0e104,0xb0e3a4,20)=={0xb0e104,0xb0e138},"service lost its saved result base")
    source_reg={0xb0e080:10,0xb0e12c:10,0xb0e1f4:11,0xb0e39c:8}
    states=deque([(WORK,(),None,None,None,False)])
    seen=set();ends={};cuts={}
    def push(history,event):
        require((history[-1] if history else None) in ALLOWED_NEXT[event] and event not in history,
                "out-of-order record operation "+str(history+(event,)))
        return history+(event,)
    while states:
        pc,h,w25,result,tag_source,alias8=state=states.popleft()
        if state in seen:continue
        seen.add(state)
        if pc in STOPS:
            end=STOPS[pc];ends.setdefault(end,set()).add(h)
            if end=="gate_accept":require(h[-1:] == ("compare",),"accept without comparison")
            if end=="gate_mismatch":require(h[-1:] in {("compare",),("hash",)},"reject without digest")
            continue
        require(pc in body,"unclassified control target "+hex(pc))
        cuts.setdefault(pc,set()).add(h)
        i=body[pc];op=i.mnemonic
        if pc in EVENTS:h=push(h,EVENTS[pc])
        if pc in (0xb0e104,0xb07fbc):
            require(alias8,"wrong private result pointer at nested caller")
        if pc in (0xb0e134,0xb0e1fc):
            require(alias8,"result write has a different pointer")
        if pc in (0xb05cd0,0xb0e160):
            alias8=True
        elif writes_reg(i,8):
            alias8=False
        if tag_source is not None and writes_reg(i,source_reg[tag_source]):tag_source=None
        if pc==0xb07fd4 or pc==0xb08060:w25=1
        if pc==0xb08004:w25=None
        if pc==0xb08090:w25=0
        if pc==0xb08098:
            require(w25 is not None,"unknown adapter result byte");result=w25
        if pc in classify_low_byte:tag_source=pc
        if pc in tails:
            require(tag_source in tails[pc],"unknown effect result source");result=classify_low_byte[tag_source]
        if pc==0xb0e390:result=0
        if pc in (0xb0e118,0xb05cfc):
            require(result is not None,"unbound return discriminant")
            successors=[target(i) if result==0 else pc+4]
        elif pc==0xb05cf4:successors=[SERVE]
        elif pc==0xb0e110:successors=[ADAPTER]
        elif op=="ret":
            require(pc in (0xb080b8,0xb0e154),"unexpected internal return")
            successors=[0xb0e114 if pc==0xb080b8 else 0xb05cf8]
        elif op=="bl" and target(i) in (0xb90d20,0xb95330):
            ends.setdefault("callee_panic",set()).add(h);successors=[]
        elif op=="b":successors=[target(i)]
        elif op.startswith("b.") or op in ("cbz","cbnz","tbz","tbnz"):successors=[pc+4,target(i)]
        else:
            require(op not in ("br","eret","braa","blraa"),"unknown indirect transfer")
            successors=[pc+4]
        if op in ("bl","blr") and pc not in (0xb05cf4,0xb0e110):
            alias8=False;tag_source=None  # ordinary AAPCS64 volatile registers
        for dest in successors:
            next_h=push(h,"accepted" if dest==0xb0807c else "rejected") if pc==0xb0805c else h
            states.append((dest,next_h,w25,result,tag_source,alias8))
    accepted=ends["gate_accept"]
    require(len(accepted)==2 and {("model" in h) for h in accepted}=={True,False},"model/direct status routes missing")
    require(any(h==() for h in ends["worker_error"]) and ("open","rejected") in ends["worker_error"],"missing early error paths")
    return {"decoded_instructions":len(body),"visited_instruction_sites":len(cuts),"state_count":len(seen),
        "scope_sha256":{name:digest(code(data,addr,size)) for name,(addr,size) in RANGES.items()},
        "cipher_table_sha256":digest(table[0]), "ordinary_decision_histories":{name:sorted(map(list,hs)) for name,hs in ends.items()}}
