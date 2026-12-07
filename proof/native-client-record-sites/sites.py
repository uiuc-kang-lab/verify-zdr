"""Original AArch64 instructions and the ordinary control paths between record sites."""
from collections import deque
import hashlib
import struct

from capstone import Cs, CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN
from capstone.arm64 import ARM64_OP_IMM

CLIENT = "4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"
REQUEST = 0x383EF8
FINISH = 0x385714
SEAL = 0x5138C8
OPEN = 0x5137D0
SEAL_CALL, SEAL_RETURN, SEAL_LENGTH_OK = 0x3840B0, 0x3840B4, 0x3840BC
FINISH_CALL, FINISH_RETURN = 0x384310, 0x384314
OPEN_CALL, OPEN_RETURN, OPEN_SOME, OPEN_NONE = 0x38579C, 0x3857A0, 0x3857A4, 0x385858
RECEIPT = 0x384350
HEADER_EOF, BODY_EOF, SHORT = 0x384270, 0x38432C, 0x384268
SITES = {
    REQUEST:"request", 0x383F88:"preseal_tail_return", SEAL_CALL:"seal_call", SEAL:"seal_entry", SEAL_RETURN:"seal_return", SEAL_LENGTH_OK:"seal_length_ok",
    0x3841B0:"request_sent",0x384248:"header_complete",0x3842D8:"frame_complete",
    HEADER_EOF:"io_before_body",BODY_EOF:"body_io_stop",SHORT:"length_stop",
    FINISH_CALL:"finish_call",OPEN_CALL:"open_call",OPEN:"open_entry",OPEN_RETURN:"open_return",
    OPEN_SOME:"some_arm",OPEN_NONE:"crypto_error_block",FINISH_RETURN:"finish_return",
    0x384344:"response_digest",RECEIPT:"receipt_call",0x384354:"receipt_return",0x38420C:"request_return",
}
EDGE_EVENTS = {
    (SEAL_CALL,SEAL_RETURN):"seal",
    (OPEN_CALL,OPEN_RETURN):"open",
    (OPEN_RETURN,OPEN_SOME):"accepted",
    (OPEN_RETURN,OPEN_NONE):"rejected",
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def segments(data):
    base=struct.unpack_from("<Q", data, 32)[0]
    size,count=struct.unpack_from("<HH", data, 54)
    for i in range(count):
        typ,flags,offset,va,_,n,mem,align=struct.unpack_from("<II6Q", data, base+i*size)
        if typ==1:
            yield va, flags, data[offset:offset+n]


def code(data, addr, length):
    for start,flags,blob in segments(data):
        if flags==5 and start<=addr and addr+length<=start+len(blob):
            return blob[addr-start:addr-start+length]
    raise ValueError("instruction outside executable segment")


def func_table(data):
    shoff=struct.unpack_from("<Q",data,40)[0]
    size,count=struct.unpack_from("<HH",data,58)
    sections=[struct.unpack_from("<II4QII2Q",data,shoff+i*size) for i in range(count)]
    out={}
    for s in sections:
        if s[1]!=2:
            continue
        strings=sections[s[6]]
        for off in range(s[4],s[4]+s[5],s[9]):
            name,info,_,_,addr,n=struct.unpack_from("<IBBHQQ",data,off)
            if info&15==2 and addr in (REQUEST,FINISH,SEAL,OPEN):
                start=strings[4]+name
                out[addr]=(n,data[start:data.index(0,start)].decode())
    return out


def target(ins):
    operand=ins.operands[-1]
    require(operand.type==ARM64_OP_IMM,"non-immediate control transfer")
    return operand.imm


def graph(data):
    require(sha(data)==CLIENT,"different selected client")
    table=func_table(data)
    expected={REQUEST:(1184,"7effects7request"),FINISH:(396,"6finish"),SEAL:(228,"4seal"),OPEN:(248,"4open")}
    decoder=Cs(CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN)
    decoder.detail=True
    body={}
    for start,(n,name) in expected.items():
        require(table[start][0]==n and name in table[start][1],"wrong symbol boundary")
        if start in (REQUEST,FINISH):
            body.update({i.address:i for i in decoder.disasm(code(data,start,n),start)})
            require(all(pc in body for pc in range(start,start+n,4)),"undecoded instruction")
    for pc,dest in [(SEAL_CALL,SEAL),(OPEN_CALL,OPEN),(FINISH_CALL,FINISH),(RECEIPT,0x382964)]:
        require(body[pc].mnemonic=="bl" and target(body[pc])==dest,"wrong selected call")
    require(body[OPEN_RETURN].mnemonic=="tbz" and body[OPEN_RETURN].op_str==f"w0, #0, #{hex(OPEN_NONE)}",
            "wrong native opening Boolean test")
    require(body[SEAL_RETURN].mnemonic=="cmp" and body[SEAL_RETURN].op_str=="x0, x28" and
            body[SEAL_RETURN+4].mnemonic=="b.ne" and target(body[SEAL_RETURN+4])==0x3841D0,"wrong seal return length")
    expected_calls={0x56C2F0,SEAL,0x533B48,0x38EE40,0x38266C,0x533AB4,0x38ADC8,FINISH,0x38EFA4,
                    0x382964,0x574F60,OPEN,0x5139AC}
    require({target(i) for i in body.values() if i.mnemonic=="bl"}==expected_calls,"unclassified callee")
    allowed={() ,("seal",),("seal","open"),("seal","open","accepted"),("seal","open","rejected")}
    pending=deque([(REQUEST,())]);visited=set();outcomes=set();marks={}
    while pending:
        pc,history=pending.popleft()
        if (pc,history) in visited:
            continue
        visited.add((pc,history))
        require(pc in body,"unexpected control target "+hex(pc))
        marks.setdefault(pc,set()).add(history)
        ins=body[pc];op=ins.mnemonic
        if pc==FINISH_CALL:
            successors=[FINISH]
        elif op=="ret":
            if pc==0x38589C:successors=[FINISH_RETURN]
            else:
                require(pc==0x38420C,"unknown return")
                outcomes.add(history);successors=[]
        elif op=="b":
            dest=target(ins)
            if dest==0x38266C:
                require(pc==0x383F88,"unexpected tail call")
                outcomes.add(history);successors=[]
            else:successors=[dest]
        elif op=="bl" and target(ins)==0x574F60:
            require(pc==0x384394,"unexpected nonreturning panic");successors=[]
        elif op.startswith("b.") or op in {"cbz","cbnz","tbz","tbnz"}:
            successors=[pc+4,target(ins)]
        else:
            require(op not in {"br","blr","eret","braa","blraa"},"unmodeled indirect transfer")
            successors=[pc+4]
        for dest in successors:
            event=EDGE_EVENTS.get((pc,dest))
            next_history=history+((event,) if event else ())
            require(next_history in allowed,"out-of-order or repeated application crypto call")
            pending.append((dest,next_history))
    require(marks[SEAL_CALL]=={()} and marks[OPEN_CALL]=={("seal",)},"unbound first traffic occurrence")
    for cut in [HEADER_EOF,BODY_EOF,SHORT]:
        require(marks[cut]=={("seal",)},"network/length stop credited with an open")
    require(outcomes=={(),("seal",),("seal","open","accepted"),("seal","open","rejected")},"unexpected return language")
    return {
        "instruction_count":len(body),"reachable_instruction_count":len(marks),"reachable_product_states":len(visited),
        "ordinary_return_sequences":sorted(map(list,outcomes)), "symbol_bytes_sha256":{
            str(hex(k)):sha(code(data,k,n)) for k,(n,_) in expected.items()},
        "site_words":{name:code(data,pc,4).hex() for pc,name in SITES.items()},
    }
