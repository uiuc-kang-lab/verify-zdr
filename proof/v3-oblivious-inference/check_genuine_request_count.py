"""Replay the enrolled genuine_request caller up to and including its successful RET."""
import argparse
from collections import Counter
from hashlib import sha256
import json
import struct
from pathlib import Path

from check_genuine_frame import DIRECT_CLIENT
from check_genuine_request_cleanup import check as check_private_buffer_callees
from check_genuine_response_backing import check as check_response_backing
from check_recipient_slot_count import END, Image, OUTPUT, STACK, STATE, machine, prove, step, substitute
from triton import MemoryAccess

PC_SEQUENCE_SHA256 = "3f823887c9895fc16113867b0541c5be96e1fa86834ddd1ede93a542583db3b6"
ENTRY = 0xa79270
FRAME = STACK - 6*8 - 0x968
# Targets for ordinary relocations and direct calls. For the two IFUNC calls
# use their linker-declared resolver addresses as distinct external placeholders.
CALLS = {
    0x032: ("memset", 0xdc0e60), 0x040: ("frame_pipe", 0xa7c230),
    0x0c0: ("stdin", 0xd55990), 0x0d8: ("try_clone_to_owned", 0xd440c0),
    0x118: ("read_preloaded", 0xa77b30), 0x205: ("close", 0xde8840),
    0x260: ("memset", 0xdc0e60), 0x281: ("prepare", 0xa8a1b0),
    0x2f8: ("drop_record", 0xa7e190), 0x302: ("wait", 0xa7ed70),
    0x38e: ("mask_request", 0xa839b0), 0x3ae: ("memcpy", 0xdc04c0),
    0x3db: ("checkpoint_request", 0xa7f9c0), 0x46d: ("write_frame", 0xa7bf00),
    0x765: ("dealloc", 0xa84698), 0x76f: ("close", 0xde8840),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def arbitrary(m, address, n):
    while n:
        size = min(n & -n, 64)
        m.cpu.symbolizeMemory(MemoryAccess(address, size))
        address += size
        n -= size


def replay(image, flags=None):
    end = ENTRY + image.sizes[ENTRY]
    m = machine(image, ENTRY, end)
    for slot, target in {**image.relative, **image.irelative}.items():
        if target in {value for _, value in CALLS.values()}:
            m.put(slot, 8, target)
    body, ids, template, record = (FRAME+i for i in (0x54c,0x138,0x30,0xbc))
    response, data = FRAME+0x30, OUTPUT
    for reg, value in zip(("rdi","rsi","rdx","rcx","r8"), (STATE,9,STATE+0x100,0,0)):
        m.setreg(reg,value)
    # Liberal boundary contracts: independent symbolic octets even where Rust
    # bool restricts values to 0 or 1. Neither may affect caller control.
    if flags is None:
        admission = m.arbitrary(STATE+0x500)
        ready = m.arbitrary(STATE+0x501)
    else:
        admission, ready = (m.a.bv(value,8) for value in flags)
    seen = []
    storage = ((FRAME-8, STACK), (data,data+26))
    def args(*values):
        for reg, expected in zip(("rdi","rsi","rdx","rcx"), values):
            require(m.get(reg) == expected, f"{name}: wrong {reg}")
    def arg_byte(reg, value):
        prove(m,m.cpu.getRegisterAst(getattr(m.r,reg)),m.a.zx(56,value))
    pc, sequence = ENTRY, []
    while pc != END:
        require(ENTRY <= pc < end and len(sequence) < 10000, "caller escaped or exceeded bound")
        offset = pc-ENTRY
        sequence.append(pc)
        pc = step(m,pc,storage)
        if offset not in CALLS:
            continue
        name, target = CALLS[offset]
        require(pc == target, f"different {name} call target")
        seen.append(offset)
        if name == "memset":
            ptr, width = (body,1052) if offset == 0x32 else (ids,1044)
            args(ptr,0,width)
            m.cpu.setConcreteMemoryAreaValue(ptr,bytes(width))
        elif name in ("frame_pipe","try_clone_to_owned"):
            dest = ids if name == "frame_pipe" else response
            args(dest)
            m.put(dest,4,0)
            m.put(dest+4,4,42 if name == "frame_pipe" else 43)
        elif name == "read_preloaded":
            args(ids, FRAME+0x14)
            m.put(ids,1,0)
            record_bytes = [m.arbitrary(ids+1+i) for i in range(65)]
        elif name == "close":
            args(43 if offset == 0x205 else 42)
        elif name == "prepare":
            args(record,body,template,ids)
            m.equal(record, record_bytes, "prepare received a different record")
            for ptr,width in ((body,1052),(template,136),(ids,1044)):
                arbitrary(m,ptr,width)
        elif name == "drop_record":
            args(record)
        elif name == "wait":
            args(FRAME+0x20)
        elif name == "mask_request":
            args(body)
            arg_byte("rsi",admission)
            arbitrary(m,body,1052)
        elif name == "memcpy":
            args(FRAME+0x148,STATE+0x100,0x130)
            arbitrary(m,FRAME+0x148,0x130)
        elif name == "checkpoint_request":
            args(response,STATE,ids)
            arg_byte("rcx",admission)
            require(m.fixed(m.mem(ids,8))==body and m.fixed(m.mem(ids+8,8))==1052,
                    "checkpoint body slice changed")
            arbitrary(m,response,0x30)
            # check_genuine_response_backing traces this triple through the joined worker.
            m.put(response,8,26)
            m.put(response+8,8,data)
            m.put(response+16,8,26)
            response_fields = [m.mem(response+i) for i in range(0x28)]
            m.assign(response+0x28,ready)
            arbitrary(m,data,26)
        elif name == "write_frame":
            args(ids)
            arg_byte("rsi",ready)
            m.equal(ids,response_fields,"write_frame received a different response")
            require(m.get("rdx")==FRAME+0x10 and m.fixed(m.mem(FRAME+0x10,4))==42,
                    "private writer descriptor changed")
        elif name == "dealloc":
            args(data,26,1)
        pc = m.ret()
        if name == "prepare":
            expr = m.cpu.newSymbolicExpression(m.a.zx(56,admission))
            m.cpu.assignSymbolicExpressionToRegister(expr,m.r.rax)
        if name in ("wait","write_frame"):
            m.setreg("rax",0)
    require(seen == list(CALLS) and m.get("rax")==0 and m.get("rsp")==STACK+8,
            "ordinary calls, result or stack differed")
    visits = Counter(pc-ENTRY for pc in sequence)
    return sequence, {hex(k):visits[k] for k in
                                  (0x290,0x2d0,0x430,0x5dd,0x5f1,0x70c,0x74e,0x780)}


def qualify(image, flags=None):
    sequence, loops = replay(image,flags)
    require(len(sequence) == 4694 and list(loops.values()) == [87,34,263,2,3,3,2,263],
            "different caller count or wipe extent")
    return sequence, loops


def certificate(sequence):
    encoded = b"".join(struct.pack("<Q",pc) for pc in sequence)
    require(sha256(encoded).hexdigest()==PC_SEQUENCE_SHA256, "different ordered caller PCs")
    return encoded


def check(path, output=None):
    image = Image(path)
    require(sha256(image.data).hexdigest() == DIRECT_CLIENT, "different client ELF")
    backing = check_response_backing(path)
    sequence, loops = qualify(image)
    for admission in (0,1):
        for ready in (0,1):
            concrete, _ = qualify(image,(admission,ready))
            require(concrete == sequence, "caller PC prefixes differ across flag values")
    encoded = certificate(sequence)
    for address, before, after in [
        (0xa795fb, "4489e6", "4489ee"),  # forward a wiped counter as admission
        (0xa7967e, "0fb6442458", "0fb6442457"),  # wrong readiness field
        (0xa79a14, "483d1c040000", "483d18040000"),  # omit final four body bytes
    ]:
        changed = substitute(image,address,bytes.fromhex(before),bytes.fromhex(after))
        try:
            qualify(changed)
        except ValueError:
            continue
        raise AssertionError(f"accepted negative control at {address:#x}")
    # Reorder two independent deallocation arguments of unequal instruction
    # width. The cost, arguments, loops and call order still qualify.
    reordered = substitute(image,0xa799ca,bytes.fromhex("ba010000004c89ff"),
                           bytes.fromhex("4c89ffba01000000"))
    equal_cost, _ = qualify(reordered)
    try:
        certificate(equal_cost)
    except ValueError:
        pass
    else:
        raise AssertionError("accepted different PC order at identical cost")
    if output is not None:
        output.write_bytes(encoded)
    return {"pc_sequence_sha256":PC_SEQUENCE_SHA256, "caller_instructions":len(sequence),
            "loop_iterations":loops, "exclusive_call_sites":len(CALLS),
            "private_buffer_callees":check_private_buffer_callees(path,caller_sequence=sequence),
            "response_backing":backing}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client",type=Path)
    parser.add_argument("--pc-sequence", type=Path, help="write verified linked PCs as consecutive uint64 little-endian words")
    args = parser.parse_args()
    print(json.dumps(check(args.client,args.pc_sequence),indent=2))
