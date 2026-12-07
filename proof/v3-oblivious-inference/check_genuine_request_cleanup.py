"""Verify the two private-buffer callee interiors in the enrolled genuine request."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import struct
from tempfile import TemporaryDirectory

from check_cache import instructions
from check_genuine_frame import DIRECT_CLIENT
from check_sqrt import output
from check_uniform_exchange_entry import check_request_mask
from check_wipe import block

DROP = 0xa7e190
MASK = 0xa839b0


def require(condition, message):
    if not condition:
        raise ValueError(message)


def mask_trace(code):
    # Existing symbolic byte-identity interpreter verifies both Rust bool
    # values, all input byte identities and complete coverage. Also validate
    # the interleaving of accesses; coverage alone permits load reordering.
    check_request_mask(code)
    expected = []
    for start, size in [(0,64), *((i,32) for i in range(64,1024,32))]:
        for op in ("read","write"):
            expected.extend((op,i,16) for i in range(start,start+size,16))
    for i in range(1024,1052,4):
        expected.extend((("read",i,4),("write",i,4)))
    seen = []
    trace = []
    for pc,(_,ins) in code.items():
        if pc==MASK+3:
            trace.append((pc,"write","stack",-1,1))
        elif pc==MASK+13:
            trace.append((pc,"read","stack",-1,1))
        elif ins=="ret":
            trace.append((pc,"read","stack",0,8))
        elif "(%rdi)" in ins:
            op, operands = ins.split()
            source,dest = operands.split(",")
            mem = source if "(%rdi)" in source else dest
            match = re.fullmatch(r"(0x[0-9a-f]+)?\(%rdi\)",mem)
            require(match and op in ("movdqu","movd"),"unexpected request memory operation")
            event = ("read" if mem==source else "write",int(match[1] or "0",0),16 if op=="movdqu" else 4)
            seen.append(event)
            trace.append((pc,event[0],"body",event[1],event[2]))
    require(seen==expected,"different ordered request addresses")
    require(len(code)==222 and len(trace)==145,"different mask extent")
    return trace


def drop_trace(code):
    pc = DROP
    trace = []
    for i in range(65):
        disp = f"{i:#x}" if i else ""
        trace.append((pc,"write","record",i,1))
        pc = block(code,pc,f"movb $0x0,{disp}(%rdi)")
    trace.append((pc,"read","stack",0,8))
    require(pc==max(code) and len(code)==66,"different destructor extent")
    block(code,pc,"ret")
    return trace


def replay(path):
    caller = instructions(path,"19nitro_framed_client15genuine_request","t")
    block(caller,0xa79560,f"lea 0xbc(%rsp),%rdi\ncall {DROP:x}")
    block(caller,0xa795f8,f"mov %rbx,%rdi\nmov %r12d,%esi\ncall {MASK:x}")
    mask = instructions(path,"16uniform_exchange12mask_request","t")
    drop = instructions(path,"9ZeroizingAhj41_ENtNtNtCs8uuN1nrGffB_4core3ops4drop4Drop4dropCslQy82Ef5jr4_19nitro_framed_client","t")
    require((min(mask),min(drop))==(MASK,DROP),"different private-buffer callee")
    reader = instructions(path,"14read_preloadedNtNtCsh0g7Hz38UNf_3std2fs4FileEB2_","t")
    require(block(reader,0xa77b72,f"call {DROP:x}")==0xa77b77 and
            caller[0xa79568][0]==0xa7956d and caller[0xa795fe][0]==0xa79603,
            "different saved return PC for the shared helpers")
    for code in (drop,mask):
        for pc,(_,op) in code.items():
            # Straight-line leaf functions keep their incoming return address at [rsp].
            # The mask writes a single scratch byte below it.
            if (op.startswith(("push","pop","call","enter","leave")) or
                    re.search(r",%(?:e|r)sp$",op) or (op=="ret" and pc!=max(code))):
                raise ValueError("helper changes the location of its return PC")
    return mask_trace(mask),drop_trace(drop),{0xa79568:tuple(drop),0xa795fe:tuple(mask)}


def check(path, trace=False, caller_sequence=None):
    data = path.read_bytes()
    require(sha256(data).hexdigest()==DIRECT_CLIENT,"different direct client")
    mask,drop,interiors = replay(path)
    text = re.search(r"^\s*\d+ \.text\s+\w+\s+(\w+)\s+\w+\s+(\w+)\s+",
                     output("objdump","-h",path),re.M)
    base,off = (int(x,16) for x in text.groups())
    with TemporaryDirectory() as d:
        changed=Path(d)/"client"
        for pc,old,new,reason in [
            # Swap independent reads, preserving every output byte and count.
            (MASK+0x28,"f30f6f5f10f30f6f6720","f30f6f6720f30f6f5f10","different ordered request addresses"),
            # Omit one erased byte by writing its predecessor twice.
            (DROP+3,"c6470100","c6470000","different instruction")]:
            start=pc-base+off
            raw=bytes.fromhex(old)
            require(data[start:start+len(raw)]==raw,"changed mutation target")
            changed.write_bytes(data[:start]+bytes.fromhex(new)+data[start+len(raw):])
            try:
                replay(changed)
            except ValueError as error:
                require(reason in str(error),"unexpected mutation failure")
            else:
                raise ValueError("altered private-buffer callee accepted")
    result=dict(mask_instructions=222,record_drop_instructions=66,mask_memory_operations=len(mask),
                record_drop_memory_operations=len(drop),exclusive_callee_instructions=288)
    if caller_sequence is not None:
        from check_genuine_schedule import verify_table
        require(all(caller_sequence.count(site)==1 for site in interiors),"wrong callee multiplicity")
        combined = []
        for pc in caller_sequence:
            combined.append(pc)
            combined.extend(interiors.get(pc,()))
        verify_table(combined)
        result["caller_and_callee_instructions"]=len(combined)
        result["caller_and_callee_pc_sha256"]=sha256(b"".join(struct.pack("<Q",pc) for pc in combined)).hexdigest()
    if trace:
        result.update(mask_trace=mask,record_drop_trace=drop)
    return result


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client",type=Path)
    parser.add_argument("--trace",action="store_true",help="include PC, operation, base, displacement and width")
    args=parser.parse_args()
    print(json.dumps(check(args.client,args.trace),indent=2))
