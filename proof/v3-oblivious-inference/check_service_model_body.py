"""Evaluate an authenticated 1,052-byte request with the enrolled service and model."""
import ctypes
from hashlib import sha256
import mmap
from struct import unpack_from

from check_service_response_wire import BUFFER,PTR,SIZE,require

WEIGHTS="a74093f6d736652f709bbfd39c436c32601125d56c674215a4b67153cf1805e9"
CACHE_WORDS=263*28*2048
VOCAB=151936


class Decoded(ctypes.Structure):
    _fields_=[("used",SIZE),("accepted",ctypes.c_ubyte)]


def evaluate(base,model,payload,*,cancelled=False):
    require(len(payload)==1052,"different authenticated request extent")
    for call,target in ((0x225d3,0x50ef0),(0x1fb34,0x54900),(0x1fb54,0x50b30),(0x1fb8b,0x54650)):
        op=ctypes.string_at(base+call,6)
        slot=base+call+6+int.from_bytes(op[2:],"little",signed=True)
        require(op[:2]==b"\xff\x15" and PTR.from_address(slot).value==base+target,"different model call")
    with model.open("rb") as source, mmap.mmap(source.fileno(),0,access=mmap.ACCESS_COPY) as weights:
        require(len(weights)==1192099840 and sha256(weights).hexdigest()==WEIGHTS,"different service model")
        w=ctypes.addressof(ctypes.c_char.from_buffer(weights))
        decoder,cache,logits=BUFFER(0x11068),BUFFER(CACHE_WORDS*4),BUFFER(VOCAB*4)
        require(all(ctypes.addressof(obj)%16==0 for obj in (decoder,cache,logits)),
                "different enrolled service decoder alignment")
        initialize=ctypes.CFUNCTYPE(PTR,PTR,PTR,SIZE,PTR,SIZE,SIZE)(base+0x50ef0)
        establish=ctypes.CFUNCTYPE(ctypes.c_ubyte)(base+0x1c5e0)
        require(establish()==1,"different worker FP environment")
        initialize(decoder,w,len(weights),cache,CACHE_WORDS,263)
        require(unpack_from("<3Q",decoder)==(2,w,len(weights)),"decoder rejected enrolled model")
        ids,reply,body=BUFFER(261*4),BUFFER(16),BUFFER(16)
        decode=ctypes.CFUNCTYPE(Decoded,PTR,SIZE,PTR)(base+0x54900)
        generate=ctypes.CFUNCTYPE(PTR,PTR,PTR,PTR,SIZE,PTR,SIZE)(base+0x50b30)
        encode=ctypes.CFUNCTYPE(None,PTR,ctypes.c_ubyte,PTR,SIZE)(base+0x54650)
        parsed=decode(payload,len(payload),ids)
        require(1<=parsed.used<=261 and parsed.accepted in (0,1),"invalid native request decoding")
        generate(reply,decoder,ids,parsed.used,logits,VOCAB)
        encode(reply,parsed.accepted & (not cancelled),body,16)
        require(body.raw[:4]==b"V3A1","different native model reply")
        return bool(parsed.accepted),body.raw


def sample(base,body,eligible):
    """Replay the completed install and the independent consumer after its successful wait."""
    from check_child_start import native_row
    from check_recipient_slot_count import Machine

    require(len(body)==16 and isinstance(eligible,bool),"different model slot inputs")
    slot,ctx,stack,out,end=0x60000000,0x61000000,0x62000000,0x63000000,0x64000000
    m=Machine(b"")
    m.cpu.setConcreteMemoryAreaValue(stack,body)
    m.setreg("rsp",stack)
    m.setreg("r14",slot)
    rr=[(stack,stack+16)]
    ww=[(slot,slot+17)]
    pc=0x1fb99
    rows=[]
    while pc!=0x1fc27:
        require(0x1fb99<=pc<0x1fc27 and len(rows)<32,"different model publication")
        rows.append(native_row(m,ctypes.string_at(base+pc,15),pc,rr,ww))
        pc=m.get("rip")
    require(m.cpu.getConcreteMemoryAreaValue(slot,16)==body,"wrong model publication")
    # The checked clock edge determines the release byte after installation.
    m.setreg("al",int(eligible))
    pc=0x1fcd8
    rows.append(native_row(m,ctypes.string_at(base+pc,15),pc,rr,ww))
    require(m.get("rip")==0x1fcdc,"different eligibility store")
    stack+=0x2000
    m.setreg("r13",ctx)
    m.setreg("r12",out)
    m.setreg("rsp",stack)
    m.put(ctx+24,8,slot)
    m.put(stack+0xc98+6*8,8,end)
    rr=[(ctx+24,ctx+32),(slot,slot+17),(stack,stack+0xcd0)]
    ww=[(stack,stack+0xc98),(out,out+16)]
    pc=0x2b4e1
    while pc!=end:
        require((0x2b4e1<=pc<=0x2b5bf or 0x2b188<=pc<=0x2b19e) and len(rows)<128,
                "different success selector")
        rows.append(native_row(m,ctypes.string_at(base+pc,15),pc,rr,ww))
        pc=m.get("rip")
    selected=m.cpu.getConcreteMemoryAreaValue(out,16)
    require(m.get("rax")==0 and m.get("rdx")==16 and selected==(body if eligible else bytes(16)),
            "different native service selection")
    return selected,rows
