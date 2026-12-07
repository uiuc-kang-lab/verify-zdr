"""Check the measured Ready worker from the request open call through response sealing."""
import argparse
import ctypes
import hashlib
import json
from pathlib import Path
import re
import subprocess

from chacha_block import HERE, STACK, equal
from chacha_bulk import reg, set_reg
from decrypt_decision import RETURN, run
from native_noise_flights import measured_image
from record_format import CLEAR, COPY, OPEN_RECORD, SEND_RECORD, Trace
from sha256_digest import store

FRAME = STACK-0x800
READY, WIRE, RX, REQUEST, RESPONSE, TX, OUTPUT, MODEL = (0x61000000+i*0x20000 for i in range(8))
STREAM = OUTPUT+0x40000
WRITE, CONFIRM = 0x1b4e0,0x1b5e0
INVOKE, ENCODE, DROP = 0x1bb90,0x653f0,0x1a040
TABLE = 0x990a18
UTF8, FROM_UTF8, CHAT = 0x49520,0xaece0,0x1c1f0
REGIONS = ((0x19c94,0x1a03d),(ENCODE,0x65609),(INVOKE,0x1bccb),(UTF8,0x4955c))


class Worker(Trace):
    def until(self, site):
        run(self.m,self.pc,site,REGIONS,self.writes)
        self.pc = site

    def copy(self, dest, source, size):
        self.until(COPY)
        self.operands("rdi rsi rdx",[dest,source,size])
        for offset in range(size):
            self.m.assign(dest+offset,self.m.mem(source+offset))
        self.returned()

    def clear(self, dest, size):
        self.until(CLEAR)
        self.operands("rdi rsi rdx",[dest,0,size])
        self.returned()

    def stack_args(self, values):
        sp = self.m.get("rsp")
        for i,value in enumerate(values,1):
            node = self.m.mem(sp+8*i,8)
            expected = self.a.bv(value,64) if isinstance(value,int) else value
            equal(self.m,[node],[expected],"stack argument")


def worker(raw, completion, oversized=False, full=False, refused=False):
    t = Worker(raw,0x19c94)
    m,a = t.m,t.a
    t.writes = ((FRAME-0x100,FRAME+0x4d8),)
    m.put(0x9b1df8,8,ENCODE)
    for i in range(16):
        m.put(TABLE+i,1,raw[TABLE+i])
    m.put(0xbad6a,1,raw[0xbad6a])
    if m.fixed(m.mem(0xbad6a)) != 0:
        raise ValueError("wrong open record kind")
    def bounded(limit):
        value = a.zx(32,t.word(32))
        return a.ite(a.bvule(value,limit),value,limit)

    req_cap = bounded(a.bv(61439,64))+1
    cap = bounded(a.bv(61439,64))+1
    n = bounded(req_cap)+9
    m.setreg("rsp",FRAME)
    m.put(FRAME+0x508,8,RETURN)
    set_reg(m,"r14",req_cap+33)
    for offset,value in ((8,READY),(0x20,STREAM),(0x10,WIRE),(0x18,RX),(0x28,MODEL),(0x518,REQUEST),
                         (0x528,RESPONSE),(0x538,TX),(0x548,OUTPUT)):
        m.put(FRAME+offset,8,value)
    for offset,value in ((0x510,req_cap+13),(0x520,req_cap+9),(0x530,cap+10),
                         (0x540,cap+14),(0x550,cap+34)):
        store(m,FRAME+offset,value)
    for i in range(0x128):
        m.arbitrary(READY+i)
    store(m,READY+0x128,a.extract(31,0,req_cap))
    store(m,READY+0x12c,a.extract(31,0,cap))
    t.copy(FRAME+0x158,READY,0x130)
    t.clear(RESPONSE,cap+10)
    t.copy(FRAME+0x30,READY,0x128)
    t.until(OPEN_RECORD)
    t.operands("rdi rsi rdx rcx r8 r9",[FRAME+0x30,0xbad6a,req_cap,WIRE,req_cap+33,RX])
    t.stack_args([req_cap+13,REQUEST,req_cap+9])
    t.returned()
    if refused:
        m.setreg("rax",0)
        t.until(DROP)
        t.operands("rdi",[FRAME+0x30])
        t.returned()
        t.until(RETURN)
        t.operands("al",[6])
        return

    # Post-state supplied by the request-open contract. The worker must carry
    # this channel, including its keys and provider handles, into send.
    channel = [m.arbitrary(FRAME+0x30+i) for i in range(0x123)]
    variant = t.word(8)
    live = a.ite(variant==2,a.bv(0,8),variant)
    store(m,FRAME+0x153,live)
    marker = t.word(32)
    store(m,FRAME+0x154,marker)
    for i in range(1,9):
        m.arbitrary(REQUEST+i)
    identifier = m.mem(REQUEST+1,8)
    set_reg(m,"rdx",n)
    m.setreg("rax",1)
    t.copy(FRAME+0x288,FRAME+0x30,0x123)
    t.copy(FRAME+0x3b0,FRAME+0x288,0x123)
    t.until(INVOKE)
    t.operands("rdi rsi rdx rcx r8",[MODEL,REQUEST+9,n-9,RESPONSE+10,cap])
    t.returned()
    m.setreg("rax",completion)
    count = t.word(64)
    if completion:
        length = count
    elif oversized:
        length = a.ite(a.bvugt(count,cap),count,cap+1)
    else:
        length = cap if full else bounded(cap-1)
    set_reg(m,"rdx",length)
    t.until(ENCODE)
    t.operands("rdi rsi rdx rcx r8 r9",[FRAME+0x288,RESPONSE,cap+10,REQUEST,n,completion])
    t.stack_args([length])
    # Execute the encoder on the caller's actual arguments. Its only direct
    # writes outside the frame are the ten response header bytes.
    t.writes += ((RESPONSE,RESPONSE+10),)
    status = 3 if oversized else completion
    if status:
        t.clear(RESPONSE,cap+10)
    t.until(0x19eaa)
    encoded = a.bv(10,64) if status else length+10
    t.operands("rax",[encoded])
    equal(m,[m.mem(RESPONSE),m.mem(RESPONSE+1,8),m.mem(RESPONSE+9)],
          [a.bv(2,8),identifier,a.bv(status,8)],"encoded response header")
    t.clear(REQUEST,req_cap+9)
    t.edge(0x19ed8,encoded==cap+10,0x19eed,0x19eda,full and not status)
    if not (full and not status):
        t.clear(a.bv(RESPONSE,64)+encoded,cap+10-encoded)
    t.copy(FRAME+0x30,FRAME+0x3b0,0x123)
    t.until(SEND_RECORD)
    t.operands("rdi rsi rdx rcx r8 r9",[FRAME+0x30,FRAME+0x158,cap,RESPONSE,encoded,TX])
    t.stack_args([cap+14,OUTPUT,cap+34])
    t.operands("r14 r15 rbp r12",[FRAME+0x30,RESPONSE,OUTPUT,cap+34])
    for i in range(0,len(channel),8):
        group = channel[i:i+8]
        expected = a.concat(list(reversed(group)))
        actual = [m.mem(FRAME+0x30+j) for j in reversed(range(i,i+len(group)))]
        equal(m,[a.concat(actual)],[expected],"pending channel")
    equal(m,[m.mem(FRAME+0x153),m.mem(FRAME+0x154,4),m.mem(FRAME+0x158),m.mem(FRAME+0x159,8)],
          [live,marker,a.bv(1,8),identifier],"response role and channel fields")


def publication(raw, sealed, written):
    t = Worker(raw,0x19f6f)
    t.writes = ((FRAME-0x100,FRAME),)
    m,a = t.m,t.a
    cap = a.zx(32,t.word(32))
    m.setreg("rsp",FRAME-32)
    m.put(FRAME+0x508,8,RETURN)
    m.put(FRAME+0x20,8,STREAM)
    store(m,FRAME+0x530,cap+10)
    m.setreg("r14",FRAME+0x30)
    m.setreg("r15",RESPONSE)
    m.setreg("rbp",OUTPUT)
    set_reg(m,"r12",cap+34)
    m.setreg("rax",int(sealed))
    t.until(DROP)
    t.operands("rdi",[FRAME+0x30])
    t.returned()
    if sealed:
        t.until(WRITE)
        t.operands("rdi rsi rdx rcx",[STREAM,OUTPUT+4,cap+30,cap+30])
        t.returned()
        code = t.word(8)
        set_reg(m,"rax",a.zx(56,code))
        t.edge(0x19fa9,code!=255,0x19fc5,0x19fab,not written)
        if written:
            t.until(CONFIRM)
            t.operands("rdi rsi rdx",[STREAM,OUTPUT,cap+34])
            t.returned()
            confirmed = t.word(8)
            set_reg(m,"rax",a.zx(56,confirmed))
            status = confirmed | 2
        else:
            status = 1
    else:
        status = 0
    t.clear(RESPONSE,cap+10)
    t.until(RETURN)
    t.operands("al",[status])


def producer(raw, outcome):
    t = Worker(raw,INVOKE)
    m,a = t.m,t.a
    sp = STACK-0x68
    for slot,target in ((0x9b1f98,UTF8),(0x9b1cf0,FROM_UTF8)):
        m.put(slot,8,target)
    body,size = t.word(64),a.zx(32,t.word(32))+1
    m.setreg("rdi",MODEL)
    m.setreg("rsi",REQUEST+9)
    set_reg(m,"rdx",body)
    m.setreg("rcx",RESPONSE+10)
    set_reg(m,"r8",size)
    t.clear(RESPONSE+10,size)
    invalid = a.lor([a.bvult(body,a.bv(8,64)),a.bvugt(body,a.bv(16392,64))])
    t.edge(0x1bbd4,invalid,0x1bca5,0x1bbda)
    t.operands("eax",[1])
    for i,site in enumerate((0x1bbdf,0x1bbea,0x1bbf5,0x1bc00)):
        byte = m.arbitrary(REQUEST+9+i)
        t.edge(site,byte!=b"ZNR1"[i],0x1bca5,site+6)
        t.operands("eax",[1])
    tokens = a.concat([m.arbitrary(REQUEST+13+i) for i in range(4)])
    t.edge(0x1bc15,a.lor([tokens==0,a.bvugt(tokens,a.bv(256,32))]),0x1bca5,0x1bc1b)
    t.operands("eax",[1])
    t.until(UTF8)
    t.operands("rdi rsi rdx",[sp+8,REQUEST+17,body-8])
    t.until(FROM_UTF8)
    result = m.get("rdi")
    t.operands("rsi rdx",[REQUEST+17,body-8])
    # core::str::from_utf8 returns the original slice on success.
    m.put(result,4,1 if outcome=="invalid_utf8" else 0)
    m.put(result+8,8,REQUEST+17)
    store(m,result+16,body-8)
    t.returned()
    if outcome=="invalid_utf8":
        t.until(RETURN)
        t.operands("rax",[1])
        return
    t.until(CHAT)
    t.operands("rdi rsi rdx r8 r9",[sp+32,MODEL,0,REQUEST+17,body-8])
    t.stack_args([MODEL+0x11068,RESPONSE+10,size,sp+8,a.zx(32,tokens),MODEL+0x110c8])
    equal(m,[m.mem(sp+i,8) for i in (8,16,24)],[a.bv(i,64) for i in (16384,2048,61440)],
          "inference limits")
    length = t.word(64)
    store(m,sp+32,length)
    m.put(sp+48,1,outcome)
    t.returned()
    t.until(RETURN)
    if outcome in (255,3):
        t.operands("rax",[1 if outcome==255 else 2])
    else:
        t.operands("rax rdx",[0,length])


def native(base):
    ptr, size = ctypes.c_void_p, ctypes.c_size_t
    encode = ctypes.CFUNCTYPE(size,ptr,ptr,size,ptr,size,size,size)(base+ENCODE)
    cases = 0
    for cap in (1,31,61440):
        for code,length in ((0,0),(0,1),(0,cap),(0,cap+1),(1,cap),(2,cap),(3,cap)):
            gate = ctypes.create_string_buffer(bytes((2,1,1,0)))
            identifier = bytes(range(31,39))
            request = bytes([1])+identifier+b"payload"
            source = bytes((j*13+3)%256 for j in range(cap))
            record = ctypes.create_string_buffer(b"X"*10+source+b"guard")
            result = encode(gate,record,cap+10,request,len(request),code,length)
            status = 3 if length>cap else code
            body = bytes(cap) if status else source
            header = bytes([2])+identifier+bytes([status])
            if (result != 10+(0 if status else length) or gate.raw[:4]!=bytes((3,1,1,1))
                    or record.raw!=header+body+b"guard\0"):
                raise ValueError("native response encoding")
            cases += 1
    return cases


def check(service):
    raw = service.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    receipt = json.loads((HERE/"record-format-evidence.json").read_bytes())
    if receipt["service_sha256"] != digest:
        raise ValueError("different measured service")
    reloc = subprocess.check_output(["readelf","-rW",service],text=True)
    for slot,target in ((0x9b1df8,ENCODE),(0x9b1490,CLEAR),(0x9b1ec8,COPY),(0x9b1f98,UTF8),(0x9b1cf0,FROM_UTF8)):
        if not re.search(rf"^0*{slot:x}\s+\w+\s+R_X86_64_RELATIVE\s+{target:x}$",reloc,re.M):
            raise ValueError("different worker helper")
    for sealed,written in ((False,False),(True,False),(True,True)):
        publication(raw,sealed,written)
    worker(raw,0,refused=True)
    for completion in range(4):
        worker(raw,completion)
    worker(raw,0,oversized=True)
    worker(raw,0,full=True)
    for outcome in ("invalid_utf8",255,0,1,2,3):
        producer(raw,outcome)
    rejected = []
    for site, old, new, probe, diagnostic in (
        (0x19e69,9,8,lambda data: worker(data,0),"record helper operands"),
        (0x65520,8,7,lambda data: worker(data,1),"encoded response header"),
        (0x1bc9d,3,2,lambda data: producer(data,3),"record helper operands"),
    ):
        if raw[site]!=old:
            raise ValueError("different mutation origin")
        try:
            probe(raw[:site]+bytes([new])+raw[site+1:])
        except ValueError as error:
            if diagnostic not in str(error):
                raise
        else:
            raise ValueError("accepted changed worker")
        rejected.append(hex(site))
    sources = ("model_record.py","record_format.py","record-format-evidence.json","chacha_block.py",
               "chacha_bulk.py","decrypt_decision.py","entropy.py","sha256_digest.py","native_noise_flights.py",
               "../../tee/producer/src/lib.rs","../padded-model-response/model.rs")
    with measured_image(raw,reloc,()) as base:
        native_cases = native(base)
    return dict(service_sha256=digest,native_encoder_cases=native_cases,completion_tags=list(range(4)),rejected_changes=rejected,
                inputs_sha256={s:hashlib.sha256((HERE/s).read_bytes()).hexdigest() for s in sources})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    print(json.dumps(check(parser.parse_args().service),indent=2))
