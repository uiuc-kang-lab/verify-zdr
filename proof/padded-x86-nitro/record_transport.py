"""Check the measured one-use application AEAD calls and replay padded records."""
import argparse
import ctypes
import hashlib
import hmac
import json
import re
import struct
import subprocess
from pathlib import Path

from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from chacha_block import HERE, STACK, OUTPUT, STATE, equal
from chacha_bulk import reg, set_reg
from decrypt_decision import branch, run
from entropy import Machine
from native_noise_flights import measured_image
from noise_handshake import OPEN, SEAL
from sha256_digest import store

OPEN_RECORD, SEND_RECORD = 0x1a950, 0x1ab20
CHANNEL, PLAIN, WIRE = STATE, OUTPUT, OUTPUT+0x20000
SLOTS = {0x9b1858: OPEN, 0x9b1890: SEAL, 0x9b1490: 0xa807a, 0x9b19c8: 0x4fbc0}


def transport(raw, sending, refusal):
    m = Machine(raw)
    a = m.a
    for address, value in SLOTS.items():
        m.put(address, 8, value)
    # Entry after record sizing, successful validation/pack for send, and
    # the matching big-endian frame length for open. Every valid domain
    # length fits a u16. The AEAD data bytes are never read by this wrapper.
    length = a.zx(48, a.variable(m.cpu.newSymbolicVariable(16)))
    m.setreg("rsp", STACK-0x58)
    sp = m.get("rsp")
    store(m, sp+0x20, a.bv(CHANNEL,64))
    m.put(sp+0x10, 8, PLAIN)
    m.put(sp+0x18, 8, PLAIN)
    store(m, sp+0x60, length)
    if sending:
        m.setreg("r14", WIRE)
        set_reg(m, "r12", length+20)
    else:
        m.setreg("r13", WIRE)
        set_reg(m, "rsi", length)
        set_reg(m, "rbx", length+20)
    used = CHANNEL + (0x120 if sending else 0x121)
    failed = CHANNEL+0x122
    old_used = m.arbitrary(used)
    old_failed = m.arbitrary(failed)
    regions = ((OPEN_RECORD, 0x1ab13), (SEND_RECORD, 0x1acbe))
    writes = ((sp-0x30, sp+0x28), (used, used+1), (failed, failed+1), (WIRE, WIRE+4))
    pc = 0x1abea if sending else 0x1aa2a
    first, second, reject = (0x1abfd, 0x1ac0a, 0x1ac83) if sending else (0x1aa40, 0x1aa4d, 0x1aac6)
    run(m, pc, first, regions, writes)
    branch(m, first, old_used != 0, reject, first+6, writes, "repeated use")
    equal(m, [m.mem(used)], [a.bv(1,8)], "consumed direction")
    run(m, first+6, second, regions, writes)
    branch(m, second, old_failed != 0, reject, second+2, writes, "failed channel")
    if refusal:
        run(m, reject, 0xa807a if sending else 0x4fbc0, regions, writes)
        equal(m, [m.mem(failed)], [a.bv(1,8)], "poisoned channel")
        return

    target = SEAL if sending else OPEN
    run(m, second+2, target, regions, writes)
    data, output = (PLAIN, WIRE+4) if sending else (WIRE+4, PLAIN)
    names = ("rdi", "rsi", "rdx", "r8", "r9")
    expected = [CHANNEL+0x80, CHANNEL+(0 if sending else 32), 0, 0, data]
    equal(m, [reg(m, name) for name in names], [a.bv(x,64) for x in expected], "record AEAD operands")
    call_sp = m.get("rsp")
    equal(m, [m.mem(call_sp+i,8) for i in (8,16,24)],
          [length if sending else length+16, a.bv(output,64), length+16 if sending else length],
          "record AEAD slices")
    pc = m.ret()
    if sending:
        result = reg(m, "rax")
        run(m, pc, 0xa807a, regions, writes)
        equal(m, [reg(m,n) for n in ("rdi","rsi","rdx")], [a.bv(PLAIN,64),a.bv(0,64),length],
              "padded plaintext clear")
        run(m, m.ret(), 0x1ac6b, regions, writes)
        branch(m, 0x1ac6b, result != length+16, 0x1ac9f, 0x1ac6d, writes, "sealed length")
        run(m, 0x1ac6d, 0x1ac81, regions, writes)
        word = a.concat([m.mem(WIRE+i) for i in range(4)])
        equal(m, [word, reg(m,"al")], [a.extract(31,0,length+16), a.bv(1,8)], "sealed frame header")
    else:
        tag, size = reg(m,"al"), reg(m,"rdx")
        run(m, pc, 0x1aa90, regions, writes)
        branch(m, 0x1aa90, (tag & 1)==0, 0x1aadb, 0x1aa92, writes, "authenticated open")
        run(m, 0x1aa92, 0x1aa95, regions, writes)
        branch(m, 0x1aa95, size != length, 0x1ab07, 0x1aa97, writes, "opened length")
        run(m, 0x1aadb, 0x4fbc0, regions, writes)
        equal(m, [m.mem(failed),reg(m,"rsi"),reg(m,"rdx")],
              [a.bv(1,8),a.bv(PLAIN,64),length], "failed open wipe")


def native_records(base):
    ptr, size = ctypes.c_void_p, ctypes.c_size_t
    buf, address = ctypes.create_string_buffer, ctypes.addressof
    class OptionSize(ctypes.Structure):
        _fields_ = [("present", size), ("value", size)]
    constructor = ctypes.CFUNCTYPE(ptr,ptr,ptr,ptr,ptr,ptr)(base+0x1cfe0)
    finish = ctypes.CFUNCTYPE(ptr,ptr,ptr,ptr,size,ptr)(base+0x1ba20)
    parameters = (ptr,ptr,ctypes.c_uint32,ptr,size,ptr,size,ptr,size)
    open_record = ctypes.CFUNCTYPE(OptionSize,*parameters)(base+OPEN_RECORD)
    send_record = ctypes.CFUNCTYPE(ctypes.c_ubyte,*parameters)(base+SEND_RECORD)
    sha = lambda data: hashlib.sha256(data).digest()
    def expand(ck, shared):
        prk = hmac.digest(ck, shared, "sha256")
        first = hmac.digest(prk, b"\x01", "sha256")
        return first, hmac.digest(prk, first+b"\x02", "sha256")
    def public(private):
        return private.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw)
    def frame(key, padded):
        encrypted = ChaCha20Poly1305(key).encrypt(bytes(12), padded, b"")
        return len(encrypted).to_bytes(4,"big")+encrypted

    cases = ("empty","full","mixed","error_status","tag","padding","header","wrong_key","wrong_id")
    for index, case in enumerate(cases):
        client, server, ephemeral = [X25519PrivateKey.from_private_bytes(sha(bytes([index,i]))) for i in range(3)]
        binding = sha(b"binding"+bytes([index]))
        protocol = b"Noise_NK_25519_ChaChaPoly_SHA256"
        transcript = sha(sha(protocol+binding)+public(server))
        def flight(ck, transcript, shared, pub):
            ad = sha(transcript+pub)
            ck, key = expand(ck,shared)
            tag = ChaCha20Poly1305(key).encrypt(bytes(12),b"",ad)
            return ck, sha(ad+tag), pub+tag
        ck, transcript, first = flight(protocol,transcript,client.exchange(server.public_key()),public(client))
        ck, transcript, second = flight(ck,transcript,client.exchange(ephemeral.public_key()),public(ephemeral))
        receive, send = expand(ck,b"")

        draws = []
        @ctypes.CFUNCTYPE(ctypes.c_ubyte,ptr,ptr,size)
        def fill(obj, dest, n):
            draws.append(n)
            if n != 32:
                return 0
            ctypes.memmove(dest,sha(bytes([index,2])),32)
            return 255
        rng_methods = (ptr*4)(None,None,None,ctypes.cast(fill,ptr))
        objects = [buf(n) for n in (8,64,112,32)]
        provider = (ptr*9)()
        for i,(obj,table) in enumerate(zip(objects,(address(rng_methods),base+0x9ae8f8,base+0x9ae958,base+0x9aea08))):
            provider[1+2*i], provider[2+2*i] = address(obj), table
        started, channel, reply = buf(640), buf(304), buf(48)
        static = buf(sha(bytes([index,1])),32)
        constructor(address(started)+24,provider,static,None,binding)
        struct.pack_into("<II",started,0x278,16392,61440)
        finish(channel,started,first,48,reply)
        if draws != [32] or reply.raw != second or channel.raw[:64] != send+receive:
            raise ValueError("responder handshake and Split")
        if channel.raw[0x120:0x123] != bytes(3):
            raise ValueError("initial transport flags")

        ident = sha(bytes([index]))[:8]
        reqcap, rescap = struct.unpack_from("<II",channel,0x128)
        if (reqcap,rescap) != (16392,61440):
            raise ValueError("returned application caps")
        n = reqcap if case=="full" else 0 if case=="empty" else 97
        request = b"\x01"+ident+bytes([0x83])*n
        padded = (len(request).to_bytes(4,"big")+request).ljust(reqcap+13,b"\0")
        if case=="padding":
            padded = padded[:-1]+b"\x01"
        wire = bytearray(frame(send if case=="wrong_key" else receive,padded))
        if case=="tag":
            wire[-1] ^= 1
        if case=="header":
            wire[0] ^= 1
        plain, dest = buf(b"\xaa"*len(padded),len(padded)), buf(b"\xcc"*(len(padded)-4),len(padded)-4)
        def read():
            return open_record(channel,b"\0",reqcap,bytes(wire),len(wire),plain,len(plain),dest,len(dest))
        result = read()
        if any(plain.raw):
            raise ValueError("request scratch remained populated")
        if case in ("tag","padding","header","wrong_key"):
            expected = {"padding": b"\0\x01\0","header": bytes(3)}.get(case,b"\0\x01\x01")
            if result.present or any(dest.raw) or channel.raw[0x120:0x123] != expected:
                raise ValueError("request refusal")
            continue
        if (result.present,result.value,dest.raw) != (1,len(request),request.ljust(len(dest),b"\0")):
            raise ValueError("opened request")
        body = bytes([0xeb])*(rescap if case=="full" else 0 if case in ("empty","error_status") else 17)
        response = b"\x02"+ident+bytes([3 if case=="error_status" else 0])+body
        kind = b"\x01"+(bytes(8) if case=="wrong_id" else ident)
        padded = (len(response).to_bytes(4,"big")+response).ljust(rescap+14,b"\0")
        scratch = buf(b"\xa5"*len(padded),len(padded))
        out = buf(b"\x5a"*(len(padded)+20),len(padded)+20)
        def write():
            return send_record(channel,kind,rescap,response,len(response),scratch,len(scratch),out,len(out))
        ok = write()
        if case=="wrong_id":
            if ok or any(out.raw) or any(scratch.raw) or channel.raw[0x120:0x123] != b"\0\x01\0":
                raise ValueError("response ID refusal")
            continue
        if ok!=1 or out.raw!=frame(send,padded) or any(scratch.raw):
            raise ValueError("sealed response")
        if case=="mixed":
            if read().present or any(dest.raw):
                raise ValueError("repeated request accepted")
        if write() or any(out.raw) or any(scratch.raw) or channel.raw[0x120:0x123] != bytes([1,1,1]):
            raise ValueError("repeated response accepted")
    return list(cases)


def check(service):
    raw = service.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if digest != json.loads((HERE/"image-evidence.json").read_bytes())["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured service")
    relocs = subprocess.check_output(["readelf","-rW",service], text=True)
    for slot, target in SLOTS.items():
        if not re.search(rf"^0*{slot:x}\s+\w+\s+R_X86_64_RELATIVE\s+{target:x}$", relocs, re.M):
            raise ValueError("different transport relocation")
    for sending in (False, True):
        for refusal in (False, True):
            transport(raw, sending, refusal)
    rejected = []
    for sending, offset, original, replacement, reason in (
        (False, 0x1aa61, 0x20, 0, "record AEAD operands"),
        (True, 0x1ac25, 4, 0, "record AEAD slices"),
        (True, 0x1ac7e, 3, 2, "sealed frame header"),
    ):
        if raw[offset] != original:
            raise ValueError("mutation origin changed")
        try:
            transport(raw[:offset]+bytes([replacement])+raw[offset+1:], sending, False)
        except ValueError as error:
            if reason not in str(error):
                raise
        else:
            raise ValueError("accepted changed transport")
        rejected.append(hex(offset))
    with measured_image(raw, relocs, ()) as base:
        cases = native_records(base)
    sources = ("record_transport.py", "native_noise_flights.py", "noise_handshake.py",
               "noise-handshake-evidence.json", "provider-handoff-evidence.json", "native-launch-evidence.json",
               "chacha_block.py", "chacha_bulk.py", "decrypt_decision.py", "sha256_digest.py", "entropy.py")
    return {"service_sha256": digest, "native_cases": cases, "rejected_changes": rejected,
            "inputs_sha256": {name: hashlib.sha256((HERE/name).read_bytes()).hexdigest() for name in sources}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service", type=Path)
    print(json.dumps(check(parser.parse_args().service), indent=2))
