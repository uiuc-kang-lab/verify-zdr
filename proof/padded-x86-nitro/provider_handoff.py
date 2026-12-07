"""Check the measured responder's primitive handles, initial transcript and key draws."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

from entropy import HERE, Machine, RELOCS, STACK


STARTED = 0x61000000
SERVICE = 0x62000000
FLIGHT = 0x63000000
EXTRA = {0x9b1660: 0x65bf0, 0x9b1ee8: 0x65d00, 0x9b13c8: 0x219f0,
         0x9b12c0: 0x4f9a0, 0x9b18f0: 0x4f790, 0x9b1858: 0x4fa30, 0x9b19c8: 0x4fbc0}


def handoff(raw):
    m = Machine(raw)
    for slot, target in EXTRA.items():
        m.put(slot, 8, target)
    base = STACK - 8
    for name, value in dict(rsp=base, rbx=STARTED, r15=SERVICE, r14=FLIGHT+256,
                            r12=FLIGHT+512).items():
        m.setreg(name, value)
    handle = [m.arbitrary(SERVICE+8+i) for i in range(64)]
    m.cpu.setConcreteMemoryAreaValue(0xb5040, raw[0xb5040:0xb5060])
    protocol = [m.a.bv(b, 8) for b in b"Noise_NK_25519_ChaChaPoly_SHA256"]
    obj = m.mem(SERVICE+8, 8)
    pc = 0x1b076

    def reach(target):
        nonlocal pc
        for _ in range(1500):
            if pc == target:
                return
            if pc == 0xa8023:
                dst, src, size = (m.get(k) for k in ("rdi", "rsi", "rdx"))
                if size not in (224, 288, 291, 296, 336, 416) or abs(dst-src) < size:
                    raise ValueError("invalid handshake copy")
                for i in range(size):
                    m.assign(dst+i, m.mem(src+i))
                pc = m.ret()
                m.setreg("rax", dst)
            else:
                pc = m.step(pc)
        raise ValueError("failed to reach "+hex(target))

    def returns(target, size):
        nonlocal pc
        reach(target)
        out = m.get("rdi")
        for i in range(size):
            m.arbitrary(out+i)
        pc = m.ret()
        return out

    def draw():
        nonlocal pc
        reach(0x4fd20)
        m.equal(m.get("rsi"), handle, "different randomness provider")
        reach(0x4fd43)
        m.require(m.cpu.getRegisterAst(m.r.rdi) == obj, "different randomness object")
        m.require(m.cpu.getRegisterAst(m.r.rax) == m.a.concat(handle[8:16][::-1]), "different randomness vtable")
        if m.get("rdx") != 32 or raw[pc:pc+3] != bytes.fromhex("ff5018"):
            raise ValueError("different fill method")
        dst = m.get("rsi")
        seed = [m.arbitrary(dst+i) for i in range(32)]
        # Abstract the successful fill at the symbolic dispatch target. Its
        # concrete NSM implementation is checked separately by entropy.py.
        sp = m.get("rsp")-8
        m.put(sp, 8, pc+3)
        m.setreg("rsp", sp)
        pc = m.ret()
        m.setreg("rax", 255)
        return seed

    reach(0x4f700)
    static_key = draw()
    reach(0x4fbd0)
    m.equal(m.get("rsi"), handle, "public derivation changed providers")
    m.equal(m.get("rdx"), static_key, "wrong static public-key input")
    out = returns(pc, 32)
    public = [m.mem(out+i) for i in range(32)]
    returns(0x65bf0, 159)
    returns(0x1cd60, 32)
    reach(0x65d00)
    m.equal(m.get("rdx"), public, "binding used different public key")
    returns(pc, 161)
    out = returns(0x1cd60, 32)
    binding = [m.mem(out+i) for i in range(32)]

    # Continue under the non-null box precondition. Verify the actual guard
    # before taking this path with a fully symbolic data pointer and vtable.
    reach(0x1cffc)
    if raw[pc:pc+6] != bytes.fromhex("0f84ac000000"):
        raise ValueError("wrong absent-provider branch")
    m.require((m.cpu.getRegisterAst(m.r.zf) == m.a.bv(1,1)) == (obj == m.a.bv(0,64)),
              "wrong provider presence test")
    pc += 6
    reach(0x4fbd0)
    m.equal(m.get("rsi"), handle, "public derivation changed providers")
    m.equal(m.get("rdx"), static_key, "different responder static key")
    out = returns(pc, 32)
    responder_public = [m.mem(out+i) for i in range(32)]

    def hash_pair(left, right):
        reach(0x4f9a0)
        m.equal(m.get("rsi"), handle, "transcript changed providers")
        if (m.get("rcx"), m.get("r9")) != (32, 32):
            raise ValueError("wrong transcript input lengths")
        m.equal(m.get("rdx"), left, "wrong transcript prefix")
        m.equal(m.get("r8"), right, "wrong transcript suffix")
        digest = returns(pc, 32)
        return [m.mem(digest+i) for i in range(32)]

    prologue = hash_pair(protocol, binding)
    transcript = hash_pair(prologue, responder_public)
    reach(0x219f0)
    m.equal(m.get("rdx"), binding, "issuer used different binding")
    m.equal(base+0xb0, handle, "builder changed provider")
    m.require(m.mem(SERVICE+8,8) == m.a.bv(0,64), "builder retained ownership")
    out = m.get("rdi")
    m.put(out, 8, 16384)
    m.put(out+8, 8, FLIGHT+4096)
    for i in range(8):
        m.arbitrary(out+16+i)
    length = m.mem(out+16, 8)
    pc = m.ret()
    reach(0x1b1ed)
    if raw[pc:pc+6] != bytes.fromhex("0f838f000000"):
        raise ValueError("wrong document length branch")
    valid = m.a.land([m.a.bvuge(length,m.a.bv(1,64)), m.a.bvule(length,m.a.bv(16384,64))])
    m.require((m.cpu.getRegisterAst(m.r.cf) == m.a.bv(0,1)) == valid, "wrong document length range")
    pc = 0x1b282
    reach(0x1b16b)
    m.equal(STARTED+0x1b8, public, "offer changed public key")
    m.equal(STARTED+0x1d8, binding, "offer changed binding")
    m.equal(STARTED+24, handle, "start changed provider")

    # native_launch.py separately verifies the worker passes all 640 bytes
    # of this Started value into finish on the accepted first-flight path.
    for name, value in dict(rsp=STACK-0x10000, rsi=STARTED, rdi=STARTED+4096,
                            rdx=FLIGHT, rcx=48, r8=FLIGHT+64).items():
        m.setreg(name, value)
    first = [m.arbitrary(FLIGHT+i) for i in range(48)]
    pc = 0x1ba20
    reach(0x12d00)
    m.equal(m.get("rsi"), handle, "read changed provider")
    read_state = m.get("rdx")
    m.equal(read_state, protocol + transcript, "wrong initial Noise state")
    out = m.get("rdi")
    returns(0x4f9a0, 32)
    reach(0x4f790)
    m.equal(m.get("rdx"), static_key, "first flight used different static key")
    m.equal(m.get("rcx"), first[:32], "first flight used different peer key")
    dh = returns(pc, 33)
    m.put(dh, 1, 1)
    reach(0x12dc4)
    if raw[pc:pc+6] != bytes.fromhex("0f8406090000"):
        raise ValueError("wrong zero-DH refusal branch")
    zero = m.a.land([m.mem(dh+1+i) == m.a.bv(0,8) for i in range(32)])
    m.require((m.cpu.getRegisterAst(m.r.zf) == m.a.bv(1,1)) == zero, "wrong zero-DH test")
    pc += 6
    for _ in range(3):
        returns(0x140d0, 32)
    reach(0x4fa30)
    pc = m.ret()
    m.setreg("rax", 1)
    m.setreg("rdx", 0)  # authenticated empty first-flight payload
    returns(0x4f9a0, 32)
    reach(0x16caa)
    m.require(m.mem(out) == m.a.bv(1,8), "first flight refused")
    m.equal(out+1, first[:32], "changed peer key")
    ephemeral_key = draw()
    reach(0x139e0)
    m.equal(m.get("rdi"), handle, "write changed providers")
    m.equal(m.get("rdx"), ephemeral_key, "second flight used different ephemeral key")
    m.equal(m.get("rcx"), first[:32], "second flight used different peer key")

    # The proved writer leaves the new chaining key and transcript at rsi,
    # and its 48-byte second flight at r8. Split must consume this very state.
    if m.get("rsi") != read_state:
        raise ValueError("writer changed symmetric state")
    updated = [m.arbitrary(m.get("rsi")+i) for i in range(64)]
    second = [m.arbitrary(m.get("r8")+i) for i in range(48)]
    pc = m.ret()
    m.setreg("rax", 1)
    reach(0x14250)
    m.equal(m.get("rsi"), handle, "Split changed providers")
    m.equal(m.get("rdx"), updated, "Split used different chaining state")
    if m.get("ecx") != 0:
        raise ValueError("Split used initiator role")
    key_output = m.get("rdi")
    state = m.get("rdx")
    keys = [m.arbitrary(key_output+i) for i in range(64)]
    for i in range(64):
        m.put(state+i, 1, 0)
    pc = m.ret()
    reach(0x1bb41)
    ready = STARTED+4096
    m.equal(ready, keys, "ready channel changed oriented keys")
    m.equal(ready+128, handle, "ready channel changed providers")
    m.equal(FLIGHT+64, second, "finish returned different second flight")
    m.equal(ready+0x120, [m.a.bv(0,8)]*3, "channel already used or failed")


def check(service):
    raw = service.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if digest != json.loads((HERE/"image-evidence.json").read_bytes())["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured service")
    relocs = subprocess.check_output(["readelf", "-rW", service], text=True)
    for slot, target in (RELOCS | EXTRA).items():
        if not re.search(rf"^0*{slot:x}\s+\w+\s+R_X86_64_RELATIVE\s+{target:x}$", relocs, re.M):
            raise ValueError("different helper relocation")
    handoff(raw)
    controls = []
    for name, offset, before, after, reason in (
        ("substitute_next_primitive_for_rng", 0x1465e, 3, 11, "builder changed provider"),
        ("substitute_hash_for_cipher", 0x14653, 0x30, 0x20, "builder changed provider"),
        ("hash_wrong_protocol_word", 0xb5040, ord("N"), ord("n"), "wrong transcript prefix"),
        ("split_with_wrong_providers", 0x16d84, 0x20, 0x30, "Split changed providers"),
        ("write_wrong_ephemeral_key", 0x16d10, 4, 12, "second flight used different ephemeral key"),
        ("read_wrong_static_key", 0x16c8d, 0xa0, 0xb0, "first flight used different static key"),
    ):
        if raw[offset] != before:
            raise ValueError("changed control origin")
        try:
            handoff(raw[:offset]+bytes([after])+raw[offset+1:])
        except ValueError as exc:
            if str(exc) != reason:
                raise
        else:
            raise ValueError("accepted "+name)
        controls.append(name)
    paths = [Path(__file__)]
    for checker, evidence in (("native_launch.py", "native-launch-evidence.json"),
                              ("entropy.py", "entropy-evidence.json")):
        source, receipt = HERE/checker, HERE/evidence
        replay = json.loads(receipt.read_bytes())
        if replay["service_sha256"] != digest or replay["checker_sha256"] != hashlib.sha256(source.read_bytes()).hexdigest():
            raise ValueError("incompatible evidence from "+checker)
        paths.extend([source, receipt])
    return {"service_sha256":digest, "inputs_sha256":{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
            "provider_bytes":64, "ready_key_bytes":64, "ready_flags":[0,0,0], "accepted_document_lengths":[1,16384], "first_flight_length":48,
            "static_keypair":"0x4f700", "shared_fill_call":"0x4fd43", "second_flight_writer":"0x139e0",
            "rejected_changes":controls}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service", type=Path)
    print(json.dumps(check(cli.parse_args().service), indent=2, sort_keys=True))
