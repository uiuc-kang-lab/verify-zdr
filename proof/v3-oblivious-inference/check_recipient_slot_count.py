"""Symbolically replay the enrolled validator and its inlined private fixture comparison."""
import argparse
from copy import copy
import hashlib
import json
import re
from pathlib import Path
import sys

PRIOR = Path(__file__).resolve().parents[1] / "padded-x86-nitro"
sys.path.insert(0, str(PRIOR))
from chacha_block import Machine, STACK, STATE, OUTPUT
from decrypt_decision import step
from native_poly1305 import Image
from triton import MemoryAccess, SOLVER_STATE

ORIGINAL = "a6366dc7d2e4ee5cd77f5f412210fb5305fbe6ff235a36525cc55d39c18c40b6"
REDUCED = "f283502893eaf3073a21eb1089b4b47d5cfe2c04ffeace2e8c0fa4ca24eece9b"
SERVICE_BOUND = "89935e03c12bb3f9865f69bbe6b4badb8bc6beecdfb991fe0cc936e92795db62"
VALIDATE = {ORIGINAL: 0x1ad6e0, REDUCED: 0x1ad700, SERVICE_BOUND: 0x1b01a0}
ENTRY = {ORIGINAL: 0x1a5c10, REDUCED: 0x1a5c10, SERVICE_BOUND: 0x1a6570}
END = 0x60000000
SLOTS = 4480


def machine(image, addr, end):
    m = Machine(bytes(addr) + image.load(addr, end-addr, 5) + bytes(15))
    for typ, mode, offset, base, _, size, _, _ in image.loads:
        if typ == 1 and mode == 4:
            m.cpu.setConcreteMemoryAreaValue(base, image.data[offset:offset+size])
    m.setreg("rsp", STACK)
    m.put(STACK, 8, END)
    return m


def private_slots(m):
    # Keep all bytes independent, including lengths, clocks, masks and padding.
    for offset in range(0, SLOTS, 64):
        m.cpu.symbolizeMemory(MemoryAccess(STATE+offset, 64))


def validate(image, base, counts):
    end = base + image.sizes[base]
    m = machine(image, base, end)
    private_slots(m)
    m.setreg("rdi", STATE)
    m.setreg("rsi", int(counts))
    stack = ((STACK-512, STACK),)
    pc = base
    steps = 0
    decision = base + 0x5fe
    while pc != decision:
        if not base <= pc < end or steps > 50000:
            raise ValueError("validator escapes before its validity decision")
        pc = step(m, pc, stack)
        steps += 1
    if not m.cpu.getRegisterAst(m.r.zf).isSymbolized():
        raise ValueError("final decision lost the protected validity bit")
    # Explore the valid continuation. The test instruction just before this
    # cut examined the aggregate, so JE transfers to the error path on zero.
    m.setreg("zf", 0)
    accepted = step(m, pc, stack)
    if accepted != base + 0x600:
        raise ValueError("different accepted validator edge")
    total = steps + 1
    while accepted != END:
        if not base + 0x600 <= accepted < base + 0x611 or total - steps > 20:
            raise ValueError("invalid validator success continuation")
        accepted = step(m, accepted, stack)
        total += 1
    if m.get("rax") != 0:
        raise ValueError("unexpected validator success result")
    m.setreg("zf", 1)
    if step(m, pc, stack) != base + 0x611:
        raise ValueError("different rejected validator edge")
    return {"through_validity_branch":steps+1, "accepted_including_ret":total}


def prove(m, actual, expected):
    predicate = m.a.distinct(actual, expected)
    _, status, _ = m.cpu.getModel(predicate, status=True, timeout=10000)
    if status != SOLVER_STATE.UNSAT:
        raise ValueError(f"fixture decision differs or proof inconclusive: {status}")


def handler(image, pin, selector):
    base = ENTRY[pin]
    m = machine(image, base, base + image.sizes[base])
    private_slots(m)
    ptr, flag, out = OUTPUT, OUTPUT+0x20, OUTPUT+0x40
    m.put(ptr, 8, ptr+0x10)
    m.put(ptr+8, 8, flag)
    m.put(ptr+0x10, 1, selector)
    for reg, value in (("rdi",ptr),("rsi",STATE),("rdx",SLOTS),("rcx",out),("r8",1)):
        m.setreg(reg,value)
    got, = [slot for slot, target in image.relative.items() if target == VALIDATE[pin]]
    m.put(got,8,image.relative[got])
    stores = ((STACK-512, STACK), (ptr,ptr+16), (flag,flag+1), (out,out+1))
    prefix = b"2 +" if selector == 0 else bytes(3)
    fields = [(1088+2240,8,0),(1088+3360,8,0),(0,1,prefix[0]),(1120,1,prefix[1]),
              (1121,1,prefix[2]),(1088,8,int(selector==0)),(1088+1120,8,2*int(selector==0))]
    checks = [m.mem(STATE+i,n) == m.a.bv(v,n*8) for i,n,v in fields]
    if pin == ORIGINAL:
        # First branch tests two zero lengths with one OR.
        predicates = [m.a.land(checks[:2]), *checks[2:]]
        decisions = dict(zip((0xa8,0xad,0xb6,0xbf,0xc8,0xd1),predicates))
    else:
        decisions = {0xe9:m.a.land(checks)}
    error = base + (0xe2 if pin == ORIGINAL else 0xeb)
    pc, count = base, 0
    mismatch = []
    validated = False
    while pc != END:
        if not base <= pc < base + image.sizes[base] or count > 200:
            raise ValueError("escaped callback")
        count += 1
        if pc == base+0x43:
            target = step(m,pc,stores)
            if (target,m.get("rdi"),m.get("rsi")) != (VALIDATE[pin],STATE,0):
                raise ValueError("invalid nested validator or occupancy option")
            pc = m.ret()
            m.setreg("rax",0)
            validated = True
        elif pc-base in decisions:
            if not validated:
                raise ValueError("fixture comparison before successful validation")
            actual = step(m,pc,stores,branch=True)
            good = base+0x142 if pin != ORIGINAL else pc+2
            expected = m.a.ite(decisions[pc-base],m.a.bv(good,64),m.a.bv(error,64))
            prove(m,actual,expected)
            mismatch.append(count)
            pc = good
        else:
            pc = step(m,pc,stores)
    if (len(mismatch)!=len(decisions) or m.get("rax") != 0 or m.get("rdx")!=1 or
            m.fixed(m.mem(flag))!=1 or m.fixed(m.mem(out))!=1):
        raise ValueError("invalid fixture acceptance or ACK")
    return {"accepted_callback_excluding_validator":count, "mismatch_entries_excluding_validator":mismatch}


def substitute(image, address, expected, replacement):
    offset = image.offset(address, len(expected), 5)
    if len(expected) != len(replacement) or image.data[offset:offset+len(expected)] != expected:
        raise ValueError("negative control differs from its reviewed instruction")
    changed = copy(image)
    changed.data = image.data[:offset] + replacement + image.data[offset+len(expected):]
    return changed


def negative_controls(image, pin):
    # Replace the public 16-byte loop offset with the private accumulated
    # answer cursor. Both cases remain bounded on ordinary 0..1024 inputs.
    # The second proof must nonetheless distinguish their address traces.
    bad_address = substitute(image, VALIDATE[pin]+0x448, bytes.fromhex("f30f6f0407"),bytes.fromhex("f30f6f0417"))
    # Compare the second slot's byte 1 twice and omit its byte 0.
    displacement = ENTRY[pin]+(0xb2 if pin==ORIGINAL else 0xae)
    bad_fixture = substitute(image,displacement,bytes.fromhex("60040000"),bytes.fromhex("61040000"))
    for run, diagnostic in (
        (lambda: validate(bad_address,VALIDATE[pin],False),"data-dependent address or control flow"),
        (lambda: handler(bad_fixture,pin,0),"fixture decision differs"),
    ):
        try:
            run()
        except ValueError as exc:
            if diagnostic not in str(exc):
                raise
        else:
            raise ValueError("native negative control escaped detection")


def check(binary):
    pin = hashlib.sha256(binary.read_bytes()).hexdigest()
    if pin not in VALIDATE:
        raise ValueError("unenrolled recipient executable")
    image = Image(binary)
    validator = {mode:validate(image,VALIDATE[pin],enabled) for mode,enabled in
                 (("ordinary",False),("occupancy_probe",True))}
    fixtures = {name:handler(image,pin,selector) for selector,name in enumerate(("admitted","refused"))}
    for row in fixtures.values():
        row["accepted_including_validator"] = row["accepted_callback_excluding_validator"] + validator["ordinary"]["accepted_including_ret"]
    expected = (60,63) if pin==ORIGINAL else (64,67)
    if (validator["ordinary"]["accepted_including_ret"]!=27766 or
            validator["occupancy_probe"]["accepted_including_ret"]!=27866 or
            tuple(r["accepted_callback_excluding_validator"] for r in fixtures.values())!=expected):
        raise ValueError("native counts differ from the published ledger")
    if pin != ORIGINAL:
        model = Path(__file__).with_name("recipient_callback_count.rs").read_text()
        constants = {name:int(value.replace("_","")) for name,value in re.findall(
            r"pub const (\w+):u64=([\d_]+);",model)}
        verified = {"VALIDATOR":validator["ordinary"]["accepted_including_ret"]}
        for name, fixture in (("ARITHMETIC","admitted"),("OVERLENGTH","refused")):
            verified[name] = fixtures[fixture]["accepted_including_validator"]
            verified[name+"_OUTER"] = fixtures[fixture]["accepted_callback_excluding_validator"]
        if constants != verified:
            raise ValueError("Verus window costs differ from the recipient executable")
    negative_controls(image,pin)
    return dict(executable_sha256=pin,validator=validator,fixtures=fixtures,negative_controls=2)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary",type=Path)
    print(json.dumps(check(cli.parse_args().binary),indent=2))
