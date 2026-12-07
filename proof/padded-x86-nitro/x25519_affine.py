"""Check the measured Montgomery ladder's affine conversion and field encoding."""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

from chacha_block import HERE, OUTPUT, STACK, equal
from decrypt_decision import RETURN, run
from noise_split import KEY, start
from sha256_digest import store, word
from snow_sha256 import returned
from x25519_adapter import FRAME, LADDER

SQUARE, MUL, ENCODE = 0x58250, 0x59cf0, 0x58480
PRIME = (1 << 255) - 19
SLOTS = {0x9b1460: SQUARE, 0x9b1dd0: ENCODE}


def field(m, address, fresh=False):
    return [word(m, address+8*i, 8) if fresh else m.mem(address+8*i, 8) for i in range(5)]


def fresh_field(m,address,bounded,bits_by_limb=(51,52,51,51,51)):
    if not bounded:
        return field(m,address,True)
    limbs = []
    for i in range(5):
        bits = bits_by_limb[i]
        limb = m.a.zx(64-bits,m.a.variable(m.cpu.newSymbolicVariable(bits)))
        store(m,address+8*i,limb)
        limbs.append(limb)
    return limbs


def affine(raw, bounded=False):
    m, saved = start(raw)
    for slot, target in SLOTS.items():
        m.put(slot, 8, target)
    for address in range(FRAME-0x350, STACK, 8):
        word(m, address, 8)
    run(m,LADDER,0x5ba59,((LADDER,0x5ba59),),((FRAME,STACK),))
    if m.get("rsp") != FRAME:
        raise ValueError("ladder frame layout")
    x = fresh_field(m,FRAME+0x10,bounded,(54,)*5)
    denominator = fresh_field(m,FRAME+0x38,bounded,(54,)*5)
    pc = 0x5bf52
    regions = ((pc, 0x5bfe0), (0x58060, 0x5824c))
    stores = ((FRAME-0x350, FRAME), (FRAME+0x178, FRAME+0x218))
    check_conversion(m,saved,x,denominator,pc,regions,stores,bounded)


def check_conversion(m,saved,x,denominator,pc,regions,stores,bounded):
    powers = {1: denominator}
    def operation(target, left, right):
        nonlocal pc
        run(m, pc, target, regions, stores)
        equal(m, field(m,m.get("rsi")), left, "field left operand")
        if target == SQUARE:
            if m.get("edx") != right:
                raise ValueError("inversion squaring count")
        else:
            equal(m, field(m,m.get("rdx")), right, "field right operand")
        dest = m.get("rdi")
        if not any(lo <= dest <= hi-40 for lo, hi in stores):
            raise ValueError("field output escapes scratch space")
        if bounded:
            buffers = [dest,m.get("rsi")]
            if target==MUL:
                buffers.append(m.get("rdx"))
            buffers.sort()
            if (buffers[0]<m.get("rsp")+8 or buffers[-1]+40>STACK
                    or any(y-x<40 for x,y in zip(buffers,buffers[1:]))):
                raise ValueError("overlapping field buffers or call frame")
            for address in buffers:
                if address!=dest:
                    equal(m,[m.a.extract(63,54,v) for v in field(m,address)],
                          [m.a.bv(0,10)]*5,"field input bound")
            size = 0x140 if target==MUL else 0x60
            for address in range(m.get("rsp")-size,m.get("rsp"),8):
                word(m,address,8)
        result = fresh_field(m,dest,bounded)
        pc = m.ret()
        return result

    def square(exponent, count):
        powers[exponent << count] = operation(SQUARE, powers[exponent], count)

    def multiply(first, second):
        powers[first+second] = operation(MUL, powers[first], powers[second])

    square(1,1)
    square(2,1)
    square(4,1)
    multiply(1,8)
    multiply(2,9)
    square(11,1)
    multiply(9,22)
    for length, count in ((5,5),(10,10),(20,20),(40,10),(50,50),(100,100),(200,50)):
        prefix = (1 << length)-1
        square(prefix,count)
        multiply(prefix << count, (1 << count)-1)
    square((1 << 250)-1,5)
    multiply(((1 << 250)-1) << 5,11)
    coordinate = operation(MUL, x, powers[PRIME-2])
    run(m, pc, ENCODE, regions, stores)
    equal(m, field(m,m.get("rsi")), coordinate, "encoded affine coordinate")
    if m.get("rdi") != OUTPUT:
        raise ValueError("affine output address")
    run(m,m.ret(),RETURN,regions,stores)
    if m.get("rax") != OUTPUT:
        raise ValueError("affine return pointer")
    returned(m,saved)


def encode(raw):
    m,saved = start(raw)
    a = m.a
    limbs = field(m,KEY,True)
    m.setreg("rsi",KEY)
    run(m,ENCODE,RETURN,((ENCODE,0x5869e),),((STACK-24,STACK),(OUTPUT,OUTPUT+32)))
    packed = m.mem(OUTPUT,32)
    # In base 2^51, moving each limb's high bits into the next limb
    # preserves the integer except at the top, where 2^255 = 19 mod p.
    mask = (1 << 51)-1
    high = [a.bvlshr(v,a.bv(51,64)) for v in limbs]
    folded = [(v & mask) + (19*high[4] if i==0 else high[i-1]) for i,v in enumerate(limbs)]
    # With B=2^51 and folded value F < 2p, the carry out of F+19
    # is exactly the indicator F >= p. Each local sum fits 64 bits.
    carry = a.bv(19,64)
    for limb in folded:
        carry = a.bvlshr(limb+carry,a.bv(51,64))
    # The low 255 bits of F+19*carry represent F-p*carry.
    carry = carry * 19
    digits = []
    for limb in folded:
        total = limb+carry
        digits.append(a.extract(50,0,total))
        carry = a.bvlshr(total,a.bv(51,64))
    equal(m,[packed],[a.zx(1,a.concat(list(reversed(digits))))],"canonical field encoding")
    returned(m,saved)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    service = parser.parse_args().service
    raw = service.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    parent = HERE/"x25519-adapter-evidence.json"
    if digest != json.loads(parent.read_bytes())["service_sha256"]:
        raise ValueError("different measured service")
    relocs = subprocess.check_output(["readelf","-rW",service],text=True)
    for slot,target in SLOTS.items():
        if not re.search(rf"^0*{slot:x}\s+\w+\s+R_X86_64_RELATIVE\s+{target:x}$",relocs,re.M):
            raise ValueError("different field relocation")
    affine(raw)
    encode(raw)
    rejected = []
    for address,checker,label in ((0x58117,affine,"inversion squaring count"),
                                  (0x58694,encode,"canonical field encoding")):
        changed = bytearray(raw)
        changed[address] ^= 1
        try:
            checker(bytes(changed))
        except ValueError as exc:
            if not str(exc).startswith(label):
                raise
        else:
            raise ValueError("accepted altered affine conversion")
        rejected.append(hex(address))
    sources = ("x25519_affine.py","x25519_adapter.py",parent.name,"chacha_block.py","chacha_bulk.py",
               "decrypt_decision.py","noise_split.py","sha256_digest.py","snow_sha256.py","entropy.py")
    print(json.dumps(dict(service_sha256=digest,inversion_exponent=str(PRIME-2),
                          rejected_mutations=rejected,inputs_sha256={
                              s:hashlib.sha256((HERE/s).read_bytes()).hexdigest() for s in sources}),indent=2))
