"""Exact byte movement in the two frozen RNG consumers' result cutpoints."""
from transition import signed, word


def outcome(image, pc, status):
    move, bics, beq = [word(image, pc+4*i) for i in range(3)]
    if move & ~0x001fffe0 != 0x52800008 or bics != 0x6a20011f or beq & 0xff00001f != 0x54000000:
        raise ValueError("unsupported W8 result mask, BICS or branch")
    mask = (move >> 5) & 0xffff
    return pc+8+4*signed((beq>>5) & 0x7ffff,19) if not (mask & ~status) else pc+12


def copy_cut(image, pc, end, gpr, result_size):
    """Execute pair/SIMD/scalar memory moves on distinguished symbolic bytes.

    The incoming owner result and stack are disjoint. Untouched owner bytes
    have distinct labels. Architectural little-endian lane order is explicit.
    """
    stack = [("sample",i) for i in range(32)]
    result = [("initial",i) for i in range(result_size)]
    areas = {"stack":stack, "result":result}
    vec = {}
    reg = dict(gpr)

    def access(rn, offset, length):
        area = areas[reg[rn]]
        if offset < 0 or offset+length > len(area):
            raise ValueError("out-of-range symbolic memory access")
        return area, slice(offset,offset+length)

    def scalar_bytes(r):
        v = reg[r] if r != 31 else 0
        if isinstance(v,int):
            return list(v.to_bytes(8,"little"))
        return [(v,i) for i in range(8)]

    for pos in range(pc, end, 4):
        w = word(image,pos)
        rt, rn, rt2 = w&31, (w>>5)&31, (w>>10)&31
        cls = w & 0xffc00000
        if cls in (0xad400000,0xad000000,0xa9000000):
            size = 8 if cls==0xa9000000 else 16
            base = size*signed((w>>15)&127,7)
            for i,r in enumerate((rt,rt2)):
                area,where = access(rn,base+i*size,size)
                if cls==0xad400000:
                    vec[r] = area[where]
                else:
                    area[where] = scalar_bytes(r) if size==8 else vec[r]
        elif w & 0xffe00c00 == 0x3c800000: # STUR Qt, [Xn,#simm9]
            area,where = access(rn,signed((w>>12)&0x1ff,9),16)
            area[where] = vec[rt]
        elif cls==0x39000000: # STRB Wt, [Xn,#imm12]
            area,where = access(rn,(w>>10)&4095,1)
            area[where] = scalar_bytes(rt)[:1]
        elif w & 0xffe00000==0x52800000: # MOVZ Wd,#imm16,LSL #0
            reg[rt] = (w>>5)&65535
        else:
            raise ValueError(f"unsupported consumer instruction {w:#x} at {pos:#x}")
    return stack,result


def verify(challenge, secret):
    tape=[("sample",i) for i in range(32)]
    if (outcome(challenge,0x5133a8,255), outcome(challenge,0x5133a8,7)) != (0x513430,0x5133b4):
        raise ValueError("wrong challenge status routing")
    if (outcome(secret,0x513b18,255), outcome(secret,0x513b18,7)) != (0x513bb8,0x513b24):
        raise ValueError("wrong ephemeral status routing")
    _,returned=copy_cut(challenge,0x513454,0x513460,{31:"stack",21:"result",19:"object",20:"vtable"},48)
    if returned[16:48]!=tape:
        raise ValueError("challenge differs from the successful callback bytes")
    _,returned=copy_cut(secret,0x513bb8,0x513bcc,{31:"stack",19:"result"},33)
    if returned!=[1]+tape:
        raise ValueError("ephemeral secret differs from the successful callback bytes")
    cleared,returned=copy_cut(secret,0x513b24,0x513ba8,{31:"stack",19:"result"},33)
    if cleared!=[0]*32 or returned!=[0]+[("initial",i) for i in range(1,33)]:
        raise ValueError("ephemeral failure returned data or missed a scratch byte")
