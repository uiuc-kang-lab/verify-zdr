"""Instantiate the empty Snow tag theorem on the worker stack and follow the original Noise reader RET."""
from types import FunctionType

import first_flight_responder_tag as incoming
from first_flight_responder import HASH, READ, READER_OFFSETS
from responder_owner_machine import CIPHER_SET, DECRYPT

# Offsets in the actual worker frame, with W denoting the SP after its allocation.
SNOW_STACK = -4544
READER_SP = SNOW_STACK + 1056
READER_RETURN = 0xB08AB8
SNOW_RETURN = 0xB069AC
SNOW_IMAGES = [(0xb41eac,1156), (0xb446c0,964), (0xb45060,292), (0xb451bc,8),
               (0xb45184,56), (0xb451c4,292), (0xb46528,20), (0xb43d40,264),
               (0xb44cd4,908), (0xb44358,872)]


class Verdict(incoming.Reader):
    def __init__(self, image, stack_bytes, sp_offset):
        # Add 1 KiB at the low end, keeping all worker-relative offsets fixed,
        # so the memory domain includes the 1056 bytes used by Snow.
        super().__init__(image, stack_bytes + 1024, sp_offset + 1024)
        self.values = {}
        self.at_reader = None

    def start(self, pc):
        if pc == READ and self.at_reader is None:
            self.at_reader = {f"x{i}": self.word(f"x{i}") for i in range(19, 30)}
        return super().start(pc)

    def arbitrary(self, name, size):
        data = super().arbitrary(name, size)
        self.values[name] = data
        return data


def physical_requirements(s, offset_delta=0):
    w = s.sp
    addr = lambda n: w + s.bv(n % (1 << 64))
    base = addr(SNOW_STACK + offset_delta)
    out, state, packet, adapter = (addr(READER_OFFSETS[k]) for k in ("x0","x2","x4","x1"))
    cipher = s.word("x0")
    p = lambda n: base + s.bv(n)
    s.add("Snow entry", s.word("pc"), DECRYPT)
    s.add("Snow stack", s.word("sp"), p(1056))
    s.add("working frame is aligned", base & s.bv(15), 0)
    s.args("physical Snow call", cipher, 0, p(1216), 32, packet+s.bv(32), 16, p(1599), 0)
    for reg, val in {"x8":p(1408), "x19":out, "x20":state, "x21":packet, "x22":adapter,
                     "x23":cipher, "x28":CIPHER_SET, "x29":p(1616), "x30":SNOW_RETURN}.items():
        s.add("linked tag decision " + reg, s.word(reg), val)
    s.bytes_at("saved reader LR", p(1624), READER_RETURN.to_bytes(8,"little"))
    s.bytes_at("entry installed key", cipher, s.values["second_expand_"])
    s.bytes_at("entry transcript", p(1216), s.values["mixed_transcript_"])
    s.bytes_at("entry tag", packet+s.bv(32), s.values["received_body_"][32:])
    s.bytes_at("entry original state", state, s.values["previous_chain_"] + s.values["previous_transcript_"])

    # Exact nonoverlap products from snow_decrypt_layout and
    # CANDIDATE_NOISE_READER_TAG_DECISION. The destination has length zero.
    lower, limit = s.stack.pointer, s.stack.pointer+s.bv(s.stack.size)
    storage = s.a.land([s.a.bvule(lower,base), s.a.bvuge(base+s.bv(1712),base),
                        s.a.bvule(base+s.bv(1712),limit)])
    s.add("available full kernel stack frame", s.a.ite(storage,s.bv(1,1),s.bv(0,1)),1)
    pairs = []
    def disjoint(left, right):
        for a, n in left:
            for b, m in right:
                if n and m:
                    safe = s.a.lor([s.a.bvule(a+s.bv(n), b), s.a.bvule(b+s.bv(m), a)])
                    s.add("nonoverlapping live Snow regions", s.a.ite(safe, s.bv(1,1), s.bv(0,1)), 1)
                pairs.append((n,m))
    fixed = lambda items: [(s.bv(x),n) for x,n in items]
    disjoint([(base,1056),(p(1408),16)], fixed(SNOW_IMAGES))
    disjoint([(base,1056)], [(p(1216),32),(packet+s.bv(32),16),(p(1599),0),(p(1408),16)])
    disjoint([(p(1408),16)], [(p(1599),0)])
    disjoint([(base,1056)], [(cipher,32)] + fixed([(0xb44118,576),(0xb452e8,96),(0xb8d220,188),(0x2002f0,16)]))
    disjoint([(base,1712),(cipher,32),(out,33)], fixed([(READ,2136),(CIPHER_SET,12),(0x202d38,16),(0x202d48,16)])
             + [(state,64),(packet,48)])
    disjoint([(base,1712)], [(cipher,32),(out,33)])
    disjoint([(cipher,32)], [(out,33)])
    return cipher,out,state,packet,p(1408),len(pairs)


def reader(image, matched, lower, offset_delta=0):
    machines = []
    def capture(*args, **kwargs):
        machine = Verdict(*args, **kwargs)
        machines.append(machine)
        return machine
    # Run the frozen positive prefix itself with our instrumented interpreter.
    # This private environment keeps the original module available to other callers.
    original = incoming.tag_route
    prefix = FunctionType(original.__code__, dict(original.__globals__, Reader=capture), original.__name__)
    proved = prefix(image, "nonzero")
    for k in ("instructions","address_and_instruction_sha256"):
        if proved[k] != lower[k]:
            raise ValueError("different responder input handoff")
    s, = machines
    cipher,out,state,packet,result,pairs = physical_requirements(s, offset_delta)
    mixes = s.values
    saved = {f"x{i}": s.word(f"x{i}") for i in range(19,30)}
    # Instantiate the conditional postcondition of CANDIDATE_SNOW_DECRYPT_ABI_MATCH:
    # 'matched' is the equality snow_handshake_tag(k,0,lo,hi) = received_tag.
    # Clobber the entire result object and caller-saved registers before installing
    # only the documented live fields. Memory below the call SP becomes dead.
    # Prove both continuations for an arbitrary reference 128-bit value.
    # The checked HOL statement specializes that value to the RFC 8439 tag
    # of precisely these key, nonce and AD bytes.
    presented = mixes["received_body_"][32:]
    expected = [s.symbol(f"reference_tag_{i}", b.evaluate() ^ int(not matched and i == 0), 8)
                for i,b in enumerate(presented)]
    equal = s.a.land([s.a.equal(a,b) for a,b in zip(expected,presented,strict=True)])
    s.domain.append(equal if matched else s.a.lnot(equal))
    s.ordinary("empty Snow public ABI", SNOW_RETURN)
    prior = s.arbitrary("unspecified_result_",16)
    s.write(result, [s.a.ite(equal,s.bv(0,8),s.bv(1,8)),s.a.ite(equal,prior[1],s.bv(6,8))]
            + prior[2:8] + [s.a.ite(equal,s.bv(0,8),b) for b in prior[8:]])
    for reg,val in saved.items():
        s.add("Snow preserves " + reg, s.word(reg), val)
    s.until(CIPHER_SET)
    s.args("retire installed receive key",cipher,0x202d38)
    s.until(0xB069BC)
    s.bytes_at("both verdicts retire every key byte",cipher,[0]*32)
    decided = s.until(0xB06AE4,0xB069C4)
    if decided != (0xB06AE4 if matched else 0xB069C4):
        raise ValueError("native branch disagrees with tag equality")
    if matched:
        s.until(HASH)
        s.args("commit exactly the received tag", s.sp+s.bv(READER_OFFSETS["x1"] % (1<<64)),
               s.sp+s.bv((READER_SP+160) % (1<<64)),32,packet+s.bv(32),16)
        s.bytes_at("commit prior transcript digest",s.word("x1"),mixes["mixed_transcript_"])
        s.bytes_at("commit original tag",s.word("x3"),mixes["received_body_"][32:])
        target = s.word("x8")
        next_hash = s.arbitrary("updated_transcript_",32)
        s.ordinary("commit transcript hash",0xB06B14)
        s.write(target,next_hash)
    s.until(READER_RETURN)
    s.bytes_at("published reader option",out,[int(matched)])
    if matched:
        s.bytes_at("returned original peer",out+s.bv(1),mixes["received_body_"][:32])
        s.bytes_at("committed chaining state",state,mixes["first_expand_"] + next_hash)
    else:
        s.bytes_at("unchanged rejected state",state,mixes["previous_chain_"] + mixes["previous_transcript_"])
    s.bytes_at("unchanged received frame",packet,mixes["received_body_"])
    s.bytes_at("retired key on reader return",cipher,[0]*32)
    s.add("restored outer SP",s.word("sp"),s.sp+s.bv(READER_OFFSETS["sp"] % (1<<64)))
    for name,val in s.at_reader.items():
        s.add("reader restores " + name, s.word(name), val)
    return s.result() | {"geometry_pairs":pairs}
