"""Execute linked AArch64 cutpoints and check every feasible path with two SMT solvers."""

import hashlib
from pathlib import Path
import sys
from triton import EXCEPTION, Instruction, MemoryAccess

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "client-approval"))
from approval import Approval  # noqa: E402

MAX = 12262
HEADER = 176
ENCODE = 0xB4C2DC
VECTOR = 0xB4C5B8
SCALAR = 0xB4C5D0
EPILOGUE = 0xB4C5F4


class Wire(Approval):
    def __init__(self, image, stack_bytes=8192, sp_offset=512):
        self.stack_bytes = stack_bytes
        self.native_stores = []
        super().__init__(image)
        self.sp = self.stack.pointer + self.bv(sp_offset)
        self.reg(self.r.sp, self.sp)

    def region(self, name, witness, size, writable=True):
        # Represent only the live callee stack. In particular, the descriptor
        # passed to offer::encode and the prefix passed to write_all really
        # reside above their respective entry SPs in the worker's frame.
        extent = self.stack_bytes if name == "caller_stack" else size
        return super().region(name, witness, extent, writable)

    def start(self, pc):
        self.reg(self.r.pc, self.bv(pc))

    def put(self, **regs):
        for name, value in regs.items():
            self.reg(
                getattr(self.r, name),
                self.bv(value) if isinstance(value, int) else value,
            )

    def length(self, low=1, high=MAX, witness=4396):
        n = self.symbol("evidence_length", witness)
        self.domain.extend(
            [self.a.bvuge(n, self.bv(low)), self.a.bvule(n, self.bv(high))]
        )
        return n

    def ins(self):
        pc = self.word("pc").evaluate()
        self.steps.append(pc)
        self.add("instruction address", self.word("pc"), pc)
        inst = Instruction(pc, self.static(pc, 4, 5))
        # Triton rc4 loses the false-condition flags on CCMP and has no
        # CCMN implementation here. Decode the bound operands explicitly and
        # apply the Arm AddWithCarry rule, or the literal NZCV when false.
        compares = {
            0xB4C2F8: ("ccmp x1, x8, #0, lo", "x1", "x8", "lo"),
            0x382B84: ("ccmp x26, x27, #0, hs", "x26", "x27", "hs"),
            0x52448C: ("ccmp w9, w10, #0, eq", "w9", "w10", "eq"),
            0xB8DEF4: ("ccmn x0, #4, #0, ne", "x0", 4, "ne"),
            0x56D824: ("ccmn x0, #4, #0, ne", "x0", 4, "ne"),
        }
        if pc in compares:
            name, reg, rhs, cc = compares[pc]
            self.t.disassembly(inst)
            if inst.getDisassembly() != name:
                raise ValueError("unexpected conditional compare")
            left = self.word(reg)
            bits = left.getBitvectorSize()
            add = isinstance(rhs, int)
            right = self.bv(rhs, bits) if add else self.word(rhs)
            result = left + right if add else left - right

            def sign(a):
                return self.a.extract(bits - 1, bits - 1, a)

            false, true = self.bv(0, 1), self.bv(1, 1)

            def bit(p):
                return self.a.ite(p, true, false)

            cond = self.a.equal(
                self.word("c" if cc in ("lo", "hs") else "z"),
                self.bv(int(cc in ("hs", "eq")), 1),
            )
            nzcv = [
                sign(result),
                bit(self.a.equal(result, self.bv(0, bits))),
                bit(self.a.bvult(result, left) if add else self.a.bvuge(left, right)),
                sign((~(left ^ right) if add else left ^ right) & (left ^ result)),
            ]
            for flag, v in zip(("n", "z", "c", "v"), nzcv):
                self.reg(getattr(self.r, flag), self.a.ite(cond, v, false))
            self.start(pc + 4)
        elif (
            self.t.processing(inst) != EXCEPTION.NO_FAULT
            or inst.getUndefinedRegisters()
        ):
            raise ValueError(str(inst))
        return inst

    def until(self, *ends, limit=1500):
        for _ in range(limit):
            pc = self.word("pc").evaluate()
            if pc in ends:
                self.add("physical cutpoint", self.word("pc"), pc)
                return pc
            inst = self.ins()
            for m, _ in inst.getLoadAccess():
                self.access(m, False)
                if not all(
                    i in self.initialized
                    for i in range(m.getAddress(), m.getAddress() + m.getSize())
                ):
                    raise ValueError(f"uninitialized read at {pc:#x}")
            for m, _ in inst.getStoreAccess():
                self.native_stores.append((m.getAddress(), m.getSize()))
                self.access(m, True)
                self.initialized.update(
                    range(m.getAddress(), m.getAddress() + m.getSize())
                )
        raise ValueError("missing cutpoint")

    def result(self):
        if not all(q.evaluate() for q in self.domain):
            raise ValueError("invalid domain witness")
        digest = hashlib.sha256()
        for pc in self.steps:
            digest.update(pc.to_bytes(8, "little") + self.static(pc, 4, 5))
        return {
            "instructions": len(self.steps),
            "address_and_instruction_sha256": digest.hexdigest(),
            "obligations": len(self.claims),
            "unsat_batches": self.prove_conditions(),
        }


def header(image, low, high):
    """The original encoder's fixed header, bounds, and exact first loop state."""
    s = Wire(image, stack_bytes=32, sp_offset=32)
    n = s.length(low, high, high)
    doc = s.symbol("doc", 0x63000000)
    out = s.place("out_header", HEADER, True)
    arg = s.place("offer_descriptor", 184)
    fields = s.arbitrary("key_and_deployment", 160)
    limits = s.symbol("packed_native_limits", (61440 << 32) + 16392)
    s.words(arg, doc, n)
    s.write(arg + s.bv(16), fields)
    s.words(arg + s.bv(176), limits)
    s.put(x0=out, x1=n + s.bv(HEADER), x2=arg)
    bank = {k: s.word(k) for k in ("sp", *(f"x{i}" for i in range(19, 31)))}
    s.start(ENCODE)
    if low == 0:
        s.until(0xB4C600)
        s.ins()
        s.add("encoder RET target", s.word("pc"), bank["x30"])
        s.add("empty document refused", s.word("x0"), 0)
    else:
        target = VECTOR if low > 16 else SCALAR
        s.until(target)
        expected = (
            list(b"ZTO1")
            + fields
            + s.be(s.a.extract(31, 0, limits), 4)
            + s.be(s.a.extract(63, 32, limits), 4)
            + s.be(n, 4)
        )
        s.bytes_at("complete wire header", out, expected)
        for key, value in {
            "x0": out,
            "x1": n + s.bv(HEADER),
            "x8": 1,
            "x10": doc,
        }.items():
            s.add("copy invariant " + key, s.word(key), value)
        if target == VECTOR:
            count = (n - s.bv(1)) & s.bv(2**64 - 16)
            for key, val in {
                "x9": count,
                "x11": n,
                "x12": out + s.bv(HEADER),
                "x13": doc,
                "x14": count,
            }.items():
                s.add("vector base " + key, s.word(key), val)
        else:
            s.add("scalar initial offset", s.word("x9"), HEADER)
            s.add("scalar length complement", s.word("x11"), -n)
        # Check the physical epilogue against the untouched saved slots.
        s.start(EPILOGUE)
        s.until(0xB4C600)
        s.ins()
        s.add("encoder RET target", s.word("pc"), bank["x30"])
        s.add("successful encoder return", s.word("x0"), 1)
    for k, origin in bank.items():
        s.add("encoder restores " + k, s.word(k), origin)
    return s.result()


def copy_step(image, vector):
    """One universally quantified native iteration. All native memory transfers
    must be the indicated load and store, of the same arbitrary byte(s).
    """
    s = Wire(image)
    width = 16 if vector else 1
    n = s.length(17 if vector else 1, MAX, 123)
    src, dst = s.symbol("document", 0x62000000), s.symbol("encoded_offer", 0x65000000)
    count = (n - s.bv(1)) & s.bv(2**64 - 16)
    j = s.symbol("copied", 16 if vector else 114)
    if vector:
        s.domain.extend([s.a.bvult(j, count), s.a.equal(j & s.bv(15), s.bv(0))])
        s.put(x9=count, x11=n, x12=dst + s.bv(HEADER) + j, x13=src + j, x14=count - j)
        begin, final = VECTOR, VECTOR + 12
    else:
        s.domain.extend([s.a.bvuge(j, count), s.a.bvult(j, n)])
        s.put(x9=s.bv(HEADER) + j, x11=-n)
        begin, final = SCALAR, 0xB4C5F0
    s.put(x0=dst, x1=n + s.bv(HEADER), x8=1, x10=src)
    raw = s.symbol("arbitrary_source_word", 0x85, width * 8)
    s.mem((src + j).evaluate(), raw)
    s.start(begin)
    loads = []
    stores = []
    allowed = ({"x12", "x13", "x14", "q0"} if vector else {"x9", "x12"}) | {
        "pc",
        "n",
        "z",
        "c",
        "v",
    }
    for _ in range(12):
        inst = s.ins()
        changed = {
            s.t.getParentRegister(r).getName() for r, _ in inst.getWrittenRegisters()
        }
        if not changed <= allowed:
            raise ValueError(f"unexpected clobber {changed - allowed}")
        loads.extend(inst.getLoadAccess())
        stores.extend(inst.getStoreAccess())
        if s.steps[-1] == final:
            break
    if len(loads) != 1 or len(stores) != 1:
        raise ValueError("wrong copy access count")
    for (m, value), addr in zip(
        (loads[0], stores[0]), (src + j, dst + s.bv(HEADER) + j)
    ):
        if m.getSize() != width:
            raise ValueError("wrong copy width")
        s.add("copy effective address", m.getLeaAst(), addr)
        s.add("unmodified copied value", value, raw)
    end = j + s.bv(width)
    s.claims.append(("inductive copy stays in document", s.a.bvule(end, n)))
    if vector:
        for k, v in {
            "x12": dst + s.bv(HEADER) + end,
            "x13": src + end,
            "x14": count - end,
        }.items():
            s.add("next vector " + k, s.word(k), v)
        s.add(
            "vector iteration successor",
            s.word("pc"),
            s.a.ite(s.a.equal(end, count), s.bv(0xB4C5C8), s.bv(VECTOR)),
        )
        # Fall-through pointer normalization before entering the scalar summary.
        s.start(0xB4C5C8)
        s.until(SCALAR)
        s.add("scalar offset from vector exit", s.word("x9"), count + s.bv(HEADER))
        s.add("scalar negative extent", s.word("x11"), -n)
        s.claims.append(("nonempty scalar tail", s.a.bvult(count, n)))
    else:
        s.add("scalar next offset", s.word("x9"), end + s.bv(HEADER))
        s.add(
            "scalar iteration successor",
            s.word("pc"),
            s.a.ite(s.a.equal(end, n), s.bv(EPILOGUE), s.bv(SCALAR)),
        )
    return s.result()


def service_calls(image, empty=False):
    """Instantiate the issuer return and encoder/write rules at their actual BL sites."""
    s = Wire(image, stack_bytes=0xD00)
    w = s.stack.pointer + s.bv(0x480)
    inner = w - s.bv(0x470)
    n = s.length(0 if empty else 1, 0 if empty else MAX, 0 if empty else 4396)
    doc = s.bv(1) if empty else s.symbol("returned_document", 0x65000000)
    out = s.place("preallocated_offer", 16560, True)
    sock = s.symbol("accepted_VsockStream", 0x66000000)
    issuer = s.symbol("issuer", 0x67000000)
    key, deployment, binding = [
        s.arbitrary(name, k)
        for name, k in (("public", 32), ("deployment", 128), ("binding", 32))
    ]
    s.put(sp=w, x29=w + s.bv(0x820))
    s.words(w + s.bv(0x138), sock)
    s.words(w + s.bv(0x28), out)
    s.words(w + s.bv(0x38), s.symbol("incoming_buffer", 0x12345678))
    s.words(w + s.bv(0x40), issuer)
    s.write(w + s.bv(0x80), deployment)
    s.write(inner, s.arbitrary("probed_stack", 8))
    s.start(0xB05984)
    s.until(0xB0E484)
    # Pre-existing success of setup/configuration/Noise construction. The
    # original responder-owner proof covers its value provenance. All bytes of
    # that opaque Start value (including padding) are unconstrained here.
    s.add("actual setup stack", s.word("sp"), inner)
    s.write(inner + s.bv(0x220), s.arbitrary("constructed_noise", 408))
    s.write(inner + s.bv(0x3B0), [1])
    s.write(s.word("x29") - s.bv(64), key)
    s.write(inner + s.bv(104), binding)
    s.start(0xB0E724)
    s.until(0xB139A4)
    s.args("original issuer", issuer, inner + s.bv(0x220))
    retbuf = s.word("x29") - s.bv(24)
    s.add("issuer return buffer", s.word("x8"), retbuf)
    s.bytes_at("requested binding", inner + s.bv(0x220), binding)
    s.ordinary("canonical NSM reply", 0xB0E780)
    s.words(retbuf, n, doc, n)
    if empty:
        s.until(0xB0D83C)
        s.add(
            "empty refuse",
            s.t.getMemoryAst(MemoryAccess((w + s.bv(0x570)).evaluate(), 8)),
            2**64 - 1,
        )
        s.args("empty result drop", inner + s.bv(0x88))
        s.ordinary("drop unused Noise", 0xB0E7D0)
        s.until(0xB05918)
    else:
        s.until(ENCODE)
        desc = w + s.bv(0x570)
        s.args("encoder input", out, n + s.bv(HEADER), desc)
        for i, val in enumerate((doc, n)):
            s.add(
                "returned Vec slice",
                s.t.getMemoryAst(MemoryAccess(desc.evaluate() + 8 * i, 8)),
                val,
            )
        s.bytes_at("preserved offered public key", desc + s.bv(16), key)
        s.bytes_at("preserved deployment", desc + s.bv(48), deployment)
        s.bytes_at(
            "native service limits", desc + s.bv(176), bytes.fromhex("0840000000f00000")
        )
        s.ordinary("certified offer encoder", 0xB05A30)
        s.put(x0=1)
        s.until(0xB0C328)
        stream = w + s.bv(0x138)
        s.args("framed prefix write", stream, desc, 4)
        s.add(
            "borrowed accepted socket",
            s.t.getMemoryAst(MemoryAccess(stream.evaluate(), 8)),
            sock,
        )
        s.bytes_at("big-endian outer frame", desc, s.be(n + s.bv(HEADER), 4))
        s.ordinary("successful full prefix write", 0xB05A50)
        s.put(x0=1)
        s.until(0xB0C328)
        s.args("framed body write", stream, out, n + s.bv(HEADER))
        s.ordinary("successful full body write", 0xB05A68)
        s.put(x0=1)
        s.until(0xB05A6C)
    return s.result()


def refused_write(image, prefix):
    """A failed first or second write takes the actual worker failure branch."""
    s = Wire(image)
    s.words(s.sp + s.bv(0x38), s.symbol("incoming_buffer", 0x65000000))
    s.put(x0=0)
    s.start(0xB05A50 if prefix else 0xB05A68)
    s.until(0xB05BBC)
    return s.result()
