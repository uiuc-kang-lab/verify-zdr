"""Symbolically follow the selected attestation ioctl's negative Linux returns."""

import hashlib
import struct

from triton import EXCEPTION, SOLVER, Instruction, MemoryAccess

from request_execution import ALLOC, ENTRY, FREE, REALLOC, SVC, ZEROED
from response_execution import DRIVER_RETURN, Document
from response_loops import ERRNO_FROM_I32, ERRNO_TABLE, WIPE_HEADS, Slice

CLASSIFIED = 0xB14044
POISON_STORE = 0xB13A60
ERROR_RET = 0xB13ADC
ERR_TAG = 0x8000000000000007
ABSENT = 2**64 - 1
CALL, CONT = 0xB0E77C, 0xB0E780
TLS_STORE = 0xB86B88


def trace_hash(pcs, image):
    return hashlib.sha256(
        b"".join(struct.pack("<Q", pc) + image.static(pc, 4, 5) for pc in pcs)
    ).hexdigest()


def classifier(image):
    """Prove exact table semantics for arbitrary inputs, independently of table contents."""
    table = Slice(image, ERRNO_FROM_I32).static(ERRNO_TABLE, 133, 4)
    if [i + 1 for i, b in enumerate(table) if b == 90] != [90]:
        raise ValueError("EMSGSIZE table membership")
    for within in (True, False):
        s = Slice(image, ERRNO_FROM_I32)
        e = s.symbol("kernel_errno", 1 if within else 134, 32)
        s.reg(s.r.x0, s.a.zx(32, e))
        idx = e - s.bv(1, 32)
        inside = s.a.bvule(idx, s.bv(132, 32))
        s.domain.append(inside if within else s.a.lnot(inside))
        byte = s.symbol("selected_table_byte", 1, 8)
        s.mem(ERRNO_TABLE, byte)
        ret = s.word("x30")
        loads = []
        offsets = [0, 4, 8] + ([12, 16, 20, 24] if within else [28, 32])
        for off in offsets:
            ins = s.step(ERRNO_FROM_I32 + off, {"x0", "x8", "x9", "n", "z", "c", "v"})
            if ins.getStoreAccess():
                raise ValueError("classifier writes memory")
            loads.extend(ins.getLoadAccess())
        if len(loads) != int(within):
            raise ValueError("classifier load count")
        if within:
            mem, _ = loads[0]
            if mem.getSize() != 1:
                raise ValueError("classifier lookup width")
            s.add(
                "lookup address", mem.getLeaAst(), s.bv(ERRNO_TABLE) + s.a.zx(32, idx)
            )
        s.add("classifier output", s.word("x0"), s.a.zx(56, byte) if within else 0)
        s.add("classifier return", s.word("pc"), ret)
        s.discharged()
    return table


class Failed(Document):
    def initialize(self):
        super().initialize()
        self.tls = next(r for r in self.regions if r.name == "musl_errno_storage")

    def after_svc(self, message_size):
        self.response = self.heap[-1]
        self.request = self.heap[-2]
        self.releases, self.wipes = [], []
        self.errno = self.symbol("linux_errno", 90 if message_size else 1, 32)
        self.domain.extend(
            [
                self.a.bvuge(self.errno, self.bv(1, 32)),
                self.a.bvule(self.errno, self.bv(4095, 32)),
            ]
        )
        is_emsgsize = self.a.equal(self.errno, self.bv(90, 32))
        self.domain.append(is_emsgsize if message_size else self.a.lnot(is_emsgsize))
        self.reg(self.r.x0, -self.a.zx(32, self.errno))
        self.reg(self.r.pc, self.bv(SVC + 4))
        # The reply bytes may be arbitrary, but this arm must never read them.
        # Also discard every byte of the ioctl descriptor at its actual stack slot.
        slot = self.word("x2").evaluate()
        for i in range(32):
            self.t.symbolizeMemory(MemoryAccess(slot + i, 1), f"kernel_iovec_{i}")
        self.steps.clear()
        self.claims.clear()
        self.t.clearPathConstraints()

    def classify(self, message_size):
        self.add("TLS errno to classifier", self.word("x0"), self.a.zx(32, self.errno))
        lr = self.word("x30")
        self.add("classifier continuation", lr, CLASSIFIED)
        for name in ("x8", "x9", "n", "z", "c", "v"):
            self.t.symbolizeRegister(getattr(self.r, name), "classify_" + name)
        # The separately proved table lookup returns a zero-extended byte, and
        # table[e-1] equals 90 only at e=90. Out-of-range returns zero.
        other = self.symbol("any_non_emsgsize", 1, 8)
        self.domain.append(self.a.distinct(other, self.bv(90, 8)))
        self.reg(self.r.x0, self.bv(90) if message_size else self.a.zx(56, other))
        self.reg(self.r.pc, lr)

    def instruction(self, pc):
        ins = Instruction(pc, self.static(pc, 4, 5))
        if self.t.processing(ins) != EXCEPTION.NO_FAULT or ins.getUndefinedRegisters():
            raise ValueError(f"unsupported instruction {ins}")
        for m, _ in ins.getLoadAccess():
            if self.locate(m.getAddress(), m.getSize()) is self.response:
                raise ValueError("failed ioctl consumed response payload")
            self.access(m, False)
        for m, _ in ins.getStoreAccess():
            dest = self.locate(m.getAddress(), m.getSize())
            if dest is self.issuer or dest is self.tls:
                expected = (
                    (POISON_STORE, 4, 1) if dest is self.issuer else (TLS_STORE, 0, 4)
                )
                if (pc, m.getAddress() - dest.witness, m.getSize()) != expected:
                    raise ValueError("unauthorized issuer/TLS write")
                self.add(
                    "exact field store",
                    m.getLeaAst(),
                    dest.pointer + self.bv(expected[1]),
                )
            else:
                self.access(m, True)

    def returned(self):
        self.add("original return PC", self.word("pc"), self.saved["x30"])
        for reg, old in self.saved.items():
            self.add("restored " + reg, self.word(reg), old)
        self.add(
            "error discriminant", self.at_pointer("result", self.out.pointer, 8), ABSENT
        )
        self.add(
            "Error::Evidence",
            self.at_pointer("code", self.out.pointer + self.bv(8), 1),
            19,
        )
        self.add(
            "poisoned",
            self.at_pointer("poison", self.issuer.pointer + self.bv(4), 1),
            1,
        )
        self.add("original fd", self.at_pointer("fd", self.issuer.pointer, 4), self.fd)

    def one_step(self, pc):
        self.steps.append(pc)
        self.add("successor", self.word("pc"), pc)
        self.add("stack alignment", self.word("sp") & self.bv(15), 0)

    def verify_path(self):
        for branch in self.t.getPathConstraints():
            self.claims.append(
                (
                    f"branch at {branch.getSourceAddress():#x}",
                    branch.getTakenPredicate(),
                )
            )
        domain = self.a.land(self.domain)
        if not domain.evaluate():
            raise ValueError("infeasible symbolic domain")
        counts = {}
        for name, solver in [("Z3", SOLVER.Z3), ("Bitwuzla", SOLVER.BITWUZLA)]:
            self.t.setSolver(solver)
            counts[name] = self.verify_groups(domain)
        return counts

    def follow(self, message_size):
        self.after_svc(message_size)
        for _ in range(230):
            pc = self.word("pc").evaluate()
            self.one_step(pc)
            if pc == ERRNO_FROM_I32:
                self.classify(message_size)
            elif pc in WIPE_HEADS:
                self.clear_response(pc)
            elif pc in (ALLOC, FREE, ZEROED, REALLOC):
                self.normal_allocator(pc)
            else:
                if pc == DRIVER_RETURN:
                    base = self.word("sp")
                    self.add(
                        "Response::Error",
                        self.at_pointer("response tag", base, 8),
                        ERR_TAG,
                    )
                    self.add(
                        "error subcode",
                        self.at_pointer("error code", base + self.bv(8), 4),
                        7 if message_size else 8,
                    )
                self.instruction(pc)
                if pc == ERROR_RET:
                    self.returned()
                    break
        else:
            raise ValueError("missing issuer return")
        if (
            self.steps.count(ERRNO_FROM_I32) != 1
            or self.steps.count(POISON_STORE) != 1
            or self.steps.count(DRIVER_RETURN) != 1
            or self.steps.count(TLS_STORE) != 1
            or self.releases != [self.response, self.request]
            or self.wipes != list(WIPE_HEADS)
        ):
            raise ValueError("incomplete native failure trace")
        first = self.steps.copy()
        # A fresh result slot and binding argument prevent a previous descriptor
        # or result from making the second call pass by coincidence.
        self.out = self.region("retry_result", 0x78000000, 32)
        retry = self.region("retry_binding", 0x79000000, 32, False)
        for off in range(32):
            self.t.symbolizeMemory(
                MemoryAccess(self.out.witness + off, 1), f"fresh_result_{off}"
            )
        self.havoc("new_caller_volatile")
        for i in range(19, 30):
            self.t.symbolizeRegister(getattr(self.r, f"x{i}"), f"new_caller_x{i}")
        self.saved = {reg: self.word(reg) for reg in self.saved}
        self.reg(self.r.x0, self.issuer.pointer)
        self.reg(self.r.x1, retry.pointer)
        self.reg(self.r.x8, self.out.pointer)
        self.reg(self.r.pc, self.bv(ENTRY))
        for _ in range(32):
            pc = self.word("pc").evaluate()
            self.one_step(pc)
            self.instruction(pc)
            if pc == ERROR_RET:
                self.returned()
                break
        else:
            raise ValueError("missing immediate poisoned return")
        repeat = self.steps[len(first) :]
        if repeat != [*range(ENTRY, ENTRY + 32, 4), *range(0xB13ABC, ERROR_RET + 4, 4)]:
            raise ValueError("retry did not take poison guard")
        return dict(
            continuation_steps=len(first),
            continuation_sha256=trace_hash(first, self),
            retry_steps=len(repeat),
            retry_sha256=trace_hash(repeat, self),
            solver_batches=self.verify_path(),
            obligations=len(self.claims),
            response_wipes=2,
            releases=[r.size for r in self.releases],
            response_error_code=7 if message_size else 8,
        )


def caller(image):
    """Connect the evidence Result slot and absent prepared-offer slot in the real caller."""
    start = CALL - 16
    s = Slice(image, start)
    frame = s.region("caller_frame", 0x18000000, 0x470)
    dest = s.region("prepared_offer", 0x28000000, 8)
    handle = s.region("issuer_handle", 0x38000000, 8)
    borrow = s.region("borrow_of_issuer", 0x48000000, 8)
    s.reg(s.r.sp, frame.pointer)
    s.reg(s.r.x29, frame.pointer + s.bv(0x420))
    s.reg(s.r.x19, dest.pointer)
    s.reg(s.r.x21, borrow.pointer)
    s.mem(borrow.witness, handle.pointer)
    loads, stores = [], []
    for pc in range(start, CONT, 4):
        ins = s.step(pc, {"x0", "x1", "x8", "x30"})
        loads.extend(ins.getLoadAccess())
        stores.extend(ins.getStoreAccess())
    if len(loads) != 1 or loads[0][0].getSize() != 8:
        raise ValueError("evidence borrow load")
    s.add("borrow address", loads[0][0].getLeaAst(), borrow.pointer)
    if len(stores) != 1 or stores[0][0].getSize() != 32:
        raise ValueError("binding store width")
    s.add("binding store", stores[0][0].getLeaAst(), frame.pointer + s.bv(0x220))
    s.add("actual callee", s.word("pc"), ENTRY)
    s.add("actual LR", s.word("x30"), CONT)
    s.add("actual issuer", s.word("x0"), handle.pointer)
    s.add("actual binding address", s.word("x1"), frame.pointer + s.bv(0x220))
    result = s.word("x8")
    s.add("issuer result slot", result, frame.pointer + s.bv(0x408))
    # Use the proved Err descriptor and restored callee-saved registers.
    # Caller output was separately allocated and is disjoint from this stack.
    s.mem(result.evaluate(), s.bv(ABSENT))
    s.mem(dest.witness, s.symbol("former_offer_discriminant", 0))
    s.havoc("after_evidence")
    s.reg(s.r.pc, s.bv(CONT))
    reads, writes = [], []
    for pc in (CONT, CONT + 4, CONT + 8, 0xB0E7C0, 0xB0E7C4, 0xB0E7C8, 0xB0E7CC):
        ins = s.step(pc, {"x0", "x8", "x21", "x30", "n", "z", "c", "v"})
        reads.extend(ins.getLoadAccess())
        writes.extend(ins.getStoreAccess())
    if (
        len(reads) != 1
        or len(writes) != 1
        or any(m.getSize() != 8 for m, _ in reads + writes)
    ):
        raise ValueError("offer result access count")
    s.add("read issuer's actual Result slot", reads[0][0].getLeaAst(), result)
    s.add("absent offer slot", writes[0][0].getLeaAst(), dest.pointer)
    s.add("absent offer discriminant", writes[0][1], ABSENT)
    s.add("drop responder state", s.word("x0"), frame.pointer + s.bv(0x88))
    s.add("cleanup entry", s.word("pc"), 0xB0D83C)
    s.add("cleanup continuation", s.word("x30"), 0xB0E7D0)
    s.discharged()
    return dict(
        call=hex(CALL),
        callee=hex(ENTRY),
        continuation=hex(CONT),
        absent_offer_store="0xb0e7c4",
        cleanup_entry="0xb0d83c",
        code_sha256=trace_hash(s.steps, s),
        steps=len(s.steps),
    )
