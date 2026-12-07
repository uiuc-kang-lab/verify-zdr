"""Parametric successful response with canonical byte-string length and an owned Vec."""

import hashlib
import struct

from triton import CALLBACK, EXCEPTION, SOLVER, Instruction, MemoryAccess

from request_execution import ALLOC, FREE, REALLOC, SVC, ZEROED, Request
from response_copy import LIMIT, MEMCPY, WORK, disjoint_from_copy_text
from response_execution import (
    ATTESTATION,
    DESERIALIZED,
    DRIVER_RETURN,
    OUTER_RET,
    Document,
)
from response_loops import ERRNO_FROM_I32, WIPE_HEADS, Slice

PREFIX = b"\xa1\x6bAttestation\xa1\x68document"
CAPACITY = 12288


INTERVALS = ((0, 0), (1, 23), (24, 255), (256, LIMIT))


def capacity_rule(image):
    """Use 128-bit arithmetic for the envelope, even for a 64-bit document length."""
    s = Slice(image, SVC)
    n = s.symbol("document_length", 0)
    width = s.bv(9, 128)
    for threshold, octets in [(2**32 - 1, 5), (65535, 3), (255, 2), (23, 1)]:
        width = s.a.ite(s.a.bvule(n, s.bv(threshold)), s.bv(octets, 128), width)
    total = s.a.zx(64, n) + s.bv(len(PREFIX), 128) + width
    s.domain.append(s.a.equal(n, n))
    s.claims.append(
        (
            "canonical capacity bound",
            s.a.iff(s.a.bvule(total, s.bv(CAPACITY, 128)), s.a.bvule(n, s.bv(LIMIT))),
        )
    )
    s.discharged()


class Path(Document):
    def predicate(self, name, condition):
        if not condition.evaluate():
            raise ValueError(f"invalid witness for {name}")
        self.claims.append((name, condition))

    def start(self, lo, hi):
        if (lo, hi) not in INTERVALS:
            raise ValueError("unsupported canonical path partition")
        self.family = False
        request = Request.run(self)
        self.steps = [SVC]
        self.claims.clear()
        self.t.clearPathConstraints()
        self.family = True
        self.n = self.symbol("document_length", lo)
        self.domain.extend(
            [self.a.bvuge(self.n, self.bv(lo)), self.a.bvule(self.n, self.bv(hi))]
        )
        self.empty = hi == 0
        header = [self.bv(b, 8) for b in PREFIX]
        if hi < 24:
            header += [self.bv(0x40, 8) + self.a.extract(7, 0, self.n)]
        elif hi < 256:
            header += [self.bv(0x58, 8), self.a.extract(7, 0, self.n)]
        else:
            header += [
                self.bv(0x59, 8),
                self.a.extract(15, 8, self.n),
                self.a.extract(7, 0, self.n),
            ]
        self.header = len(header)
        self.released_size = self.n + self.bv(self.header)
        self.predicate(
            "canonical reply fits in ioctl iovec",
            self.a.bvule(self.released_size, self.bv(CAPACITY)),
        )
        self.request, self.response = self.heap[-2:]
        self.owned = None
        self.releases = []
        self.wipes = []
        self.returns = []
        self.copies = 0
        self.errno_calls = 0
        for i, b in enumerate(header):
            self.mem(self.response.witness + i, b)
        slot = self.word("x2") + self.bv(24)
        self.add(
            "driver response length slot",
            slot,
            self.stack.pointer + self.bv(self.stack.size - 496),
        )
        self.mem(slot.evaluate(), self.released_size)
        self.reg(self.r.x0, self.bv(0))
        self.reg(self.r.pc, self.bv(SVC + 4))
        self.t.addCallback(CALLBACK.GET_CONCRETE_MEMORY_VALUE, self.table_read)
        return request

    def table_read(self, ctx, m):
        p, w = m.getAddress(), m.getSize()
        if all(u in self.immutable for u in range(p, p + w)):
            return
        if any(
            base <= p < p + w <= base + fs and flags == 4
            for base, _, _, fs, flags in self.segments
        ):
            ctx.setConcreteMemoryAreaValue(p, self.static(p, w, 4), False)
            self.immutable.update(range(p, p + w))

    def access(self, m, write):
        if not self.family:
            return super().access(m, write)
        p, w = m.getAddress(), m.getSize()
        area = self.locate(p, w)
        if area is self.response and (
            write or p + w > self.response.witness + self.header
        ):
            raise ValueError(
                "unexpected write to packet or payload read outside proven copy"
            )
        if area is not None and area is self.owned:
            raise ValueError("unexpected document access outside linked copy")
        if not write and area is None and w == 2 and p in self.immutable:
            # Compact byte-string tags may index different halfwords of the
            # same jump table. Read real, immutable ELF bytes at every alternative.
            value = self.static(p, w, 4)
            alternatives = [
                q for q in range(p - 48, p + 49, 2) if self.static(q, w, 4) == value
            ]
            checks = [self.a.equal(m.getLeaAst(), self.bv(q)) for q in alternatives]
            self.predicate(
                "actual dispatch entries have the loaded value",
                self.a.lor(checks) if len(checks) > 1 else checks[0],
            )
            return
        super().access(m, write)

    def allocate_document(self):
        self.add("document allocation size", self.word("x0"), self.n)
        self.add("allocation alignment", self.word("x1"), 1)
        lr = self.word("x30")
        self.add("document allocation return PC", lr, 0xB14900)
        live = self.regions.copy()
        area = self.region("owned_document", 0x77000000, 1)
        # One byte above suffices to establish the ordinary non-null/alignment
        # conditions. The actual live region has exactly n bytes, at a symbolic
        # address, disjoint from each other currently live region and ELF mapping.
        area.size = self.n.evaluate()
        end = area.pointer + self.n
        self.domain.append(self.a.bvugt(end, area.pointer))
        for start, size in [(a.pointer, self.bv(a.size)) for a in live] + [
            (self.bv(p), self.bv(n)) for p, n, *_ in self.segments
        ]:
            self.domain.append(
                self.a.lor(
                    [self.a.bvule(end, start), self.a.bvule(start + size, area.pointer)]
                )
            )
        self.owned = area
        self.havoc("dynamic_document_malloc")
        sp = self.word("sp")
        used = sp.evaluate() - self.stack.witness
        if not 0 <= used <= self.stack.size:
            raise ValueError("allocator stack")
        self.add("dynamic allocator stack", sp, self.stack.pointer + self.bv(used))
        for i in range(used):
            self.t.symbolizeMemory(
                MemoryAccess(self.stack.witness + i, 1), f"allocate_scratch_{i}"
            )
        self.reg(self.r.x0, area.pointer)
        self.reg(self.r.pc, lr)

    def copy_document(self):
        # Instantiate the checked universal-byte memcpy rule using the data
        # pointer immediately after this particular decoded header.
        if (
            self.empty
            or self.owned is None
            or self.copies
            or self.wipes
            or self.response not in self.regions
        ):
            raise ValueError("unexpected native document copy")
        self.add("copy destination", self.word("x0"), self.owned.pointer)
        self.add(
            "copy source", self.word("x1"), self.response.pointer + self.bv(self.header)
        )
        self.add("copy exact length", self.word("x2"), self.n)
        self.add("copy return", self.word("x30"), 0xB14914)
        source = self.word("x1")
        dest = self.word("x0")
        n = self.word("x2")
        self.predicate(
            "positive bounded copy length",
            self.a.land([self.a.bvugt(n, self.bv(0)), self.a.bvule(n, self.bv(LIMIT))]),
        )
        self.predicate(
            "copy sources and destinations do not wrap",
            self.a.land(
                [
                    self.a.bvule(source, source + n),
                    self.a.bvule(dest, dest + n),
                    self.a.bvule(source + n, self.response.pointer + self.bv(CAPACITY)),
                ]
            ),
        )
        self.predicate(
            "disjoint live source and destination",
            self.a.lor(
                [self.a.bvule(dest + n, source), self.a.bvule(source + n, dest)]
            ),
        )
        self.predicate(
            "immutable linked copy instructions", disjoint_from_copy_text(self, dest, n)
        )
        self.add("aligned memcpy destination", dest & self.bv(15), 0)

        for k in sorted(WORK):
            self.t.symbolizeRegister(getattr(self.r, k), "copied_" + k)
        self.reg(self.r.pc, self.word("x30"))
        self.copies += 1

    def descriptor(self, where, tag):
        p = self.bv(1) if self.empty else self.owned.pointer
        values = ([ATTESTATION] if tag else []) + [self.n, p, self.n]
        for i, v in enumerate(values):
            self.add(
                "parametric descriptor",
                self.at_pointer("descriptor slot", where + self.bv(8 * i), 8),
                v,
            )

    def trace_digest(self):
        return hashlib.sha256(
            b"".join(struct.pack("<Q", p) + self.static(p, 4, 5) for p in self.steps)
        ).hexdigest()

    def execute(self, lo, hi):
        request = self.start(lo, hi)
        for _ in range(3000):
            pc = self.word("pc").evaluate()
            self.steps.append(pc)
            self.add(f"native successor {pc:#x}", self.word("pc"), pc)
            self.add("stack alignment", self.word("sp") & self.bv(15), 0)
            if pc in WIPE_HEADS:
                if self.returns != [DESERIALIZED] or self.copies != int(not self.empty):
                    raise ValueError(
                        "document copy must precede retirement of the response buffer"
                    )
                self.clear_response(pc)
            elif pc == ERRNO_FROM_I32:
                self.errno_calls += 1
                lr = self.word("x30")
                for k in ("x0", "x8", "x9", "n", "z", "c", "v"):
                    self.t.symbolizeRegister(getattr(self.r, k), "errno_result_" + k)
                self.reg(self.r.pc, lr)
            elif pc == ALLOC and not self.empty and self.owned is None:
                self.allocate_document()
            elif pc == FREE:
                self.normal_allocator(pc)
            elif pc in (ALLOC, REALLOC, ZEROED):
                raise ValueError("unexpected allocator")
            elif pc == MEMCPY and self.word("x30").evaluate() == 0xB14914:
                self.copy_document()
            else:
                if pc in (DESERIALIZED, DRIVER_RETURN):
                    self.returns.append(pc)
                    self.descriptor(
                        self.word("sp") + self.bv(160 if pc == DESERIALIZED else 0),
                        True,
                    )
                ins = Instruction(pc, self.static(pc, 4, 5))
                if (
                    self.t.processing(ins) != EXCEPTION.NO_FAULT
                    or ins.getUndefinedRegisters()
                ):
                    raise ValueError("unsupported " + str(ins))
                for m, _ in ins.getLoadAccess():
                    self.access(m, False)
                for m, _ in ins.getStoreAccess():
                    self.access(m, True)
                if pc == OUTER_RET:
                    self.add("original LR", self.word("pc"), self.saved["x30"])
                    for reg, val in self.saved.items():
                        self.add("restored " + reg, self.word(reg), val)
                    self.add(
                        "issuer unpoisoned",
                        self.at_pointer(
                            "poison flag", self.issuer.pointer + self.bv(4), 1
                        ),
                        0,
                    )
                    self.descriptor(self.out.pointer, False)
                    break
        else:
            raise ValueError("original RET not reached")
        if (
            self.returns != [DESERIALIZED, DRIVER_RETURN]
            or self.releases != [self.response, self.request]
            or self.wipes != list(WIPE_HEADS)
            or self.copies != int(not self.empty)
            or self.errno_calls != 1
            or (not self.empty and self.owned not in self.regions)
        ):
            raise ValueError("incomplete response transfer")
        for path in self.t.getPathConstraints():
            self.predicate("conditional branch", path.getTakenPredicate())
        domain = self.a.land(self.domain)
        # This fixed nonoverlapping assignment also accommodates the largest
        # length in this class. All size-dependent geometry inequalities become
        # weaker as n decreases with the same placement.
        v = self.n.getSymbolicVariable()
        self.t.setConcreteVariableValue(v, hi)
        if not domain.evaluate():
            raise ValueError("upper end of interval has no placement witness")
        self.t.setConcreteVariableValue(v, lo)
        if not domain.evaluate():
            raise ValueError("invalid placement witness")
        batches = {}
        for name, solver in [("Z3", SOLVER.Z3), ("Bitwuzla", SOLVER.BITWUZLA)]:
            self.t.setSolver(solver)
            batches[name] = self.verify_groups(domain)
        return dict(
            document_bytes=[lo, hi],
            response_instruction_trace_sha256=self.trace_digest(),
            header_bytes=self.header,
            solver_batches=batches,
            response_conditions=len(self.claims),
            request_executed_code_sha256=request["executed_code_sha256"],
        )
