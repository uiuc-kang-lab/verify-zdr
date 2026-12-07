"""Follow a successful ioctl to the original owned Nitro attestation document."""

import hashlib
import struct

from triton import EXCEPTION, SOLVER, Instruction, MemoryAccess

from request_execution import ALLOC, ENTRY, FREE, REALLOC, SVC, ZEROED, Request
from response_loops import (
    ERRNO_FROM_I32,
    RESPONSE_CAPACITY,
    WIPE_HEADS,
    errno_returns,
    wipe_step,
)

DOCUMENT_SIZE = 4396
REPLY_HEADER = b"\xa1\x6bAttestation\xa1\x68document\x59" + DOCUMENT_SIZE.to_bytes(
    2, "big"
)
REPLY_SIZE = len(REPLY_HEADER) + DOCUMENT_SIZE
ATTESTATION = 0x8000000000000005
DESERIALIZED = 0xB13ED0 + 452
DRIVER_RETURN = ENTRY + 124
OUTER_RET = ENTRY + 172
# Four mapped halfword dispatch-table entries used to decode this CBOR shape.
DISPATCH = (0x5ED0E0, 0x5EDA14, 0x5EE6BE, 0x5EE900)


class Document(Request):
    def region(self, name, witness, size, writable=True):
        if name == "stack":
            size = 1152
        area = super().region(name, witness, size, writable)
        if name in ("allocation_6", "owned_document"):
            # Musl heap placement for the 12288-byte reply and owned byte Vec.
            self.domain.append(self.a.equal(area.pointer & self.bv(15), self.bv(0)))
        return area

    def initialize(self):
        super().initialize()
        self.saved = {
            reg: self.word(reg)
            for reg in ["sp", "x30", *(f"x{i}" for i in range(19, 30))]
        }
        self.out = next(a for a in self.regions if a.name == "result")
        self.issuer = next(a for a in self.regions if a.name == "issuer")
        tls = self.region("musl_errno_storage", 0x68000000, 0xA4, False)
        self.reg(self.r.tpidr_el0, tls.pointer + self.bv(0xA4))
        self.mem(tls.witness, self.symbol("arbitrary_thread_errno", 0, 32))

    def kernel_reply(self, document):
        if len(document) != DOCUMENT_SIZE:
            raise ValueError("unsupported document length")
        self.response = self.heap[-1]
        self.request = self.heap[-2]
        self.owned = None
        self.releases = []
        self.wipes = []
        self.returns = []
        self.errno_calls = 0
        self.bytes = []
        for i, b in enumerate(REPLY_HEADER):
            self.mem(self.response.witness + i, self.bv(b, 8))
        for i, b in enumerate(document):
            var = self.symbol(f"document_byte_{i}", b, 8)
            self.mem(self.response.witness + len(REPLY_HEADER) + i, var)
            self.bytes.append(var)
        # The driver supplied a real, writable 12288-byte iovec. The kernel
        # returns zero, the same response address, and the complete CBOR length.
        slot = self.word("x2") + self.bv(24)
        self.add(
            "kernel response length slot",
            slot,
            self.stack.pointer + self.bv(self.stack.size - 496),
        )
        self.mem(slot.evaluate(), self.bv(REPLY_SIZE))
        self.reg(self.r.x0, self.bv(0))
        self.reg(self.r.pc, self.bv(SVC + 4))
        for loc in DISPATCH:
            self.t.setConcreteMemoryAreaValue(loc, self.static(loc, 2, 4))
            self.immutable.update((loc, loc + 1))

    def normal_allocator(self, pc):
        lr = self.word("x30")
        if pc == ALLOC and self.owned is None:
            self.add("document allocation size", self.word("x0"), DOCUMENT_SIZE)
            self.add("document allocation alignment", self.word("x1"), 1)
            self.add("document allocation return PC", lr, 0xB14900)
            self.owned = self.region("owned_document", 0x77000000, DOCUMENT_SIZE)
            for i in range(DOCUMENT_SIZE):
                self.t.symbolizeMemory(
                    MemoryAccess(self.owned.witness + i, 1), f"fresh_document_byte_{i}"
                )
            name = "document_malloc"
        elif pc == FREE and len(self.releases) < 2:
            area = (self.response, self.request)[len(self.releases)]
            ret = (0xB14194, 0xB141A8)[len(self.releases)]
            self.add("released allocation pointer", self.word("x0"), area.pointer)
            self.add("released allocation size", self.word("x1"), area.size)
            self.add("released allocation alignment", self.word("x2"), 1)
            self.add("deallocator return PC", lr, ret)
            if area is self.response:
                if self.wipes != list(WIPE_HEADS):
                    raise ValueError("response allocation freed before both wipes")
                for i in range(area.size):
                    self.add(
                        "freed response byte",
                        self.t.getMemoryAst(MemoryAccess(area.witness + i, 1)),
                        0,
                    )
            self.releases.append(area)
            self.regions.remove(area)
            name = "free_" + area.name
        else:
            raise ValueError(f"unexpected decoder allocation at {pc:#x}")
        self.havoc(name)
        sp = self.word("sp")
        used = sp.evaluate() - self.stack.witness
        if not 0 <= used <= self.stack.size:
            raise ValueError("allocator stack outside frame")
        self.add("decoder allocator stack", sp, self.stack.pointer + self.bv(used))
        for i in range(used):
            self.t.symbolizeMemory(
                MemoryAccess(self.stack.witness + i, 1), f"{name}_scratch_{i}"
            )
        self.reg(self.r.pc, lr)
        if pc == ALLOC:
            self.reg(self.r.x0, self.owned.pointer)

    def clear_response(self, pc):
        # wipe_step proves the one-iteration transfer for every i<12288. Its
        # unsigned rank 12288-i decreases by one. Instantiating at i=0 gives
        # exactly these byte writes, register values and successor.
        self.add("wipe starts at zero", self.word("x8"), 0)
        self.add("wipe destination", self.word("x22"), self.response.pointer)
        if self.response not in self.regions:
            raise ValueError("wipe targets a retired allocation")
        end = self.response.witness + self.response.size
        for address in range(self.response.witness, end):
            self.t.concretizeMemory(MemoryAccess(address, 1))
        self.t.setConcreteMemoryAreaValue(
            self.response.witness, bytes(self.response.size)
        )
        self.reg(self.r.x8, self.bv(RESPONSE_CAPACITY))
        self.reg(self.r.x9, self.bv(RESPONSE_CAPACITY - 1))
        for flag, value in [("n", 0), ("z", 1), ("c", 1), ("v", 0)]:
            self.reg(getattr(self.r, flag), self.bv(value, 1))
        self.reg(self.r.pc, self.bv(pc + 20))
        self.wipes.append(pc)

    def checked_descriptor(self, base, tagged):
        if self.owned is None:
            raise ValueError("document returned without an owned allocation")
        values = [DOCUMENT_SIZE, self.owned.pointer, DOCUMENT_SIZE]
        if tagged:
            values.insert(0, ATTESTATION)
        for i, value in enumerate(values):
            slot = base + self.bv(i * 8)
            self.add(
                "owned document descriptor",
                self.at_pointer("descriptor slot", slot, 8),
                value,
            )

    def document_return(self):
        self.add("original RET", self.word("pc"), self.saved["x30"])
        for reg, value in self.saved.items():
            self.add("restored " + reg, self.word(reg), value)
        self.checked_descriptor(self.out.pointer, False)
        self.add(
            "issuer not poisoned",
            self.at_pointer("poison byte", self.issuer.pointer + self.bv(4), 1),
            0,
        )
        for i, byte in enumerate(self.bytes):
            self.add(
                f"document byte {i}",
                self.at_pointer("owned byte", self.owned.pointer + self.bv(i), 1),
                byte,
            )
        if (
            self.returns != [DESERIALIZED, DRIVER_RETURN]
            or self.errno_calls != 1
            or self.releases != [self.response, self.request]
            or self.owned not in self.regions
        ):
            raise ValueError("incomplete decoder or ownership transfer")

    def run_document(self, document):
        for head in WIPE_HEADS:
            wipe_step(self.image, head)
        errno_returns(self.image)
        # The predecessor executes and discharges the actual complete request on
        # this very state. Carry its stack, register expressions and allocations
        # directly into the kernel response; there is no assumed decoded Response.
        request = super().run()
        self.steps.clear()
        self.claims.clear()
        self.t.clearPathConstraints()
        self.kernel_reply(document)
        count = 0
        executed = []
        while count < 10000:
            pc = self.t.getConcreteRegisterValue(self.r.pc)
            self.steps.append(pc)
            self.add("response successor", self.word("pc"), pc)
            self.add("response stack alignment", self.word("sp") & self.bv(15), 0)
            if pc in WIPE_HEADS:
                self.clear_response(pc)
            elif pc == ERRNO_FROM_I32:
                self.errno_calls += 1
                # Both native paths return to X30 and preserve memory. Use their
                # verified frame and allow arbitrary values in the changed regs.
                lr = self.word("x30")
                for r in ("x0", "x8", "x9", "n", "z", "c", "v"):
                    self.t.symbolizeRegister(
                        getattr(self.r, r), "classified_errno_" + r
                    )
                self.reg(self.r.pc, lr)
            elif pc in (ALLOC, FREE, REALLOC, ZEROED):
                self.normal_allocator(pc)
            else:
                if pc in (DESERIALIZED, DRIVER_RETURN):
                    self.returns.append(pc)
                    base = self.word("sp") + (
                        self.bv(160) if pc == DESERIALIZED else self.bv(0)
                    )
                    self.checked_descriptor(base, True)
                ins = Instruction(pc, self.static(pc, 4, 5))
                if (
                    self.t.processing(ins) != EXCEPTION.NO_FAULT
                    or ins.getUndefinedRegisters()
                ):
                    raise ValueError("unsupported response instruction " + str(ins))
                for m, _ in ins.getLoadAccess():
                    if (
                        self.locate(m.getAddress(), m.getSize()) is self.response
                        and m.getAddress() + m.getSize()
                        > self.response.witness + REPLY_SIZE
                    ):
                        raise ValueError("decoder read beyond the returned CBOR")
                    self.access(m, False)
                for m, _ in ins.getStoreAccess():
                    self.access(m, True)
                executed.append(pc)
                if pc == OUTER_RET:
                    self.document_return()
                    break
            count += 1
        else:
            raise ValueError("issuer did not return")
        for path in self.t.getPathConstraints():
            guard = path.getTakenPredicate()
            if not guard.evaluate():
                raise ValueError("infeasible response branch")
            self.claims.append((f"response branch {path.getSourceAddress():#x}", guard))
        domain = self.a.land(self.domain)
        if not domain.evaluate():
            raise ValueError("invalid response placement witness")
        batches = {}
        for name, solver in [("Z3", SOLVER.Z3), ("Bitwuzla", SOLVER.BITWUZLA)]:
            self.t.setSolver(solver)
            batches[name] = self.verify_groups(domain)
        return dict(
            request_executed_code_sha256=request["executed_code_sha256"],
            response_executed_code_sha256=hashlib.sha256(
                b"".join(struct.pack("<Q", p) + self.static(p, 4, 5) for p in executed)
            ).hexdigest(),
            issuer_entry=hex(ENTRY),
            ioctl_svc=hex(SVC),
            deserializer_return=hex(DESERIALIZED),
            driver_return=hex(DRIVER_RETURN),
            issuer_ret_instruction=hex(OUTER_RET),
            document_bytes=DOCUMENT_SIZE,
            kernel_response_bytes=REPLY_SIZE,
            cbor_prefix=REPLY_HEADER.hex(),
            response_buffer_capacity=RESPONSE_CAPACITY,
            typed_attestation_tag=hex(ATTESTATION),
            wipes=[hex(p) for p in self.wipes],
            wipe_iterations_each=RESPONSE_CAPACITY,
            caller_stack_bytes=self.stack.size,
            response_instructions_outside_summaries=len(executed),
            response_conditions=len(self.claims),
            response_solver_batches=batches,
        )
