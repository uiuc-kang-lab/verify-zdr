"""Symbolically decode status-zero NSM responses that carry no attestation."""

from triton import CALLBACK, EXCEPTION, Instruction

from failure import CLASSIFIED, ERR_TAG, ERROR_RET, POISON_STORE, Failed, trace_hash
from request_execution import ALLOC, FREE, REALLOC, SVC, ZEROED
from response_execution import DESERIALIZED, DRIVER_RETURN
from response_loops import ERRNO_FROM_I32, WIPE_HEADS


def cbor_error(name):
    # A one-entry map of two definite UTF-8 strings, both shorter than 24 bytes.
    raw = name.encode("ascii")
    if len(raw) >= 24:
        raise ValueError("unsupported variant name length")
    return b"\xa1\x65Error" + bytes([0x60 + len(raw)]) + raw


class Returned(Failed):
    def rom(self, ctx, mem):
        address, size = mem.getAddress(), mem.getSize()
        if all(i in self.immutable for i in range(address, address + size)):
            return
        if any(
            flags == 4 and base <= address < address + size <= base + file_size
            for base, _, _, file_size, flags in self.segments
        ):
            ctx.setConcreteMemoryAreaValue(
                address, self.static(address, size, 4), False
            )
            self.immutable.update(range(address, address + size))

    def receive(self, payload):
        self.request, self.response = self.heap[-2:]
        self.releases, self.wipes = [], []
        self.read_offsets = set()
        for i, byte in enumerate(payload):
            self.mem(self.response.witness + i, self.bv(byte, 8))
        slot = self.word("x2") + self.bv(24)
        self.add(
            "response iovec length slot",
            slot,
            self.stack.pointer + self.bv(self.stack.size - 496),
        )
        self.mem(slot.evaluate(), self.bv(len(payload)))
        self.reg(self.r.x0, self.bv(0))
        self.reg(self.r.pc, self.bv(SVC + 4))
        self.t.addCallback(CALLBACK.GET_CONCRETE_MEMORY_VALUE, self.rom)
        self.t.clearPathConstraints()
        self.claims.clear()
        self.steps.clear()

    def check_instruction(self, pc, length):
        ins = Instruction(pc, self.static(pc, 4, 5))
        if self.t.processing(ins) != EXCEPTION.NO_FAULT or ins.getUndefinedRegisters():
            raise ValueError("unsupported response instruction " + str(ins))
        for mem, _ in ins.getLoadAccess():
            start, width = mem.getAddress(), mem.getSize()
            if self.locate(start, width) is self.response:
                offset = start - self.response.witness
                if offset + width > length:
                    raise ValueError("read beyond the returned response")
                self.read_offsets.update(range(offset, offset + width))
            self.access(mem, False)
        for mem, _ in ins.getStoreAccess():
            area = self.locate(mem.getAddress(), mem.getSize())
            if area is self.response:
                raise ValueError("decoder modified the returned payload")
            if area is self.issuer:
                if pc != POISON_STORE or mem.getSize() != 1:
                    raise ValueError("unexpected issuer write")
                self.add(
                    "poison field address",
                    mem.getLeaAst(),
                    self.issuer.pointer + self.bv(4),
                )
            else:
                self.access(mem, True)

    def follow(self, response_case):
        payload, code = response_case
        self.receive(payload)
        for _ in range(3200):
            pc = self.word("pc").evaluate()
            self.one_step(pc)
            if pc == ERRNO_FROM_I32:
                lr = self.word("x30")
                self.add("errno return", lr, CLASSIFIED)
                # Status zero discards this classifier's value. The classifier
                # frame is independently replayed for every input before this run.
                for n in ("x0", "x8", "x9", "n", "z", "c", "v"):
                    self.t.symbolizeRegister(
                        getattr(self.r, n), "classified_errno_" + n
                    )
                self.reg(self.r.pc, lr)
            elif pc in WIPE_HEADS:
                self.clear_response(pc)
            elif pc in (ALLOC, FREE, REALLOC, ZEROED):
                self.normal_allocator(pc)
            else:
                if pc == DESERIALIZED:
                    base = self.word("x29") - self.bv(80)
                    tag = self.at_pointer("serde tag address", base, 8)
                    self.add("serde variant", tag, ERR_TAG if payload else 2**64 - 1)
                    if payload:
                        self.add(
                            "serde subcode",
                            self.at_pointer("decoded error", base + self.bv(8), 4),
                            code,
                        )
                if pc == DRIVER_RETURN:
                    base = self.word("sp")
                    self.add(
                        "driver error discriminant",
                        self.at_pointer("driver tag", base, 8),
                        ERR_TAG,
                    )
                    self.add(
                        "driver error code",
                        self.at_pointer("driver code", base + self.bv(8), 4),
                        code,
                    )
                self.check_instruction(pc, len(payload))
                if pc == ERROR_RET:
                    self.returned()
                    break
        else:
            raise ValueError("missing native issuer return")
        for pc in (
            ERRNO_FROM_I32,
            0xB14090,
            0xB33FF8,
            DESERIALIZED,
            DRIVER_RETURN,
            POISON_STORE,
        ):
            if self.steps.count(pc) != 1:
                raise ValueError(f"missing unique native cut {pc:#x}")
        if self.wipes != list(WIPE_HEADS) or self.releases != [
            self.response,
            self.request,
        ]:
            raise ValueError("incomplete cleanup")
        if self.read_offsets != set(range(len(payload))):
            raise ValueError("decoder did not consume exactly the specified payload")
        return dict(
            code=code,
            payload_hex=payload.hex(),
            received_bytes=len(payload),
            response_load_bytes=len(self.read_offsets),
            steps=len(self.steps),
            trace_sha256=trace_hash(self.steps, self),
            solver_batches=self.verify_path(),
            obligations=len(self.claims),
            serde="Error" if payload else "DecodeError",
            return_error=19,
            poison=1,
            response_wipes=len(self.wipes),
            released_allocations=[r.size for r in self.releases],
        )
