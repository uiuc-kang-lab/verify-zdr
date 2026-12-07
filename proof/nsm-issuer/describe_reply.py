"""Execute the native DescribeNSM reply decoder and expose the actual owned result."""

import hashlib
import struct

from probe_execution import OPENAT, Probe
from request_execution import ALLOC, FREE, SVC, Counterexample
from response_execution import DESERIALIZED, Document
from response_loops import ERRNO_FROM_I32, WIPE_HEADS
from triton import (
    AST_NODE,
    CALLBACK,
    EXCEPTION,
    SOLVER,
    SOLVER_STATE,
    Instruction,
    MemoryAccess,
)

RETURN = 0xB13768


def text(value):
    data = value.encode("utf-8")
    if len(data) <= 23:
        return bytes([0x60 + len(data)]) + data
    if len(data) <= 255:
        return bytes([0x78, len(data)]) + data
    raise ValueError("text exceeds the selected wire profile")


def reply_bytes(module, versions, max_pcrs, digest="SHA384", locked=()):
    def uint(n):
        if 0 <= n < 24:
            return bytes([n])
        if 24 <= n <= 255:
            return bytes([24, n])
        if 256 <= n <= 65535:
            return bytes([25, n >> 8, n & 255])
        raise ValueError("outside the u16 wire profile")

    if len(locked) > 23:
        raise ValueError("PCR array exceeds the selected wire profile")
    fields = {
        "version_major": uint(versions[0]),
        "version_minor": uint(versions[1]),
        "version_patch": uint(versions[2]),
        "module_id": text(module),
        "max_pcrs": uint(max_pcrs),
        "locked_pcrs": bytes([0x80 + len(locked)]) + b"".join(map(uint, locked)),
        "digest": text(digest),
    }
    wire = bytearray(b"\xa1" + text("DescribeNSM") + b"\xa7")
    offsets = {}
    for name in sorted(fields, key=lambda k: text(k)):
        wire.extend(text(name))
        offsets[name] = len(wire)
        wire.extend(fields[name])
    return bytes(wire), offsets


class ReachedRejection(Exception):
    """The raw response reached and executed the Nsm::open error return."""


class Describe(Probe):
    def __init__(
        self,
        image,
        max_pcrs=32,
        locked=(),
        module_length=8,
        versions=(1, 2, 3),
        digest="SHA384",
    ):
        super().__init__(image)
        self.maximum = max_pcrs
        self.module_length = module_length
        self.version_witnesses = versions
        self.digest = digest
        self.accepts = module_length > 0 and digest == "SHA384" and max_pcrs >= 3
        self.tree = None
        self.returned_owned = False
        self.rejecting = False
        self.release_order = []
        self.literal_callback = None
        self.locked = locked
        self.suffix = {}
        self.literals = set()

    def region(self, name, witness, size, writable=True):
        r = super().region(name, witness, size, writable)
        if name in ("buffer_2", "owned_module", "pcr_node"):
            self.domain.append(self.a.equal(r.pointer & self.bv(15), self.bv(0)))
        return r

    def initialize_probe(self, cancellable, debug):
        super().initialize_probe(cancellable, debug)
        self.outer_frame = {
            r: self.word(r) for r in ("sp", "x30", *(f"x{i}" for i in range(19, 30)))
        }
        # The parent test used a typed return oracle. Remove its hypothetical
        # module allocation and every premise involving its four placeholder
        # variables. Nothing from the typed oracle is used by this execution.
        self.regions.remove(self.module)
        obsolete = {"module_id", "module_capacity", "module_length", "max_pcrs"}

        def has_old(term):
            return any(
                n.getSymbolicVariable().getAlias() in obsolete
                for n in self.a.search(term, AST_NODE.VARIABLE)
            )

        self.domain = [term for term in self.domain if not has_old(term)]
        self.module = None

    def kernel(self):
        self.response = self.heap[-1]
        self.request = self.heap[-2]
        self.check_value("ioctl syscall", "x8", 29)
        self.check_value("ioctl fd", "x0", self.a.sx(32, self.fd))
        self.check_value("ioctl command", "x1", 0xFFFFFFFFC0200A00)
        msg = self.word("x2")
        for k, v in enumerate((self.request.pointer, 12, self.response.pointer, 12288)):
            self.add(
                "Describe iovec", self.at_pointer("message", msg + self.bv(8 * k), 8), v
            )
        for i, b in enumerate(b"\x6bDescribeNSM"):
            self.add(
                "Describe request",
                self.at_pointer("request", self.request.pointer + self.bv(i), 1),
                b,
            )
        if self.static(SVC, 4, 5) != bytes.fromhex("010000d4"):
            raise Counterexample("missing ioctl trap")
        top = self.stack.witness + self.stack.size
        for address in set(range(top - 4096, top)) - self.represented_stack:
            self.t.symbolizeMemory(
                MemoryAccess(address, 1), f"decoder_stack_{address:x}"
            )
            self.represented_stack.add(address)
        wire, off = reply_bytes(
            "a" * self.module_length,
            self.version_witnesses,
            self.maximum,
            self.digest,
            self.locked,
        )
        self.wire_size = len(wire)
        dst = self.response.witness
        self.t.setConcreteMemoryAreaValue(dst, wire)
        self.module_bytes = []
        for i in range(self.module_length):
            v = self.symbol(f"ascii_module_byte_{i}", ord("a") + i % 26, 8)
            self.domain.append(self.a.bvult(v, self.bv(128, 8)))
            self.mem(
                dst + off["module_id"] + (1 if self.module_length <= 23 else 2) + i, v
            )
            self.module_bytes.append(v)
        self.indices = []
        for i, value in enumerate(self.locked):
            v = self.symbol(f"wire_locked_pcr_{i}", value, 8)
            self.domain.append(self.a.bvult(v, self.bv(24, 8)))
            if self.indices:
                self.domain.append(self.a.bvult(self.indices[-1], v))
            self.indices.append(v)
            self.mem(dst + off["locked_pcrs"] + 1 + i, v)

        def wire_u16(name, witness):
            width = 8 if witness <= 255 else 16
            v = self.symbol("wire_" + name, witness, width)
            at = dst + off[name]
            if witness < 24:
                self.domain.append(self.a.bvult(v, self.bv(24, 8)))
                self.mem(at, v)
            elif width == 8:
                self.domain.append(self.a.bvuge(v, self.bv(24, 8)))
                self.mem(at + 1, v)
            else:
                self.domain.append(self.a.bvuge(v, self.bv(256, 16)))
                self.mem(at + 1, self.a.extract(15, 8, v))
                self.mem(at + 2, self.a.extract(7, 0, v))
            return self.a.zx(8, v) if width == 8 else v

        self.versions = [
            wire_u16(name, v)
            for name, v in zip(
                ("version_major", "version_minor", "version_patch"),
                self.version_witnesses,
                strict=True,
            )
        ]
        self.pcrs = wire_u16("max_pcrs", self.maximum)
        self.domain.append(
            (self.a.bvuge if self.maximum >= 3 else self.a.bvult)(
                self.pcrs, self.bv(3, 16)
            )
        )
        self.received = hashlib.sha256(
            self.t.getConcreteMemoryAreaValue(dst, len(wire))
        ).hexdigest()
        self.mem((msg + self.bv(24)).evaluate(), self.bv(len(wire)))
        self.reg(self.r.x0, self.bv(0))
        self.reg(self.r.pc, self.bv(SVC + 4))
        self.events.append("injected_DescribeNSM_CBOR")
        self.wipes = []
        self.releases = []
        if not self.module_length:
            self.length = self.bv(0)
            self.capacity = self.bv(0)

    def alloc_return(self, pc):
        sp = self.word("sp")
        concrete = sp.evaluate()
        self.add(
            "allocator SP",
            sp,
            self.stack.pointer + self.bv(concrete - self.stack.witness),
        )
        # On return the callee may have overwritten every previously defined
        # byte below its incoming SP. New reads outside this ledger are rejected.
        for address in self.represented_stack:
            if address < concrete:
                self.t.symbolizeMemory(
                    MemoryAccess(address, 1),
                    f"allocator_scratch_{len(self.steps)}_{address:x}",
                )
        if pc == ALLOC:
            if self.module is not None:
                if not self.locked or self.tree is not None:
                    raise ValueError("unexpected response allocation")
                self.check_value("PCR node size", "x0", 40)
                self.check_value("PCR node alignment", "x1", 8)
                self.tree = self.region("pcr_node", 0x69000000, 40)
                for i in range(40):
                    self.t.symbolizeMemory(
                        MemoryAccess(self.tree.witness + i, 1), f"new_pcr_node_{i}"
                    )
                self.return_call("pcr_node_allocate", self.tree.pointer)
                return
            self.check_value("owned module allocation extent", "x0", self.module_length)
            self.check_value("owned module allocation alignment", "x1", 1)
            self.module = self.region("owned_module", 0x68000000, self.module_length)
            for i in range(self.module_length):
                self.t.symbolizeMemory(
                    MemoryAccess(self.module.witness + i, 1), f"new_module_{i}"
                )
            self.capacity = self.bv(self.module_length)
            self.length = self.bv(self.module_length)
            self.return_call("owned_module_allocate", self.module.pointer)
        else:
            area = (self.response, self.request)[len(self.releases)]
            self.check_value("released buffer", "x0", area.pointer)
            self.check_value("released capacity", "x1", area.size)
            self.check_value("released alignment", "x2", 1)
            if area is self.response:
                if self.wipes != list(WIPE_HEADS):
                    raise ValueError("response released before both clear loops")
                for i in range(area.size):
                    self.add(
                        "cleared ioctl buffer at free",
                        self.t.getMemoryAst(MemoryAccess(area.witness + i, 1)),
                        0,
                    )
            self.regions.remove(area)
            self.releases.append(area)
            self.return_call("free_" + area.name)

    def check_result(self, ptr):
        for i, v in enumerate(
            [self.capacity, self.module.pointer if self.module else 1, self.length]
        ):
            self.add(
                "actual owned String header",
                self.at_pointer("String field", ptr + self.bv(i * 8), 8),
                v,
            )
        for i, v in enumerate(self.module_bytes):
            self.add(
                "owned module byte " + str(i),
                self.at_pointer(
                    "owned module address", self.module.pointer + self.bv(i), 1
                ),
                v,
            )

        def read(label, base, off, n):
            return self.at_pointer(label, base + self.bv(off), n)

        self.add(
            "PCR set root",
            read("root", ptr, 24, 8),
            self.tree.pointer if self.tree else 0,
        )
        self.add("PCR set length", read("set length", ptr, 40, 8), len(self.indices))
        if self.tree:
            self.add("PCR root height", read("height", ptr, 32, 8), 0)
            self.add(
                "PCR root has no parent", read("parent", self.tree.pointer, 0, 8), 0
            )
            self.add(
                "PCR leaf length",
                read("node length", self.tree.pointer, 10, 2),
                len(self.indices),
            )
            for i, v in enumerate(self.indices):
                self.add(
                    "PCR key " + str(i),
                    read("node key", self.tree.pointer, 12 + 2 * i, 2),
                    self.a.zx(8, v),
                )
        self.add(
            "decoded digest tag",
            self.at_pointer("digest", ptr + self.bv(48), 4),
            ("SHA256", "SHA384", "SHA512").index(self.digest),
        )
        for i, v in enumerate(self.versions):
            self.add(
                "returned version " + str(i),
                self.at_pointer("version field", ptr + self.bv(52 + 2 * i), 2),
                v,
            )
        self.add(
            "returned max_pcrs",
            self.at_pointer("max PCR field", ptr + self.bv(58), 2),
            self.pcrs,
        )

    def accepted_describe(self):
        self.kernel()
        prefix = self.steps
        self.steps = []

        def map_literal(ctx, m):
            addr, size = m.getAddress(), m.getSize()
            if all(a in self.immutable for a in range(addr, addr + size)):
                return
            if any(
                base <= addr < addr + size <= base + fs and flags == 4
                for base, _, _, fs, flags in self.segments
            ):
                ctx.setConcreteMemoryAreaValue(addr, self.static(addr, size, 4), False)
                self.immutable.update(range(addr, addr + size))
                self.literals.update(range(addr, addr + size))

        self.literal_callback = map_literal
        self.t.addCallback(CALLBACK.GET_CONCRETE_MEMORY_VALUE, map_literal)
        decoded = False
        for _ in range(25000):
            pc = self.word("pc").evaluate()
            self.steps.append(pc)
            self.add("decoder next PC", self.word("pc"), pc)
            self.add("decoder SP alignment", self.word("sp") & self.bv(15), 0)
            if pc in WIPE_HEADS:
                Document.clear_response(self, pc)
            elif pc == ERRNO_FROM_I32:
                lr = self.word("x30")
                for r in ("x0", "x8", "x9", "n", "z", "c", "v"):
                    self.t.symbolizeRegister(
                        getattr(self.r, r), "classified_errno_" + r
                    )
                self.reg(self.r.pc, lr)
            elif pc in (ALLOC, FREE):
                self.alloc_return(pc)
            elif pc == RETURN:
                self.check_result(self.driver_out)
                self.returned_owned = True
                for r, v in self.driver_regs.items():
                    if r != "x30":
                        self.add("driver restored " + r, self.word(r), v)
                if not decoded or self.releases != [self.response, self.request]:
                    raise Counterexample("missing owned decoder return")
                break
            else:
                if pc == DESERIALIZED:
                    self.check_result(self.word("sp") + self.bv(160))
                    decoded = True
                ins = Instruction(pc, self.static(pc, 4, 5))
                if (
                    self.t.processing(ins) != EXCEPTION.NO_FAULT
                    or ins.getUndefinedRegisters()
                ):
                    raise ValueError("unsupported Describe instruction " + str(ins))
                for m, _ in ins.getLoadAccess():
                    if (
                        self.locate(m.getAddress(), m.getSize()) is self.response
                        and m.getAddress() + m.getSize()
                        > self.response.witness + self.wire_size
                    ):
                        raise ValueError("decoder read past kernel reply: " + str(ins))
                    self.access(m, False)
                    if (
                        self.locate(m.getAddress(), m.getSize()) is self.stack
                        and not set(range(m.getAddress(), m.getAddress() + m.getSize()))
                        <= self.represented_stack
                    ):
                        raise ValueError("undefined decoder stack input " + str(ins))
                for m, _ in ins.getStoreAccess():
                    self.access(m, True)
                    if self.locate(m.getAddress(), m.getSize()) is self.stack:
                        self.represented_stack.update(
                            range(m.getAddress(), m.getAddress() + m.getSize())
                        )
        else:
            raise ValueError("native decoder did not return")
        self.suffix = {
            "instructions_and_cuts": len(self.steps),
            "wire_bytes": self.wire_size,
            "pc_sha256": hashlib.sha256(
                b"".join(struct.pack("<Q", pc) for pc in self.steps)
            ).hexdigest(),
            "wire_witness_sha256": self.received,
            "ro_bytes": len(self.literals),
        }
        self.steps = prefix

    def hook(self, pc):
        if self.returned_owned and pc == 0xB137C8:
            if self.accepts:
                raise Counterexample("valid decoded fields rejected")
            self.rejecting = True
            self.events.append("entered_rejection")
            # At this single-threaded startup the musl AIO-active BSS flag is
            # still clear. Verify its actual initial PT_LOAD zero-fill binding.
            addr = 0xBC2110
            if not any(
                flags == 6 and base + filesz <= addr and addr + 4 <= base + size
                for base, size, _, filesz, flags in self.segments
            ):
                raise ValueError("AIO global is outside zero-filled data")
            self.t.setConcreteMemoryAreaValue(addr, bytes(4))
            self.immutable.update(range(addr, addr + 4))
            self.t.setConcreteMemoryAreaValue(0xBB0A90, self.static(0xBB0A90, 8, 6))
            self.immutable.update(range(0xBB0A90, 0xBB0A98))
            return False
        if self.rejecting and pc == 0xB85E84:
            # DMB ISH orders accesses and alters no register or addressable
            # memory in this single-threaded, non-interfering execution.
            if self.static(pc, 4, 5) != bytes.fromhex("bf3b03d5"):
                raise Counterexample("missing close DMB ISH")
            self.reg(self.r.pc, self.bv(pc + 4))
            return True
        if self.rejecting and pc in OPENAT:
            if self.static(pc, 4, 5) != bytes.fromhex("010000d4"):
                raise Counterexample("missing close trap")
            self.check_value("close syscall", "x8", 57)
            self.check_value("close opened fd", "x0", self.a.sx(32, self.fd))
            self.reg(self.r.x0, self.bv(0))
            self.reg(self.r.pc, self.bv(pc + 4))
            self.events.append("successful_close")
            return True
        if self.rejecting and pc == 0xB13844:
            if self.events.count("successful_close") != 1:
                raise Counterexample("missing unique descriptor close")
            ins = Instruction(pc, self.static(pc, 4, 5))
            if (
                self.t.processing(ins) != EXCEPTION.NO_FAULT
                or ins.getUndefinedRegisters()
            ):
                raise ValueError("unsupported rejection return")
            if ins.getLoadAccess() or ins.getStoreAccess():
                raise ValueError("reject return touched memory")
            self.check_value("returned rejection error", "x0", 0x200000013)
            for r, value in self.outer_frame.items():
                self.check_value("rejection restores " + r, r, value)
            self.check_value("returned to controller", "pc", self.outer_frame["x30"])
            raise ReachedRejection()
        if self.returned_owned and pc == 0xB13790 and not self.accepts:
            raise Counterexample("invalid decoded fields admitted")
        if self.returned_owned and pc == 0xB134E4:
            self.check_value(
                "set destructor receiver",
                "x0",
                self.driver_out + self.bv(88 if self.rejecting else 24),
            )
            self.events.append("entered_owned_set_destructor")
            return False
        if self.returned_owned and pc == FREE:
            area = self.module if not self.release_order else self.tree
            if area is None or area not in self.regions:
                raise ValueError("unexpected owned reply free")
            label = "module" if area is self.module else "pcr_node"
            self.check_value("free owned " + label, "x0", area.pointer)
            self.check_value("free size " + label, "x1", area.size)
            self.check_value(
                "free alignment " + label, "x2", 1 if label == "module" else 8
            )
            self.regions.remove(area)
            self.release_order.append(label)
            self.return_call("release_" + label)
            return True
        return super().hook(pc)

    def verify_groups(self, domain):
        # Checking one conjunction per solver amortizes its initialization.
        # The prior checker also diagnoses individual obligations if this
        # query times out or has a counterexample.
        good = self.a.land([node for _, node in self.claims])
        _, status, _ = self.t.getModel(
            self.a.land([domain, self.a.lnot(good)]), status=True, timeout=30000
        )
        if status == SOLVER_STATE.UNSAT:
            return 1
        return super().verify_groups(domain)

    def run_describe(self, cancellable=0, debug=False):
        try:
            outer = super().run_probe(cancellable, debug)
        except ReachedRejection:
            for p in self.t.getPathConstraints():
                self.claims.append(("rejection branch", p.getTakenPredicate()))
            dom = self.a.land(self.domain)
            if not dom.evaluate():
                raise ValueError("invalid rejection witness")
            for name, solver in (("Z3", SOLVER.Z3), ("Bitwuzla", SOLVER.BITWUZLA)):
                self.t.setSolver(solver)
                self.solver_batches[name] = self.verify_groups(dom)
            outer = {
                "instructions_and_cuts": len(self.steps),
                "symbolic_checks": len(self.claims),
                "solver_batches": self.solver_batches,
                "events": self.events,
                "pc_sha256": hashlib.sha256(
                    b"".join(struct.pack("<Q", p) for p in self.steps)
                ).hexdigest(),
            }
        finally:
            if self.literal_callback:
                self.t.removeCallback(
                    CALLBACK.GET_CONCRETE_MEMORY_VALUE, self.literal_callback
                )
                self.literal_callback = None
        expected = (["module"] if self.module_length else []) + (
            ["pcr_node"] if self.locked else []
        )
        if self.release_order != expected:
            raise Counterexample("owned allocations survive probe")

        out = outer | {"reply_decode": self.suffix, "accepted": self.accepts}
        return out
