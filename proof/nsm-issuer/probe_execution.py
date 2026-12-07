"""Follow the linked device open, typed probe return and guarded worker handoff."""

import hashlib
import struct

from request_execution import ALLOC, REALLOC, SVC, ZEROED, Counterexample, Request
from triton import EXCEPTION, SOLVER, Instruction, MemoryAccess

PROBE = 0xB13728
OPENAT = {0xB8DF3C, 0xB8E08C}
DESCRIBE = 0xB13ED0
WORKER_HANDLE = 0xB0CAB0
NSM_PATH = b"/dev/nsm\0"


class Probe(Request):
    def initialize_probe(self, cancellable, debug):
        self.havoc("initial_volatile")
        for i in range(19, 31):
            self.t.symbolizeRegister(getattr(self.r, f"x{i}"), f"initial_x{i}")
        self.stack = self.region("private_stack", 0x11000000, 0x33000)
        self.platform = self.region("platform", 0x22000000, 12)
        self.tls = self.region("thread", 0x33000000, 256)
        self.module = self.region("module_id", 0x44000000, 1, False)
        self.domain.append(self.a.equal(self.stack.pointer & self.bv(15), self.bv(0)))
        top = self.stack.witness + self.stack.size
        self.represented_stack = set(range(top - 2400, top))
        self.stack_low = top
        self.top = self.stack.pointer + self.bv(self.stack.size)
        # The probe is entered at the actual return link established by the
        # successful hardening proof. Main constructed None in the platform.
        self.reg(self.r.sp, self.top - self.bv(64))
        self.reg(self.r.x19, self.platform.pointer)
        self.reg(self.r.x30, self.bv(0xB0BEA0))
        self.reg(self.r.pc, self.bv(PROBE))
        self.reg(self.r.tpidr_el0, self.tls.pointer + self.bv(200))
        for address in [
            *range(top - 2400, top),
            *range(self.platform.witness, self.platform.witness + 12),
            *range(self.tls.witness, self.tls.witness + 256),
        ]:
            self.t.symbolizeMemory(MemoryAccess(address, 1), f"initial_{address:x}")
        self.mem(self.platform.witness + 8, self.bv(2, 8))
        cancel_mode = self.symbol("cancellation_state", (1, 0, 2)[int(cancellable)], 8)
        guard = (
            self.a.bvugt(cancel_mode, self.bv(1, 8))
            if int(cancellable) == 2
            else self.a.equal(cancel_mode, self.bv(int(not cancellable), 8))
        )
        self.domain.append(guard)
        self.mem(self.tls.witness + 48, cancel_mode)
        self.mem(self.tls.witness + 44, self.bv(0, 32))
        self.fd = self.symbol("nonnegative_openat_fd", 37, 32)
        self.parent = self.symbol("original_supervisor_pid", 123, 32)
        self.domain.extend(
            [
                self.a.bvsge(self.fd, self.bv(0, 32)),
                self.a.bvsgt(self.parent, self.bv(0, 32)),
            ]
        )
        # Success with an arbitrary valid nonempty module ID and PCR count.
        self.capacity = self.symbol("module_capacity", 1)
        self.length = self.symbol("module_length", 1)
        self.pcrs = self.symbol("max_pcrs", 32, 16)
        self.domain.extend(
            [
                self.a.bvsgt(self.length, self.bv(0)),
                self.a.bvsge(self.capacity, self.length),
                self.a.bvuge(self.pcrs, self.bv(3, 16)),
            ]
        )
        end = self.module.pointer + self.capacity
        self.domain.append(self.a.bvugt(end, self.module.pointer))
        for area in self.regions:
            if area is not self.module:
                self.domain.append(
                    self.a.lor(
                        [
                            self.a.bvule(end, area.pointer),
                            self.a.bvule(
                                area.pointer + self.bv(area.size), self.module.pointer
                            ),
                        ]
                    )
                )
        for base, n, *_ in self.segments:
            self.domain.append(
                self.a.lor(
                    [
                        self.a.bvule(end, self.bv(base)),
                        self.a.bvule(self.bv(base + n), self.module.pointer),
                    ]
                )
            )
        for p, n, flags in [
            (0x202DE8, 8, 4),
            (0xBB0A28, 8, 6),
            (0xBB0A38, 8, 6),
            (0x200640, 32, 4),
            (0x200250, 16, 4),
            (0x5EF686, 11, 4),
        ]:
            self.t.setConcreteMemoryAreaValue(p, self.static(p, n, flags))
            self.immutable.update(range(p, p + n))
        # Rust's mutable maximum log level is not device output. Check both
        # native logging branches with arbitrary values in their respective ranges.
        log = self.symbol("max_log_level", 4 if debug else 0)
        self.mem(0xBC1800, log)
        self.immutable.update(range(0xBC1800, 0xBC1808))
        self.domain.append((self.a.bvuge if debug else self.a.bvult)(log, self.bv(4)))
        self.events = []
        self.reached = set()

    def check_value(self, name, register, value):
        self.add(name, self.word(register), value)

    def return_call(self, tag, out=None):
        lr = self.word("x30")
        self.havoc(tag)
        self.reg(self.r.pc, lr)
        if out is not None:
            self.reg(self.r.x0, out)
        self.events.append(tag)

    def handle_syscall(self, pc, expected):
        if self.static(pc, 4, 5) != bytes.fromhex("010000d4"):
            raise Counterexample("kernel cut does not contain SVC")
        self.check_value("kernel number", "x8", expected)
        if pc in OPENAT:
            self.check_value("openat dirfd", "x0", 2**64 - 100)
            self.check_value("openat flags", "x2", 0xA0002)
            self.check_value("openat mode", "x3", 0)
            path = self.word("x1")
            for i, b in enumerate(NSM_PATH):
                self.add(
                    f"device path byte {i}",
                    self.at_pointer("path address", path + self.bv(i), 1),
                    b,
                )
            self.reg(self.r.x0, self.a.zx(32, self.fd))
            self.events.append("openat")
        else:
            self.check_value("F_SETFD descriptor", "x0", self.a.zx(32, self.fd))
            self.check_value("F_SETFD command", "x1", 2)
            self.check_value("close-on-exec flag", "x2", 1)
            self.reg(self.r.x0, self.symbol("arbitrary_fcntl_return", 2**64 - 1))
            self.events.append("fcntl")
        self.reg(self.r.pc, self.bv(pc + 4))

    def begin_describe(self):
        self.check_value("DescribeNSM original fd", "w0", self.fd)
        self.add(
            "DescribeNSM variant",
            self.at_pointer("request", self.word("x1"), 8),
            0x8000000000000004,
        )
        out = self.word("x8")
        self.check_value("Describe response destination", "sp", out)
        self.driver_regs = {
            k: self.word(k) for k in ("sp", "x30", *(f"x{i}" for i in range(19, 30)))
        }
        self.driver_out = out
        self.events.append("DescribeNSM")

    def accepted_describe(self):
        # The Linux response and its normal typed decode into an allocated,
        # nonempty DescribeNSM response are a named callee contract.
        self.check_value("ioctl syscall", "x8", 29)
        self.check_value("ioctl original descriptor", "x0", self.a.sx(32, self.fd))
        self.check_value("ioctl command", "x1", 0xFFFFFFFFC0200A00)
        message = self.word("x2")
        if len(self.heap) != 3:
            raise ValueError(
                f"unexpected request allocation history: {self.allocations}"
            )
        req, resp = self.heap[-2:]
        for k, v in enumerate((req.pointer, 12, resp.pointer, 12288)):
            self.add(
                "DescribeNSM iovec",
                self.at_pointer("iovec", message + self.bv(8 * k), 8),
                v,
            )
        for i, byte in enumerate(b"\x6bDescribeNSM"):
            self.add(
                f"DescribeNSM wire byte {i}",
                self.at_pointer("encoded request", req.pointer + self.bv(i), 1),
                byte,
            )
        if self.static(SVC, 4, 5) != bytes.fromhex("010000d4"):
            raise Counterexample("missing NSM ioctl trap")
        for r in (req, resp):
            self.regions.remove(r)
        self.havoc("typed_driver_return")
        for r, v in self.driver_regs.items():
            self.reg(getattr(self.r, r), v)
        dest = self.driver_out.evaluate()
        self.represented_stack.update(range(dest, dest + 64))
        # Only this procedure's response object is modified. Other consumed
        # fields are unconstrained except the ordinary typed success contract.
        for i in range(64):
            self.t.symbolizeMemory(MemoryAccess(dest + i, 1), f"response_{i}")
        for offset, value in [
            (0, self.capacity),
            (8, self.module.pointer),
            (16, self.length),
            (48, self.bv(1, 32)),
            (58, self.pcrs),
        ]:
            self.mem(dest + offset, value)
        self.reg(self.r.pc, self.driver_regs["x30"])
        self.events.append("typed_DescribeNSM_return")

    def allocate(self, pc):
        number = len(self.heap)
        retained = []
        if pc == REALLOC:
            old = self.heap[-1]
            for r, v in (("x0", old.pointer), ("x1", old.size), ("x2", 1)):
                self.check_value("request realloc argument", r, v)
            retained = [
                self.t.getMemoryAst(MemoryAccess(old.witness + i, 1))
                for i in range(old.size)
            ]
            self.regions.remove(old)
            size_reg = "x3"
        else:
            self.check_value("buffer alignment", "x1", 1)
            size_reg = "x0"
        size = self.word(size_reg).evaluate()
        if (pc, size) not in ((ALLOC, 8), (REALLOC, 16), (ZEROED, 12288)):
            raise ValueError(f"unexpected allocation {pc:#x}, {size}")
        self.check_value("buffer extent", size_reg, size)
        area = self.region(f"buffer_{number}", 0x55000000 + 0x10000 * number, size)
        self.heap.append(area)
        self.allocations.append((hex(pc), size))
        if pc != ZEROED:
            for i in range(size):
                self.mem(
                    area.witness + i,
                    retained[i]
                    if i < len(retained)
                    else self.symbol(f"raw_{number}_{i}", 0, 8),
                )
        self.return_call("allocate_" + str(size), area.pointer)

    def hook(self, pc):
        if pc in OPENAT:
            self.handle_syscall(pc, 56)
        elif pc == 0xB86B3C:
            self.handle_syscall(pc, 25)
        elif pc == 0xB8DEF4:
            # Triton lacks CCMN. On this ordinary returning open the incoming NE
            # holds and nonnegative int32 fd + 4 has N=Z=C=V=0 as a 64-bit add.
            if self.static(pc, 4, 5) != bytes.fromhex("001844ba"):
                raise Counterexample("unbound CCMN instruction")
            self.check_value("CCMN predicate", "z", 0)
            self.check_value("CCMN operand", "x0", self.a.zx(32, self.fd))
            x = self.word("x0")
            total = self.a.zx(1, x) + self.bv(4, 65)
            low = self.a.extract(63, 0, total)
            flags = {
                "n": self.a.extract(63, 63, low),
                "z": self.a.ite(
                    self.a.equal(low, self.bv(0)), self.bv(1, 1), self.bv(0, 1)
                ),
                "c": self.a.extract(64, 64, total),
                "v": self.a.extract(63, 63, (~x) & low),
            }
            for r, flag in flags.items():
                self.add("CCMN " + r, flag, 0)
                self.reg(getattr(self.r, r), flag)
            self.reg(self.r.pc, self.bv(pc + 4))
        elif pc == DESCRIBE:
            self.begin_describe()
            return False
        elif pc == SVC:
            self.accepted_describe()
        elif pc in (ALLOC, REALLOC, ZEROED):
            self.allocate(pc)
        elif pc in (0xB39DB8, 0xB134E4, 0xB0F1D8):
            tag = {
                0xB39DB8: "debug_log",
                0xB134E4: "drop_pcr_set",
                0xB0F1D8: "drop_module_id",
            }[pc]
            if tag == "drop_module_id":
                self.check_value("drop module pointer", "x0", self.module.pointer)
                self.check_value("drop module capacity", "x1", self.capacity)
            self.return_call(tag)
        elif pc == 0xB8FD40:
            self.return_call("getpid", self.a.zx(32, self.parent))
        elif pc == 0xB89C50:
            self.return_call("fork_child", self.bv(0))
        elif pc == 0xB86CAC:
            for i, value in enumerate([1, 9, 0, 0, 0]):
                self.check_value("child protection argument", f"x{i}", value)
            self.return_call("parent_death_guard", self.bv(0))
        elif pc == 0xB8FD4C:
            self.return_call("getppid", self.a.zx(32, self.parent))
        else:
            return False
        return True

    def run_probe(self, cancellable=False, debug=False):
        self.initialize_probe(cancellable, debug)
        while len(self.steps) < 2500:
            pc = self.t.getConcreteRegisterValue(self.r.pc)
            self.steps.append(pc)
            self.add("next PC", self.word("pc"), pc)
            self.add("aligned SP", self.word("sp") & self.bv(15), 0)
            if pc == WORKER_HANDLE:
                break
            if pc == 0xB13748:
                self.check_value("nsm_init returns openat fd", "w0", self.fd)
            if pc == 0xB0BEA0:
                self.check_value(
                    "Nsm::open unpoisoned returned fd", "x0", self.a.zx(32, self.fd)
                )
            if pc == 0xB0CA58:
                self.check_value(
                    "guarded worker owns platform", "x0", self.platform.pointer
                )
                self.add(
                    "inherited fd",
                    self.at_pointer("inherited", self.platform.pointer + self.bv(4), 4),
                    self.fd,
                )
                self.add(
                    "inherited poison",
                    self.at_pointer("inherited", self.platform.pointer + self.bv(8), 1),
                    0,
                )
            if pc in (0xB13748, 0xB0BEA0, 0xB0CA58):
                self.reached.add(pc)
            if self.hook(pc):
                continue
            i = Instruction(pc, self.static(pc, 4, 5))
            if self.t.processing(i) != EXCEPTION.NO_FAULT or i.getUndefinedRegisters():
                raise ValueError("unsupported probe instruction " + str(i))
            for m, _ in i.getLoadAccess():
                self.access(m, False)
                if self.locate(m.getAddress(), m.getSize()) is self.stack:
                    touched = set(range(m.getAddress(), m.getAddress() + m.getSize()))
                    if (
                        not touched <= self.represented_stack
                        and i.getDisassembly() != "ldr xzr, [sp]"
                    ):
                        raise ValueError("uninitialized stack read " + str(i))
            for m, _ in i.getStoreAccess():
                self.access(m, True)
                if self.locate(m.getAddress(), m.getSize()) is self.stack:
                    self.represented_stack.update(
                        range(m.getAddress(), m.getAddress() + m.getSize())
                    )
        else:
            raise ValueError("worker handle not reached")
        self.check_value("worker frame", "sp", self.top - self.bv(64 + 96 + 0x324C0))
        sp = self.word("sp")
        self.add(
            "worker saved descriptor",
            self.at_pointer("worker fd", sp + self.bv(72), 4),
            self.fd,
        )
        self.add(
            "worker saved poison",
            self.at_pointer("worker poison", sp + self.bv(76), 1),
            0,
        )
        self.add(
            "worker consumed platform option",
            self.at_pointer("platform tag", self.platform.pointer + self.bv(8), 1),
            2,
        )
        for p in self.t.getPathConstraints():
            self.claims.append(("branch predicate", p.getTakenPredicate()))
        if self.reached != {0xB13748, 0xB0BEA0, 0xB0CA58}:
            raise Counterexample("missing checked handle edge")
        domain = self.a.land(self.domain)
        if not domain.evaluate():
            raise ValueError("invalid witness")
        for name, solver in [("Z3", SOLVER.Z3), ("Bitwuzla", SOLVER.BITWUZLA)]:
            self.t.setSolver(solver)
            self.solver_batches[name] = self.verify_groups(domain)
        return {
            "instructions_and_cuts": len(self.steps),
            "symbolic_checks": len(self.claims),
            "solver_batches": self.solver_batches,
            "events": self.events,
            "pc_sha256": hashlib.sha256(
                b"".join(struct.pack("<Q", p) for p in self.steps)
            ).hexdigest(),
        }


def reply_guard(image, case):
    """Characterize the caller's admission predicate for arbitrary returned fields."""
    q = Request(image)
    q.stack = q.region("response_frame", 0x11000000, 192)
    q.stack_low = q.stack.witness + 192
    q.reg(q.r.sp, q.stack.pointer)
    q.reg(q.r.pc, q.bv(0xB13768))
    fields = [
        q.symbol("capacity_or_tag", 2**63 if case == 0 else 1),
        q.symbol("digest_tag", 2 if case == 1 else 1, 32),
        q.symbol("module_length", 0 if case == 2 else 1),
        q.symbol("max_pcrs", 2 if case == 3 else 3, 16),
    ]
    for off, value in zip((0, 48, 16, 58), fields, strict=True):
        q.mem(q.stack.witness + off, value)
    passed = [
        q.a.bvsge(fields[0], q.bv(0)),
        q.a.equal(fields[1], q.bv(1, 32)),
        q.a.distinct(fields[2], q.bv(0)),
        q.a.bvuge(fields[3], q.bv(3, 16)),
    ]
    for _ in range(16):
        pc = q.word("pc").evaluate()
        q.steps.append(pc)
        if pc in (0xB13790, 0xB137C8):
            break
        ins = Instruction(pc, q.static(pc, 4, 5))
        if (
            q.t.processing(ins) != EXCEPTION.NO_FAULT
            or ins.getUndefinedRegisters()
            or ins.getStoreAccess()
        ):
            raise ValueError("unsupported probe gate instruction " + str(ins))
        for access, _ in ins.getLoadAccess():
            q.access(access, False)
    else:
        raise ValueError("probe tag gate endpoint missing")
    if pc != (0xB13790 if case == 4 else 0xB137C8):
        raise Counterexample("wrong Describe reply decision")
    expected = passed if case == 4 else [*passed[:case], q.a.lnot(passed[case])]
    actual = [p.getTakenPredicate() for p in q.t.getPathConstraints()]
    both = lambda xs: q.a.land(xs) if len(xs) > 1 else xs[0]
    q.claims.append(
        ("Describe gate equivalence", q.a.iff(both(actual), both(expected)))
    )
    for solver in (SOLVER.Z3, SOLVER.BITWUZLA):
        q.t.setSolver(solver)
        q.verify_groups(q.a.land(q.domain))
    return {
        "guard": (
            "wrong_variant",
            "wrong_digest",
            "empty_module",
            "few_pcrs",
            "accepted",
        )[case],
        "endpoint": hex(pc),
        "path_conditions": len(actual),
    }
