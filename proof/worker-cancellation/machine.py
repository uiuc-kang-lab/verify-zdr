"""Step selected ELF instructions and check bounded, initialized memory accesses."""

import hashlib
import struct

from binding import Calls
from kv_lifetime_machine import decoded, require
from triton import EXCEPTION, Instruction, MemoryAccess

STACK = 0x5000000
TLS = 0x6000000
AUX = 0x7000000
RETURN = 0x9000000


class Image:
    def __init__(self, data, integration):
        self.data = data
        self.code = {}
        self.inventory = {}
        self.loads = []
        self.headers = []
        (phoff,) = struct.unpack_from("<Q", data, 32)
        size, count = struct.unpack_from("<HH", data, 54)
        require(data[:6] == b"\x7fELF\x02\x01" and size == 56, "expected ELF64LE")
        self.header_bytes = data[phoff : phoff + size * count]
        for i in range(count):
            kind, flags, off, va, _, filesz, memsz, align = struct.unpack_from(
                "<IIQQQQQQ", self.header_bytes, i * size
            )
            self.headers.append((kind, va, filesz, memsz, align))
            if kind == 1:
                self.loads.append((va, off, filesz, memsz, flags))
        syms, _ = integration.native.elf.machine.symbols(data)
        expected = {
            "__init_tls": 0xB865CC,
            "__copy_tls": 0xB86520,
            "__init_tp": 0xB86490,
            "fork": 0xB89C50,
            "_Fork": 0xB89E80,
            "__post_Fork": 0xB89E04,
            "__fork_handler": 0xB89C4C,
            "pthread_rwlock_init": 0xB8EE30,
            "__syscall_ret": 0xB86B54,
            "pthread_cancel": 0xB8DF74,
            "aio_cancel": 0xB85D3C,
            "__aio_atfork": 0xB85EB0,
            "__errno_location": 0xB86804,
            "close": 0xB8FBCC,
            "__syscall_cp": 0xB8DAB0,
            "__syscall_cp_c": 0xB8DE9C,
            "__cancel": 0xB8DDA8,
            "__pthread_exit": 0xB8E1F4,
            "__pthread_tsd_run_dtors": 0xB8E6A0,
            "exit": 0xB868FC,
            "_Exit": 0xB86920,
            "__funcs_on_exit": 0xB868BC,
            "__libc_exit_fini": 0xB868C0,
            "__stdio_exit": 0xB8A9FC,
        }
        for name, addr in expected.items():
            matches = [r for r in syms if r["address"] == addr and r["symbol"] == name]
            require(len(matches) == 1, "missing or ambiguous linked " + name)
            self.add(name, addr, matches[0]["size"], integration)
        self.add("controller_fork_call", 0xB0BEF0, 8, integration)
        self.add("set_thread_pointer", 0xB8DD40, 12, integration)
        self.add("cancellable_assembly", 0xB8E068, 48, integration)

    def add(self, name, addr, n, integration):
        raw = integration.native.elf._linked_data(self.data, addr, n, 5)
        self.code.update({pc: bytes(i.bytes) for pc, i in decoded(raw, addr).items()})
        self.inventory[name] = {
            "pc": hex(addr),
            "bytes": n,
            "sha256": hashlib.sha256(raw).hexdigest(),
        }

    def initial(self, addr, n):
        for va, off, filesz, memsz, _ in self.loads:
            if va <= addr and addr + n <= va + memsz:
                i = addr - va
                count = max(0, min(filesz - i, n))
                return self.data[off + i : off + i + count] + bytes(n - count)
        raise ValueError(f"unmapped image data at {addr:#x}")


class Run(Calls):
    """Track every direct access through its symbolically checked base and offset."""

    def __init__(self, image, engine, generic_tls=True):
        super().__init__(image.code)
        self.t.setSolver(engine)
        self.spbase = self.reg("sp", STACK, True)
        self.tpbase = self.reg("tpidr_el0", TLS, generic_tls)
        self.reg("x30", RETURN)
        self.valid = set()
        self.facts = []
        self.access = []
        self.events = []
        self.refuted = []

    def seed(self, addr, n, value=0, label=None):
        self.valid.update(range(addr, addr + n))
        return self.mem(addr, n, value, label)

    def load(self, addr, data):
        self.t.setConcreteMemoryAreaValue(addr, data)
        self.valid.update(range(addr, addr + len(data)))

    def step(self, pc):
        ins = Instruction(pc, self.code[pc])
        require(
            self.t.processing(ins) == EXCEPTION.NO_FAULT,
            f"unsupported instruction at {pc:#x}",
        )
        self.steps += 1
        self.visited.append(pc)
        for write, ops in [(False, ins.getLoadAccess()), (True, ins.getStoreAccess())]:
            for mem, _ in ops:
                addr, size = mem.getAddress(), mem.getSize()
                if not write:
                    require(
                        all(a in self.valid for a in range(addr, addr + size)),
                        f"uninitialized read {pc:#x} {addr:#x}/{size}",
                    )
                else:
                    self.valid.update(range(addr, addr + size))
                if STACK - 4096 <= addr < STACK + 128:
                    expected = self.spbase + (addr - STACK)
                elif TLS - 512 <= addr < TLS + 128:
                    expected = self.tpbase + (addr - TLS)
                else:
                    expected = addr
                self.facts.append(mem.getLeaAst() == expected)
                self.access.append((pc, write, addr, size))

    def walk(self, stop):
        start = self.steps
        while (pc := self.t.getConcreteRegisterValue(self.t.registers.pc)) != stop:
            require(self.steps - start < 600, f"missing cut {stop:#x} from {pc:#x}")
            require(
                pc in self.code,
                f"unclassified call/transfer at {pc:#x} toward {stop:#x}",
            )
            self.step(pc)
            if self.reg("pc").isSymbolized():
                self.check(
                    self.reg("pc")
                    == self.t.getConcreteRegisterValue(self.t.registers.pc)
                )

    def at_call(self, site, target):
        self.walk(site)
        self.step(site)
        self.check(self.reg("pc") == target, self.reg("x30") == site + 4)

    def abstract(self, site, target, name, args=(), result=None):
        self.at_call(site, target)
        if args:
            self.check(*(self.reg("x" + str(i)) == a for i, a in enumerate(args)))
        self.events.append(name)
        self.skip(site + 4, 0 if result is None else result)
        if result is None:
            self.flag("x0", f"unspecified_return_{site:x}")

    def svc(self, pc, number, args, result=0):
        self.walk(pc)
        require(self.code[pc] == bytes.fromhex("010000d4"), f"missing SVC at {pc:#x}")
        self.check(
            self.reg("x8") == number,
            *(self.reg("x" + str(i)) == v for i, v in enumerate(args)),
        )
        self.events.append(f"svc {number}")
        self.put("x0", result)
        self.start(pc + 4)

    def val(self, addr, n):
        return self.t.getMemoryAst(MemoryAccess(addr, n))

    def flag(self, reg, tag):
        self.t.symbolizeRegister(getattr(self.t.registers, reg), tag)
        return self.reg(reg)

    def refute(self, label, claim):
        # Falsify an overstrong postcondition on the unchanged instructions.
        from width import Counterexample

        try:
            self.check(claim)
        except Counterexample:
            self.refuted.append(label)
        else:
            raise ValueError("unsupported negative claim passed: " + label)

    def finish(self):
        if self.facts:
            self.check(*self.facts)
        return self.steps
