"""Same-invocation interpretation of selected AArch64 user instructions up to exit_group."""

import hashlib
import struct

from kv_lifetime_machine import decoded
from machine import Run, STACK, TLS
from triton import MemoryAccess


def require(condition, message):
    if not condition:
        raise ValueError(message)


class Instructions(dict):
    def __init__(self, image):
        super().__init__()
        self.image = image

    def __contains__(self, pc):
        return pc % 4 == 0 and any(
            flags == 5 and lo <= pc and pc + 4 <= lo + filesz
            for flags, lo, _, filesz, _ in self.image.loads
        )

    def __missing__(self, pc):
        require(pc in self, f"non-executable target {pc:#x}")
        self[pc] = self.image.bytes(pc, 4)
        return self[pc]


class Elf:
    def __init__(self, raw):
        self.raw = raw
        require(raw[:6] == b"\x7fELF\x02\x01", "expected ELF64 little endian")
        start = struct.unpack_from("<Q", raw, 32)[0]
        width, count = struct.unpack_from("<HH", raw, 54)
        require(width == 56, "bad program header size")
        self.loads = []
        for i in range(count):
            typ, flags, pos, va, _, filesz, memsz, _ = struct.unpack_from(
                "<IIQQQQQQ", raw, start + width * i
            )
            if typ == 1:
                self.loads.append((flags, va, pos, filesz, memsz))
        self.code = Instructions(self)

    def bytes(self, address, size):
        for _, base, off, filesz, memsz in self.loads:
            if base <= address and address + size <= base + memsz:
                i = address - base
                n = max(0, min(size, filesz - i))
                return self.raw[off + i : off + i + n] + bytes(size - n)
        raise ValueError(f"unmapped bytes {address:#x}/{size}")


# Status is the sole GPR written by a failed AArch64 store-exclusive.
RETRIES = {
    0xB8E260: ("w1, w0, [x21]", 1, 0xB8E254),
    0xB8E17C: ("w0, w20, [x19]", 0, 0xB8E174),
    0xB8D960: ("w0, w1, [x4]", 0, 0xB8D958),
    0xB8DA70: ("w2, w0, [x3]", 2, 0xB8DA68),
}


class Checked(Run):
    def failed_exclusive(self, pc):
        operands, status, head = RETRIES[pc]
        op = decoded(self.code[pc], pc)[pc]
        branch = decoded(self.code[pc + 4], pc + 4)[pc + 4]
        require(
            (op.mnemonic, op.op_str) == ("stlxr", operands)
            and (branch.mnemonic, branch.op_str) == ("cbnz", f"w{status}, #{head:#x}"),
            "changed exclusive retry operands",
        )
        self.retries.add(pc)
        live = [*(f"x{i}" for i in range(31) if i != status), "sp", "n", "z", "c", "v"]
        before = [self.reg(name) for name in live]
        access_start = len(self.access)
        self.steps += 1
        self.visited.append(pc)
        self.put(f"x{status}", 1)
        self.start(pc + 4)
        self.walk(pc)
        require(
            not any(w for _, w, _, _ in self.access[access_start:]),
            "exclusive retry wrote to memory",
        )
        self.check(
            *(self.reg(name) == value for name, value in zip(live, before, strict=True))
        )

    def step(self, pc):
        require(
            self.code[pc] != bytes.fromhex("010000d4"),
            f"unclassified system call at {pc:#x}",
        )
        if self.code[pc] == bytes.fromhex("bf3b03d5"):  # DMB ISH, no user-byte store
            self.steps += 1
            self.visited.append(pc)
            self.start(pc + 4)
            return
        if pc in RETRIES and pc not in self.retries:
            self.failed_exclusive(pc)
        try:
            super().step(pc)
        except TypeError as error:
            raise ValueError(f"unsupported word at {pc:#x}") from error

    def return_word(self, name):
        return self.a.variable(self.t.newSymbolicVariable(64, name))

    def same_word(self, address, value):
        mem = MemoryAccess(address, 8)
        self.t.assignSymbolicExpressionToMemory(
            self.t.newSymbolicExpression(value), mem
        )

    def linked(self, image, address, size):
        self.load(address, image.bytes(address, size))


def reach(image, engine, site, fini_was_done, inherited_locks):
    m = Checked(image, engine)
    m.retries = set()
    for name in [*(f"x{i}" for i in range(31)), "n", "z", "c", "v"]:
        m.flag(name, "entry_" + name)
    fd = m.reg("x0", 11, True)
    m.domain.append(m.a.bvule(m.a.extract(31, 0, fd), m.a.bv(0x7FFFFFFF, 32)))
    pending = m.seed(TLS - 156, 4, 1, "pending cancellation")
    m.domain.append(pending != 0)
    m.seed(TLS - 152, 1, 0)
    m.seed(TLS - 96, 8, 0)
    m.seed(TLS - 160, 4, 2)
    dirty = m.seed(TLS - 150, 1, 0, "TSD flags")
    m.domain.append((dirty & 1) == 0)
    m.seed(TLS - 184, 8, TLS - 200)
    m.same_word(TLS - 184, m.tpbase - 200)
    tid = m.seed(TLS - 168, 4, 11, "live tid")
    m.domain.append(m.a.bvule(tid, m.a.bv(0x7FFFFFFF, 32)))
    m.domain.append(tid != 0)
    m.seed(TLS - 40, 4, 0)

    # Writable globals need the indicated live values. Each is also checked
    # against this image's initial PT_LOAD state, including BSS expansion.
    for address, size in [
        (0xBC2110, 4),
        (0xBC1788, 4),
        (0xBC2714, 4),
        (0xBC2718, 4),
        (0xBC26C0, 8),
        (0xBC26B8, 8),
        (0xBC26B0, 8),
    ]:
        require(image.bytes(address, size) == bytes(size), "changed initial libc state")
        m.linked(image, address, size)
    # __post_Fork sets a previously active flag to -1 or retains zero.
    m.seed(0xBC1723, 1, 0xFF if inherited_locks else 0)
    for address, value in [
        (0xBB0B70, 0xBABC70),
        (0xBB0B78, 0xBABC68),
        (0xBABC68, 0xB056C8),
        (0xBB0A08, 0),
        (0xBB0A10, 0),
        (0xBC1700, 0xBC1618),
    ]:
        require(
            int.from_bytes(image.bytes(address, 8), "little") == value,
            "changed linked finalizer/stream pointer",
        )
        m.linked(image, address, 8)
    guard = m.seed(0xBC17B8, 1, int(fini_was_done), "fini guard")
    m.domain.append(guard != 0 if fini_was_done else guard == 0)
    stderr = 0xBC1618
    require(
        int.from_bytes(image.bytes(stderr + 0x8C, 4), "little", signed=True) < 0,
        "linked stderr lock is active",
    )
    lock = m.seed(stderr + 0x8C, 4, 0xFFFFFFFF, "stderr lock")
    m.domain.append((lock & 0x80000000) != 0)
    for left, right, name in [(8, 16, "read"), (0x28, 0x38, "write")]:
        require(
            image.bytes(stderr + left, 8) == image.bytes(stderr + right, 8),
            "linked stderr is not quiescent",
        )
        m.seed(stderr + right, 8, 0)
        m.same_word(stderr + right, m.seed(stderr + left, 8, 0, name + " cursor"))
    m.start(site)
    m.at_call(site, 0xB8FBCC)
    m.walk(0xB8E1F4)
    m.check(m.reg("x0") == (1 << 64) - 1)
    m.walk(0xB89FB8)
    mask_offset = m.t.getConcreteRegisterValue(m.t.registers.x2) - STACK
    m.svc(
        0xB89FB8,
        135,
        [0, 0xAD9030, m.spbase + mask_offset, 8],
        m.return_word("block_mask_result"),
    )
    m.seed(STACK + mask_offset, 8, 0, "old mask after kernel return")
    m.svc(
        0xB89FD4,
        135,
        [2, m.spbase + mask_offset, 0, 8],
        m.return_word("restore_mask_result"),
    )
    m.walk(0xB8A9FC)
    stdio_data = [(0xBC26B0, 24), (0xBC1700, 8), (stderr, 232)]
    for _, _, address, size in m.access:
        require(
            all(
                address + size <= base or base + n <= address for base, n in stdio_data
            ),
            "earlier instruction depends on stdio case",
        )
    stdio_cut_steps = m.steps
    m.walk(0xB8692C)
    m.check(m.reg("x0") == 0, m.reg("x8") == 94)
    require(m.code[0xB8692C] == bytes.fromhex("010000d4"), "missing exit_group svc")
    m.svc(0xB8692C, 94, [0], m.return_word("exit_group_return"))
    m.walk(0xB86938)
    m.check(m.reg("x0") == 0, m.reg("x8") == 93)
    require(m.code[0xB86938] == bytes.fromhex("010000d4"), "missing exit retry svc")
    m.finish()
    for pc in [
        0xB8E094,
        0xB8E23C,
        0xB8E260,
        0xB8E17C,
        0xB868E8,
        0xB056C8,
        0xB9BC28,
        0xB8A9FC,
        0xB8A994,
    ]:
        require(pc in m.visited, f"missing lifecycle step {pc:#x}")
    require((0xB056DC in m.visited) != fini_was_done, "wrong fini guard arm")
    require(
        0xB8A9B4 not in m.visited and 0xB8A9E0 not in m.visited,
        "unhandled active stream",
    )
    # The native bootstrap keeps TLS in static image storage. It is the
    # accessed objects, rather than the two entire mappings, that must not alias.
    startup_tp = 0xBC2230
    for _, _, address, size in m.access:
        if STACK - 4096 <= address < STACK + 128:
            continue
        if TLS - 512 <= address < TLS + 128:
            require(TLS - 200 <= address < address + size <= TLS, "wrong TLS field")
        else:
            require(
                address + size <= startup_tp - 200 or startup_tp <= address,
                "bootstrap thread object aliases a live image access",
            )
    stack, tls, static = [], [], []
    for pc, writing, address, size in m.access:
        if not writing:
            continue
        if STACK - 4096 <= address < STACK + 128:
            stack.append((address - STACK, size))
        elif TLS - 512 <= address < TLS + 128:
            tls.append((address - TLS, size))
        else:
            require(
                any(
                    flags == 6 and base <= address and address + size <= base + memsz
                    for flags, base, _, _, memsz in image.loads
                ),
                "unclassified non-stack store",
            )
            static.append((hex(address), size))
    stack.append((mask_offset, 8))  # rt_sigprocmask's only possible userspace write
    reads = sorted(
        {
            (address - STACK, size)
            for _, writable, address, size in m.access
            if not writable and STACK - 4096 <= address < STACK + 128
        }
    )
    reads.append((mask_offset, 8))
    visits = m.visited + [0xB89FB8, 0xB89FD4, 0xB8692C, 0xB86938]
    fingerprint = hashlib.sha256(
        b"".join(struct.pack("<Q", pc) + image.code[pc] for pc in visits)
    ).hexdigest()
    require(
        m.retries == (set(RETRIES) if inherited_locks else {0xB8E260, 0xB8E17C}),
        "missing retry proof for a selected exclusive store",
    )
    return {
        "tested_bootstrap_thread_pointer": hex(startup_tp),
        "retry_sites": sorted(hex(pc) for pc in m.retries),
        "site": hex(site),
        "fini_guard_nonzero": fini_was_done,
        "inherited_lock_flag": -1 if inherited_locks else 0,
        "stack_reads": sorted(set(reads)),
        "instruction_visits_without_svcs": m.steps,
        "executed_words_sha256": fingerprint,
        "instructions_to_stdio_entry": stdio_cut_steps,
        "kernel_mask_output": [mask_offset, 8],
        "stack_stores": sorted(set(stack)),
        "tls_stores": sorted(set(tls)),
        "image_stores": sorted(set(static)),
        "exit_syscall": [94, 0],
        "prior_syscalls": [135, 135],
        "if_exit_group_returns": [93, 0],
    }
