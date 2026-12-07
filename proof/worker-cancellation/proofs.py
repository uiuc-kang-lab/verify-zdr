"""TLS origin, protected child fork, and pending-cancel/last-thread control."""

from kv_lifetime_machine import require
from machine import AUX, RETURN, STACK, TLS, Run


def fresh(image, engine):
    m = Run(image, engine, False)
    rows = [r for r in image.headers if r[0] == 6]
    require(len(rows) == 1, "expected one PT_PHDR")
    phdr = rows[0][1]
    tls_headers = [r for r in image.headers if r[0] == 7]
    require(len(tls_headers) == 1, "expected one TLS template")
    _, template, file_bytes, mem_bytes, align = tls_headers[0]
    require(
        (file_bytes, mem_bytes, align) == (48, 80, 8), "changed selected TLS geometry"
    )
    m.load(phdr, image.header_bytes)
    m.seed(AUX + 24, 8, phdr)
    m.seed(AUX + 32, 8, 56)
    m.seed(AUX + 40, 8, len(image.headers))
    m.load(0xBB09E8, image.initial(0xBB09E8, 8))
    m.load(0xBC1700, image.initial(0xBC1700, 0x100))
    m.seed(0xBC1790, 8, 0, "auxiliary sysinfo value")
    m.load(0xBC2168, image.initial(0xBC2168, 0x180))
    require(
        image.initial(0xBC2168, 0x150) == bytes(0x150), "builtin TLS is not zero-fill"
    )
    m.reg("x0", AUX)
    m.start(0xB865CC)
    m.at_call(0xB86594, 0xB8D220)
    dest = m.t.getConcreteRegisterValue(m.t.registers.x0)
    m.check(m.reg("x0") == dest, m.reg("x1") == template, m.reg("x2") == file_bytes)
    m.load(dest, image.initial(template, file_bytes))
    m.skip(0xB86598, dest)
    m.at_call(0xB86760, 0xB86490)
    base = m.t.getConcreteRegisterValue(m.t.registers.x0)
    require(
        0xBC2168 <= base and base + 0xC8 <= dest,
        "TLS template overlaps thread descriptor",
    )
    m.check(m.reg("x0") == base)
    m.svc(0xB864D8, 96, [0xBC1788], m.flag("x14", "set_tid_address reply"))
    m.walk(RETURN)
    m.finish()
    tp = base + 0xC8
    m.check(
        m.reg("tpidr_el0") == tp,
        m.reg("sp") == m.spbase,
        m.reg("x0") == 0,
        m.val(tp - 156, 4) == 0,
        m.val(tp - 152, 1) == 0,
        m.val(tp - 151, 1) == 0,
        m.val(tp - 184, 8) == base,
        m.val(tp - 192, 8) == base,
        m.val(tp - 160, 4) == 2,
    )
    return {
        "initial_context": "valid Linux auxv for selected ELF, freshly loaded segment state",
        "thread_base": hex(base),
        "thread_pointer": hex(tp),
        "template_destination": hex(dest),
        "template_bytes": file_bytes,
        "tls_memory_bytes": mem_bytes,
        "instructions": m.steps,
    }


def post_fork(image, engine, locked, caller=False):
    m = Run(image, engine)
    flags = m.seed(0xBC1723, 1, 0xFF if locked else 0, "libc need-locks")
    inherited = m.seed(TLS - 156, 4, 7, "inherited pending cancellation word")
    disabled = m.seed(TLS - 152, 1, 0, "inherited cancellation state")
    m.domain += [flags != 0 if locked else flags == 0]
    if caller:
        # This is the ordinary single-threaded libc fork entry, also used after
        # libc marked the inherited process locks disabled with a negative byte.
        if locked:
            m.domain.append(m.a.bvuge(flags, m.a.bv(128, 8)))
        m.seed(TLS - 164, 4, 0, "caller errno")
        m.start(0xB0BEF0)
        m.at_call(0xB0BEF0, 0xB89C50)
        m.abstract(0xB89C78, 0xB89FA0, "save caller signal mask", [m.spbase - 128])
        m.abstract(0xB89E94, 0xB89F80, "save all-signal mask", [m.spbase - 352])
        m.abstract(0xB89EA0, 0xB8D93C, "lock process lock", [0xBC1798])
        m.svc(0xB89EB0, 220, [17, 0], 0)
        m.at_call(0xB89EB8, 0xB89E04)
        frame = m.spbase - 384
        lr = 0xB89EBC
    else:
        m.reg("x0", 0)
        m.start(0xB89E04)
        frame = m.spbase
        lr = RETURN
    tid = m.flag("x10", "child tid")
    m.svc(0xB89E24, 96, [0xBC1788], tid)
    m.abstract(0xB89E64, 0xB8DA54, "unlock process lock", [0xBC1798])
    m.walk(0xB85EB0)
    m.check(
        m.reg("x0") == 1,
        m.reg("sp") == frame,
        m.reg("x30") == lr,
        m.val(TLS - 0xB8, 8) == m.tpbase - 0xC8,
        m.val(TLS - 0xC0, 8) == m.tpbase - 0xC8,
        m.val(0xBC1724, 4) == 0,
        m.val(TLS - 0xA8, 4) == m.a.extract(31, 0, tid),
        m.val(TLS - 156, 4) == inherited,
        m.val(TLS - 152, 1) == disabled,
    )
    m.refute("fork forces pending to zero", m.val(TLS - 156, 4) == 0)
    # Continue through the ordinary AIO hook on the no-active-AIO table arm.
    m.seed(0xBC2120, 8, 0)
    m.abstract(0xB85ED8, 0xB8EF44, "try read lock", [0xBC2128], result=0)
    m.walk(0xB8EE30)
    m.check(
        m.reg("x0") == 0xBC2128,
        m.reg("x1") == 0,
        m.reg("x30") == lr,
        m.reg("sp") == frame,
    )
    if caller:
        m.abstract(0xB89EC0, 0xB89FC0, "restore inner signal mask", [m.spbase - 352])
        m.abstract(0xB89DC4, 0xB89FC0, "restore caller signal mask", [m.spbase - 128])
        m.walk(0xB0BEF4)
        m.check(
            m.reg("x0") == 0,
            m.reg("sp") == m.spbase,
            m.val(TLS - 156, 4) == inherited,
            m.val(TLS - 152, 1) == disabled,
            m.val(TLS - 0xB8, 8) == m.tpbase - 0xC8,
            m.val(TLS - 0xC0, 8) == m.tpbase - 0xC8,
            m.val(0xBC1724, 4) == 0,
        )
        m.walk(0xB0BF98)
        require(0xB89DEC in m.visited, "missing native fork return")
    m.finish()
    return {
        "previous_need_locks_nonzero": locked,
        "instructions": m.steps,
        "cut": "worker branch 0xb0bf98"
        if caller
        else "pthread_rwlock_init on AIO lock",
        "inherited_pending": "arbitrary uint32, preserved",
        "incorrect_claims_refuted": m.refuted,
    }


def pending_close(image, engine):
    m = Run(image, engine)
    fd = m.reg("x0", 11, True)
    m.seed(TLS - 152, 1, 0)
    pending = m.seed(TLS - 156, 4, 1, "nonzero pending")
    m.domain += [
        m.a.bvule(m.a.extract(31, 0, fd), m.a.bv(0x7FFFFFFF, 32)),
        pending != 0,
    ]
    m.start(0xB8FBD8)  # __aio_close has returned the accepted descriptor.
    m.walk(0xB8E068)
    m.check(
        m.reg("x0") == m.tpbase - 156,
        m.reg("x1") == 57,
        m.reg("x2") == m.a.zx(32, m.a.extract(31, 0, fd)),
    )
    m.walk(0xB8E1F4)
    m.check(m.reg("x0") == 2**64 - 1, m.reg("x30") == 0xB8DDE4)
    m.refute("pending branch enters pthread_exit with zero result", m.reg("x0") == 0)
    require(
        0xB8E094 in m.visited
        and 0xB8DDA8 in m.visited
        and all(image.code[pc] != bytes.fromhex("010000d4") for pc in m.visited),
        "pending close reached a syscall or skipped cancellation",
    )
    m.finish()
    return {
        "instructions": m.steps,
        "callee": "__pthread_exit",
        "argument": "PTHREAD_CANCELED (-1)",
        "socket_close_syscalls": 0,
        "incorrect_claims_refuted": m.refuted,
    }


def last_thread(image, engine, reported_state):
    m = Run(image, engine)
    m.seed(TLS - 0x60, 8, 0)  # thread+0x68: no registered cleanup handlers
    tsd = m.seed(TLS - 0x96, 1, 0, "thread-specific dirty flag")
    m.domain.append((tsd & 1) == 0)
    m.seed(TLS - 0xA0, 4, reported_state)
    # The self link on this path is the value produced by __post_Fork.
    from triton import MemoryAccess

    slot = MemoryAccess(TLS - 0xB8, 8)
    m.seed(TLS - 0xB8, 8, TLS - 0xC8)
    m.t.assignSymbolicExpressionToMemory(
        m.t.newSymbolicExpression(m.tpbase - 0xC8), slot
    )
    m.reg("x0", 2**64 - 1)
    m.start(0xB8E1F4)
    m.walk(0xB8E23C)
    m.check(
        m.val(TLS - 0x98, 1) == 1,
        m.val(TLS - 0x97, 1) == 0,
        m.val(TLS - 0x68, 8) == 2**64 - 1,
    )
    m.at_call(0xB8E23C, 0xB8E6A0)
    m.walk(0xB8E240)
    require(0xB8E6EC not in m.visited, "unexpected TSD callback")
    m.abstract(0xB8E24C, 0xB89FA0, "block application signals", [m.spbase - 128])
    m.walk(0xB8E268)
    m.abstract(0xB8E270, 0xB8D93C, "lock thread kill-lock", [m.tpbase - 40])
    m.abstract(0xB8E274, 0xB8E114, "lock thread list")
    m.abstract(0xB8E33C, 0xB8E194, "unlock thread list")
    m.abstract(0xB8E344, 0xB8DA54, "unlock thread kill-lock", [m.tpbase - 40])
    m.abstract(0xB8E350, 0xB89FC0, "restore signal mask", [m.spbase - 128])
    m.at_call(0xB8E358, 0xB868FC)
    m.check(m.reg("x0") == 0)
    m.walk(0xB86910)  # __funcs_on_exit is the linked one-instruction weak dummy.
    m.abstract(0xB86910, 0xB868C0, "libc finalizers")
    m.abstract(0xB86914, 0xB8A9FC, "stdio finalizers")
    m.at_call(0xB8691C, 0xB86920)
    m.walk(0xB8692C)
    status = m.t.getConcreteRegisterValue(m.t.registers.x0)
    m.refute(
        "last-thread cancellation requests failing process status", m.reg("x0") != 0
    )
    m.svc(0xB8692C, 94, [0], m.flag("x12", "exit_group reply"))
    m.svc(0xB86938, 93, [0], m.flag("x12", "exit reply"))
    m.walk(0xB86938)
    m.check(m.reg("x0") == 0, m.reg("x8") == 93)
    m.finish()
    return {
        "instructions": m.steps,
        "detach_state": reported_state,
        "ordinary_callees": m.events,
        "request_status": status,
        "incorrect_claims_refuted": m.refuted,
        "exit_request": "exit_group(0)",
        "if_traps_return": "exit(0) retry at 0xb86930",
    }


def cancellation_decision(image, engine, enabled, asynchronous):
    """Classify the values actually re-read at __cancel; no reachability assumption."""
    m = Run(image, engine)
    flag = m.seed(TLS - 152, 1, 0 if enabled else 1, "sampled disable")
    kind = m.seed(TLS - 151, 1, 1 if asynchronous else 0, "sampled type")
    m.domain += [
        flag == 0 if enabled else flag != 0,
        kind != 0 if asynchronous else kind == 0,
    ]
    m.reg("x30", 0xB8DEF0)
    m.reg("x19", 57)
    m.start(0xB8DDA8)
    if enabled or asynchronous:
        m.walk(0xB8E1F4)
        m.check(m.reg("x0") == 2**64 - 1)
        destination = "pthread_exit(-1)"
    else:
        # Ordinary close's callee-saved frames, with the syscall dispatcher's
        # LR pointing back into close and the caller's return above that.
        for offset, value in [
            (0, 11),
            (8, 0xB8FBF8),
            (16, 22),
            (24, 33),
            (32, 44),
            (40, RETURN),
        ]:
            m.seed(STACK + offset, 8, value)
        m.walk(0xB8DEF4)
        m.check(m.reg("z") == 1, m.reg("x0") == 2**64 - 125, m.val(TLS - 152, 1) == 1)
        # Architected false-NE CCMN fallback assigns its NZCV immediate (zero).
        ins = image.code[0xB8DEF4]
        from kv_lifetime_machine import decoded

        d = decoded(ins, 0xB8DEF4)[0xB8DEF4]
        require(
            (d.mnemonic, d.op_str) == ("ccmn", "x0, #4, #0, ne"),
            "unexpected close CCMN",
        )
        for n in ("n", "z", "c", "v"):
            m.put(n, 0)
        m.start(0xB8DEF8)
        m.walk(RETURN)
        m.check(
            m.reg("x0") == 2**64 - 1,
            m.val(TLS - 164, 4) == 125,
            m.reg("sp") == m.spbase + 48,
        )
        destination = "ordinary close return -1, errno 125"
    require(
        not any(image.code[pc] == bytes.fromhex("010000d4") for pc in m.visited),
        "unexpected syscall on cancellation resolution",
    )
    m.finish()
    return {
        "sampled_enabled": enabled,
        "sampled_type_nonzero": asynchronous,
        "destination": destination,
        "instructions": m.steps,
    }


def exclusive_retry(image, engine):
    # Linux/ARM may permit an exclusive-store attempt to lose the reservation.
    # From its architected status, prove the caller repeats the same load on
    # every positive status, without writing or calling anything on that edge.
    m = Run(image, engine)
    retry = m.reg("x1", 1, True)
    address = m.reg("x21", TLS - 160, True)
    m.domain.append(m.a.extract(31, 0, retry) != 0)
    m.start(0xB8E264)
    m.walk(0xB8E254)
    m.check(m.reg("x21") == address)
    require(
        m.access == [] and m.visited == [0xB8E264], "unexpected exclusive retry effect"
    )
    return m.finish()
