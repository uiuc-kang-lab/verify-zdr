"""Induction on each original request/response socket cursor, with Linux return values."""

from client_application_verdict import FRAME_COMPLETE, bytes_le
from client_transport_handoff import (
    BODY_READ,
    BODY_WRITE,
    HEADER_READ,
    HEADER_WRITE,
    Handoff,
)
from first_flight_client import CLASSIFY, DEFAULT, HANDLERS, OS_SLOT, SVC, FirstFlight

# Head, normalized OS result, unsigned cursor branch, completed phase, cursor register.
PHASES = {
    "request_header": (HEADER_WRITE, 0x384158, 0x384168, 0x38416C, "x27"),
    "request_body": (BODY_WRITE, 0x38419C, 0x3841AC, 0x3841B0, "x19"),
    "response_header": (HEADER_READ, 0x384234, 0x384244, 0x384248, "x21"),
    "response_body": (BODY_READ, 0x3842C0, 0x3842D4, FRAME_COMPLETE, "x19"),
}


def cursor(image, phase, event, mode, callbacks):
    head, classified, branch, done, cursor_reg = PHASES[phase]
    sending = phase.startswith("request")
    header = phase.endswith("header")
    s = FirstFlight(image, callbacks)
    frame = s.sp
    at = lambda off: frame + s.bv(off)
    borrow = s.place("original_StreamIo", 8)
    sock = s.place("original_socket", 4)
    fd = s.symbol("connected_socket_descriptor", 7, 32)
    s.domain.append(s.a.bvule(fd, s.bv(0x7FFFFFFF, 32)))
    s.write(sock, bytes_le(s, fd, 4))
    s.words(borrow, sock)
    tls = s.place("musl_thread", 208, True)
    s.write(tls + s.bv(44), bytes(4))
    s.write(tls + s.bv(48), [int(mode == "direct")])
    s.reg(s.r.tpidr_el0, tls + s.bv(200))
    data = at(0x290) if header else s.place("whole_frame", 61466, not sending)
    n = s.bv(4) if header else s.length(25 if sending else 1, 61465 if sending else 61466, 53)
    i = s.symbol("existing_stream_prefix", 1)
    s.domain.append(s.a.bvult(i, n))
    owner = s.arbitrary("awaiting_saved_", 312)
    s.write(at(0x30), owner)
    out = s.place("private_return", 24, True)
    s.words(at(0x28), out)
    s.put(x20=borrow, x22=sock, x24=at(0x30))
    if phase == "request_header":
        s.put(x19=data, x21=n)
    if phase == "request_body":
        s.words(at(0x20), data)
        s.put(x28=n)
    if phase == "response_header":
        s.put(x23=data, x19=n)
    if phase == "response_body":
        s.put(x21=data, x23=n)
    s.put(**{cursor_reg: i})
    saved = {f"x{j}": s.word(f"x{j}") for j in range(19, 30) if "x" + str(j) != cursor_reg}
    s.start(head)
    trap = SVC[mode]
    s.until(trap)
    if s.static(trap, 4, 5) != bytes.fromhex("010000d4"):
        raise ValueError("different socket supervisor call")
    s.add("selected Linux socket operation", s.word("x8"), 206 if sending else 207)
    s.args(
        "same descriptor and exact remaining suffix",
        s.a.zx(32, fd),
        data + i,
        n - i,
        0x4000 if sending else 0,
        0,
        0,
    )
    if event == "progress":
        count = s.symbol("accepted_prefix_length", 1)
        s.domain.extend([s.a.bvugt(count, s.bv(0)), s.a.bvule(count, n - i)])
    elif event == "zero":
        count = s.bv(0)
    else:
        sample, lo, hi = {"eintr": (4, 4, 4), "table_error": (32, 1, 122), "other_error": (123, 123, 4095)}[
            event
        ]
        errno = s.symbol("linux_errno", sample)
        s.domain.extend([s.a.bvuge(errno, s.bv(lo)), s.a.bvule(errno, s.bv(hi))])
        if event == "table_error":
            s.domain.append(s.a.distinct(errno, s.bv(4)))
        count = -errno
    # Linux recvfrom may write exactly the newly received prefix into its
    # supplied suffix. That interval is disjoint from the Awaiting object.
    if not sending and event == "progress":
        s.claims.append(("kernel writes inside receive buffer", s.a.bvule(i + count, n)))
    s.put(x0=count)
    s.start(trap + 4)
    if event not in ("zero", "progress"):
        s.until(CLASSIFY)
        s.add("kernel errno through TLS", s.word("w0"), s.a.extract(31, 0, errno))
        if event == "other_error":
            s.until(DEFAULT)
        else:
            s.ordinal_return(errno)
    s.until(classified)
    status = 0 if event in ("zero", "progress") else (1 if event == "eintr" else 2)
    s.add("native socket result", s.word("x0"), status)
    if not status:
        s.add("native transferred count", s.word("x1"), count)
    else:
        s.bytes_at("original classifier installed", s.bv(OS_SLOT), HANDLERS.to_bytes(8, "little"))
    if event == "progress":
        s.until(branch)
        s.ins()
        s.add("cursor advances by the actual transfer", s.word(cursor_reg), i + count)
        s.add(
            "partial repeats; completion changes phase",
            s.word("pc"),
            s.a.ite(s.a.equal(i + count, n), s.bv(done), s.bv(head)),
        )
    elif event == "eintr":
        s.until(head, done, 0x384270, 0x38432C)
        s.add("interrupt retries this phase", s.word("pc"), head)
        s.add("interrupt retains the cursor", s.word(cursor_reg), i)
    else:
        s.until(0x38266C)
        s.bytes_at("terminal private IO error", out, [1, 3])
        s.args("release same Awaiting channel", at(0x38))
    s.bytes_at("same Awaiting state including request ID and T2", at(0x30), owner)
    s.add("same caller stack", s.word("sp"), frame)
    if event in ("progress", "eintr"):
        for reg, val in saved.items():
            s.add("retained live " + reg, s.word(reg), val)
    allowed = {(tls.evaluate() + 36, 4), (OS_SLOT, 8)}
    if event not in ("progress", "eintr"):
        allowed |= {(out.evaluate(), 1), (out.evaluate() + 1, 1)}
    for addr, width in s.native_stores:
        if frame.evaluate() - 256 <= addr and addr + width <= frame.evaluate():
            continue
        if (addr, width) not in allowed:
            raise ValueError("unexpected live caller write during socket operation")
    return s.result()


def setup(image, phase):
    s = Handoff(image)
    saved = {f"x{n}": s.word(f"x{n}") for n in (20, 22, 24, 25, 26, 28, 29)}
    base = s.place("original_response_allocation", 61466, True)
    s.words(s.sp + s.bv(24), base)
    if phase == "request_body":
        s.start(0x38416C)
        s.until(BODY_WRITE)
        s.add("first ciphertext cursor", s.word("x19"), 0)
    elif phase == "response_header":
        s.start(0x3841B0)
        s.until(HEADER_READ)
        s.add("first response-header cursor", s.word("x21"), 0)
        s.add("first response-header extent", s.word("x19"), 4)
        s.add("first response-header base", s.word("x23"), s.sp + s.bv(0x290))
        s.bytes_at("new header cleared", s.word("x23"), [0] * 4)
        if s.steps != list(range(0x3841B0, 0x3841C4, 4)):
            raise ValueError("extra call between write completion and first read")
    else:
        approved = phase == "accepted_length"
        n = s.symbol("big_endian_returned_length", 123 if approved else 61467, 32)
        legal = s.a.land([s.a.bvuge(n, s.bv(1, 32)), s.a.bvule(n, s.bv(61466, 32))])
        s.domain.append(legal if approved else s.a.lnot(legal))
        s.write(s.sp + s.bv(0x290), s.be(n, 4))
        s.put(x26=61466)
        saved["x26"] = s.word("x26")
        s.start(0x384248)
        s.until(BODY_READ, 0x384268)
        s.add("decode full big-endian response extent", s.word("x23"), s.a.zx(32, n))
        s.add(
            "all and only nonempty bounded frames continue", s.word("pc"), BODY_READ if approved else 0x384268
        )
        if approved:
            s.add("response comes into original allocation", s.word("x21"), base)
            s.add("first body cursor", s.word("x19"), 0)
    for reg, val in saved.items():
        s.add("same live " + reg, s.word(reg), val)
    return s.result()
