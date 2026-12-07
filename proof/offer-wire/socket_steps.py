"""Cursor induction over each actual send/receive, down to the Linux SVC."""

from triton import MemoryAccess
from machine import HEADER, MAX, Wire


def transfer(image, role, part, event):
    service = role == "send"
    s = Wire(image, stack_bytes=256 if service else 512, sp_offset=256)
    prefix = part == "prefix"
    frame = s.sp
    s.put(sp=frame)
    bank = {k: s.word(k) for k in [f"x{i}" for i in range(19, 31)]}
    n = s.length()
    extent = s.bv(4) if prefix else n + s.bv(HEADER)
    i = s.symbol("completed_prefix", 1)
    s.domain.append(s.a.bvult(i, extent))
    base = (
        frame + s.bv(96)
        if (prefix and not service)
        else s.place("io_bytes", 4 if prefix else MAX + HEADER, not service)
    )
    stream = s.place("socket_handle", 4)
    fd = s.symbol("socket_descriptor", 7, 32)
    s.domain.append(s.a.bvule(fd, s.bv(0x7FFFFFFF, 32)))
    s.write(stream, [s.a.extract(j * 8 + 7, j * 8, fd) for j in range(4)])
    tls = s.place("musl_thread", 208)
    s.words(tls + s.bv(40), 0, 0)
    s.reg(s.r.tpidr_el0, tls + s.bv(200))
    if service:
        wrapper = s.place("checked_stream", 8)
        s.words(wrapper, stream)
        s.put(x0=wrapper, x1=base, x2=extent)
        s.start(0xB0C328)
        head, svc, classified, advance, done, bad = (
            0xB0C360,
            0xB8E08C,
            0xB0C374,
            0xB0C384,
            0xB0C388,
            0xB0C3A4,
        )
        cursor = "x22"
    else:
        if prefix:
            head, advance, done = 0x382B44, 0x382B68, 0x382B6C
            s.start(0x382B20)
            cursor = "x27"
        else:
            head, advance, done = 0x382BC0, 0x382BE4, 0x382BE8
            s.put(x20=base, x27=extent)
            s.start(0x382BA8)
            cursor = "x23"
        s.put(x21=stream)
        svc, classified, bad = 0x56D9BC, (0x382B58 if prefix else 0x382BD4), 0x3833F8
    s.until(head)
    s.add("zero initial cursor", s.word(cursor), 0)
    # Inductive state after any successful sequence of transfers, before the
    # next request. The prefix invariant covers the already transferred bytes.
    s.put(**{cursor: i})
    at_request = {
        k: s.word(k) for k in ("sp", *(f"x{i}" for i in range(19, 30))) if k != cursor
    }
    if event in ("interrupted", "error"):
        # This premise is the result of Rust's io_step error classification.
        # No errno-to-ErrorKind or interruption fairness assumption is hidden.
        s.start(classified)
        s.havoc("classified_io")
        s.put(x0=1 if event == "interrupted" else 2)
        s.until(head if event == "interrupted" else bad)
        s.add("no bytes advanced on classified error", s.word(cursor), i)
    else:
        s.until(svc)
        if s.static(svc, 4, 5) != bytes.fromhex("010000d4"):
            raise ValueError("wrong syscall instruction")
        s.add("Linux socket syscall", s.word("x8"), 206 if service else 207)
        s.args(
            "native syscall",
            s.a.zx(32, fd),
            base + i,
            extent - i,
            0x4000 if service else 0,
            0,
            0,
        )
        k = s.bv(0) if event == "zero" else s.symbol("kernel_transfer_count", 1)
        if event == "progress":
            s.domain.extend([s.a.bvugt(k, s.bv(0)), s.a.bvule(k, extent - i)])
        # Linux returns k, sending from / receiving into precisely [base+i,base+i+k).
        s.put(x0=k)
        s.start(svc + 4)
        if event == "zero":
            s.until(bad)
            s.add("zero is terminal", s.word(cursor), i)
        else:
            s.until(advance)
            s.ins()
            s.add("cursor after transfer", s.word(cursor), i + k)
            s.add(
                "next request or exact completion",
                s.word("pc"),
                s.a.ite(s.a.equal(i + k, extent), s.bv(done), s.bv(head)),
            )
            s.claims += [
                ("strict progress", s.a.bvugt(i + k, i)),
                ("no overrun", s.a.bvule(i + k, extent)),
            ]
        if event == "progress":
            invariant = (
                {"x19": extent, "x20": base, "x21": stream}
                if service
                else (
                    {"x21": stream, "x23": extent, "x28": base}
                    if prefix
                    else {"x21": stream, "x20": base, "x27": extent}
                )
            )
            for reg, value in invariant.items():
                s.add("inductive " + reg, s.word(reg), value)
    for reg, value in at_request.items():
        s.add("preserved reader/worker state " + reg, s.word(reg), value)
    # Memory-access normalizations prove that these representative offsets
    # denote the same addresses for every admitted stack placement. Calls
    # may spill below SP; initialized/trusted caller fields stay live.
    frame_address = frame.evaluate()
    for address, width in s.native_stores:
        if frame_address - 256 <= address and address + width <= frame_address:
            continue
        if not service and prefix and (address, width) == (frame_address + 96, 4):
            continue
        raise ValueError("unexpected caller-visible store in I/O loop")
    if service and event != "interrupted":
        good = event == "progress"
        s.start(done if good else bad)
        s.until(0xB0C398 if good else 0xB0C3B4)
        s.ins()
        s.add("write_all result", s.word("x0"), int(good))
        s.add("write_all RET", s.word("pc"), bank["x30"])
        s.add("restored SP", s.word("sp"), frame)
        for key, val in bank.items():
            s.add("restored " + key, s.word(key), val)
    return s.result()


def receive_offer(image, small=False):
    """The completed first read selects the second extent. The exact completed
    second read becomes a borrowed document slice in the native offer decoder.
    """
    s = Wire(image, stack_bytes=0xD80, sp_offset=256)
    n = s.length()
    extent = n + s.bv(HEADER)
    capacity = s.symbol("client_buffer_capacity", (4396 + 175) if small else 16560)
    s.domain.append(
        s.a.bvult(capacity, extent) if small else s.a.bvuge(capacity, extent)
    )
    body = s.place("client_offer", MAX + HEADER, True)
    key = s.arbitrary("offered_key", 32)
    dep = s.arbitrary("offered_deployment", 128)
    expected = (
        list(b"ZTO1") + key + dep + list(bytes.fromhex("000040080000f000")) + s.be(n, 4)
    )
    s.put(x20=body, x26=capacity)
    s.write(s.sp + s.bv(96), s.be(extent, 4))
    s.start(0x382B6C)
    if small:
        s.until(0x3833FC)
        s.add("insufficient-capacity error", s.word("x8"), 4)
    else:
        s.until(0x382BC0)
        s.add("exact body receive length", s.word("x27"), extent)
        s.add("body cursor", s.word("x23"), 0)
        # The receive step establishes equality at every position of the
        # faithfully forwarded body. Only its first 176 bytes are loaded by
        # this decoder, which borrows the remaining bytes in place.
        s.write(body, expected)
        s.start(0x382BE8)
        s.until(0x524430)
        s.args("native offer decoder", body, extent)
        out = s.sp + s.bv(0xB80)
        s.add("decoded offer storage", s.word("x8"), out)
        s.until(0x382C04)
        for i, v in enumerate((body + s.bv(HEADER), n)):
            s.add(
                "exact borrowed document slice",
                s.t.getMemoryAst(MemoryAccess(out.evaluate() + i * 8, 8)),
                v,
            )
        s.bytes_at("decoded recipient", out + s.bv(16), key)
        s.bytes_at("decoded deployment", out + s.bv(48), dep)
        s.bytes_at("decoded limits", out + s.bv(176), bytes.fromhex("0840000000f00000"))
    return s.result()
