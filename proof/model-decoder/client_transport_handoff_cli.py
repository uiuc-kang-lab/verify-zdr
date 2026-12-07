"""Carry the client's selected Split output and TcpStream through both public wrappers."""

import functools
import operator

from client_application_verdict import bytes_le
from client_transport_handoff import PUBLIC_ID, REQUEST, Handoff, channel

CONNECT = 0x382A44
SECRET_ALLOC = 0x512DF4
ZERO_ALLOC = 0x38B0D0


def cli(image, cleanup):
    live_resolver = cleanup != "consumed"
    s = Handoff(image, stack_bytes=0x2000, sp_offset=0x1200)
    main = s.sp
    caller = lambda n: main + s.bv(n)
    parent = main - s.bv(0x250)
    connect = lambda n: parent + s.bv(n)
    socket = caller(0x19C)
    fd = s.symbol("connected_fd", 9, 32)
    s.write(socket, bytes_le(s, fd, 4))
    policy = caller(0xE8)
    s.write(policy, s.arbitrary("approved_policy_", 176))
    fp = caller(0x460)
    s.put(x29=fp)
    s.start(0x38A8DC)
    s.until(0x389E48)
    s.args("main passes original socket to connect_nitro", caller(0x2D0), socket, policy)
    s.until(0x513358)
    s.add("client constructor result", s.word("x8"), connect(0xD8))
    s.ordinary("construct native ClientStart", 0x389E84)
    resolver = s.place("resolver_owner", 32, True)
    rtable = s.place("resolver_drop_table", 24)
    s.words(connect(0xD8), resolver, rtable)
    s.write(connect(0xE8), s.arbitrary("other_constructor_output_", 32))
    s.until(ZERO_ALLOC)
    s.args("offer allocation", 0x40B0, 1)
    offer = s.place("offer", 0x40B0, True)
    s.ordinary("fresh zeroed offer Vec", 0x389EE8)
    s.put(x0=offer)
    s.until(CONNECT)
    result = connect(0xD8)
    s.args(
        "original effects connect", parent + s.bv(0x208), connect(0x20), connect(0xB0), parent, offer, 0x40B0
    )
    s.add("ordered Split output address", s.word("x8"), result)
    s.bytes_at("socket lent to handshake", s.word("x0"), bytes_le(s, socket, 8))
    s.ordinary("accepted original second flight and Split", 0x389F18)
    limit = s.symbol("negotiated_request_maximum", 16392, 32)
    maximum = s.symbol("negotiated_response_maximum", 61440, 32)
    s.domain.extend([s.a.bvule(limit, s.bv(61440, 32)), s.a.bvule(maximum, s.bv(61440, 32))])
    obj = s.place("cipher_object", 32, True)
    session = channel(s, obj, limit, maximum)
    s.write(result, session)
    # effects::connect may consume the caller's resolver. In either case its
    # ordinary cleanup accesses only the disjoint resolver and its allocation.
    s.words(connect(0x20), resolver if live_resolver else 0, rtable)
    s.until(0x38B0C8)
    s.args("free original offer buffer", offer, 0x40B0, 1)
    s.ordinary("release offer allocation", 0x389FA0)
    if live_resolver:
        runs_drop = cleanup in ("drop_only", "drop_and_release")
        releases = cleanup in ("release_only", "drop_and_release")
        destructor = s.symbol("resolver_destructor_address", 0x389194)
        s.domain.append(s.a.distinct(destructor, s.bv(0)))
        size = s.symbol("resolver_layout_size", 32)
        align = s.symbol("resolver_layout_alignment", 8)
        s.domain.extend([s.a.distinct(size, s.bv(0)), s.a.distinct(align, s.bv(0))])
        s.words(rtable, destructor if runs_drop else 0, size if releases else 0, align)
        if runs_drop:
            s.until(0x389FB8)
            s.ins()
            s.add("actual resolver destructor from original table", s.word("pc"), destructor)
            s.args("drop resolver owner", resolver)
            s.ordinary("ordinary resolver destructor", 0x389FBC)
        if releases:
            s.until(0x38B0C8)
            s.args("free resolver allocation", resolver, size, align)
            s.ordinary("release resolver allocation", 0x389FD0)
    s.until(0x38A8F0)
    s.bytes_at("same returned Split channel at main", caller(0x2D0), session)
    s.add("restored main frame", s.word("sp"), main)
    s.until(0x542FC4)
    channel_at = caller(0x1A0)
    s.bytes_at("entire saved session in main", channel_at, session)
    s.ordinary("obtain stdin", 0x38A960)
    s.until(0x535538)
    s.args("clone separate stdin descriptor", fp - s.bv(0x48))
    s.add("stdin clone result slot", s.word("x8"), fp - s.bv(0x30))
    s.ordinary("successful clone of stdin", 0x38A970)
    stdin_fd = s.symbol("duplicated_input_fd", 7, 32)
    s.write(fp - s.bv(0x30), [0] * 4 + bytes_le(s, stdin_fd, 4))
    s.until(0x388F78)
    text = s.place("user_prompt", 16385, True)
    prompt_len = s.symbol("successful_raw_prompt_length", 37)
    prompt_cap = s.bv(16385)
    s.domain.append(s.a.bvult(prompt_len, prompt_cap))
    s.args("read separate user prompt", caller(0x2D0), s.a.zx(32, stdin_fd))
    s.ordinary("successful private prompt read", 0x38A9C4)
    s.words(caller(0x2D0), prompt_cap, text, prompt_len)
    s.until(0x575AD4)
    s.args("validate the user prompt", text, prompt_len)
    s.add("UTF-8 result slot", s.word("x8"), caller(0x2D0))
    s.ordinary("valid UTF-8 private input", 0x38A9EC)
    s.words(caller(0x2D0), 0, text, prompt_len)
    s.until(0x38ED68)
    s.args("encode private request body", text, prompt_len)
    s.add("encoder result slot", s.word("x8"), fp - s.bv(0x30))
    n = s.symbol("encoded_body_length", 16)
    s.domain.append(s.a.bvule(n, s.a.zx(32, limit)))
    body = s.place("separate_encoded_request", 61440, True)
    s.ordinary("successfully encoded bounded private body", 0x38AA54)
    s.words(fp - s.bv(0x30), 61440, body, n)
    s.until(0x389194)
    s.args("drop old prompt owner", caller(0x2D0))
    s.bytes_at("drop accesses separate prompt", caller(0x2D8), bytes_le(s, text, 8))
    s.ordinary("release original prompt", 0x38AA84)
    s.until(0x389FF4)
    s.args("main selects established session and original socket", caller(0x2D0), socket, channel_at, body, n)
    s.until(SECRET_ALLOC)
    record = s.place("secret_request_record", 61449, True)
    encrypted = s.place("encrypted_request_allocation", 61465, True)
    incoming = s.place("response_allocation", 61466, True)
    plain = s.place("secret_response_record", 61450, True)
    local = s.word("sp")
    slot = s.word("x8")
    s.args("private request buffer length", n + s.bv(9))
    s.add("request SecretBuffer slot", slot, local + s.bv(0x158))
    s.ordinary("allocate exact private request record", 0x38A070)
    s.words(slot, n + s.bv(9), record, n + s.bv(9))
    for length, ret, mem in ((n + s.bv(25), 0x38A084, encrypted), (61466, 0x38A09C, incoming)):
        s.until(ZERO_ALLOC)
        s.args("zeroed transport allocation", length, 1)
        s.ordinary("allocate distinct zeroed transport buffer", ret)
        s.put(x0=mem)
    s.until(SECRET_ALLOC)
    s.args("private response buffer length", s.a.zx(32, maximum) + s.bv(10))
    slot = s.word("x8")
    s.add("response SecretBuffer slot", slot, local + s.bv(0x170))
    s.ordinary("allocate exact private response record", 0x38A0B0)
    plain_cap = s.a.zx(32, maximum) + s.bv(10)
    s.words(slot, plain_cap, plain, plain_cap)
    s.until(REQUEST)
    s.args(
        "effects request uses same channel socket and ID",
        local + s.bv(0x188),
        local + s.bv(0x190),
        PUBLIC_ID,
        body,
        n,
        record,
        n + s.bv(9),
        encrypted,
    )
    s.bytes_at("same CLI socket borrow", s.word("x0"), bytes_le(s, socket, 8))
    s.bytes_at("original descriptor unchanged", socket, bytes_le(s, fd, 4))
    s.bytes_at("complete authenticated channel passed into request", s.word("x1"), session)
    s.bytes_at(
        "all additional request buffers",
        local,
        functools.reduce(
            operator.iadd,
            (bytes_le(s, v, 8) for v in (n + s.bv(25), incoming, s.bv(61466), plain, plain_cap)),
            [],
        ),
    )
    if s.static(PUBLIC_ID, 8, 4) != bytes(8):
        raise ValueError("selected CLI request ID changed")
    return s.result() | {"ordinary_calls": s.contracts}
