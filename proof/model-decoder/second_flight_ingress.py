"""The selected TCP client's second-flight receive call, cursor induction and frame header."""
from first_flight_client import FirstFlight, CLASSIFY, DEFAULT, HANDLERS, OS_SLOT, SVC

ENTRY, HEADER, DECODE = 0x3835B4, 0x3835D4, 0x383604
BODY_INIT, BODY, COMPLETE = 0x383634, 0x38363C, 0x38366C
IO_ERROR, CLEANUP = 0x3838E8, 0x3838F8
HEADER_OFFSET, BODY_OFFSET = 0xB80, 0x7E0


def setup(image):
    s = FirstFlight(image, 'installed')
    bank = {f'x{i}': s.word(f'x{i}') for i in (19, 20, 21, 22, 23, 27, 28, 29)}
    s.start(ENTRY)
    s.until(HEADER)
    s.add('header cursor starts at zero', s.word('x24'), 0)
    s.add('fixed header extent', s.word('x25'), 4)
    s.add('header storage', s.word('x26'), s.sp + s.bv(HEADER_OFFSET))
    s.bytes_at('cleared four-byte header', s.sp + s.bv(HEADER_OFFSET), bytes(4))
    s.bytes_at('cleared 48-byte reply slot', s.sp + s.bv(BODY_OFFSET), bytes(48))
    for reg, value in bank.items():
        s.add('setup retains owner '+reg, s.word(reg), value)
    expected_stores = {(s.sp.evaluate()+i, size) for i, size in ((HEADER_OFFSET, 4), (BODY_OFFSET, 16),
                      (BODY_OFFSET+16, 16), (BODY_OFFSET+32, 16))}
    if set(s.native_stores) != expected_stores:
        raise ValueError('unexpected caller-visible write during setup')
    return s.result()


def header(image, accepted):
    s = FirstFlight(image, 'installed')
    length = s.symbol('unsigned_big_endian_length', 35 if accepted else 0xffffffff, 32)
    in_range = s.a.land([s.a.bvuge(length, s.bv(1, 32)), s.a.bvule(length, s.bv(48, 32))])
    s.domain.append(in_range if accepted else s.a.lnot(in_range))
    encoded = [s.a.extract(j+7, j, length) for j in (24, 16, 8, 0)]
    result = s.place('return', 0x124, True)
    s.put(x19=result)
    s.write(s.sp+s.bv(HEADER_OFFSET), encoded)
    s.start(DECODE)
    s.until(BODY, CLEANUP)
    s.add('all and only admitted wire lengths', s.word('pc'), BODY if accepted else CLEANUP)
    s.add('decoded network length', s.word('x24'), s.a.zx(32, length))
    if accepted:
        s.add('raw header retained', s.word('w26'), s.a.concat(list(reversed(encoded))))
        s.add('body cursor starts at zero', s.word('x25'), 0)
        s.add('body slot', s.word('x27'), s.sp+s.bv(BODY_OFFSET))
    else:
        s.bytes_at('invalid declared frame', result, [4])
        s.bytes_at('invalid frame return variant', result+s.bv(0x123), [2])
    return s.result()


def value_at_cursor(s, received, previous, cursor):
    return [s.a.ite(s.a.bvult(s.bv(j), cursor), byte, previous[j]) for j, byte in enumerate(received)]


def receive(image, part, event, mode, callbacks):
    s = FirstFlight(image, callbacks)
    frame = s.sp
    header_part = part == 'header'
    head, next_pc, limit, offset = (HEADER, DECODE, 4, HEADER_OFFSET) if header_part else (BODY, COMPLETE, 48, BODY_OFFSET)
    length = s.bv(4) if header_part else s.symbol('admitted_body_length', 37)
    s.domain.append(s.a.bvule(length, s.bv(limit)))
    s.domain.append(s.a.bvugt(length, s.bv(0)))
    cursor = s.symbol('completed_prefix', 1)
    s.domain.append(s.a.bvult(cursor, length))
    sock = s.place('TcpStream', 4)
    borrow = s.place('borrowed_stream', 8)
    result = s.place('caller_result', 0x124, True)
    tls = s.place('musl_thread', 208, True)
    s.write(tls+s.bv(44), bytes(4))
    s.write(tls+s.bv(48), [int(mode == 'direct')])
    s.reg(s.r.tpidr_el0, tls+s.bv(200))
    fd = s.symbol('socket_fd', 7, 32)
    s.domain.append(s.a.bvule(fd, s.bv(0x7fffffff, 32)))
    s.write(sock, [s.a.extract(i+7, i, fd) for i in (0, 8, 16, 24)])
    s.words(borrow, sock)
    base = frame+s.bv(offset)
    received, prior = (s.arbitrary(label, limit) for label in ('stream_octet_', 'previous_octet_'))
    before = value_at_cursor(s, received, prior, cursor)
    s.write(base, before)
    cursor_reg = 'x24' if header_part else 'x25'
    s.put(x19=result, x22=borrow)
    if header_part:
        s.put(x24=cursor, x25=length, x26=base)
    else:
        # The native reader retains the four raw header bytes in W26 for its
        # separate handshake-length test after filling an admitted body.
        word = s.a.extract(31, 0, length)
        wire = s.a.concat([s.a.extract(i+7, i, word) for i in (0, 8, 16, 24)])
        s.put(x24=length, x25=cursor, x26=s.a.zx(32, wire), x27=base)
    bank = {f'x{i}': s.word(f'x{i}') for i in range(19, 30) if f'x{i}' != cursor_reg}
    s.start(head)
    trap = SVC[mode]
    s.until(trap)
    if s.static(trap, 4, 5) != bytes.fromhex('010000d4'):
        raise ValueError('wrong recvfrom SVC instruction')
    s.add('Linux recvfrom', s.word('x8'), 207)
    s.args('recvfrom suffix', s.a.zx(32, fd), base+cursor, length-cursor, 0, 0, 0)
    if event == 'progress':
        count = s.symbol('kernel_received', 1)
        s.domain.append(s.a.bvugt(count, s.bv(0)))
        s.domain.append(s.a.bvule(count, length-cursor))
        # A Linux positive return places exactly the new stream bytes in its
        # output interval. Normalize each symbolic address to its stack slot.
        for j, b in enumerate(received):
            pos = s.bv(j)
            changed = s.a.land([s.a.bvuge(pos, cursor), s.a.bvult(pos, cursor+count)])
            s.write(base+pos, [s.a.ite(changed, b, before[j])])
    elif event == 'zero':
        count = s.bv(0)
    else:
        sample, lo, hi = {'eintr': (4, 4, 4), 'table_error': (32, 1, 122), 'other_error': (123, 123, 4095)}[event]
        errno = s.symbol('kernel_errno', sample)
        s.domain.append(s.a.bvuge(errno, s.bv(lo)))
        s.domain.append(s.a.bvule(errno, s.bv(hi)))
        if event == 'table_error':
            s.domain.append(s.a.distinct(errno, s.bv(4)))
        count = -errno
    s.put(x0=count)
    s.start(trap+4)
    if event not in ('progress', 'zero'):
        s.until(CLASSIFY)
        s.add('raw errno through musl TLS', s.word('w0'), s.a.extract(31, 0, errno))
        if event == 'other_error':
            s.until(DEFAULT)
        else:
            s.ordinal_return(errno)
    s.until(0x3835E4 if header_part else 0x38364C)
    status = 0 if event in ('progress', 'zero') else 1 if event == 'eintr' else 2
    s.add('read result classification', s.word('x0'), status)
    if status == 0:
        s.add('reported read count', s.word('x1'), count)
    else:
        s.bytes_at('installed OS callbacks', s.bv(OS_SLOT), HANDLERS.to_bytes(8, 'little'))
        s.bytes_at('stored errno', tls+s.bv(36), [s.a.extract(j+7, j, errno) for j in (0, 8, 16, 24)])
    if event == 'progress':
        after = cursor+count
        s.until(0x383600 if header_part else 0x383668)
        s.ins()
        s.add('exact cursor advance', s.word(cursor_reg), after)
        s.add('retry or finish exact extent', s.word('pc'),
              s.a.ite(s.a.equal(after, length), s.bv(next_pc), s.bv(head)))
        s.claims.extend([('strict progress', s.a.bvugt(after, cursor)), ('bounded progress', s.a.bvule(after, length))])
    else:
        after = cursor
        s.until(head, IO_ERROR, next_pc)
        s.add('EINTR retries; zero and errors terminate', s.word('pc'), head if event == 'eintr' else IO_ERROR)
        if event != 'eintr':
            s.until(CLEANUP)
            s.bytes_at('transport failure', result, [3])
            s.bytes_at('I/O return variant', result+s.bv(0x123), [2])
        s.add('stable cursor', s.word(cursor_reg), cursor)
    s.bytes_at('received prefix and unchanged suffix', base, value_at_cursor(s, received, prior, after))
    s.add('restored SP', s.word('sp'), frame)
    for reg, val in bank.items():
        s.add('retained register '+reg, s.word(reg), val)
    allowed = {(tls.evaluate()+36, 4), (OS_SLOT, 8)}
    if event in ('zero', 'table_error', 'other_error'):
        allowed |= {(result.evaluate(), 1), (result.evaluate()+0x123, 1)}
    for address, size in s.native_stores:
        if frame.evaluate()-256 <= address and address+size <= frame.evaluate():
            continue
        if (address, size) not in allowed:
            raise ValueError('unexpected caller-visible instruction write during receive')
    return s.result()
