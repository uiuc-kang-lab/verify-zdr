"""Read-only ELF cuts for the two distinct parent-specific waits."""

import hashlib
import struct


def digest(data):
    return hashlib.sha256(data).hexdigest()


def load_bytes(data, va, size):
    assert data[:6] == b'\x7fELF\x02\x01' and struct.unpack_from('<H', data, 18)[0] == 183
    off, = struct.unpack_from('<Q', data, 32)
    stride, count = struct.unpack_from('<HH', data, 54)
    ranges = []
    for j in range(count):
        typ, flags, start, base, _, file_size, _, _ = struct.unpack_from('<IIQQQQQQ', data, off + stride * j)
        if typ == 1 and flags & 1 and base <= va and va + size <= base + file_size:
            where = start + va - base
            ranges.append(data[where:where + size])
    assert len(ranges) == 1
    return ranges[0]


def signed(n, bits):
    return n - (1 << bits) if n & (1 << (bits - 1)) else n


def check_branch(words, pc, eq):
    # B.cond with either EQ or NE. Flags at the three sites come from CMP Ws,Wt.
    word = words[pc]
    assert word & 0xff00001e == 0x54000000
    taken = eq if word & 1 == 0 else not eq
    return pc + 4 * signed(word >> 5 & 0x7ffff, 19) if taken else pc + 4


def bit_branch(words, pc, value):
    word = words[pc]
    assert word & 0xfe000000 == 0x36000000 and word >> 19 & 31 == 31
    take = bool(value & (1 << 31)) == bool(word & (1 << 24))
    return pc + 4 * signed(word >> 5 & 0x3fff, 14) if take else pc + 4


def direct(words, pc, call):
    word = words[pc]
    assert word >> 26 == (0b100101 if call else 0b000101)
    return pc + 4 * signed(word & 0x3ffffff, 26)


def words(data, pc):
    return {pc + 4*j: w for j, (w,) in enumerate(struct.iter_unpack('<I', data))}


def inner(code, child, result, errno, warm):
    assert child > 0 and [code[a] for a in (0xb0bf2c,0xb0bf30,0xb0bf34)] == [
        0x2a1403e0, 0xaa1f03e1, 0x2a1f03e2]  # waitpid(W20,NULL,0)
    assert direct(code,0xb0bf38,True) == 0xb89ed8
    assert code[0xb0bf3c] == 0x6b14001f  # compare W0 to W20
    pc = check_branch(code,0xb0bf40,result == child)
    if pc == 0xb0bf44:
        pc = bit_branch(code,pc,result)
        if pc == 0xb0bf48:
            # errno value read from returned __errno_location and hook state supplied.
            assert direct(code,pc,True) == 0xb86804 and code[0xb0bf4c] == 0xb9400016
            assert code[0xb0bf54] == 0xeb13011f
            pc = check_branch(code,0xb0bf58,warm)
            if pc == 0xb0bf68:
                assert direct(code,0xb0bf6c,True) == 0xb97ee4
                pc = 0xb0bf70
            assert pc in (0xb0bf5c,0xb0bf70) and code[pc] == 0x710012df
            pc = check_branch(code,pc+4,errno == 4)
            if pc == 0xb0bf64:
                pc = direct(code,pc,False)
    if pc == 0xb0bf2c:
        return 'retry'
    if pc == 0xb0bf78:
        assert code[pc] == 0x2a1403e0 and code[pc+4] == 0x52800121
        assert direct(code,pc+8,True) == 0xb89fdc
        return 'kill_then_poweroff'
    assert pc == 0xb0bf84 and direct(code,pc+8,True) == 0xb86cec
    assert direct(code,0xb0bf90,True) == 0xb6a86c and direct(code,0xb0bf94,False) == 0xb0bf90
    return 'exact_worker_then_poweroff'


def outer(code, service, result):
    assert direct(code,0x4106d4,True) == 0x46c5a0 and code[0x4106d8] == 0x2a0003f3
    assert direct(code,0x4106ec,True) == 0x424a80
    pc = bit_branch(code,0x4106f0,result)
    if pc == 0x410860:
        return 'wait_error'
    assert pc == 0x4106f4 and code[pc] == 0x6b13001f  # saved service in W19
    pc = check_branch(code,0x4106f8,result == service)
    if pc == 0x4106e8:
        return 'wait_again'
    assert pc == 0x4106fc and direct(code,0x410718,True) == 0x425e20 and code[0x410738] == 0xd65f03c0
    return 'exact_service_then_status'


def cut_checks(service_spans, init_span):
    observations = {}
    for controller in service_spans:
        c = words(controller,0xb0be7c)
        cases = [(31,31,4,True,'exact_worker_then_poweroff'), (31,17,0,False,'kill_then_poweroff'),
                 (31,0,0,True,'kill_then_poweroff'), (31,-1,4,True,'retry'),
                 (31,-1,4,False,'retry'), (31,-1,5,True,'kill_then_poweroff'),
                 (31,-1,5,False,'kill_then_poweroff')]
        for pid, ret, err, warm, expect in cases:
            assert inner(c,pid,ret,err,warm) == expect
        inverted = dict(c)
        inverted[0xb0bf40] ^= 1
        assert inner(inverted,31,31,0,True) != cases[0][-1]
        observations['service'] = [x[-1] for x in cases]
    p = words(init_span,0x4106d4)
    observations['pid1'] = [outer(p,17,x) for x in (17,31,-1)]
    assert observations['pid1'] == ['exact_service_then_status','wait_again','wait_error']
    inverted = dict(p)
    inverted[0x4106f8] ^= 1
    assert outer(inverted,17,31) != 'wait_again'
    return observations
