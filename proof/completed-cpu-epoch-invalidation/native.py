"""Interpret the selected AArch64 helper and flush tail on public bitmaps only."""
from hashlib import sha256
from struct import unpack_from

CALL, GATE, END = 0x1c2dc, 0x1c2e0, 0x1c2fc
HELPER, STORE, RET = 0x6faeb8, 0x6faedc, 0x6faeec
BARRIERS = [(0x1c2e4,0xd503369f), (0x1c2e8,0xd508871f),
            (0x1c2f4,0xd503379f), (0x1c2f8,0xd5033fdf)]
TAIL = list(range(STORE + 4, RET + 4, 4)) + list(range(GATE, END, 4))


def sign(value, bits):
    return value - (1 << bits) if value & (1 << (bits - 1)) else value


def branch(pc, word, bits, offset):
    return pc + 4 * sign((word >> offset) & ((1 << bits) - 1), bits)


def execute(image, cpu, incoming, retries):
    bitmap = list(incoming)
    x = [0] * 32
    x[0] = cpu
    pc = CALL
    journal = []
    raw_cuts = []
    sync = []
    for _ in range(128):
        if pc == END:
            return bitmap, raw_cuts, journal, sync
        word, = unpack_from('<I', image, pc)
        following = pc + 4
        raw_cuts.append(pc)
        if word >> 26 == 0b100101:
            x[30], following = following, branch(pc,word,26,0)
        elif word == 0x12001403:
            x[3] = x[0] & 63
        elif word == 0x4a030000:
            x[0] ^= x[3]
        elif word == 0xd2800022:
            x[2] = 1
        elif word == 0x8b400c21:
            x[1] += x[0] >> 3
        elif word in (0xf9800031,0xd503201f):  # prefetch and NOP
            pass
        elif word == 0x9ac32044:
            x[4] = x[2] << x[3]
        elif word == 0xc85f7c22:
            assert x[1] in (0,8)
            x[2] = bitmap[x[1] // 8]
        elif word == 0x9ac32440:
            x[0] = x[2] >> x[3]
        elif word == 0x8a240042:
            x[2] &= ~x[4]
        elif word == 0xc805fc22:
            x[5] = int(retries > 0)
            if retries:
                retries -= 1
            else:
                bitmap[x[1] // 8] = x[2]
            journal.append((pc, x[5] == 0, x[0] & 1, tuple(bitmap)))
        elif word >> 24 in (0x34,0x35):
            nonzero = word >> 24 == 0x35
            if bool(x[word & 31] & 0xffffffff) == nonzero:
                following = branch(pc,word,19,5)
        elif word == 0xd5033bbf:  # helper's DMB ISH is before its return
            pass
        elif word == 0x92400000:
            x[0] &= 1
        elif word == 0xd65f03c0:
            following = x[30]
        elif word in dict(BARRIERS).values():
            sync.append((pc,word))
        else:
            raise ValueError(f'unrecognized selected instruction at {pc:#x}')
        pc = following
    raise ValueError('unexpected selected helper control flow')


def check(image):
    assert sha256(image).hexdigest() == '03808bbf031a6f27178b35657e6b4b8cdf11820c349396407995ceeec82ec9b9'
    samples = (0, 0xaaaaaaaa55555555, 0x13579bdf2468ace0, 0xffffffffffffffff)
    runs = early = skips = 0
    for cpu in range(128):
        w, bit = divmod(cpu,64)
        for sample in samples:
            for old in (False,True):
                before = [sample, 0xffffffffffffffff ^ sample]
                before[w] = (before[w] & ~(1 << bit)) | (int(old) << bit)
                for failures in (0,2):
                    after, cuts, stores, sync = execute(image,cpu,before,failures)
                    expected = before.copy()
                    expected[w] &= ~(1 << bit)
                    assert after == expected and all(not ok and b == tuple(before) for _,ok,_,b in stores[:-1])
                    assert len(stores) == failures+1 and stores[-1] == (STORE,True,int(old),tuple(expected))
                    last_store = len(cuts) - 1 - list(reversed(cuts)).index(STORE)
                    retired = cuts[last_store+1:]
                    if old:
                        assert retired == TAIL and sync == BARRIERS
                        early += 1
                    else:
                        assert retired == TAIL[:5] and not sync
                        skips += 1
                    runs += 1
    # Two original calls, on opposite bitmap words. The stored pending bits
    # can both be zero while the second CPU has not retired its final ISB.
    # The first invocation completes before the next acquires the kernel lock.
    mask = [1 << 63, 1]
    a = execute(image,63,mask,0)
    b = execute(image,64,a[0],0)
    assert a[2][0][3] == (0,1) and b[2][0][3] == (0,0)
    assert a[1].index(STORE)<a[1].index(0x1c2f8) and b[1].index(STORE)<b[1].index(0x1c2f8)
    spans = {}
    for title, lo, hi in [('test_and_clear_bit',HELPER,RET+4),('selected_call_and_tail',CALL,END)]:
        spans[title] = {'offset':lo,'bytes':hi-lo,'sha256':sha256(image[lo:hi]).hexdigest()}
    return {'runs':runs,'armed':early,'unarmed':skips,'cpu_ids':128,'interrupted_post_store_words':[0,0],
            'armed_tail':TAIL,'barrier_cuts':[pc for pc,_ in BARRIERS], 'spans':spans}
