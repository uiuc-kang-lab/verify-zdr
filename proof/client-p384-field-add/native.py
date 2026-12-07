"""Symbolic cuts in the selected field addition, including the six-word subtraction."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'client-cose-signature'))
from machine import Slice, cell, region, setmem, slot, touch

ENTRY, EXPAND, HEAD, SUB, NORM = 0x3a7c80, 0x3a6838, 0x3a7b9c, 0x3a1190, 0x3a728c
AFTER_SUM, AFTER_SUB, RETURN = 0x3a7bec, 0x3a7c04, 0x74000000
P = 2**384 - 2**128 - 2**96 + 2**32 - 1
MASK = 2**64 - 1
FLAGS = {'n', 'z', 'c', 'v'}
REGS = FLAGS | {'sp', *(f'x{i}' for i in range(31))}
MODES = ('separate', 'left', 'right', 'equal', 'in_place_equal')


def put(s, name, value):
    s.reg(getattr(s.r, name), s.bv(value) if isinstance(value, int) else value)


def registers(s, **values):
    for k, v in values.items():
        s.add(k, s.word(k), v)


def until(s, stop):
    for _ in range(300):
        pc = s.word('pc').evaluate()
        if pc == (stop if isinstance(stop, int) else stop.evaluate()):
            s.add('reached cut', s.word('pc'), stop)
            return
        if pc == 0x3a11c8:
            # CSINV X9, XZR, XZR, HS. The pinned Triton decoder cannot execute
            # this alias. No memory or flags change.
            if s.static(pc, 4, 5) != bytes.fromhex('e9239fda'):
                raise ValueError('different subtraction conditional-invert')
            s.add('conditional-invert PC', s.word('pc'), pc)
            put(s, 'x9', s.a.ite(s.word('c') == 1, s.bv(0), s.bv(MASK)))
            put(s, 'pc', pc+4)
            s.steps.append(pc)
        else:
            touch(s, s.step(pc, REGS))
    raise ValueError('unexpected loop in native cut')


def resume(s, at, value):
    s.add('native return site', s.word('x30'), at)
    s.havoc('callee')
    put(s, 'pc', at)
    put(s, 'x0', value)


def preserved(s):
    return {f'x{i}': s.word(f'x{i}') for i in range(19, 30)}


def prefix(image, mode, fail=False):
    s = Slice(image, ENTRY)
    frame = region(s, 'stack', 0x51000000, 240)
    sp = frame + 240
    s.domain.append((sp & 15) == 0)
    left = region(s, 'left', 0x52000000, 24, False)
    right = left if mode in ('equal', 'in_place_equal') else region(s, 'right', 0x52001000, 24, False)
    mod = region(s, 'modulus', 0x52002000, 24, False)
    out = (left if mode in ('left', 'in_place_equal') else right if mode == 'right'
           else region(s, 'destination', 0x52003000, 24))
    previous = preserved(s)
    lr = s.symbol('return_pc', RETURN)
    for k, v in dict(sp=sp, x0=out, x1=left, x2=right, x3=mod, x30=lr).items():
        put(s, k, v)
    setmem(s, mod + 8, s.bv(6, 32))
    until(s, EXPAND)
    registers(s, x0=out, x1=6)
    resume(s, 0x3a7b18, 0 if fail else out)
    if fail:
        until(s, lr)
        registers(s, pc=lr, sp=sp, x0=0, **previous)
    else:
        # The allocation contract supplies the post-expansion descriptors. Its
        # result may have moved, preserving any live normalized input words.
        desc = {}
        for name, pointer in [('left', left), ('right', right)]:
            if pointer.evaluate() not in desc:
                ptr = s.symbol(name + '_words', 0x53000000 + 0x1000*len(desc))
                cap = s.symbol(name + '_capacity', 7, 32)
                top = s.symbol(name + '_top', 4, 32)
                s.domain += [s.a.bvule(top, s.bv(6, 32)), s.a.bvule(top, cap),
                             s.a.bvule(cap, s.bv(2**31-1, 32)), s.a.lor([ptr != 0, cap == 0])]
                if pointer.evaluate() == out.evaluate():
                    s.domain.extend([ptr != 0, s.a.bvuge(cap, s.bv(6, 32))])
                setmem(s, pointer, ptr)
                setmem(s, pointer + 8, top)
                setmem(s, pointer + 12, cap)
                desc[pointer.evaluate()] = (s.a.ite(ptr == 0, frame, ptr), s.a.zx(32, top), s.a.zx(32, cap))
        until(s, HEAD)
        ap, at, ac = desc[left.evaluate()]
        bp, bt, bc = desc[right.evaluate()]
        registers(s, sp=frame, x8=ap, x9=bp, x10=0, x11=0, x12=1-bc, x13=1-ac,
                  x14=0-bt, x15=0-at, x16=frame, x17=6, x19=out, x20=6, x21=6,
                  x22=frame, x23=mod, x26=0, x27=previous['x27'], x28=previous['x28'], x29=frame+128)
        # Both frames must restore the register values saved by their own callers.
        inner = [(128, frame+208), (136, s.bv(0x3a7c94)), (144, previous['x26']),
                 (152, previous['x25']), (160, previous['x24']), (168, previous['x23']),
                 (176, previous['x22']), (184, previous['x21']), (192, previous['x20']), (200, out)]
        outer = [(208, previous['x29']), (216, lr), (224, previous['x20']), (232, previous['x19'])]
        for off, value in inner + outer:
            s.add('saved caller state', cell(s, frame+off, 8), value)
    s.discharged()
    return len(s.claims)


def index(s, i, capacity):
    # A zero capacity uses the initial pointer or the frame substitute.
    last = s.a.ite(capacity == 0, s.bv(0), capacity-1)
    return s.a.ite(s.a.bvult(i, last), i, last)


def add_word(image):
    s = Slice(image, HEAD)
    a = s.a
    i = s.symbol('column', 2)
    s.domain.append(a.bvult(i, s.bv(6)))
    frame = s.symbol('scratch', 0x51000000)
    carry = s.symbol('incoming_carry', 1, 1)
    put(s, 'x16', frame+i*8)
    put(s, 'x17', 6-i)
    put(s, 'x26', a.zx(63, carry))
    words, addresses, next_indices, metadata = [], [], [], []
    for j, (base, cap, top) in enumerate([(0x54000000, 4, 2), (0x54001000, 2, 1)]):
        base = s.symbol(f'base{j}', base)
        cap = s.symbol(f'capacity{j}', cap)
        top = s.symbol(f'top{j}', top)
        s.domain += [a.bvule(cap, s.bv(2**31-1)), a.bvule(top, cap), a.bvule(top, s.bv(6))]
        current = index(s, i, cap)
        addr = base + 8*current
        word = s.symbol(f'fetched_word{j}', (1 << 64) - j - 1)
        setmem(s, addr, word)
        put(s, f'x{8+j}', base)
        put(s, f'x{10+j}', current)
        put(s, f'x{13-j}', i+1-cap)
        put(s, f'x{15-j}', i-top)
        active = a.bvult(i, top)
        s.add('active read uses original limb', a.ite(active, current, i), i)
        s.add('inactive reads stay in capacity or use slot zero',
              a.ite(a.lor([a.land([cap == 0, current == 0]), a.bvult(current, cap)]), s.bv(1), s.bv(0)), 1)
        metadata.append((cap, top))
        words.append(a.ite(active, word, s.bv(0)))
        addresses.append(addr)
        next_indices.append(index(s, i+1, cap))
    reads, writes = [], []
    changed = FLAGS | {f'x{r}' for r in (0, 1, 10, 11, 12, 13, 14, 15, 16, 17, 18, 26)}
    for pc in range(HEAD, 0x3a7be4, 4):
        ins = s.step(pc, changed)
        reads.extend(ins.getLoadAccess())
        writes.extend(ins.getStoreAccess())
    if len(reads) != 2 or len(writes) != 1 or any(m.getSize() != 8 for m, _ in reads+writes):
        raise ValueError('wrong native loop memory footprint')
    for (m, _), addr in zip(reads, addresses, strict=True):
        s.add('actual source word', m.getLeaAst(), addr)
    out, stored = writes[0]
    z = a.zx(1, words[0]) + a.zx(1, words[1]) + a.zx(64, carry)
    s.add('sum address', out.getLeaAst(), frame+8*i)
    s.add('low 64 bits', stored, a.extract(63, 0, z))
    registers(s, x10=next_indices[0], x11=next_indices[1], x16=frame+8*(i+1), x17=5-i,
              x26=a.zx(63, a.extract(64, 64, z)), pc=a.ite(i == 5, s.bv(0x3a7be4), s.bv(HEAD)))
    for j in range(2):
        # Counter invariants are required for the following iteration.
        cap_delta = 13-j
        top_delta = 15-j
        # Their initial values were i+1-capacity and i-top.
        initial_cap, initial_top = metadata[j]
        s.add('capacity cursor advances', s.word(f'x{cap_delta}'), i+2-initial_cap)
        s.add('active mask cursor advances', s.word(f'x{top_delta}'), i+1-initial_top)
    s.discharged()
    return len(s.claims)


def unpack(s, base, value):
    for i in range(6):
        setmem(s, base + 8*i, s.a.extract(64*i+63, 64*i, value))


def packed(s, base):
    return s.a.concat([cell(s, base + 8*i, 8) for i in reversed(range(6))])


def subtract(image):
    s = Slice(image, SUB)
    result = region(s, 'requested_out', 0x55000000, 48)
    source = region(s, 'summed_limbs', 0x55001000, 48, False)
    modulus = region(s, 'modulus_limbs', 0x55002000, 48, False)
    low = s.symbol('ordinary_sum_low', P-1, 384)
    lr = s.symbol('return_to_mask', AFTER_SUB)
    old = preserved(s)
    sp = s.word('sp')
    for k, v in dict(x0=result, x1=source, x2=modulus, x3=6, x30=lr).items():
        put(s, k, v)
    unpack(s, source, low)
    unpack(s, modulus, s.bv(P, 384))
    until(s, lr)
    # Subtraction has only disjoint storage at this particular call. The
    # output may alias either original addend, whose last read preceded it.
    s.add('all six subtraction words', packed(s, result), low - s.bv(P, 384))
    registers(s, x0=s.a.ite(s.a.bvult(low, s.bv(P, 384)), s.bv(1), s.bv(0)), sp=sp, **old)
    s.discharged()
    return len(s.claims)


def finish(image):
    s = Slice(image, 0x3a7be4)
    a = s.a
    frame = region(s, 'both_frames', 0x51000000, 240)
    dest = region(s, 'destination', 0x52000000, 24)
    mod = region(s, 'modulus', 0x52001000, 24, False)
    ptr = region(s, 'destination_limbs', 0x53000000, 48)
    mp = region(s, 'modulus_limbs', 0x53001000, 48, False)
    lr = s.symbol('caller_return', RETURN)
    old = {f'x{i}': s.symbol(f'saved{i}', 0x57000000+i) for i in range(19, 30)}
    for i in (27, 28):
        put(s, f'x{i}', old[f'x{i}'])
    save = [(128, frame+208), (136, s.bv(0x3a7c94)), (144, old['x26']), (152, old['x25']),
            (160, old['x24']), (168, old['x23']), (176, old['x22']), (184, old['x21']),
            (192, old['x20']), (200, dest), (208, old['x29']), (216, lr),
            (224, old['x20']), (232, old['x19'])]
    for off, v in save:
        setmem(s, frame+off, v)
    setmem(s, dest, ptr)
    setmem(s, mod, mp)
    low = s.symbol('sum_low_words', P-1, 384)
    carry = s.symbol('sum_carry', 0, 1)
    total = a.concat([carry, low])
    s.domain.extend([a.bvult(total, s.bv(2*P, 385)), ((frame+240) & 15) == 0])
    unpack(s, frame, low)
    for k, v in dict(sp=frame, x19=dest, x20=6, x21=6, x22=frame, x23=mod,
                     x26=a.zx(63, carry), x29=frame+128).items():
        put(s, k, v)
    until(s, SUB)
    registers(s, x0=ptr, x1=frame, x2=mp, x3=6)
    s.add('all original sum limbs remain live', packed(s, frame), low)
    unpack(s, ptr, low-s.bv(P, 384))
    resume(s, AFTER_SUB, a.ite(a.bvult(low, s.bv(P, 384)), s.bv(1), s.bv(0)))
    until(s, NORM)
    reduced = a.ite(a.bvult(total, s.bv(P, 385)), total, total-s.bv(P, 385))
    registers(s, x0=dest)
    s.add('same destination pointer', cell(s, dest, 8), ptr)
    s.add('fixed-top result', cell(s, dest+8, 4), 6)
    s.add('nonnegative result', cell(s, dest+16, 4), 0)
    s.add('canonical reduced residue', packed(s, ptr), a.extract(383, 0, reduced))
    s.add('temporary cleared', packed(s, frame), 0)
    # The pinned normalization theorem permits updating top and sign, retaining
    # the words. The caller must tolerate havoc of all ABI-volatile registers.
    resume(s, 0x3a7ca4, s.symbol('volatile_normalization_return', 0))
    until(s, lr)
    registers(s, x0=1, sp=frame+240, **old)
    s.discharged()
    return len(s.claims)
