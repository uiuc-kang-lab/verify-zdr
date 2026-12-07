"""Run the client’s actual short-body rejection and exact-body reader handoff."""
from first_flight_client import wire
from second_flight_ingress import BODY_OFFSET, CLEANUP, COMPLETE

READER = 0x384398
HASH = 0x51372C
DROP = 0x382558
FREE = 0x38B0C8
EPILOGUE = 0x383408


def continuation(image, case, owned=(True, True)):
    s = wire.Wire(image, stack_bytes=0x1600, sp_offset=0x300)
    sp = s.sp
    at = lambda off: sp + s.bv(off)
    result = s.place('original_result', 0x130, True)
    s.put(x19=result)
    capacities, pointers = [], []
    for i, active in enumerate(owned):
        cap = s.symbol(f'nonzero_capacity_{i}', i+7) if active else s.bv(0)
        if active:
            s.domain.append(s.a.distinct(cap, s.bv(0)))
        pointer = s.place(f'owned_object_{i}', 1, True)
        slot = at(0x60 + 24*i)
        s.words(slot, cap, pointer)
        capacities.append(cap)
        pointers.append(pointer)
    s.put(x23=capacities[0])
    # The lower caller has already produced the Started variant. Its first
    # 64 bytes are the provider, followed by chain/transcript and ephemeral.
    started = s.arbitrary('started_', 416)
    started[339] = s.bv(3, 8)
    s.write(at(0xb8), started)
    s.write(at(0xb80), s.arbitrary('inactive_state_copy_', 0x160))
    incoming = s.arbitrary('reply_', 48)
    s.write(at(BODY_OFFSET), incoming)
    saved = [s.symbol(f'saved_register_{i}', 0x611100+i) for i in range(12)]
    # The final pair-load order is X29/X30,X28/X27,...,X20/X19.
    s.words(at(0x1180), *saved)
    if case in ('short', 'exact'):
        length = s.bv(48) if case == 'exact' else s.symbol('short_body_length', 19)
        if case == 'short':
            s.domain.extend([s.a.bvuge(length, s.bv(1)), s.a.bvult(length, s.bv(48))])
        low = s.a.extract(31, 0, length)
        raw = s.a.concat([s.a.extract(i+7, i, low) for i in (0, 8, 16, 24)])
        s.put(x24=length, x25=length, x26=s.a.zx(32, raw))
        s.start(COMPLETE)
        # This copy uses the original musl instructions at the real SP alignment.
        s.until(0x383690)
        s.bytes_at('saved Started state copy', at(0x320), started)
        if case == 'exact':
            s.until(READER, 0x383dcc, 0x383bb8, 0x383948)
            s.add('exact full frame enters client reader', s.word('pc'), READER)
            s.args('reader handoff', at(0xf70), at(0x9e0), at(0xa20), at(0xa60), at(BODY_OFFSET))
            s.add('original reader return slot', s.word('x30'), 0x3837f0)
            s.bytes_at('same provider, chaining state, transcript, ephemeral', at(0x9e0), started[:160])
            s.bytes_at('received peer and tag on original stack', s.word('x4'), incoming)
            s.until(HASH)
            s.args('mix exactly prior transcript and received peer', at(0x9e0), at(0xa40), 32,
                   sp-s.bv(0x240)+s.bv(0x80), 32)
            s.bytes_at('first hash peer bytes', s.word('x3'), incoming[:32])
            s.bytes_at('tag suffix retained for authentication', s.word('x21')+s.bv(32), incoming[32:])
            return s.result()
        s.until(DROP, READER)
        s.add('short record drops state before reader', s.word('pc'), DROP)
        s.args('short record drops moved state', at(0x320))
        s.ordinary('Moved Started drop', 0x383e94)
        s.write(at(0x320), s.arbitrary('discarded_moved_state_', 416))
        free_returns = (0x383eac, 0x383ec0)
        error = 4
    else:
        error = {'io_error': 3, 'invalid_header': 4}[case]
        s.write(result, [error])
        s.write(result+s.bv(0x123), [2])
        s.start(CLEANUP)
        s.until(DROP)
        s.args('failure drops original Started state', at(0xb8))
        s.ordinary('Started drop', 0x383904)
        s.write(at(0xb8), s.arbitrary('discarded_started_', 416))
        free_returns = (0x383918, 0x38392c)
    for i, active in enumerate(owned):
        if active:
            s.until(FREE, EPILOGUE, READER)
            s.add('expected ordinary deallocation', s.word('pc'), FREE)
            s.args('free the correct allocation', pointers[i], capacities[i], 1)
            s.ordinary('deallocation', free_returns[i])
    s.until(EPILOGUE, FREE, READER)
    s.add('failure reaches ordinary return epilogue', s.word('pc'), EPILOGUE)
    s.bytes_at('returned failure class', result, [error])
    s.bytes_at('returned error discriminant', result+s.bv(0x123), [2])
    s.until(0x383428)
    s.ins()
    s.add('return to original caller', s.word('pc'), saved[1])
    s.add('restore incoming stack', s.word('sp'), at(0x11e0))
    for i, reg in enumerate((29,30,28,27,26,25,24,23,22,21,20,19)):
        s.add('restore register '+str(reg), s.word('x'+str(reg)), saved[i])
    return s.result()
