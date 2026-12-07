"""Execute the linked musl large-copy path on an aligned 4,096-byte destination."""

import struct

from norm_body import MASK, logical_immediate
from transition import Address, signed

MEMCPY = 0xB8D220
SIZE = 4096


def execute(code):
    x = [f"x{i}" for i in range(31)]
    x[:3] = [Address("dst"), Address("src"), SIZE]
    pc = MEMCPY
    memory = {}
    reads = set()
    z = c = None
    count = 0
    while pc != "x30":
        if not MEMCPY <= pc <= MEMCPY + len(code) - 4 or count > 850:
            raise ValueError(f"memcpy missed original return at {pc!r}")
        (op,) = struct.unpack_from("<I", code, pc - MEMCPY)
        d, n, m = op & 31, (op >> 5) & 31, (op >> 16) & 31
        nxt = pc + 4
        if op & 0xFFE0FC00 in (0x8B000000, 0xCB000000):
            a = x[n]
            b = x[m] * (1 if op >> 24 == 0x8B else -1)
            x[d] = a.plus(b) if isinstance(a, Address) else (a + b) & MASK
        elif op & 0xFF800000 == 0x92000000:
            # The caller stack and both destination offsets are 16-byte aligned.
            a, mask = x[n], logical_immediate(op)
            if a != Address("dst") or mask not in (15, MASK - 15):
                raise ValueError("unproved memcpy alignment mask")
            x[d] = 0 if mask == 15 else a
        elif op & 0xFFC00000 == 0xF1000000:
            a, b = x[n], (op >> 10) & 4095
            z, c = a == b, a >= b
            if d != 31:
                x[d] = (a - b) & MASK
        elif op & 0xFF000010 == 0x54000000:
            if c is None or z is None:
                raise ValueError("undefined memcpy flags")
            if {8: c and not z, 9: not c or z}[op & 15]:
                nxt = pc + 4 * signed((op >> 5) & 0x7FFFF, 19)
        elif op & 0xFF000000 == 0xA9000000:
            mode = (op >> 23) & 3
            if mode not in (2, 3):
                raise ValueError("unhandled GPR pair mode")
            a = x[n].plus(8 * signed((op >> 15) & 127, 7))
            for j, r in enumerate((d, (op >> 10) & 31)):
                k = a.offset + 8 * j
                if k < 0 or k + 8 > SIZE:
                    raise ValueError("copy overrun")
                if op & (1 << 22):
                    if a.region != "src":
                        raise ValueError("memcpy read source")
                    x[r] = tuple(
                        range(k, k + 8)
                    )  # eight arbitrary bytes labelled by original address
                    reads.update(x[r])
                else:
                    if a.region != "dst" or not isinstance(x[r], tuple):
                        raise ValueError("invalid copy store")
                    memory.update(zip(range(k, k + 8), x[r], strict=True))
            if mode == 3:
                x[n] = a
        elif op & 0xFFFFFC1F == 0xD65F0000:
            nxt = x[n]
        else:
            raise ValueError(f"unsupported memcpy instruction {op:08x} at {pc:#x}")
        pc = nxt
        count += 1
    return {
        "every_byte": memory == {i: i for i in range(SIZE)},
        "source_read_extent": reads == set(range(SIZE)),
        "original_dst_and_nonvolatiles": x[0] == Address("dst")
        and x[19:] == [f"x{i}" for i in range(19, 31)],
    }, count
