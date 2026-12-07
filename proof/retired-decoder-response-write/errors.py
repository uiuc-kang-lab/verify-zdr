"""Socket errors construct the immediate OS variant and select the real callback."""

import struct
from routes import assignments, expect, need, sequence


def errors(c, data):
    got = struct.unpack("<Q", data(0xBB0A28, 8, 6))[0]
    callback = struct.unpack("<Q", data(0xBAC298, 8, 6))[0]
    need(got == 0xBC1718 and callback == 0xB0F62C, "unbound OS error-kind dispatch")
    sequence(
        c,
        "make_error",
        0,
        [
            "adrp x8, #0xbb0000",
            "nop",
            "adr x9, #0xbac290",
            "ldr x8, [x8, #0xa28]",
            "ldr x8, [x8]",
            "cmp x8, x9",
            "b.ne #0xb0f678",
            "mov w8, #2",
            "orr x0, x8, x0, lsl #32",
            "ret",
        ],
    )
    sequence(
        c,
        "make_error",
        0x28,
        [
            "stp x29, x30, [sp, #-0x20]!",
            "str x19, [sp, #0x10]",
            "mov x29, sp",
            "nop",
            "adr x8, #0xbac290",
            "mov x19, x0",
            "mov x0, x8",
            "bl #0xb97ee4",
            "mov x0, x19",
            "ldr x19, [sp, #0x10]",
            "ldp x29, x30, [sp], #0x20",
            "mov w8, #2",
            "orr x0, x8, x0, lsl #32",
            "ret",
        ],
    )
    sequence(c, "set_functions", 0, ["nop", "adr x8, #0xbc1718", "str x0, [x8]", "ret"])
    sequence(c, "get_functions", 0, ["nop", "adr x8, #0xbc1718", "ldr x0, [x8]", "ret"])
    for name, start in (("socket_read", 0xB0F3D8), ("socket_write", 0xB0F42C)):
        sequence(
            c,
            name,
            0x1C,
            [
                "ldr w8, [sp]",
                f"cbz w8, #{start + 0x40:#x}",
                "ldr w0, [sp, #4]",
                "bl #0xb0f650",
                "mov x1, x0",
                "mov w0, #1",
                "ldp x29, x30, [sp, #0x10]",
                "add sp, sp, #0x20",
                "ret",
                "ldr x1, [sp, #8]",
                "mov x0, xzr",
                "ldp x29, x30, [sp, #0x10]",
                "add sp, sp, #0x20",
                "ret",
            ],
        )
    sequence(
        c,
        "classify",
        0,
        [
            "cmp x0, #1",
            "b.ne #0xb138b0",
            "sub sp, sp, #0x40",
            "stp x29, x30, [sp, #0x10]",
            "str x21, [sp, #0x20]",
            "stp x20, x19, [sp, #0x30]",
            "add x29, sp, #0x10",
            "and x20, x1, #3",
            "cmp x20, #1",
            "b.gt #0xb138b8",
        ],
    )
    sequence(
        c,
        "classify",
        0x40,
        [
            "mov x0, xzr",
            "ret",
            "cmp x20, #2",
            "b.ne #0xb13948",
            "lsr x19, x1, #0x20",
            "mov x21, x1",
            "bl #0xb9561c",
            "ldr x8, [x0, #8]",
            "mov w0, w19",
            "blr x8",
            "mov x1, x21",
            "and w8, w0, #0xff",
            "cmp w8, #0x23",
            "b.ne #0xb138fc",
            "b #0xb13958",
        ],
    )
    for k, dest, val in [(0x8C, 0xB13930, 2), (0xE8, 0xB1398C, 1)]:
        sequence(
            c, "classify", k, ["sub x8, x20, #2", "cmp x8, #2", f"b.lo #{dest:#x}"]
        )
        expect(c, "classify", dest - 0xB13870, f"mov w0, #{val}")
    sequence(
        c,
        "convert_errno",
        0,
        [
            "sub w8, w0, #1",
            "cmp w8, #0x84",
            "b.hi #0xb0f618",
            "adrp x9, #0x203000",
            "add x9, x9, #0x540",
            "ldrb w0, [x9, w8, uxtw]",
            "ret",
            "mov w0, wzr",
            "ret",
        ],
    )
    sequence(
        c,
        "decode_kind",
        0,
        [
            "sub w8, w0, #1",
            "cmp w8, #0x79",
            "b.hi #0xb0f648",
            "adrp x9, #0x203000",
            "add x9, x9, #0x5c8",
            "ldrb w0, [x9, w8, uxtw]",
            "ret",
            "mov w0, #0x2b",
            "ret",
        ],
    )
    assignments(c, "classify", "x20", [0x1C, 0xC4, 0x120])
    errno_tab, kind_tab = data(0x203540, 133, 4), data(0x2035C8, 122, 4)
    interrupted = []
    for e in range(1, 4096):
        num = errno_tab[e - 1] if e <= len(errno_tab) else 0
        kind = kind_tab[num - 1] if 1 <= num <= len(kind_tab) else 0x2B
        if kind == 0x23:
            interrupted.append(e)
    need(interrupted == [4], "incorrect EINTR retry domain")
    # For success, classify branches straight to +0x40. On error both
    # constructors give the same tag (2); X20 is kept across the two calls.
    edges = {
        ("classify", 0x24): (True, False),
        ("classify", 0x4C): (False, True),
        ("classify", 0x94): (True, False),
        ("classify", 0xF0): (True, False),
    }
    return edges, {
        "ordinary_errno_domain": [1, 4095],
        "retry_errno": interrupted,
        "os_callback": hex(callback),
        "global_slot": hex(got),
        "immediate_low_tag": 2,
    }
