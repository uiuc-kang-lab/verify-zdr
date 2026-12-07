"""Bind the two native session cuts and the mallocng containment-rank argument."""
import struct
from machine import decode, part, require, sequence, successors, text


def owner_routes(image):
    def block(pc, lines):
        sequence(decode(part(image, pc, 4 * len(lines)), pc), pc, lines, "session route")

    block(0xB05778, ["stp x29, x30, [sp, #-0x60]!", "stp x28, x27, [sp, #0x10]",
          "stp x26, x25, [sp, #0x20]", "stp x24, x23, [sp, #0x30]",
          "stp x22, x21, [sp, #0x40]", "stp x20, x19, [sp, #0x50]",
          "mov x29, sp", "sub sp, sp, #0x820"])
    block(0xB05B90, ["add sp, sp, #0x820", "ldp x20, x19, [sp, #0x50]",
          "ldp x22, x21, [sp, #0x40]", "ldp x24, x23, [sp, #0x30]",
          "ldp x26, x25, [sp, #0x20]", "ldp x28, x27, [sp, #0x10]",
          "ldp x29, x30, [sp], #0x60", "ret"])
    block(0xB0D37C, ["bl #0xb05778", "cbz x0, #0xb0d42c", "mov x23, x0",
          "mov w0, #8", "bl #0xb0c824", "mov x21, x0", "nop",
          "adr x22, #0xbabf30", "str x23, [x0]", "b #0xb0d3f4"])
    pre = ["add x0, sp, #0x10, lsl #12", "add x0, x0, #0x350", "bl #0xb3f660",
           "add x0, sp, #0x10, lsl #12", "add x0, x0, #0x2a0", "bl #0xb0c41c"]
    block(0xB0D42C, pre + ["ldr w0, [x24, #0x40]", "bl #0xb8fbcc"])
    block(0xB0D3F4, pre + ["ldr w23, [x24, #0x40]", "mov w0, w23", "bl #0xb8fbcc"])
    # First shared continuation after the earlier receipt proof. Every instruction
    # before the frontier is accounted for: one outer and one nested native push.
    block(0xB05DE8, ["mov w0, #4", "b #0xb05d38"])
    block(0xB05D38, ["ldr x20, [sp, #0x28]", "mov w19, w0", "add x0, sp, #0x570",
                      "bl #0xb06258"])
    block(0xB05DA4, ["add x0, sp, #0x570", "bl #0xb06258"])
    block(0xB06258, ["stp x29, x30, [sp, #-0x20]!", "str x19, [sp, #0x10]",
                      "mov x29, sp", "mov x19, x0", "add x0, x0, #0xe0", "bl #0xb0637c"])
    block(0xB0637C, ["stp x29, x30, [sp, #-0x30]!", "str x21, [sp, #0x10]",
                      "stp x20, x19, [sp, #0x20]", "mov x29, sp",
                      "ldp x20, x21, [x0]", "mov x19, x0", "ldr x8, [x21]"])
    return {"zero_status": {"first": "0xb0d380", "reset": "0xb0d434", "drop": "0xb0d440",
                            "before_connected_close": "0xb0d448"},
            "nonzero_status": {"first": "0xb0d390", "new_error_box_bytes": 8,
                               "reset": "0xb0d3fc", "drop": "0xb0d408",
                               "before_connected_close": "0xb0d414"}}


def rank(code, starts, table):
    require(len(table) == 48 and table[0] > 0 and all(a < b for a, b in zip(table, table[1:])),
            "size-class ordering")
    sequence(code, 0xB86F14, ["mov x19, x0"], "child metadata parameter")
    sequence(code, 0xB870D8, ["ldr x1, [x19, #0x20]", "ands x1, x1, #-0x1000",
                              "b.eq #0xb87208"], "map-length guard")
    sequence(code, 0xB87208, ["ldr x3, [x19, #0x10]", "ands x2, x3, #0xf",
                              "b.eq #0xb8721c"], "nested group address")
    sequence(code, 0xB8721C, ["ldurb w0, [x3, #-4]", "ldurb w1, [x3, #-3]",
                             "ldurh w4, [x3, #-2]", "and w1, w1, #0x1f",
                             "cbz w0, #0xb8724c"], "containing slot prefix")
    sequence(code, 0xB8723C, ["ldur w4, [x3, #-8]", "mov w0, #0xffff",
                             "cmp w4, w0", "b.le #0xb87234"], "extended offset")
    sequence(code, 0xB8724C, ["lsl w2, w4, #4", "mov x0, #-0x10",
                             "sub x0, x0, w2, sxtw", "add x5, x3, x0",
                             "ldr x0, [x3, x0]", "ldr x2, [x0, #0x10]",
                             "cmp x5, x2", "b.ne #0xb86f60"], "parent metadata lookup")
    sequence(code, 0xB872AC, ["ldrh w2, [x0, #0x20]", "ubfx x5, x2, #6, #6",
                             "cmp w5, #0x2f", "b.hi #0xb8730c", "nop",
                             "adr x2, #0xad8f58", "ldrh w2, [x2, w5, sxtw #1]"],
             "parent size-class lookup")
    sequence(code, 0xB87300, ["str xzr, [x3]", "bl #0xb86f04"], "recursive argument")
    # The child metadata is held in X19. The recovered parent in X0 and slot
    # index in W1 survive to the recursive call on every ordinary reaching path.
    graph = {pc: successors(code, i, starts) for pc, i in code.items()}
    def reach(begin, omitted=None):
        pending, seen = [begin], set()
        while pending:
            pc = pending.pop()
            if pc not in seen and pc != omitted:
                seen.add(pc)
                pending.extend(graph[pc])
        return seen
    target = 0xB87304
    for mandatory in (0xB86F14, 0xB870D8, 0xB870E0, 0xB87208, 0xB87228,
                      0xB8725C, 0xB87264, 0xB87268, 0xB872AC, 0xB87300):
        require(target not in reach(min(code), mandatory), "bypassed containment guard")
    require(target not in reach(0xB870E4, 0xB870D8), "mapped group may recurse")
    for pc in reach(min(code)):
        if target not in reach(pc) or pc == target:
            continue
        i = code[pc]
        if pc >= 0xB87260 and pc in reach(0xB87260):
            require(i.mnemonic != "bl", "nested argument clobber")
            if i.mnemonic not in ("cmp", "cmn", "tst"):
                written = {i.reg_name(r) for r in i.regs_access()[1]}
                require(not written & {"x0", "w0", "x1", "w1"}, "changed parent or slot")
        if pc != 0xB86F14 and i.mnemonic not in ("cmp", "tst"):
            require(not {"x19", "w19"} & {i.reg_name(r) for r in i.regs_access()[1]},
                    "changed child metadata")
    return {"physical_classes": len(table), "max_simultaneous_group_frames": len(table) + 1,
            "mapped_group_terminal": True, "class_units_bytes": 16,
            "physical_stride_units": list(table)}
