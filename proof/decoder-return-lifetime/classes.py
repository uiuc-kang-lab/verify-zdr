"""Replay the actual original nested-group selector for each admitted small geometry."""
import struct
import triton
from machine import decode, part, require, sequence


def enumerate_pages(image, table):
    def bind(pc, lines):
        sequence(decode(part(image, pc, 4*len(lines)), pc), pc, lines, "native stride source")
    bind(0xB87A54, ["sxtw x23, w0"])
    bind(0xB87CC8, ["adrp x26, #0xad8000", "add x0, x26, #0xf58",
         "ldrh w1, [x0, x23, lsl #1]", "lsl w27, w1, #4", "ubfiz x24, x1, #4, #0x10"])
    bind(0xB87CF8, ["ldr x4, [x2, #0x750]"])
    start, call = 0xB87D7C, 0xB88130
    end = 0xB88134
    image_code = part(image, start, end - start)
    code = decode(image_code, start)
    sequence(code, 0xB87D8C, ["mul x0, x24, x28", "add x3, x0, #0x10", "cmp x3, x1",
                              "b.ls #0xb880ac"], "ordinary group geometry")
    sequence(code, call, ["bl #0xb87a48"], "allocator slot call")
    data_start = 0xAD8F58
    # The halfword size table is immediately followed by the 32-byte class lookup table.
    data = part(image, data_start, 128, 4)
    require(struct.unpack_from("<48H", data) == table, "allocation table mismatch")
    ctx = triton.TritonContext(triton.ARCH.AARCH64)
    r = ctx.registers
    ctx.setConcreteMemoryAreaValue(data_start, data)
    out = {}
    for page in (4096, 16384, 65536):
        edges, nested, other = set(), 0, 0
        for child, units in enumerate(table):
            for count in range(1, 33):
                # cnt==1 has a special branch which tries a two-slot group. Reuse
                # the real adjustment and both size comparisons; no game outcome input.
                for register, value in ((r.x20, count), (r.x24, 16 * units),
                                        (r.x4, page), (r.x26, 0xAD8000)):
                    ctx.setConcreteRegisterValue(register, value)
                pc = start
                for _ in range(80):
                    if pc in (call, 0xB87D9C, 0xB87E10):
                        break
                    offset = pc - start
                    require(0 <= offset < len(image_code), "unexpected size-class branch")
                    instruction = triton.Instruction(pc, image_code[offset:offset + 4])
                    require(ctx.processing(instruction) == triton.EXCEPTION.NO_FAULT,
                            "class selector instruction semantics")
                    pc = ctx.getConcreteRegisterValue(r.pc)
                else:
                    raise ValueError("class selector did not terminate")
                actual_slots = max(2, count)
                needed = actual_slots * units * 16 + 16
                require((pc == call) == (needed <= page // 2), "allocation size gate")
                if pc != call:
                    other += 1
                    continue
                parent = ctx.getConcreteRegisterValue(r.w0)
                require(0 <= child < parent < len(table) and
                        (parent == 0 or table[parent - 1] * 16 < needed) and
                        needed <= table[parent] * 16, "wrong parent class")
                edges.add((child, parent))
                nested += 1
        # Extra terminal may itself be mapped; a direct allocation can start there.
        heights = [1] * len(table)
        for child, parent in sorted(edges, reverse=True):
            heights[child] = max(heights[child], 1 + heights[parent])
        out[str(page)] = {"nested_geometries": nested, "other_geometries": other,
                          "reachable_class_edges": len(edges),
                          "maximum_group_frames": max(heights)}
    return out
