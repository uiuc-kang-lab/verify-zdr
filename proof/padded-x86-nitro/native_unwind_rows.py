"""Decode the subset of .eh_frame used at the pinned x86 client's canceled writes."""
from bisect import bisect_right
import struct


def uleb(data, i):
    value = 0
    for shift in range(0, 64, 7):
        byte = data[i]
        i += 1
        value |= (byte & 127) << shift
        if byte < 128:
            return value, i
    raise ValueError("invalid CFI operand")


class UnwindRows:
    def __init__(self, image, header, size):
        self.image = image
        self.header = header
        data = image(header, size)
        if data[:4] != bytes.fromhex("011b033b"):
            raise ValueError("different unwind index encoding")
        count, = struct.unpack_from("<I", data, 8)
        if size != 12 + 8 * count:
            raise ValueError("wrong unwind index size")
        self.entries = list(struct.iter_unpack("<ii", data[12:]))
        self.starts = [header + entry[0] for entry in self.entries]
        if self.starts != sorted(self.starts):
            raise ValueError("unsorted unwind index")

    def row(self, ret):
        # Ordinary call frames use the instruction immediately before the
        # return PC. This matters at the two nonreturning cancellation calls.
        pc = ret - 1
        index = bisect_right(self.starts, pc) - 1
        if index < 0:
            raise ValueError("no unwind index entry")
        fde = self.header + self.entries[index][1]
        size, distance, displacement, length, augmentation = struct.unpack("<IIiIB", self.image(fde, 17))
        start = fde + 8 + displacement
        if start != self.starts[index] or not start <= pc < start+length or size < 13 or augmentation:
            raise ValueError("unwind index or FDE mismatch")
        cie = self.image(fde+4-distance, 24)
        # Version 1, zR, alignment factors +1 and -8, RIP register 16,
        # PC-relative signed 4-byte FDE pointer. No personality or LSDA.
        if cie != bytes.fromhex("14000000 00000000 01 7a5200 01 78 10 01 1b 0c0708 9001 0000"):
            raise ValueError("unexpected CIE or language handler")
        data = self.image(fde+17, size-13)
        cfa_reg, cfa_offset = 7, 8
        saved = {16:-8}
        states = []
        where, i = start, 0
        while i < len(data):
            op = data[i]
            i += 1
            if op == 0:
                continue
            if op >> 6 == 1 or op in (2,3):
                if op >> 6 == 1:
                    amount = op & 63
                else:
                    width = 1 if op == 2 else 2
                    amount = int.from_bytes(data[i:i+width], "little")
                    i += width
                where += amount
                if where > pc:
                    break
            elif op >> 6 == 2:
                offset, i = uleb(data, i)
                saved[op & 63] = -8*offset
            elif op == 10:
                states.append((cfa_reg,cfa_offset,saved.copy()))
            elif op == 11:
                cfa_reg,cfa_offset,saved = states.pop()
            elif op == 12:
                cfa_reg,i = uleb(data,i)
                cfa_offset,i = uleb(data,i)
            elif op == 13:
                cfa_reg,i = uleb(data,i)
            elif op == 14:
                cfa_offset,i = uleb(data,i)
            else:
                raise ValueError(f"unsupported CFI opcode {op:#x}")
        if cfa_reg not in (6,7) or saved[16] != -8:
            raise ValueError("unexpected CFA or return rule")
        return cfa_reg,cfa_offset,saved
