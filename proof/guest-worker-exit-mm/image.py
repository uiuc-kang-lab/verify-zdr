"""Resolve this published Image's embedded kallsyms and its native control-flow cuts."""

import hashlib
import struct
from capstone import Cs, CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


class Image:
    # Locations in the pinned flat kernel Image, independent of the symbol names.
    OFFSETS, LINK_BASE, COUNT, NAMES = 0x7A5500, 0x7C3900, 0x7C3A00, 0x7C3B00
    MARKERS, TOKENS, INDEX = 0x81DE00, 0x81E200, 0x81E600

    def __init__(self, data):
        self.data = data
        self.code = {}
        self.cs = Cs(CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN)
        require(data[56:60] == b"ARM\x64", "wrong image architecture")
        self.base = self.u64(self.LINK_BASE)
        self.count = self.u64(self.COUNT)
        require(
            self.count == 30965 and self.base == 0xFFFFFF8008080000,
            "different kernel link geometry",
        )
        indexes = struct.unpack_from("<256H", data, self.INDEX)
        tokens = []
        cursor = self.TOKENS
        for offset in indexes:
            require(cursor == self.TOKENS + offset, "bad kallsyms token index")
            end = data.index(0, cursor, self.INDEX)
            tokens.append(data[cursor:end])
            cursor = end + 1
        self.names = {}
        cursor = self.NAMES
        previous = 0
        for i in range(self.count):
            if i % 256 == 0:
                require(
                    cursor == self.NAMES + self.u64(self.MARKERS + 8 * (i // 256)),
                    "bad kallsyms marker",
                )
            size = data[cursor]
            text = b"".join(
                tokens[j] for j in data[cursor + 1 : cursor + 1 + size]
            ).decode("ascii")
            cursor += size + 1
            address = struct.unpack_from("<I", data, self.OFFSETS + 4 * i)[0]
            require(
                address >= previous and cursor <= self.MARKERS and text,
                "bad compressed kernel name or offset",
            )
            self.names.setdefault(text[1:], set()).add(address)
            previous = address
        require(cursor == self.MARKERS - 1, "wrong compressed names endpoint")

    def u64(self, address):
        return struct.unpack_from("<Q", self.data, address)[0]

    def symbol(self, name):
        addresses = self.names[name]
        require(len(addresses) == 1, "ambiguous symbol " + name)
        return next(iter(addresses))

    def at(self, pc):
        if pc not in self.code:
            [op] = self.cs.disasm(self.data[pc : pc + 4], pc)
            self.code[pc] = op
        return self.code[pc]

    def block(self, pc, assembly):
        for line in assembly.strip().splitlines():
            op = self.at(pc)
            rendered = op.mnemonic + (" " + op.op_str if op.op_str else "")
            expected = line.strip()
            if expected.startswith("call "):
                expected = "bl #" + hex(self.symbol(expected[5:]))
            require(
                rendered == expected, f"native cut at {pc:#x}: {rendered} / {expected}"
            )
            pc += 4
        return pc

    def edges(self, pc, cut=None):
        op = self.at(pc)
        name = op.mnemonic
        if pc == cut or name in ("ret", "brk"):
            return []
        if name in ("br", "blr", "eret"):
            raise ValueError(f"unresolved control transfer at {pc:#x}")
        if (
            name == "b"
            or name.startswith("b.")
            or name in ("cbz", "cbnz", "tbz", "tbnz")
        ):
            target = int(op.op_str.split("#")[-1], 16)
            return [target] if name == "b" else [pc + 4, target]
        return [pc + 4]  # ABI call may return to the following instruction

    def domination(self, start, end, stops, required, forced=None):
        def reached(cut):
            pending = [start]
            seen = set()
            while pending:
                pos = pending.pop()
                if pos in seen or pos < start or pos >= end:
                    continue
                seen.add(pos)
                edges = self.edges(pos, cut)
                if edges and forced and pos in forced:
                    require(forced[pos] in edges, "infeasible selected branch edge")
                    edges = [forced[pos]]
                pending.extend(edges)
            return seen

        all_nodes = reached(None)
        require(
            set(stops + required) <= all_nodes, "unreached positive control-flow cut"
        )
        for gate in required:
            require(
                not set(stops).intersection(reached(gate)),
                f"native path bypasses {gate:#x}",
            )
        return len(all_nodes)
