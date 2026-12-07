"""Audit the opt-in canonical scan in unstripped x86-64 Linux ELF candidates."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess

from capstone import CS_ARCH_X86, CS_MODE_64, Cs

from check_decomposition_native import TABLE

ROOT = Path(__file__).resolve().parents[2]
ROWS = 2060
SLOTS = 133
ROW_BYTES = 24
SCAN_SHA256 = "a5d8d00b3fa1d223b70bf6abe0e12325a00badf6d3ef3bae09e6c1edeec44aed"


def require(test, message):
    if not test:
        raise ValueError(message)


class Elf:
    def __init__(self, path):
        self.raw = path.read_bytes()
        require(self.raw[:6] == b'\x7fELF\x02\x01' and self.raw[18:20] == b'\x3e\x00',
                "expected a little-endian x86-64 ELF")
        phoff, = struct.unpack_from('<Q', self.raw, 32)
        size, count = struct.unpack_from('<HH', self.raw, 54)
        self.segments = [struct.unpack_from('<II6Q', self.raw, phoff + index * size)
                         for index in range(count)]
        records = subprocess.check_output(['nm', '-nSC', str(path)], text=True).splitlines()
        self.functions = {}
        for record in records:
            fields = record.split(None, 3)
            if len(fields) == 4 and fields[2] in ('t', 'T'):
                self.functions.setdefault(fields[3], []).append((int(fields[0], 16), int(fields[1], 16)))
        self.decoder = Cs(CS_ARCH_X86, CS_MODE_64)

    def contents(self, address, length, flags):
        matches = [offset + address - base for kind, mode, offset, base, _, size, _, _ in self.segments
                   if kind == 1 and mode == flags and base <= address <= base + size - length]
        require(len(matches) == 1, f"missing unique segment with flags {flags} at {address:#x}")
        offset = matches[0]
        data = self.raw[offset:offset + length]
        require(len(data) == length, "truncated segment")
        return data

    def function(self, name):
        full_name = 'confined_inference::tokenizer::verified_normalization::' + name
        entries = self.functions.get(full_name, ())
        require(len(entries) == 1, f"missing unique text symbol {full_name}")
        address, size = entries[0]
        data = self.contents(address, size, 5)
        instructions = list(self.decoder.disasm(data, address))
        require(sum(op.size for op in instructions) == size, f"incomplete decoding of {full_name}")
        return address, data, instructions


def capacity_rows(data):
    previous = -1
    for scalar, count, *parts in struct.iter_unpack('<6I', data):
        require(previous < scalar and 1 <= count <= 4, "invalid decomposition ordering or width")
        previous = scalar
        width = len(chr(scalar).encode('utf8'))
        emitted = sum(len(chr(cp).encode('utf8')) for cp in parts[:count])
        require(emitted <= (1 if scalar < 128 else 3 * width), "row exceeds serialized byte allowance")
        require(2 * count <= (2 if scalar < 128 else 3 * width), "row exceeds scalar allowance")


def check(path):
    elf = Elf(path)
    scan, scan_data, scan_ops = elf.function('decomposition_scan::scan')
    batch, batch_data, batch_ops = elf.function('decomposition_batch::scan_all')
    pack, _, _ = elf.function('decomposition_batch::pack')
    _, _, formatted = elf.function('decomposition_batch::ordered_batch::formatted')

    # The digest covers the complete inspected function, including the branchless
    # Hangul tail and final fixed-address 16-byte store. Check the loop separately
    # so its counter and three input memory operands are visible in the audit.
    require(sha256(scan_data).hexdigest() == SCAN_SHA256, "different scalar kernel")
    jumps = [op for op in scan_ops if op.mnemonic.startswith('j')]
    require(len(jumps) == 1 and jumps[0].mnemonic == 'jne', "unexpected scalar control flow")
    head = int(jumps[0].op_str, 16)
    loop = [(op.mnemonic, op.op_str) for op in scan_ops if head <= op.address < jumps[0].address]
    require(('mov', 'eax, 8') in [(op.mnemonic, op.op_str) for op in scan_ops if op.address < head]
            and loop[-2:] == [('add', 'rax, 0x18'), ('cmp', 'rax, 0xc128')], "different row counter")
    require([operands for _, operands in loop if '[rdi' in operands] == [
        'dword ptr [rdi + rax - 8], esi', 'xmm1, xmmword ptr [rdi + rax]', 'r8d, dword ptr [rdi + rax - 4]'
    ], "different row loads")

    # Match every byte of scan_all except its two link-time displacements.
    # The stack save/restore encloses one unconditional call per 24-byte slot.
    def displacement(start):
        return batch + start + 4 + struct.unpack_from('<i', batch_data, start)[0]

    body = bytearray(batch_data)
    table = displacement(21)
    require(displacement(42) == scan, "batch call targets a different kernel")
    body[21:25] = bytes(4)
    body[42:46] = bytes(4)
    require(body == bytes.fromhex(
        '4157 4156 53 4889fb 4883c308 41bf780c0000 4c8d3500000000 0f1f8000000000 '
        '8b73f8 4c89f7 4889da e800000000 8943fc 4883c318 4983c7e8 75e5 5b 415e 415f c3'
    ), "different batch counter, memory access or control flow")
    require([(op.mnemonic, op.op_str) for op in batch_ops if op.mnemonic.startswith('j')]
            == [('jne', hex(batch + 32))], "different slot loop")
    calls = [(op.mnemonic, op.op_str) for op in formatted]
    pack_calls = [i for i, op in enumerate(calls) if op == ('call', hex(pack))]
    require(len(pack_calls) == 1, "expected one direct formatter call to pack")
    index = pack_calls[0]
    # The two compilers used different callee-saved registers for this stack allocation.
    for register in ('r12', 'r15'):
        if (('lea', f'{register}, [rsp + 0x560]') in calls[:index]
                and calls[index - 1:index + 3] == [('mov', f'rdx, {register}'), ('call', hex(pack)),
                    ('mov', f'rdi, {register}'), ('call', hex(batch))]):
            break
    else:
        raise ValueError("formatter does not pass the packed batch to the audited scan")

    rows = elf.contents(table, ROWS * ROW_BYTES, 4)
    require(sha256(rows).hexdigest() == TABLE, "different enrolled table digest")
    require(rows == (ROOT / 'models/tokenizer/decompositions.bin').read_bytes(), "different checkout table")
    capacity_rows(rows)
    return dict(file=str(path), elf_sha256=sha256(elf.raw).hexdigest(), scan_sha256=SCAN_SHA256,
                batch_sha256=sha256(batch_data).hexdigest(), table_sha256=sha256(rows).hexdigest(),
                rows_per_scan=ROWS, slots=SLOTS, row_visits=ROWS * SLOTS, table_bytes=ROWS * ROW_BYTES * SLOTS)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binaries', nargs='+', type=Path)
    print(json.dumps([check(path) for path in parser.parse_args().binaries], indent=2))
