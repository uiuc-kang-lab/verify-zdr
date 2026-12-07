"""Reproduce the framed order of four live functions and their DWARF unwind entries."""
from pathlib import Path
import re
import struct

from check_service_profile import headers


PREFIX = '.text._RNvNtCsbx7qpnpzxB3_17confined_boundary'
OFFER = PREFIX + '5offer6encode'
PREIMAGES = [PREFIX + '8preimage' + name for name in ('10deployment', '13configuration', '7binding')]
# Original link locations and extents used by the framed ARM proofs.
FUNCTIONS = {0xb4c2dc: 1216, 0xb4c79c: 112, 0xb4c80c: 140, 0xb4c898: 96}


def text_layout(link_map):
    """Keep the linker's input order, moving only offer::encode before the three preimages."""
    items = []
    in_text = False
    for line in link_map.splitlines():
        section = re.fullmatch(r'\s*[0-9a-f]+\s+[0-9a-f]+\s+[0-9a-f]+\s+\d+ (\.\S+)', line)
        if section:
            in_text = section[1] == '.text'
            continue
        if not in_text:
            continue
        row = re.fullmatch(r'\s*[0-9a-f]+\s+[0-9a-f]+\s+[0-9a-f]+\s+\d+\s+(\S+):\((\S+)\)', line)
        if row is None:
            continue
        path, name = row.groups()
        member = re.fullmatch(r'(.+)\(([^()]+)\)', path)
        selector = Path(member[1]).name + ':' + member[2] if member else Path(path).name
        # Use only ordinary literal basenames and input section names in the generated script.
        if not re.fullmatch(r'[\w.$:+-]+', selector) or not re.fullmatch(r'[\w.$+-]+', name):
            raise ValueError('unexpected linker input name')
        items.append((selector, name))
    names = [name for _, name in items]
    if any(names.count(name) != 1 for name in [OFFER, *PREIMAGES]):
        raise ValueError('expected four distinct input sections for the framed layout')
    pivot = names.index(OFFER)
    if names[pivot-3:pivot] != PREIMAGES:
        raise ValueError('input section order differs from the measured source build')
    items.insert(pivot-3, items.pop(pivot))
    rules = [f'  *{file}({name})' for file, name in items[:pivot+1]]
    return 'SECTIONS { .text : {\n' + '\n'.join(rules) + '\n  *(.text .text.*)\n} } INSERT BEFORE .init;\n'


def sections(raw):
    headers(raw)
    base, = struct.unpack_from('<Q', raw, 40)
    stride, count, names_idx = struct.unpack_from('<HHH', raw, 58)
    if stride != 64 or names_idx >= count or base + count*stride > len(raw):
        raise ValueError('invalid ELF section table')
    rows = list(struct.iter_unpack('<IIQQQQIIQQ', raw[base:base + count*stride]))
    _, kind, _, _, off, size, *_ = rows[names_idx]
    if kind != 3 or off+size > len(raw):
        raise ValueError('invalid section names')
    names = raw[off:off+size]
    result = {}
    for idx, kind, _, addr, off, size, *_ in rows:
        if kind != 8 and off+size > len(raw):
            raise ValueError('invalid section bounds')
        end = names.find(b'\0', idx)
        if end < 0:
            raise ValueError('unterminated section name')
        name = names[idx:end].decode('ascii')
        if name in result:
            raise ValueError('duplicate section name')
        result[name] = (addr, off, size)
    return result


def unwind_rows(raw):
    sec = sections(raw)
    va, off, size = sec['.eh_frame']
    hv, ho, hs = sec['.eh_frame_hdr']
    # Version 1, pcrel sdata4 .eh_frame pointer, udata4 count, datarel sdata4 search table.
    count, = struct.unpack_from('<I', raw, ho+8)
    if (raw[ho:ho+4] != bytes.fromhex('011b033b') or hs != 12+8*count
            or hv+4+struct.unpack_from('<i', raw, ho+4)[0] != va):
        raise ValueError('unsupported unwind index')
    records = {}
    for i in range(count):
        slot = ho+12+8*i
        pc_rel, fde_rel = struct.unpack_from('<ii', raw, slot)
        pc = hv+pc_rel
        if pc not in FUNCTIONS:
            continue
        loc = hv+fde_rel-va
        if loc < 0 or loc+16 > size:
            raise ValueError('invalid frame record offset')
        length, back, first, extent = struct.unpack_from('<IIiI', raw, off+loc)
        cie = loc+4-back
        end = loc+4+length
        if (pc in records or length < 13 or end > size or pc != va+loc+8+first or extent != FUNCTIONS[pc]
                or cie < 0 or cie+20 > size or raw[off+cie:off+cie+20] != bytes.fromhex('1000000000000000017a5200017c1e011b0c1f00')
                or raw[off+loc+16] != 0):
            raise ValueError('unsupported CIE, FDE or covered instruction range')
        records[pc] = (loc, cie, slot, bytes(raw[off+loc:off+end]))
    if set(records) != set(FUNCTIONS):
        raise ValueError('missing covered function in unwind index')
    return sec, records


def order_unwind(raw):
    """Order existing FDEs by code address, retaining their CIE, extents and CFI programs."""
    sec, before = unwind_rows(raw)
    va, off, _ = sec['.eh_frame']
    hv, _, _ = sec['.eh_frame_hdr']
    spans = sorted((pos, pos+len(data)) for pos, _, _, data in before.values())
    if any(end != start for (_, end), (start, _) in zip(spans, spans[1:])):
        raise ValueError('interleaved frame records')
    raw = bytearray(raw)
    cursor = spans[0][0]
    for pc, (_, cie, slot, record) in sorted(before.items()):
        raw[off+cursor:off+cursor+len(record)] = record
        struct.pack_into('<Ii', raw, off+cursor+4, cursor+4-cie, pc-(va+cursor+8))
        struct.pack_into('<i', raw, slot+4, va+cursor-hv)
        cursor += len(record)
    _, after = unwind_rows(raw)
    for pc, (_, cie, slot, record) in before.items():
        _, new_cie, new_slot, new_record = after[pc]
        if (cie, slot, record[:4], record[12:]) != (new_cie, new_slot, new_record[:4], new_record[12:]):
            raise ValueError('changed unwind interpretation')
    return bytes(raw)
