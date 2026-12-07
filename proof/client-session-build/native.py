"""Read named, complete ARM64 instruction ranges from a little-endian static ELF."""
from collections import Counter, defaultdict
import hashlib
from pathlib import Path
import re
import struct
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'experiments/static-sha256'))
from check_service_profile import headers

LABELS = (
    'confined_boundary::effects::write_frame', 'confined_boundary::effects::connect',
    'confined_boundary::effects::request', 'confined_nitro::protocol::connect_nitro',
    'confined_nitro::protocol::request', 'nitro_client::release_response',
)


def load(path):
    data = path.read_bytes()
    segments = [(v, data[o:o+s]) for t, f, o, v, _, s, _, _ in headers(data) if t == 1 and f & 1]
    names = defaultdict(set)
    chosen = {}
    listing = subprocess.check_output(['nm', '-CS', '--defined-only', path], text=True)
    for line in listing.splitlines():
        row = re.fullmatch(r'([0-9a-f]+) ([0-9a-f]+) (\S) (.+)', line)
        if not row or row[3] not in 'tTwW':
            continue
        address, size = int(row[1], 16), int(row[2], 16)
        names[address].add(row[4])
        label = row[4].split('::<', 1)[0]
        if label not in LABELS:
            continue
        if label in chosen or not size or size % 4 or address % 4:
            raise ValueError('ambiguous or invalid native symbol ' + label)
        code, = [s[address-v:address-v+size] for v, s in segments if v <= address and address+size <= v+len(s)]
        chosen[label] = (row[4], address, code)
    if set(chosen) != set(LABELS):
        raise ValueError('missing concrete client instantiation')
    return names, chosen


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pc_relative(word):
    if word >> 26 in (0b000101, 0b100101):
        return 'jump'
    if word & 0x1f000000 == 0x10000000:
        return 'address'
    if word & 0x3b000000 == 0x18000000:
        return 'literal'
    if word & 0xff000000 == 0x54000000 or word & 0x7e000000 in (0x34000000, 0x36000000):
        return 'conditional'
    return None


def jump(word, pc):
    immediate = word & 0x3ffffff
    return pc + 4 * (immediate - (0x4000000 if immediate & 0x2000000 else 0))


def load_bytes(segments, address, length):
    piece, = [data[address-v:address-v+length] for v, data in segments
              if v <= address and address+length <= v+len(data)]
    return piece


ADDRESS_USES = {
    (LABELS[1], 1604): ('literal', (ROOT / 'tee/nitro/aws-root.der').read_bytes()),
    (LABELS[1], 1900): ('literal', b'confined-nitro/pcr012/v1\0'),
    (LABELS[1], 2120): ('literal', b'aws-nitro-enclaves-v1'),
    (LABELS[1], 3820): ('location', b'boundary/src/effects.rs'),
    (LABELS[2], 1168): ('location', b'boundary/src/preimage.rs'),
    (LABELS[3], 32): ('resolver', None),
    (LABELS[4], 220): ('literal', bytes(8)),
    (LABELS[4], 792): ('location', b'nitro/src/protocol.rs'),
    (LABELS[4], 816): ('location', b'nitro/src/protocol.rs'),
    (LABELS[5], 8): ('literal', b'enclave rejected/cancelled/failed request'),
}


def data_operand(label, offset, target, segments, names):
    kind, expected = ADDRESS_USES[label, offset]
    if kind == 'literal':
        if load_bytes(segments, target, len(expected)) != expected:
            raise ValueError('changed data literal ' + label)
        return [kind, len(expected), sha(expected)]
    if kind == 'location':
        file, n, line, column = struct.unpack('<QQII', load_bytes(segments, target, 24))
        if n != len(expected) or load_bytes(segments, file, n) != expected:
            raise ValueError('changed diagnostic path ' + label)
        return [kind, expected.decode(), line, column]
    drop, size, align, *methods = struct.unpack('<7Q', load_bytes(segments, target, 56))
    if (drop, size, align) != (0, 0, 1):
        raise ValueError('changed resolver layout')
    labels = []
    for address, suffix in zip(methods, ('rng', 'dh', 'hash', 'cipher'), strict=True):
        name = '<snow::resolvers::default::DefaultResolver as snow::resolvers::CryptoResolver>::resolve_' + suffix
        if name not in names.get(address, ()):
            raise ValueError('changed resolver method ' + suffix)
        labels.append(name)
    return ['resolver', drop, size, align, labels]


def signed(bits, width):
    return bits - (1 << width) if bits >= (1 << (width-1)) else bits


def symbolize(path):
    data = path.read_bytes()
    segments = [(v, data[o:o+s]) for t, _, o, v, _, s, _, _ in headers(data) if t == 1]
    names, code = load(path)
    occurrences = Counter(name for at in names.values() for name in at)
    functions = {}
    seen = set()
    for label in LABELS:
        instance, pc, body = code[label]
        words = [w for (w,) in struct.iter_unpack('<I', body)]
        operations = []
        data_refs = {}
        branches = {}
        local_targets = set()
        j = 0
        while j < len(words):
            w, off = words[j], 4*j
            kind = pc_relative(w)
            if kind == 'jump':
                a = jump(w, pc+off)
                if pc <= a < pc+len(body):
                    entry = ['local', a-pc]
                    local_targets.add(a-pc)
                else:
                    symbols = sorted(n for n in names.get(a, ()) if occurrences[n] == 1)
                    if not symbols:
                        raise ValueError('branch target lacks function symbol')
                    entry = ['symbols', symbols]
                branches[off] = entry
                operations.append(['branch', w >> 26])
            elif kind == 'address':
                # Only adjacent ADRP Xd,page; ADD Xd,Xd,#imm12. Retain register,
                # reconstruct the complete target and validate its typed bytes.
                add = words[j+1]
                reg = w & 31
                if w >> 31 != 1 or add & 0xffc003ff != (0x91000000 | reg << 5 | reg):
                    raise ValueError('unexpected address materialization')
                page_off = signed((w >> 29 & 3) | ((w >> 5 & 0x7ffff) << 2), 21)
                target = ((pc+off) & ~4095) + page_off*4096 + (add >> 10 & 4095)
                data_refs[off] = data_operand(label, off, target, segments, names)
                seen.add((label, off))
                operations.extend([['adrp', reg], ['add', reg]])
                j += 1
            elif kind == 'literal':
                raise ValueError('unexpected PC-relative literal instruction')
            else:
                if kind == 'conditional':
                    width = 14 if w & 0x7e000000 == 0x36000000 else 19
                    dest = off + 4*signed((w >> 5) & ((1 << width)-1), width)
                    local_targets.add(dest)
                    if not 0 <= dest < len(body):
                        raise ValueError('conditional branch outside symbol')
                operations.append(w)
            j += 1
        if any(offset+4 in local_targets for offset in data_refs):
            raise ValueError('branch enters the middle of an address materialization')
        functions[label] = dict(instance=instance, pc=pc, body=body, ops=operations, data=data_refs, branches=branches)
    if seen != set(ADDRESS_USES):
        raise ValueError('incomplete static data reference inventory')
    return functions


def compare_images(paths):
    import json
    images = {k: symbolize(p) for k, p in paths.items()}
    results = {}
    for label in LABELS:
        rows = {k: image[label] for k, image in images.items()}
        canonical = rows['selected']
        if any((r['instance'], r['ops']) != (canonical['instance'], canonical['ops']) for r in rows.values()):
            raise ValueError('changed instruction, register or local conditional branch ' + label)
        branches = {}
        for off, (kind, target) in canonical['branches'].items():
            targets = [r['branches'][off] for r in rows.values()]
            if any(t[0] != kind for t in targets):
                raise ValueError('changed branch kind ' + label)
            if kind == 'symbols':
                shared = set.intersection(*(set(t[1]) for t in targets))
                if not shared:
                    raise ValueError('different named callee ' + label)
                branches[off] = [kind, sorted(shared)]
            elif any(t[1] != target for t in targets):
                raise ValueError('changed local branch target ' + label)
            else:
                branches[off] = [kind, target]
        differences = {}
        for off, operand in canonical['data'].items():
            targets = {k: r['data'][off] for k, r in rows.items()}
            if any(t != operand for t in targets.values()):
                if ((label, off) != (LABELS[1], 3820) or
                        any(t[:2] != operand[:2] or t[3:] != operand[3:] for t in targets.values())):
                    raise ValueError('changed linked data operand ' + label)
                differences[str(off)] = {k: t[2] for k, t in targets.items()}
        encode = lambda obj: json.dumps(obj, separators=(',', ':'), sort_keys=True).encode()
        results[label] = dict(bytes=len(canonical['body']), selected_pc=hex(canonical['pc']),
                              selected_bytes_sha256=sha(canonical['body']),
                              instruction_form_sha256=sha(encode(canonical['ops'])),
                              branch_target_sha256=sha(encode(branches)), direct_branches=len(branches),
                              data_operands=canonical['data'], different_panic_lines=differences,
                              pinned_vs_current_raw=rows['pinned']['body']==rows['current']['body'])
    return results
