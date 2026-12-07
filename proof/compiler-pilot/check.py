#!/usr/bin/env python3
"""Validate actual compiled wrapper instances under an explicit A64 model.

This small trusted validator decodes instruction WORDS from the Mach-O artifact,
or ELF, not disassembler mnemonics. SMT establishes equivalence for all inputs,
modulo NaN payload/sign, with signed zeros distinct. Unsupported instructions
fail closed. It is not a verified lifter or a whole-program compiler proof.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
RET = 0xD65F03C0
BINARY = {0x1E202800: 'add', 0x1E203800: 'sub',
          0x1E200800: 'mul', 0x1E201800: 'div'}
EXPECTED = {
    'assurance_add': '(fp.add RNE s0 s1)',
    'assurance_sub': '(fp.sub RNE s0 s1)',
    'assurance_mul': '(fp.mul RNE s0 s1)',
    'assurance_div': '(fp.div RNE s0 s1)',
    'assurance_neg': '(fp.neg s0)',
    'assurance_mul_add': '(fp.add RNE (fp.mul RNE s0 s1) s2)',
    'assurance_lt': '(ite (fp.lt s0 s1) #x00000001 #x00000000)',
    'assurance_le': '(ite (fp.leq s0 s1) #x00000001 #x00000000)',
    'assurance_eq': '(ite (fp.eq s0 s1) #x00000001 #x00000000)',
    'assurance_to_i32': '(ite (fp.isNaN s0) #x00000000 '
                        '(ite (fp.geq s0 ((_ to_fp 8 24) #x4f000000)) #x7fffffff '
                        '(ite (fp.leq s0 ((_ to_fp 8 24) #xcf000000)) #x80000000 '
                        '((_ fp.to_sbv 32) RTZ s0))))',
    'assurance_from_i32': '((_ to_fp 8 24) RNE w0)',
}
INTEGER_RESULTS = {'assurance_lt', 'assurance_le', 'assurance_eq', 'assurance_to_i32'}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def source_inputs():
    paths = [ROOT / 'Cargo.toml', ROOT / 'Cargo.lock',
             ROOT / 'examples/assurance_primitives.rs', Path(__file__).resolve()]
    paths += sorted((ROOT / 'src').glob('*.rs'))
    return {str(p.relative_to(ROOT)): sha(p) for p in paths}


def macho_words(data):
    """Read the checked little-endian ARM64 Mach-O symbol/text table subset."""
    if len(data) < 32:
        raise ValueError('truncated Mach-O')
    magic, cpu, _, kind, ncmds, sizeofcmds, _, _ = struct.unpack_from('<8I', data)
    if magic != 0xFEEDFACF or cpu != 0x0100000C or kind != 2:
        raise ValueError('expected little-endian ARM64 Mach-O executable')
    if 32 + sizeofcmds > len(data):
        raise ValueError('truncated load commands')
    offset, text, symbols = 32, None, None
    section_ordinal = 0
    mappings = []
    for _ in range(ncmds):
        if offset + 8 > 32 + sizeofcmds:
            raise ValueError('invalid load command bounds')
        command, size = struct.unpack_from('<II', data, offset)
        if size < 8 or offset + size > 32 + sizeofcmds:
            raise ValueError('invalid load command size')
        if command == 0x19:  # LC_SEGMENT_64
            if size < 72:
                raise ValueError('short segment')
            segname, vmaddr, vmsize, fileoff, filesize, maxprot, initprot, nsects, flags = struct.unpack_from('<16sQQQQIIII', data, offset + 8)
            if (fileoff + filesize > len(data) or filesize > vmsize
                    or vmaddr + vmsize > 2**64 or vmaddr % 16384 or fileoff % 16384):
                raise ValueError('invalid segment file mapping')
            if vmsize:
                end_page = (vmaddr + vmsize + 16383) // 16384 * 16384
                if any(vmaddr < end and start < end_page for start, end in mappings):
                    raise ValueError('overlapping virtual segment pages')
                mappings.append((vmaddr, end_page))
            if 72 + nsects * 80 > size:
                raise ValueError('short section list')
            for i in range(nsects):
                section_ordinal += 1
                s = offset + 72 + 80 * i
                name, segment, address, length, fileoffset = struct.unpack_from('<16s16sQQI', data, s)
                if name.rstrip(b'\0') == b'__text' and segment.rstrip(b'\0') == b'__TEXT':
                    if text is not None or fileoffset + length > len(data):
                        raise ValueError('invalid/duplicate text section')
                    sectionflags = struct.unpack_from('<I', data, s + 64)[0]
                    if (segname.rstrip(b'\0') != b'__TEXT' or initprot & 7 != 5
                            or maxprot & 5 != 5 or flags != 0
                            or sectionflags & 0xff != 0 or not sectionflags & 0x80000000
                            or not vmaddr <= address <= address + length <= vmaddr + vmsize
                            or fileoffset != fileoff + address - vmaddr
                            or fileoffset < 32 + sizeofcmds
                            or fileoffset + length > fileoff + filesize):
                        raise ValueError('text does not match executable segment mapping')
                    text = (address, length, fileoffset, section_ordinal)
        elif command == 2:  # LC_SYMTAB
            if size != 24 or symbols is not None:
                raise ValueError('invalid/duplicate symbol table')
            symbols = struct.unpack_from('<IIII', data, offset + 8)
        offset += size
    if offset != 32 + sizeofcmds or text is None or symbols is None:
        raise ValueError('missing or inconsistent executable tables')
    symoff, count, stroff, strsize = symbols
    if symoff + 16 * count > len(data) or stroff + strsize > len(data):
        raise ValueError('truncated symbol/string table')
    found = {}
    for i in range(count):
        nameidx, typ, section, _, value = struct.unpack_from('<IBBHQ', data, symoff + i * 16)
        if nameidx >= strsize:
            raise ValueError('invalid symbol name')
        end = data.find(b'\0', stroff + nameidx, stroff + strsize)
        if end < 0:
            raise ValueError('unterminated symbol')
        raw = data[stroff + nameidx:end]
        if not raw.startswith(b'_assurance_'):
            continue
        name = raw[1:].decode('ascii')
        if name not in EXPECTED:
            continue
        start, length, fileoffset, ordinal = text
        if (typ & 0xE0 or typ & 0x0E != 0x0E or section != ordinal
                or not start <= value < start + length):
            raise ValueError('pilot symbol is not executable section code')
        if name in found or (value - start) % 4:
            raise ValueError('duplicate/unaligned symbol')
        words = []
        for j in range(16):
            address = value + 4 * j
            if address + 4 > start + length:
                raise ValueError('function crosses text boundary')
            word = struct.unpack_from('<I', data, fileoffset + address - start)[0]
            words.append(word)
            if word == RET:
                break
        else:
            raise ValueError('no return within pilot instruction limit')
        found[name] = words
    if set(found) != set(EXPECTED):
        raise ValueError('missing pilot functions')
    return found


def elf_words(data, expected=None, metadata=None):
    """Checked ELF64 little-endian AArch64 executable/symbol subset."""
    # Optional exact raw-symbol -> proof-name selection also supports production
    # Rust-mangled leaf functions in the separate service machine checker.
    selected = {name.encode('ascii'): name for name in EXPECTED} if expected is None else {
        raw.encode('ascii'): name for raw, name in expected.items()}
    if len(data) < 64 or data[:7] != b'\x7fELF\x02\x01\x01':
        raise ValueError('expected little-endian ELF64')
    kind, machine, version, _, phoff, shoff, flags, ehsize, phsize, phnum, shsize, shnum, _ = struct.unpack_from('<HHIQQQIHHHHHH', data, 16)
    if (kind != 2 or machine != 183 or version != 1 or flags != 0
            or ehsize != 64 or phsize != 56 or shsize != 64 or not phnum or not shnum
            or phoff + phsize * phnum > len(data) or shoff + shsize * shnum > len(data)):
        raise ValueError('invalid AArch64 executable headers')
    mappings = []
    for i in range(phnum):
        typ, prot, offset, address, _, filesz, memsz, align = struct.unpack_from('<IIQQQQQQ', data, phoff + i * phsize)
        if typ in (2, 3):  # No dynamic linker/relocations in this static ELF subset.
            raise ValueError('dynamic ELF execution is outside this pilot')
        if typ != 1:  # PT_LOAD
            continue
        if (filesz > memsz or offset + filesz > len(data) or address + memsz > 2**64
                or (align > 1 and (align & (align - 1) or address % align != offset % align))
                or any(address < a + m and a < address + memsz for a, m, _, _, _ in mappings)):
            raise ValueError('invalid/overlapping ELF load mapping')
        # Linux maps whole pages, including bytes before p_vaddr. Disjoint
        # byte ranges alone allow a later PT_LOAD to replace analyzed code.
        # Require compatibility and disjoint mappings for all supported ARM64
        # Linux page granules, not only the build host's page size.
        if memsz:
            for page in (4096, 16384, 65536):
                begin, end = address // page, (address + memsz + page - 1) // page
                if (address % page != offset % page
                        or any(m and begin < (a + m + page - 1) // page and a // page < end
                               for a, m, _, _, _ in mappings)):
                    raise ValueError('incongruent/overlapping ELF load pages')
        mappings.append((address, memsz, offset, filesz, prot))
    sections = [struct.unpack_from('<IIQQQQIIQQ', data, shoff + i * shsize) for i in range(shnum)]
    found = {}
    for section in sections:
        _, typ, _, _, offset, size, link, _, _, entsize = section
        if typ != 2:  # SHT_SYMTAB; a stripped deployment needs a separate symbol map
            continue
        if entsize != 24 or size % 24 or offset + size > len(data) or not 0 < link < shnum:
            raise ValueError('invalid ELF symbol table')
        _, stype, _, _, stroff, strsize, _, _, _, _ = sections[link]
        if stype != 3 or stroff + strsize > len(data):
            raise ValueError('invalid ELF string table')
        for pos in range(offset, offset + size, 24):
            nameidx, info, other, index, value, length = struct.unpack_from('<IBBHQQ', data, pos)
            if nameidx >= strsize:
                raise ValueError('invalid ELF symbol name')
            end = data.find(b'\0', stroff + nameidx, stroff + strsize)
            if end < 0:
                raise ValueError('unterminated ELF symbol')
            raw = data[stroff + nameidx:end]
            if raw not in selected:
                continue
            name = selected[raw]
            if info != 0x12 or other != 0 or not 0 < index < shnum or name in found:
                raise ValueError('invalid/duplicate ELF function symbol')
            _, stype, sflags, start, fileoff, ssize, _, _, _, _ = sections[index]
            if (stype != 1 or sflags & 7 != 6 or not start <= value < value + length <= start + ssize
                    or length % 4 or value % 4 or not 0 < length <= 64
                    or fileoff + ssize > len(data)):
                raise ValueError('invalid ELF code section/function bounds')
            matching = [(a, o, f) for a, _, o, f, p in mappings
                        if p == 5 and a <= start and start + ssize <= a + f
                        and fileoff == o + start - a]
            if len(matching) != 1:
                raise ValueError('ELF text does not match executable load mapping')
            found[name] = list(struct.unpack_from('<' + 'I' * (length // 4), data, fileoff + value - start))
            if metadata is not None:
                metadata[name] = {'symbol': raw.decode('ascii'), 'address': value,
                                  'file_offset': fileoff + value - start,
                                  'size': length, 'section_index': index}
    if set(found) != set(selected.values()):
        raise ValueError('missing ELF pilot functions')
    return found


def compiled_words(data):
    return elf_words(data) if data.startswith(b'\x7fELF') else macho_words(data)


def divergent_mapping(data):
    """Regression: section words are correct but the loader maps wrong code."""
    changed = bytearray(data)
    if data.startswith(b'\x7fELF'):
        shoff = struct.unpack_from('<Q', data, 40)[0]
        shsize, shnum = struct.unpack_from('<HH', data, 58)
        for i in range(shnum):
            s = shoff + i * shsize
            _, typ, flags, _, offset, size = struct.unpack_from('<IIQQQQ', data, s)
            if typ == 1 and flags & 7 == 6 and size:
                copy_offset = len(changed)
                changed.extend(data[offset:offset + size])
                changed[offset:offset + size] = bytes(size)
                struct.pack_into('<Q', changed, s + 24, copy_offset)
                # Redirect every executable section to ensure a pilot section
                # is affected even when .init precedes .text.
        return bytes(changed)
    ncmds = struct.unpack_from('<I', data, 16)[0]
    offset = 32
    for _ in range(ncmds):
        command, size = struct.unpack_from('<II', data, offset)
        if command == 0x19:
            for i in range(struct.unpack_from('<I', data, offset + 64)[0]):
                s = offset + 72 + 80 * i
                name, segment, _, length, fileoffset = struct.unpack_from('<16s16sQQI', data, s)
                if name.rstrip(b'\0') == b'__text' and segment.rstrip(b'\0') == b'__TEXT':
                    copy_offset = len(changed)
                    changed.extend(data[fileoffset:fileoffset + length])
                    changed[fileoffset:fileoffset + length] = bytes(length)
                    struct.pack_into('<I', changed, s + 48, copy_offset)
                    return bytes(changed)
        offset += size
    raise ValueError('no text section for mapping regression')


def overlapping_load_page(data):
    """Later PT_LOAD replaces a code page without overlapping segment bytes."""
    if not data.startswith(b'\x7fELF'):
        raise ValueError('ELF regression only')
    changed = bytearray(data)
    phoff = struct.unpack_from('<Q', data, 32)[0]
    phsize, phnum = struct.unpack_from('<HH', data, 54)
    replacement = executable = None
    for i in range(phnum):
        pos = phoff + i * phsize
        typ, prot, _, address, _, _, _, _ = struct.unpack_from('<IIQQQQQQ', data, pos)
        if typ == 1 and prot == 5:
            executable = address
        if typ == 0x6474E551:  # PT_GNU_STACK
            replacement = pos
    if replacement is None or executable is None or executable % 4096 < 16:
        raise ValueError('ELF layout changed; update page-alias regression')
    address = executable - 16
    offset = (len(changed) + 65535) // 65536 * 65536 + address % 65536
    changed.extend(bytes(offset + 4 - len(changed)))
    struct.pack_into('<IIQQQQQQ', changed, replacement, 1, 5, offset, address, address, 4, 4, 65536)
    return bytes(changed)


def misaligned_macho_mapping(data):
    """Byte equations agree, but the loader rounds a noncongruent address."""
    changed = bytearray(data)
    ncmds = struct.unpack_from('<I', data, 16)[0]
    offset, ordinal, selected, symbols = 32, 0, None, None
    for _ in range(ncmds):
        command, size = struct.unpack_from('<II', data, offset)
        if command == 0x19:
            segname = data[offset + 8:offset + 24].rstrip(b'\0')
            nsects = struct.unpack_from('<I', data, offset + 64)[0]
            if segname == b'__TEXT':
                for field, delta in ((24, 4), (32, -4), (48, -4)):
                    struct.pack_into('<Q', changed, offset + field,
                                     struct.unpack_from('<Q', data, offset + field)[0] + delta)
            for i in range(nsects):
                ordinal += 1
                s = offset + 72 + i * 80
                if segname == b'__TEXT' and data[s:s + 16].rstrip(b'\0') == b'__text':
                    selected = ordinal
                    struct.pack_into('<Q', changed, s + 32, struct.unpack_from('<Q', data, s + 32)[0] + 4)
        elif command == 2:
            symbols = struct.unpack_from('<II', data, offset + 8)
        offset += size
    if selected is None or symbols is None:
        raise ValueError('Mach-O layout changed; update congruence regression')
    symoff, count = symbols
    for i in range(count):
        pos = symoff + 16 * i
        if data[pos + 5] == selected:
            struct.pack_into('<Q', changed, pos + 8, struct.unpack_from('<Q', data, pos + 8)[0] + 4)
    return bytes(changed)


def lift(words, integer_result=False):
    registers = [f's{i}' for i in range(32)]
    integers = [f'w{i}' for i in range(31)] + ['#x00000000']
    conditions = None
    if not words or words[-1] != RET or RET in words[:-1]:
        raise ValueError('expected one final RET X30')
    for word in words[:-1]:
        rd, rn, rm = word & 31, (word >> 5) & 31, (word >> 16) & 31
        if rd >= 8:
            raise ValueError('pilot writes outside caller-saved scalar argument registers')
        operation = BINARY.get(word & 0xFFE0FC00)
        if operation:
            registers[rd] = f'(fp.{operation} RNE {registers[rn]} {registers[rm]})'
        elif word & 0xFFFFFC00 == 0x1E214000:
            registers[rd] = f'(fp.neg {registers[rn]})'
        elif word & 0xFFE0FC1F == 0x1E202000:  # FCMP Sn, Sm
            a, b = registers[rn], registers[rm]
            conditions = {
                0: f'(fp.eq {a} {b})',
                1: f'(not (fp.eq {a} {b}))',
                4: f'(fp.lt {a} {b})',
                5: f'(not (fp.lt {a} {b}))',
                9: f'(fp.leq {a} {b})',
                8: f'(not (fp.leq {a} {b}))',
            }
        elif word & 0xFFFF0FE0 == 0x1A9F07E0:  # CSET Wd, cond (CSINC WZR,WZR,!cond)
            condition = ((word >> 12) & 15) ^ 1
            if conditions is None or condition not in conditions:
                raise ValueError('unsupported/uninitialized integer condition flags')
            integers[rd] = f'(ite {conditions[condition]} #x00000001 #x00000000)'
        elif word & 0xFFFFFC00 == 0x1E220000:  # SCVTF Sd, Wn
            registers[rd] = f'((_ to_fp 8 24) RNE {integers[rn]})'
        elif word & 0xFFFFFC00 == 0x1E380000:  # FCVTZS Wd, Sn (signed saturation)
            a = registers[rn]
            integers[rd] = (f'(ite (fp.isNaN {a}) #x00000000 '
                            f'(ite (fp.lt {a} ((_ to_fp 8 24) #xcf000000)) #x80000000 '
                            f'(ite (fp.geq {a} ((_ to_fp 8 24) #x4f000000)) #x7fffffff '
                            f'((_ fp.to_sbv 32) RTZ {a}))))')
        else:
            raise ValueError(f'unsupported reachable instruction {word:08x}')
    return integers[0] if integer_result else registers[0]


def query(words, expected, integer_result=False):
    actual = lift(words, integer_result)
    # SMT floating-point equality distinguishes signed zeros and identifies all
    # NaN representations, exactly the advertised result-value quotient. There
    # is no fp.to_ieee_bv axiom or claim about an arbitrary NaN payload.
    return '\n'.join([
        '(set-logic QF_FPBV)', '(set-option :timeout 30000)',
        *[f'(declare-fun s{i} () (_ FloatingPoint 8 24))' for i in range(32)],
        *[f'(declare-fun w{i} () (_ BitVec 32))' for i in range(31)],
        f'(assert (not (= {actual} {expected})))', '(check-sat)', '',
    ])


def solve(solver, words, expected, out, integer_result=False):
    out.write_text(query(words, expected, integer_result))
    result = subprocess.run([str(solver), '-smt2', str(out)], text=True,
                            capture_output=True, timeout=40, check=True)
    (out.with_suffix('.solver.txt')).write_text(result.stdout + result.stderr)
    answer = result.stdout.strip()
    if answer not in ('sat', 'unsat') or result.stderr.strip():
        raise ValueError(f'solver did not decide the obligation: {answer}')
    return answer


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=ROOT / 'target/compiler-pilot')
    parser.add_argument('--target', choices=['aarch64-apple-darwin', 'aarch64-unknown-linux-musl'])
    args = parser.parse_args()
    target = args.target
    if target is None:
        if (platform.system(), platform.machine()) == ('Darwin', 'arm64'):
            target = 'aarch64-apple-darwin'
        elif (platform.system(), platform.machine()) == ('Linux', 'aarch64'):
            target = 'aarch64-unknown-linux-musl'
        else:
            raise SystemExit('Select a supported AArch64 --target; unsupported targets are not silently skipped.')
    out = args.output.resolve(); out.mkdir(parents=True, exist_ok=True)
    receipt = out / 'report.json'
    receipt.unlink(missing_ok=True)
    verus = Path(os.environ.get('ZDR_VERUS', ''))
    solver = verus.parent / 'z3'
    if not solver.is_file():
        raise SystemExit('Source scripts/env.sh first; the pinned verifier Z3 is required.')
    solver_hash = sha(solver)
    solver_version = subprocess.check_output([str(solver), '--version'], text=True).strip()
    before = source_inputs()
    version = subprocess.check_output(['rustc', '-vV'], text=True)
    if not version.startswith('rustc 1.100.0 '):
        raise SystemExit('Pilot requires pinned Rust 1.100.0')
    command = ['cargo', 'build', '--release', '--locked', '--offline', '--target', target,
               '--example', 'assurance_primitives']
    with tempfile.TemporaryDirectory(prefix='build-', dir=out) as build:
        env = os.environ.copy(); env['CARGO_TARGET_DIR'] = build
        if target == 'aarch64-unknown-linux-musl':
            sysroot = subprocess.check_output(['rustc', '--print', 'sysroot'], text=True).strip()
            host = next(line[6:] for line in version.splitlines() if line.startswith('host: '))
            linker = Path(sysroot) / 'lib/rustlib' / host / 'bin/rust-lld'
            if not linker.is_file():
                raise ValueError('pinned rust-lld required for Linux ARM64 pilot')
            env['CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_LINKER'] = str(linker)
        with (out / 'build.log').open('w') as log:
            subprocess.run(command, cwd=ROOT, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
        binary = Path(build) / target / 'release/examples/assurance_primitives'
        # Keep the exact analyzed binary after the fresh build directory is gone.
        artifact = out / 'assurance_primitives'
        artifact.write_bytes(binary.read_bytes())
    analyzed = artifact.read_bytes()
    artifact_hash = hashlib.sha256(analyzed).hexdigest()
    words = compiled_words(analyzed)
    proofs = {}
    for name, expected in EXPECTED.items():
        answer = solve(solver, words[name], expected, out / (name + '.smt2'), name in INTEGER_RESULTS)
        if answer != 'unsat':
            raise ValueError(f'compiled function fails universal equivalence: {name}')
        proofs[name] = {'words': [f'{w:08x}' for w in words[name]],
                        'counterexample_query': answer, 'expected': expected}
    # These change machine operations/operands, not just SMT expected results.
    mutations = {
        'add-to-sub': ('assurance_add', [(words['assurance_add'][0] & ~0x0000F000) | 0x3000, RET]),
        'mul-to-add': ('assurance_mul', [(words['assurance_mul'][0] & ~0x0000F000) | 0x2000, RET]),
        'sub-stale-register': ('assurance_sub', [(words['assurance_sub'][0] & ~0x1F0000) | (7 << 16), RET]),
        'omit-multiply': ('assurance_mul_add', words['assurance_mul_add'][1:]),
        'skip-operation': ('assurance_neg', [RET]),
        'lt-to-not-lt': ('assurance_lt', [words['assurance_lt'][0], words['assurance_lt'][1] ^ 0x1000, RET]),
        'le-to-eq': ('assurance_le', [words['assurance_le'][0], 0x1A9F17E0, RET]),
        'eq-to-not-eq': ('assurance_eq', [words['assurance_eq'][0], words['assurance_eq'][1] ^ 0x1000, RET]),
        'convert-stale-float': ('assurance_to_i32', [(words['assurance_to_i32'][0] & ~0x3E0) | (7 << 5), RET]),
        'convert-stale-int': ('assurance_from_i32', [(words['assurance_from_i32'][0] & ~0x3E0) | (7 << 5), RET]),
    }
    rejected = {}
    for name, (function, changed) in mutations.items():
        answer = solve(solver, changed, EXPECTED[function], out / (name + '.smt2'), function in INTEGER_RESULTS)
        if answer != 'sat':
            raise ValueError(f'machine mutation lacked a real counterexample: {name}')
        rejected[name] = answer
    for name, changed in [('unknown-opcode', [0, RET]), ('early-return', [RET, RET]),
                          ('missing-return', words['assurance_add'][:-1]),
                          ('uninitialized-flags', [0x1A9F17E0, RET]),
                          ('unmodeled-condition', [0x1A9FD7E0, RET])]:
        try:
            lift(changed)
        except ValueError:
            rejected[name] = 'unsupported-program-rejected'
        else:
            raise ValueError(f'unsupported machine program accepted: {name}')
    malformed = {'divergent-loader-mapping': divergent_mapping(analyzed)}
    if analyzed.startswith(b'\x7fELF'):
        malformed['overlapping-load-pages'] = overlapping_load_page(analyzed)
    else:
        malformed['noncongruent-macho-mapping'] = misaligned_macho_mapping(analyzed)
    for name, changed in malformed.items():
        try:
            compiled_words(changed)
        except ValueError:
            rejected[name] = 'malformed-image-rejected'
        else:
            raise ValueError('accepted malformed loader image: ' + name)
    after = source_inputs()
    if before != after:
        raise ValueError('proof/build source changed during pilot')
    if sha(artifact) != artifact_hash or sha(solver) != solver_hash:
        raise ValueError('analyzed artifact or solver changed during pilot')
    report = {
        'schema': 2, 'kind': 'conditional-instruction-validation-pilot', 'target': target,
        'host': platform.platform(), 'rustc': version.strip(), 'build_command': command,
        'artifact_sha256': artifact_hash, 'sources_sha256': before,
        'solver_version': solver_version,
        'solver_sha256': solver_hash, 'functions': proofs, 'mutations': rejected,
        'queries_sha256': {p.name: sha(p) for p in sorted(out.glob('*.smt2'))},
        'assumptions': ['trusted pilot Mach-O/ELF decoder, A64 instruction lifter and SMT solver',
                        'ABI inputs in S0/S1/S2 or W0, return through valid X30, FP enabled',
                        'instruction memory matches analyzed bytes; no loader/runtime patching',
                        'IEEE binary32 RNE, gradual underflow, no FP traps/alternate FP behavior',
                        'FPSR and NaN payload/sign are not observations of this value theorem'],
        'scope': 'Eleven compiled wrapper instances calling actual production native_float functions; '
                 'not full-service machine code, hardware acceptance, effect/erasure or constant-time proof.',
    }
    receipt.write_text(json.dumps(report, indent=2) + '\n')
    print(f'PASS: 11 universal compiled-function obligations; 10 semantic machine mutations; 5 unsupported programs and {len(malformed)} malformed images rejected')
    print(receipt)


if __name__ == '__main__':
    main()
