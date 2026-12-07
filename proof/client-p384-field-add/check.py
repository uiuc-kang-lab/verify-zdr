#!/usr/bin/env python3
"""Check P-384 field addition at the original point addition and doubling calls."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import native
from request_execution import Counterexample
from triton import __file__ as triton_library

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE.parent / 'client-p384'))
from dispatch import CLIENT, REV, integration, selected, static_bindings
import importlib.util
vector_module = importlib.util.spec_from_file_location('field_add_public_vectors', HERE.parent/'client-p384/vectors.py')
vectors = importlib.util.module_from_spec(vector_module)
vector_module.loader.exec_module(vectors)
from check_primitive_vectors import build_linked_runner

P = native.P
B = 2**64
R = B**6
PARENTS = {
    'proof/client-p384-products/evidence.json': '00082bc1a42eea3adf00b4a12cac4eb3fb93ebed12aea43c8f47a5705daeb8d9',
    'proof/client-p384-point-mul/evidence.json': '70a8fd19cbfdb76e3e1f909dd787e1d57234b505fe7c616a0c6e2fd94d35f73e',
    'proof/client-p384-wnaf/evidence.json': '51a664ca145303a32a4e1004a218267f711d01d29e4197bc70df4d5d935dcb5c',
}
CALLERS = {'ossl_ec_GFp_simple_add': [0x3d3b20, 0x3d3b38],
           'ossl_ec_GFp_simple_dbl': [0x3d3e50, 0x3d3e68, 0x3d3ec0, 0x3d3f60]}
GUEST = ('BN_mod_add_quick', 'BN_bn2binpad', 'BN_bin2bn', 'BN_new', 'BN_free', 'read', 'write', '__libc_start_main')


def digest(data):
    return hashlib.sha256(data).hexdigest()


def checked(condition, message):
    if not condition:
        raise ValueError(message)


def integer_sum(solver):
    names = [f'{v}{i}' for v, count in [('a', 6), ('b', 6), ('s', 6), ('c', 7)] for i in range(count)]
    def value(v):
        return '(+ ' + ' '.join(f'(* {B**i} {v}{i})' for i in range(6)) + ')'
    lines = ['(set-logic QF_LIA)', *(f'(declare-const {name} Int)' for name in names),
             *(f'(assert (and (<= 0 {v}) (< {v} {2 if v.startswith("c") else B})))' for v in names),
             '(assert (= c0 0))',
             *(f'(assert (= (+ a{i} b{i} c{i}) (+ s{i} (* {B} c{i+1}))))' for i in range(6)),
             f'(define-fun S () Int {value("s")})', f'(define-fun A () Int {value("a")})',
             f'(define-fun D () Int {value("b")})', '(define-fun T () Int (+ A D))',
             f'(assert (and (< A {P}) (< D {P})))', f'(define-fun z () Int (ite (< T {P}) T (- T {P})))',
             f'(assert (not (and (= T (+ S (* c6 {R}))) (<= 0 T) (< T {2*P}) (= z (mod T {P})))))',
             '(check-sat)']
    result = subprocess.run([solver, '-in'], input='\n'.join(lines), text=True, capture_output=True, check=True, timeout=45)
    checked(result.stdout.strip() == 'unsat' and not result.stderr, 'six-word integer reconstruction failed')


def fixture(args, entries):
    pairs = {(a, b) for a in [0, 1, P-1, P-2, *[B**i for i in range(1, 6)]]
             for b in [0, 1, P-1, P-2, *[B**i-1 for i in range(1, 6)]]}
    for point, _, _ in vectors.historical_signatures():
        x, y = (int.from_bytes(point[lo:lo+48], 'big') for lo in (1, 49))
        pairs.update([(x, y), (x, x), (y, y), ((x*R) % P, (y*R) % P)])
    records = [(mode, a, b) for a, b in sorted(pairs) for mode in range(5 if a == b else 3)]
    packet, expected = bytearray(), bytearray()
    for mode, x, y in records:
        packet.append(mode)
        for k in (P, x, y):
            packet.extend(k.to_bytes(48, 'big'))
        z = (x+y) % P
        expected.extend(bytes([(z.bit_length()+63)//64, 0]) + z.to_bytes(48, 'big'))
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        asm = work / 'public.s'
        subprocess.run([args.clang, '-target', 'aarch64-linux', '-ffreestanding', '-fno-stack-protector', '-Os',
                        '-fno-asynchronous-unwind-tables', '-S', HERE/'public.c', '-o', asm], check=True)
        stubs = {('libc_start' if k == '__libc_start_main' else k): entries[k] for k in GUEST}
        startup = (HERE.parent/'client-p384/fixture.S').read_text().split('run_case:\n')[0]
        exe = build_linked_runner(args.elf, work, args.clang, args.lld, stubs, startup+asm.read_text(), CLIENT)
        outputs = {}
        for cpu in ('cortex-a53', 'max'):
            res = subprocess.run([args.qemu, '-cpu', cpu, exe], input=packet, capture_output=True, check=True, timeout=60)
            checked(res.stdout == expected and not res.stderr, 'wrong native field sum, top or sign')
            outputs[cpu] = digest(res.stdout)
    return dict(cases_per_cpu=len(records), cases_crossing_radix=sum(x+y >= R for _, x, y in records),
                cases_at_or_above_prime=sum(x+y >= P for _, x, y in records), outputs_sha256=outputs)


def altered(image, pc, patch):
    s = native.Slice(image, pc)
    original = s.static(pc, 4, 5)
    base, _, off, _, _ = next(row for row in s.segments if row[0] <= pc < row[0]+row[3] and row[-1] == 5)
    pos = off+pc-base
    edited = bytearray(image)
    edited[pos:pos+4] = patch.to_bytes(4, 'little')
    checked(edited[pos:pos+4] != original, 'missing mutation')
    return bytes(edited)


def verify(args):
    parents = {}
    for path, expected in PARENTS.items():
        raw = (ROOT/path).read_bytes()
        checked(digest(raw) == expected, 'changed parent '+path)
        parents[Path(path).parent.name] = json.loads(raw)
    product, points, recoder = (parents['client-p384-'+key] for key in ('products', 'point-mul', 'wnaf'))
    tool_digests = {k: digest(Path(shutil.which(str(getattr(args, k))) or getattr(args, k)).read_bytes())
                    for k in ('clang', 'lld', 'qemu', 'solver')}
    for k in ('clang', 'lld', 'qemu'):
        checked(tool_digests[k] == product['native_tool_sha256'][k], 'wrong guest tool '+k)
    checked(tool_digests['solver'] == product['solver_sha256'], 'wrong arithmetic solver')
    lib = Path(triton_library).resolve()
    for p in [lib, *sorted(lib.with_name('triton_library.libs').iterdir())]:
        if p.is_file():
            k = 'triton' if p == lib else p.name
            tool_digests[k] = digest(p.read_bytes())
            checked(tool_digests[k] == recoder['tools_sha256'][k], 'wrong machine proof tool '+k)
    image, _, syms = selected(args.elf)
    static_bindings(image, syms)
    elf = integration.native.elf
    names = sorted(set(GUEST) | set(CALLERS) | {'bn_mod_add_fixed_top','bn_sub_words','bn_correct_top','bn_wexpand'})
    symbols, _ = elf.machine.symbols(image)
    entries = {}
    for name in names:
        row, = [r for r in symbols if r['symbol'] == name]
        pc, n = row['address'], row['size']
        entries[name] = dict(symbol=name, pc=hex(pc), bytes=n, sha256=digest(elf._linked_data(image,pc,n,5)),
                             aliases=[r['symbol'] for r in symbols if r['address']==pc and r['symbol']!=name])
    norm = entries['bn_correct_top']
    checked([norm[k] for k in ('pc','bytes','sha256')] == product['linked_symbols']['bn_correct_top']
            and product['normalization_shape_queries'] == 91, 'wrong normalization proof')
    for name, expected in CALLERS.items():
        row = entries[name]
        checked(row['sha256'] == points['routine_sha256'][name], 'point method differs')
        pc, size = int(row['pc'], 16), row['bytes']
        code = elf._linked_data(image, pc, size, 5)
        found = []
        for i in range(0, size, 4):
            w = int.from_bytes(code[i:i+4], 'little')
            if w >> 26 == 0x25:
                delta = (((w & 0x3ffffff) ^ (1 << 25)) - (1 << 25)) * 4
                if pc+i+delta == native.ENTRY:
                    found.append(pc+i)
        checked(found == expected, 'linked field-add call sites differ')
    counts = {mode: native.prefix(image, mode) for mode in native.MODES}
    counts.update(failed_expansion=native.prefix(image, 'left', fail=True), sum_word=native.add_word(image),
                  subtract_prime=native.subtract(image), final_selection=native.finish(image))
    integer_sum(args.solver)
    controls = {}
    for name, pc, edit, check in [
            ('ignore_inactive_input', 0x3a7bb4, 0xd503201f, native.add_word),
            ('drop_word_carry', 0x3a7bd4, 0xaa1f03fa, native.add_word),
            ('drop_subtraction_borrow', 0x3a11d4, 0x2a1f03e8, native.subtract),
            ('drop_final_carry', 0x3a7c08, 0xcb0003e8, native.finish),
            ('retain_scratch_word', 0x3a7c30, 0xf800854b, native.finish)]:
        try:
            check(altered(image, pc, edit))
        except Counterexample:
            controls[name] = hex(pc)
        else:
            raise ValueError('missed native control '+name)
    inputs = [HERE/'native.py', HERE/'check.py', HERE/'public.c', HERE.parent/'client-p384/dispatch.py',
              HERE.parent/'client-p384/vectors.py', HERE.parent/'client-p384/fixture.S',
              HERE.parent/'client-cose-signature/machine.py', HERE.parent/'nsm-issuer/response_loops.py',
              HERE.parent/'nsm-issuer/request_execution.py', ROOT/'experiments/static-sha256/check_primitive_vectors.py']
    return {'schema':1, 'client_sha256': CLIENT, 'source_revision': REV, 'field_prime_hex': f'{P:096x}',
            'parents_sha256': PARENTS, 'tools_sha256': tool_digests,
            'inputs_sha256': {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in inputs},
            'linked_symbols': {k: [r['pc'], r['bytes'], r['sha256']] for k, r in entries.items()},
            'point_call_sites': {k: list(map(hex, calls)) for k, calls in CALLERS.items()},
            'dual_solver_conditions': counts, 'semantic_controls': controls, 'native': fixture(args, entries)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf', type=Path)
    for tool in ('solver', 'clang', 'lld', 'qemu'):
        parser.add_argument('--'+tool, required=True)
    print(json.dumps(verify(parser.parse_args()), indent=2, sort_keys=True))
