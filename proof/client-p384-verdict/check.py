#!/usr/bin/env python3
"""Symbolically execute the pinned ECDSA result through the client's offer decision."""
import argparse
import hashlib
from importlib.metadata import version
import json
from pathlib import Path
import struct
import sys

import triton
from triton import EXCEPTION, Instruction, MemoryAccess, SOLVER

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(ROOT / 'proof/nsm-issuer'), str(ROOT / 'proof/client-p384')]
from dispatch import CLIENT, REV, integration, selected
from request_execution import Request

CALL = 0x3831A8
TEST = 0x3831AC
NEXT = 0x3831B0
REJECT = 0x383440
VTABLE = 0x58D418
SIG = 0x3CBEFC
GET_ERROR = 0x390558
SHIM = 0x38B0D4
ALLOC = 0x38B0C4
OOM = 0x570C04
DROP_ERROR = 0x38F1A0
DEALLOC = 0x38B0C8
RELEASES = {
    0x3BEC30: 'sig', 0x3C4D28: 'key', 0x3C63A8: 'point', 0x3A2C8C: 'ctx', 0x3C62C8: 'group',
}
STATUS_CASES = ('one', 'other_nonnegative', 'negative', 'negative_allocation_failure')
CASES = STATUS_CASES + ('wrong_signature_length', 'point_at_infinity', 'point_off_curve', 'failed_key_check')
INIT = '_RNvNtCs5K4bC0KDNye_11openssl_sys7openssl4init'
SETUP = (INIT, 'EC_GROUP_new_by_curve_name', 'BN_CTX_new', 'EC_POINT_new', 'EC_POINT_oct2point',
         'EC_POINT_is_at_infinity', 'EC_POINT_is_on_curve', 'EC_KEY_new', 'EC_KEY_set_group',
         'EC_KEY_set_public_key', 'EC_KEY_check_key', 'BN_bin2bn', 'CRYPTO_zalloc')
SETUP_SEQUENCE = (INIT, 'EC_GROUP_new_by_curve_name', INIT, 'BN_CTX_new', 'EC_POINT_new',
                  'EC_POINT_oct2point', 'EC_POINT_is_at_infinity', 'EC_POINT_is_on_curve',
                  'EC_KEY_new', 'EC_KEY_set_group', 'EC_KEY_set_public_key', 'EC_KEY_check_key',
                  INIT, 'BN_bin2bn', INIT, 'BN_bin2bn', 'CRYPTO_zalloc')
MASK = 2**64 - 1


def sha(data):
    return hashlib.sha256(data).hexdigest()


class Verdict(Request):
    def __init__(self, image, case, setup, point_length):
        super().__init__(image)
        self.case = case
        self.setup = setup
        self.point_length = point_length
        self.constructed = []
        for i in range(31):
            self.t.symbolizeRegister(getattr(self.r, f'x{i}'), f'caller_x{i}')
        for suffix in [*(f'q{i}' for i in range(32)), 'n', 'z', 'c', 'v']:
            self.t.symbolizeRegister(getattr(self.r, suffix), 'caller_' + suffix)
        self.saved_simd = self.callee_saved_simd()
        self.saved = {i: self.word(f'x{i}') for i in range(19, 30)}
        self.stack = self.region('stack', 0x61000000, 0x200)
        self.entry_sp = self.stack.pointer + self.bv(self.stack.size)
        self.domain.append((self.entry_sp & self.bv(15)) == self.bv(0))
        self.reg(self.r.sp, self.entry_sp)
        # Padding copied inside the error representation has arbitrary contents.
        for off in range(0, self.stack.size, 8):
            self.mem(self.stack.witness + off, self.symbol(f'stack_{off}', 0))
        self.objects = {k: self.symbol(k, 0x62000000 + 0x100 * i) for i, k in
                        enumerate(('group', 'ctx', 'point', 'key', 'r', 's'))}
        self.domain.extend(self.a.distinct(x, self.bv(0)) for x in self.objects.values())
        self.sig = self.region('sig', 0x62001000, 16)
        self.objects['sig'] = self.sig.pointer
        self.objects['digest'] = self.region('digest', 0x62002000, 48, False).pointer
        self.raw_sig = self.region('raw_signature', 0x62003000, 96, False).pointer
        self.pub = self.region('public_point', 0x62004000, point_length, False).pointer
        wrong = case == 'wrong_signature_length'
        length = self.symbol('signature_length', 95 if wrong else 96)
        self.domain.append(self.a.distinct(length, self.bv(96)) if wrong else length == self.bv(96))
        for i, arg in enumerate((self.pub, self.bv(point_length), self.objects['digest'], self.raw_sig, length), 1):
            self.reg(getattr(self.r, f'x{i}'), arg)
        self.box = self.region('error_box', 0x63000000, 24)
        self.err = [self.symbol(f'error_word_{i}', i) for i in range(3)]
        self.domain.append(self.a.distinct(self.err[0], self.bv(MASK)))
        witness = {'one': 1, 'other_nonnegative': 2}.get(case, 2**32 - 1)
        self.status = self.symbol('openssl_int_result', witness, 32)
        sign = self.a.extract(31, 31, self.status)
        if case == 'one':
            self.domain.append(self.status == self.bv(1, 32))
        elif case == 'other_nonnegative':
            self.domain.extend((sign == self.bv(0, 1), self.a.distinct(self.status, self.bv(1, 32))))
        elif case.startswith('negative'):
            self.domain.append(sign == self.bv(1, 1))
        self.negative = case.startswith('negative')
        self.oom = case == 'negative_allocation_failure'
        data = integration.native.elf._linked_data(image, VTABLE, 24, 6, relro=True)
        if struct.unpack('<3Q', data) != (DROP_ERROR, 24, 8):
            raise ValueError('changed error-box drop table')
        self.t.setConcreteMemoryAreaValue(VTABLE, data)
        self.immutable.update(range(VTABLE, VTABLE + len(data)))
        self.reg(self.r.pc, self.bv(CALL))
        self.events = []
        self.executed = []

    def callee_saved_simd(self):
        return {i: self.a.extract(63, 0, self.word(f'q{i}')) for i in range(8, 16)}

    def call_clobbers(self, name):
        # An AAPCS64 caller can rely on the low halves of V8 to V15 and its own frame.
        preserved = self.callee_saved_simd()
        self.havoc(name)
        for i, low in preserved.items():
            q = getattr(self.r, f'q{i}')
            self.reg(q, self.a.concat([self.a.extract(127, 64, self.word(f'q{i}')), low]))
        sp = self.word('sp')
        self.add('helper stack boundary', sp, self.stack.pointer + self.bv(sp.evaluate() - self.stack.witness))
        for addr in range(self.stack.witness, sp.evaluate(), 8):
            self.mem(addr, self.symbol(f'{name}_scratch_{addr}', 0))

    def arg(self, index, expected):
        self.add(f'helper argument x{index}', self.word(f'x{index}'), expected)

    def construction(self, name):
        obj = self.objects
        args, result = {
            INIT: ((), None), 'EC_GROUP_new_by_curve_name': ((715,), obj['group']),
            'BN_CTX_new': ((), obj['ctx']), 'EC_POINT_new': ((obj['group'],), obj['point']),
            'EC_POINT_oct2point': ((obj['group'], obj['point'], self.pub, self.point_length, obj['ctx']), 1),
            'EC_POINT_is_at_infinity': ((obj['group'], obj['point']), int(self.case == 'point_at_infinity')),
            'EC_POINT_is_on_curve': ((obj['group'], obj['point'], obj['ctx']), int(self.case != 'point_off_curve')),
            'EC_KEY_new': ((), obj['key']), 'EC_KEY_set_group': ((obj['key'], obj['group']), 1),
            'EC_KEY_set_public_key': ((obj['key'], obj['point']), 1),
            'EC_KEY_check_key': ((obj['key'],), int(self.case != 'failed_key_check')),
            'BN_bin2bn': ((self.raw_sig, 48, 0), obj['r']),
            'CRYPTO_zalloc': ((16,), obj['sig']),
        }[name]
        if name == 'BN_bin2bn' and name in self.constructed:
            args, result = ((self.raw_sig + self.bv(48), 48, 0), obj['s'])
        if name == 'CRYPTO_zalloc':
            self.mem(self.sig.witness, self.bv(0))
            self.mem(self.sig.witness + 8, self.bv(0))
        for i, arg in enumerate(args):
            self.arg(i, arg)
        self.constructed.append(name)
        return self.bv(result) if isinstance(result, int) else result

    def summary(self, pc):
        lr = self.word('x30')
        result = None
        if pc in self.setup:
            result = self.construction(self.setup[pc])
            name = None
        elif pc == SIG:
            for i, component in enumerate(('r', 's')):
                actual = self.t.getMemoryAst(MemoryAccess(self.sig.witness + 8*i, 8))
                self.add('assembled signature ' + component, actual, self.objects[component])
            for i, arg in enumerate((self.objects['digest'], 48, self.objects['sig'], self.objects['key'])):
                self.arg(i, arg)
            result = self.a.concat([self.symbol('unspecified_x0_high', 0, 32), self.status])
            name = 'ECDSA_do_verify'
        elif pc == GET_ERROR:
            out = self.word('x8')
            dest = (self.word('x29') - self.bv(24) if self.case == 'failed_key_check'
                    else self.word('sp') + self.bv(8))
            self.add('error stack destination', out, dest)
            for i, val in enumerate(self.err):
                self.mem(out.evaluate() + 8*i, val)
            name = 'ErrorStack::get'
        elif pc == SHIM:
            name = 'allocation shim'
        elif pc == ALLOC:
            self.arg(0, 24)
            self.arg(1, 8)
            result = self.bv(0) if self.oom else self.box.pointer
            name = 'allocate error box'
        elif pc in RELEASES:
            name = 'free ' + RELEASES[pc]
            self.arg(0, self.objects[RELEASES[pc]])
        elif pc == DROP_ERROR:
            self.arg(0, self.box.pointer)
            for i, val in enumerate(self.err):
                raw = self.t.getMemoryAst(MemoryAccess(self.box.witness + 8*i, 8))
                self.add('original boxed error contents', raw, val)
            name = 'drop boxed error contents'
        elif pc == DEALLOC:
            self.arg(0, self.box.pointer)
            self.arg(1, 24)
            self.arg(2, 8)
            name = 'deallocate error box'
        else:
            return False
        if name is not None:
            self.events.append(name)
        self.call_clobbers(f'call_{len(self.constructed)}_{len(self.events)}')
        if result is not None:
            self.reg(self.r.x0, result)
        self.reg(self.r.pc, lr)
        return True

    def check(self):
        end = OOM if self.oom else NEXT if self.case == 'one' else REJECT
        for _ in range(800):
            pc = self.word('pc').evaluate()
            self.steps.append(pc)
            self.add('path PC', self.word('pc'), pc)
            if pc == end:
                break
            if self.summary(pc):
                continue
            if pc == TEST:
                self.add('C status to boolean', self.word('x0'),
                         self.a.ite(self.status == self.bv(1, 32), self.bv(1), self.bv(0))
                         if self.case in STATUS_CASES else self.bv(0))
                self.add('restored caller SP', self.word('sp'), self.entry_sp)
                for i, expr in self.saved.items():
                    self.add(f'restored x{i}', self.word(f'x{i}'), expr)
                for i, expr in self.callee_saved_simd().items():
                    self.add(f'restored d{i}', expr, self.saved_simd[i])
            self.executed.append(pc)
            op = Instruction(pc, self.static(pc, 4, 5))
            if self.t.processing(op) != EXCEPTION.NO_FAULT:
                raise ValueError('unsupported instruction at ' + hex(pc))
            for m, _ in op.getLoadAccess():
                self.access(m, False)
                area = self.locate(m.getAddress(), m.getSize())
                if area and not area.writable:
                    raise ValueError('unexpected direct read of helper-owned input: ' + area.name)
            for m, _ in op.getStoreAccess():
                self.access(m, True)
        else:
            raise ValueError('unexpected signature return path')
        if self.oom:
            self.arg(0, 8)
            self.arg(1, 24)
        elif TEST not in self.executed:
            raise ValueError('client did not test its verifier result')
        setup_count = {'wrong_signature_length': 0, 'point_at_infinity': 7,
                       'point_off_curve': 8, 'failed_key_check': 12}.get(self.case, len(SETUP_SEQUENCE))
        if tuple(self.constructed) != SETUP_SEQUENCE[:setup_count]:
            raise ValueError(f'unexpected signature setup calls: {self.constructed}')
        expected = ['ECDSA_do_verify'] if self.case in STATUS_CASES else []
        error = self.negative or self.case == 'failed_key_check'
        if error:
            expected += ['ErrorStack::get', 'allocation shim', 'allocate error box']
        if not self.oom and self.case != 'wrong_signature_length':
            resources = list(RELEASES.values())
            if self.case not in STATUS_CASES:
                resources = resources[1:] if self.case == 'failed_key_check' else resources[2:]
            expected.extend('free ' + name for name in resources)
            if error:
                expected += ['drop boxed error contents', 'deallocate error box']
        if self.events != expected:
            raise ValueError('unexpected C call or resource cleanup order')
        for branch in self.t.getPathConstraints():
            self.claims.append(('executed branch', branch.getTakenPredicate()))
        domain = self.a.land(self.domain)
        if not domain.evaluate():
            raise ValueError('unsatisfied memory or status premises')
        batches = {}
        for name, solver in [('Z3', SOLVER.Z3), ('Bitwuzla', SOLVER.BITWUZLA)]:
            self.t.setSolver(solver)
            batches[name] = self.verify_groups(domain)
        return {'end': hex(end), 'instructions': len(self.executed), 'calls': self.events, 'setup_calls': self.constructed,
                'solver_batches': batches, 'executed_sha256': sha(b''.join(
                    struct.pack('<Q', pc) + self.static(pc, 4, 5) for pc in self.executed))}


def verify(client):
    data, _, images = selected(client)
    symbols, _ = integration.native.elf.machine.symbols(data)
    setup = {s['address']: s['symbol'] for s in symbols if s['symbol'] in SETUP}
    expected = {
        GET_ERROR: '10ErrorStack3get', SHIM: '35___rust_no_alloc_shim_is_unstable_v2',
        ALLOC: '12___rust_alloc', OOM: '18handle_alloc_error', DEALLOC: '14___rust_dealloc',
        DROP_ERROR: '10ErrorStackECscLZDYZ0ljNs_14confined_nitro',
        **dict(zip(RELEASES, ('ECDSA_SIG_free', 'EC_KEY_free', 'EC_POINT_free', 'BN_CTX_free', 'EC_GROUP_free'))),
    }
    for pc, suffix in expected.items():
        if not any(s['address'] == pc and s['symbol'].endswith(suffix) for s in symbols):
            raise ValueError(f'different linked helper for {suffix}')
    if set(setup.values()) != set(SETUP) or version('triton-library') != '1.0.0rc4':
        raise ValueError('unexpected construction helpers or symbolic executor')
    layout_file = 'proof/client-approval/layout.json'
    layout = json.loads((ROOT / layout_file).read_bytes())['verify_signature']
    if (images['nitro'][0] != int(layout['pc'], 16) or sha(images['nitro'][1]) != layout['sha256']
            or images['rust_verify'][0] != 0x38f118 or images['ECDSA_do_verify'][0] != SIG):
        raise ValueError('different client signature adapter')
    inputs = ['proof/client-p384/dispatch.py', 'proof/client-entropy/check_rng.py', layout_file,
              'proof/nsm-issuer/request_execution.py', 'proof/nsm-issuer/request-requirements.txt',
              'experiments/arm64-client/profiles.json', 'proof/native-wipe/elf.py', 'proof/nsm-issuer/wire_vectors.py',
              'experiments/static-sha256/check_integration.py', 'proof/client-entropy/transition.py',
              *(str(Path(module.__file__).resolve().relative_to(ROOT)) for module in
                (integration.native, integration.native.elf.machine, integration.native.elf.machine.pilot)),
              'proof/client-p384-verdict/check.py', 'tee/nitro/src/verify.rs']
    parents = ['proof/client-p384/evidence.json', 'proof/client-p384/scalar-evidence.json', 'proof/client-approval/evidence.json']
    return {'client_sha256': CLIENT, 'source_revision': REV, 'verification_method_sha256': layout['sha256'],
            'signature_call': hex(CALL), 'signature_test': hex(TEST), 'triton': version('triton-library'),
            'triton_sha256': sha(Path(triton.__file__).read_bytes()),
            'parents_sha256': {p: sha((ROOT/p).read_bytes()) for p in parents},
            'inputs_sha256': {p: sha((ROOT/p).read_bytes()) for p in inputs},
            'cases_by_point_length': {str(length): {case: Verdict(data, case, setup, length).check() for case in CASES}
                                      for length in (49, 97)}}


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('client', type=Path)
    print(json.dumps(verify(cli.parse_args().client), indent=2, sort_keys=True))
