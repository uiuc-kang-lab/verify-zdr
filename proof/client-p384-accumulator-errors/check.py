"""Inductive ownership frame and error return for the selected two-row wNAF loop."""
import argparse
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys
from types import FunctionType

import capstone
import triton

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
for directory in ('client-p384', 'client-p384-order', 'client-p384-point-add-errors',
                  'client-p384-point-add'):
    sys.path.insert(0, str(HERE.parent / directory))
import wnaf
from binding import Calls
from width import Counterexample

ERRORS = 'proof/client-p384-point-add-errors/evidence.json'
MUL = 'proof/client-p384-point-mul/evidence.json'
PARENTS = {ERRORS: '48a315088d19f4d13a4c134b65a8f03e54784193a3ea31306abb94d86dd6fa07',
           MUL: '70a8fd19cbfdb76e3e1f909dd787e1d57234b505fe7c616a0c6e2fd94d35f73e'}
ENTRY, GUARD, PREPARE, ADD = 0x3c98b8, 0x3c9970, 0x3c98ec, 0x3c98f8
EXITS = {0x3c9a54, 0x3c9a80, 0x3c9a88, 0x3c9a90, 0x3c9ab0}
PRESERVED = ('x23', 'x25', 'x26', 'x29', 'sp')
CALLS = {0x3c98d0: 'EC_POINT_dbl', ADD: 'EC_POINT_add', 0x3c9950: 'EC_POINT_invert',
         0x3c9980: 'EC_POINT_copy', 0x3c9998: 'ossl_ec_point_blind_coordinates'}


def require(condition, message):
    if not condition:
        raise Counterexample(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def loop_frame(code, symbols):
    """Compute the reachable caller CFG including both sides of each branch."""
    decoder = capstone.Cs(capstone.CS_ARCH_ARM64, capstone.CS_MODE_LITTLE_ENDIAN)
    decoder.detail = True
    states, incoming, called, exits = {}, {}, {}, set()
    pending = [ENTRY]
    while pending:
        pc = pending.pop()
        if pc in states:
            continue
        require(0x3c98ac <= pc < 0x3c99ac, 'unrecognized edge out of the digit loop')
        instruction, = decoder.disasm(code[pc], pc)
        machine = Calls(code)
        before = {reg: machine.reg(reg, 0x600000 + 32 * i, True)
                  for i, reg in enumerate(PRESERVED)}
        machine.step(pc)
        require(not machine.writes, 'loop instruction wrote caller storage')
        written = {instruction.reg_name(r) for r in instruction.regs_access()[1]}
        owner_names = {'x23', 'w23', 'x25', 'w25', 'x26', 'w26', 'x29', 'w29', 'fp', 'sp', 'wsp'}
        require(not written.intersection(owner_names), 'loop instruction targets an ownership register')
        require(not written.intersection({'x24', 'w24'}), 'loop replaces the selected group')
        machine.check(*(machine.reg(reg) == value for reg, value in before.items()))
        name = instruction.mnemonic
        successors = [pc + 4]
        if name == 'bl':
            callee = CALLS.get(pc)
            require(callee is not None and instruction.operands[0].imm == symbols[callee][0],
                    'unframed call in digit loop')
            called[pc] = callee
        elif name == 'b':
            successors = [instruction.operands[0].imm]
        elif name in ('cbz', 'cbnz') or name.startswith('b.'):
            successors.append(instruction.operands[-1].imm)
        else:
            require(name in ('ldr', 'ldur', 'ldp', 'ldrb', 'mov', 'sub', 'add', 'cmp', 'cneg',
                             'sxtb', 'cset', 'ubfx'), 'unknown instruction flow')
        states[pc] = written
        for target in successors:
            incoming.setdefault(target, set()).add(pc)
            if target in EXITS:
                exits.add(target)
            else:
                pending.append(target)
    require(set(called) == set(CALLS) and exits == EXITS, 'different loop calls or exits')
    # Any visit to the addition instruction comes through the taken W19==0 edge.
    require(incoming[PREPARE] == {GUARD} and all(incoming[p] == {p - 4}
            for p in range(PREPARE + 4, ADD + 1, 4)), 'unguarded accumulator addition')
    for p in range(PREPARE, ADD, 4):
        require(not states[p].intersection({'x19', 'w19'}), 'addition prefix changes empty flag')
    guard = Calls(code)
    flag = guard.reg('x19', 0, True)
    guard.step(GUARD)
    guard.check((guard.reg('pc') == PREPARE) == (guard.a.extract(31, 0, flag) == 0))
    return {'reachable_instructions': len(states), 'exit_edges_to': sorted(map(hex, exits)),
            'framed_calls': {hex(k): v for k, v in sorted(called.items())},
            'preserved_registers': list(PRESERVED), 'native_caller_stores': 0,
            'only_add_predecessor_tests_w19_zero': True, 'group_register_unchanged': True}


def returned_error(code, symbols, table, first_width, second_width):
    """Start with actual owned allocations; forget all history except the proved frame."""
    def factory(body, methods):
        return wnaf.Probe(body, methods, (-1, 0), None)
    setup = FunctionType(wnaf.w.setup.__code__, {**wnaf.w.setup.__globals__, 'Run': factory})
    m = setup(code, symbols, wnaf.frozen.GROUP_METHOD, table, first_width, second_width, True)
    # Bind the destination whose partial writes are permitted to the original OUT.
    m.start(PREPARE)
    for pc in range(PREPARE, ADD + 4, 4):
        m.check(m.reg('pc') == pc)
        m.step(pc)
    m.check(m.reg('pc') == symbols['EC_POINT_add'][0], m.reg('x0') == wnaf.w.GROUP,
            m.reg('x1') == wnaf.w.OUT, m.reg('x2') == wnaf.w.OUT, m.reg('x4') == wnaf.w.CTX)
    # The callee-owned resources and the callback/loop save frames are present
    # just after normalization. Prior helper calls retain their ABI/memory frames.
    for i in range(31):
        reg = f'x{i}'
        if reg not in PRESERVED:
            m.reg(reg, 0, True)
    m.domain.append(m.a.extract(31, 0, m.reg('x19')) == 0)
    m.fault = True
    m.output = wnaf.w.OUT
    m.cut_read, m.cut_write = len(m.reads), len(m.writes)
    m.skip(ADD + 4, 0)
    high = m.t.newSymbolicVariable(32, 'unspecified_return_upper')
    m.put('x0', m.a.concat([m.a.variable(high), m.a.bv(0, 32)]))
    started = m.steps
    try:
        while m.steps - started < 500:
            m.one(m.pointer_pc())
    except wnaf.Completed as done:
        table_size = 2**(first_width - 1) + 2**(second_width - 1)
        expected = {'released_points': table_size + 2, 'released_arrays': 7, 'released_contexts': 1}
        require(all(done.result[k] == v for k, v in expected.items()), 'wrong returned ownership')
        return {**expected, 'native_steps': m.steps - started}
    raise Counterexample('failed addition did not reach verifier error return')


def run(elf):
    parents = {}
    for file, expected in PARENTS.items():
        path = ROOT / file
        require(digest(path) == expected, 'wrong parent')
        parents[file] = json.loads(path.read_bytes())
    for parent, field in ((ERRORS, 'inputs_sha256'), (MUL, 'sources_sha256')):
        for source, expected in parents[parent][field].items():
            require(digest(ROOT / source) == expected, 'changed predecessor source ' + source)
    require(digest(Path(capstone._cs._name)) == 'fb3e851989440c51fa026fa5be0441a5d5f09d3c4018f6521138762bfbf473b8',
            'changed instruction decoder')
    symbols, code, table = wnaf.image(elf)
    frame = loop_frame(code, symbols)
    returns = {f'{q},{g}': returned_error(code, symbols, table, q, g)
               for q, g in product(range(1, 5), repeat=2)}
    require(returns.keys() == parents[MUL]['table_setups'].keys(), 'incomplete window coverage')
    # Semantic counterclaims change one instruction only in the verifier's private map.
    controls = {}
    for label, pc, replacement, why in (
        ('unguarded digit', GUARD, (int.from_bytes(code[GUARD], 'little') & ~31 | 27).to_bytes(4, 'little'),
         'native postcondition has a counterexample'),
        ('clobbered table owner', 0x3c98f0, bytes.fromhex('f70318aa'), 'loop instruction targets an ownership register'),
        ('caller stack write', 0x3c98f0, bytes.fromhex('f50300f9'), 'loop instruction wrote caller storage')):
        try:
            loop_frame({**code, pc: replacement}, symbols)
        except Counterexample as error:
            require(str(error) == why, 'different control failure: ' + str(error))
            controls[label] = why
        else:
            raise ValueError('accepted counterclaim ' + label)
    old = parents[ERRORS]
    require(digest(Path(triton.__file__)) == old['triton_sha256'], 'changed machine solver')
    sources = (HERE/'check.py', HERE/'README.md', HERE.parent/'client-p384-point-add-errors/wnaf.py',
               HERE.parent/'client-p384-point-mul/mulpath.py', HERE.parent/'client-p384-order/binding.py',
               HERE.parent/'client-p384-order/width.py')
    return {'schema': 1, 'source_revision': old['source_revision'], 'client_sha256': old['client_sha256'],
            'parents_sha256': PARENTS, 'inputs_sha256': {str(p.relative_to(ROOT)): digest(p) for p in sources},
            'triton_sha256': digest(Path(triton.__file__)), 'capstone_sha256': digest(Path(capstone._cs._name)),
            'loop_frame': frame, 'returns_by_window': returns, 'error_return_pc': old['callers']['callback_ret'],
            'verifier_signed_status': -1, 'point_add_call': hex(ADD), 'mutation_controls': controls}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf', type=Path)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    output = json.dumps(run(args.elf), indent=2, sort_keys=True) + '\n'
    if args.check:
        require(output == (HERE/'evidence.json').read_text(), 'different replay')
        print('Matched accumulator failure proof')
    else:
        print(output, end='')
