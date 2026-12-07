"""Original ARM64 store addresses from the encoded request and its linked musl copy."""
from response_loops import Slice

PREFIX = 0x38ede8
AFTER_COPY = 0x38ee00
COPY = 0x56c2f0
HEAD = 0x56c420
TAIL = 0x56c448
# Every tuple is (smallest prompt, largest prompt, last store PC, transfer width).
CASES = ((1, 3, 0x56c374, 1), (4, 7, 0x56c350, 4), (8, 15, 0x56c334, 8),
         (16, 32, 0x56c31c, 16), (33, 64, 0x56c3a4, 16), (65, 96, 0x56c3e4, 16),
         (97, 128, 0x56c3e4, 16), (129, 16384, 0x56c474, 16))
REGISTERS = {f'x{i}' for i in range(31)} | {'n', 'z', 'c', 'v'}


def store_span(s, ins, base, width):
    """AArch64 pairs can appear as two lane accesses in the symbolic engine."""
    stores = sorted((mem for mem, _ in ins.getStoreAccess()), key=lambda mem: mem.getAddress())
    used = 0
    for mem in stores:
        s.add('committed store address', mem.getLeaAst(), base + s.bv(used))
        used += mem.getSize()
    if used != width:
        raise ValueError('unexpected native store width')


def fields(s, n, low, high):
    s.domain.extend((s.a.bvuge(n, s.bv(low)), s.a.bvule(n, s.bv(high))))


def summary(s):
    s.discharged()
    return {'steps': len(s.steps), 'symbolic_claims_per_solver': len(s.claims)}


def encoder_entry(raw, path):
    s = Slice(raw, 0x38ed68)
    n = s.symbol('prompt_argument', 16385 if path == 'oversize' else 223)
    token = s.symbol('token_argument', 0 if path == 'invalid_tokens' else 1)
    fields(s, n, 16385 if path == 'oversize' else 0, (1 << 64)-1 if path == 'oversize' else 16384)
    good_tokens = s.a.land([s.a.bvuge(token,s.bv(1)),s.a.bvule(token,s.bv(256))])
    s.domain.append(s.a.lnot(good_tokens) if path == 'invalid_tokens' else good_tokens)
    s.reg(s.r.x1, n)
    s.reg(s.r.x2, token)
    s.reg(s.r.sp, s.symbol('valid_stack',0x55004000))
    allocated = s.symbol('returned_body',0x55020000)
    s.domain.append(s.a.distinct(allocated,s.bv(0)))
    calls = []
    while s.word('pc').evaluate() not in (0x38edd4,0x38ed94):
        pc = s.word('pc').evaluate()
        if pc in (0x38b0d4,0x38b0c4):
            link = s.word('x30')
            s.add('linked allocator return',link,0x38edc8 if pc==0x38b0d4 else 0x38edd4)
            if pc == 0x38b0c4:
                s.add('encoded allocation size',s.word('x0'),n+s.bv(8))
                s.add('encoded allocation alignment',s.word('x1'),1)
            # Returning Rust allocator callbacks obey AAPCS64. Keep only its
            # nonvolatile registers, the return address and the allocator result.
            s.havoc('allocator_' + hex(pc))
            s.reg(s.r.x30,link)
            s.reg(s.r.pc,link)
            if pc == 0x38b0c4:
                s.reg(s.r.x0,allocated)
            calls.append(pc)
        else:
            if not 0x38ed68 <= pc <= 0x38edd0 or len(s.steps)>50:
                raise ValueError('different encoder prefix')
            s.step(pc, REGISTERS | {'sp'})
    if path == 'admitted':
        if calls != [0x38b0d4,0x38b0c4]:
            raise ValueError('different allocating calls')
        s.add('allocator returned to encoder',s.word('pc'),0x38edd4)
        s.add('saved prompt byte count',s.word('x19'),n)
        s.add('returned body storage',s.word('x0'),allocated)
    else:
        if calls:
            raise ValueError('invalid encoder input reached allocator')
        s.add('rejected before allocation',s.word('pc'),0x38ed94)
    return summary(s)


def caller(raw, nonempty):
    # At the original store, successful allocation and the normal ABI have returned.
    # The move into x24 and the positive-return branch are included below.
    s = Slice(raw, 0x38edd4)
    n = s.symbol('prompt_bytes', int(nonempty))
    b = s.symbol('allocated_body', 0x55020000)
    s.reg(s.r.x0, b)
    s.reg(s.r.x19, n)
    s.domain.append(s.a.distinct(b, s.bv(0)))
    fields(s, n, int(nonempty), 16384 if nonempty else 0)
    saw_prefix = False
    while True:
        pc = s.word('pc').evaluate()
        if pc in (COPY, AFTER_COPY):
            break
        if not 0x38edd4 <= pc <= 0x38edfc:
            raise ValueError('different encoder path')
        ins = s.step(pc, REGISTERS)
        if pc == PREFIX:
            store_span(s, ins, b, 8)
            saw_prefix = True
    if not saw_prefix:
        raise ValueError('missing prefix store')
    s.add('post-store successor', s.word('pc'), COPY if nonempty else AFTER_COPY)
    if nonempty:
        s.add('copy destination', s.word('x0'), b + s.bv(8))
        s.add('copy length', s.word('x2'), n)
        s.add('copy return address', s.word('x30'), AFTER_COPY)
    return summary(s)


def copy_path(raw, case, stage='short', enters=False):
    low, high, final_pc, width = case
    pc = {'short': COPY, 'entry': COPY, 'iteration': HEAD, 'tail': TAIL}[stage]
    s = Slice(raw, pc)
    # Keep a nonzero, aligned representative. Symbols can take any 64-bit addresses.
    b = s.symbol('body_base', 0x55020000)
    n = s.symbol('prompt_bytes', (256 if enters else 129) if stage == 'entry' else low)
    end = b + s.bv(8) + n
    s.domain.extend((s.a.bvugt(end, b), s.a.bvuge(b + s.bv(8), b)))
    fields(s, n, low, high)
    if stage in ('short', 'entry'):
        s.reg(s.r.x0, b + s.bv(8))
        s.reg(s.r.x1, s.symbol('source_address', 0x57000100))
        s.reg(s.r.x2, n)
    else:
        s.reg(s.r.x5, end)
    s.reg(s.r.x30, s.bv(AFTER_COPY))
    if stage == 'entry':
        adjusted = n + ((b + s.bv(8)) & s.bv(15))
        test = s.a.bvugt(adjusted, s.bv(144))
        s.domain.append(test if enters else s.a.lnot(test))
    if stage == 'iteration':
        remaining = s.symbol('positive_remaining', 100 if enters else 1)
        fields(s, remaining, 65 if enters else 1, 16255 if enters else 64)
        s.reg(s.r.x2, remaining)
    stores = 0
    while True:
        pc = s.word('pc').evaluate()
        if stage in ('entry','iteration') and s.steps and pc in (HEAD, TAIL):
            s.add('loop boundary', s.word('pc'), HEAD if enters else TAIL)
            s.add('preserve encoder return address', s.word('x30'), AFTER_COPY)
            s.add('preserve exclusive end', s.word('x5'), end)
            if enters:
                count = adjusted - s.bv(144) if stage == 'entry' else remaining - s.bv(64)
                s.add('positive decreasing remaining count', s.word('x2'), count)
                s.claims.append(('upper loop bound', s.a.bvule(count, s.bv(16255))))
            break
        if pc == AFTER_COPY:
            if stores != 1:
                raise ValueError('no unique terminal store before return')
            s.add('returned to encoder', s.word('pc'), AFTER_COPY)
            break
        if not COPY <= pc < COPY + 396 or len(s.steps) > 90:
            raise ValueError('different copy path')
        ins = s.step(pc, REGISTERS)
        if ins.getLoadAccess():
            # Havoc the architectural data destinations of each original load.
            # This prevents concrete fixture contents from deciding a later branch
            # or address. A postindexed base register remains the native expression.
            import re
            operands = ins.getDisassembly().split('[', 1)[0]
            names = re.findall(r'\b[wx](\d+)\b', operands)
            if not names or not operands.startswith(('ldp ', 'ldr', 'ldur')):
                raise ValueError('unhandled load destination: ' + operands)
            for name in names:
                reg = getattr(s.r, 'x' + name)
                s.t.symbolizeRegister(reg, 'load_' + hex(pc) + '_' + name)
        if pc == final_pc:
            store_span(s, ins, end - s.bv(width), width)
            stores += 1
        elif stores and ins.getStoreAccess():
            raise ValueError('another store after candidate terminal store')
    return summary(s)


def replay(raw):
    rows = {path:encoder_entry(raw, path) for path in ('admitted','oversize','invalid_tokens')}
    rows.update({f'encoder_empty_{empty}': caller(raw, not empty) for empty in (True, False)})
    for case in CASES[:-1]:
        rows[str(case[0]) + '_' + str(case[1])] = copy_path(raw, case)
    last = CASES[-1]
    for stage in ('entry', 'iteration'):
        for enters in (False, True):
            rows[stage + '_' + str(enters)] = copy_path(raw, last, stage, enters)
    rows['long_tail'] = copy_path(raw, last, 'tail')
    return rows
