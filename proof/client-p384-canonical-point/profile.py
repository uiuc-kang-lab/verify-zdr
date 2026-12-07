"""Connect the encoding predicate to the accepted certificate profile's key span."""
import capstone
from triton import MemoryAccess

from binding import Calls
from filter import ENTRY, Filter

PROFILE = 0x5239EC
DER_RETURN = 0x523C74
CALL = 0x523CD8
AFTER = CALL + 4
PASSED = AFTER + 4
FAILED = 0x523E6C
SAVED = 0x523E24
DONE = 0x523E68
RETURN = 0x523E90
STACK = 0x12000000
DER = 0x11000000
OUTPUT = 0x13000000


def control_flow(buf, symbols):
    decoder = capstone.Cs(capstone.CS_ARCH_ARM64, capstone.CS_MODE_LITTLE_ENDIAN)
    decoder.detail = True
    graph = {}
    helpers = {0x523C50: 'attestation_der4read', 0x523C70: 'attestation_der4read',
               CALL: 'p384_signature15canonical_point', 0x523CF0: 'attestation_path15validity_period',
               0x523D18: 'attestation_path16parse_extensions', 0x523D50: 'attestation_path21certificate_signature'}
    bound = set()
    for ins in decoder.disasm(buf, PROFILE):
        pc = ins.address
        op = ins.mnemonic
        following = [pc + 4]
        if op == 'b':
            following = [ins.operands[0].imm]
        elif op.startswith('b.') or op in ('cbnz', 'cbz', 'tbz', 'tbnz'):
            following.append(ins.operands[-1].imm)
        elif op == 'bl':
            name = symbols[ins.operands[0].imm]
            if pc in helpers:
                if not name.endswith(helpers[pc]):
                    raise ValueError('unexpected certificate-profile helper target')
                bound.add(pc)
            if name.endswith(('slice_index_fail', 'panic_bounds_check')):
                following = []
        elif op == 'ret':
            following = []
        elif ins.group(capstone.CS_GRP_JUMP) or ins.group(capstone.CS_GRP_CALL):
            raise ValueError('unknown control flow in certificate profile')
        graph[pc] = following
    if bound != set(helpers) or len(graph) * 4 != len(buf) or graph[AFTER] != [PASSED, FAILED]:
        raise ValueError('incomplete profile control flow or changed filter branch')

    def reachable(start, stop):
        visited = set()
        pending = [start]
        while pending:
            pc = pending.pop()
            if pc not in stop and pc not in visited:
                visited.add(pc)
                pending.extend(graph[pc])
        return visited

    if (DONE not in reachable(PROFILE, {}) or DONE in reachable(PROFILE, {CALL})
            or any(CALL in reachable(PROFILE, {guard}) for guard in (DER_RETURN, 0x523C88, 0x523C94, 0x523CA4))
            or DONE in reachable(PROFILE, {PASSED}) or DONE in reachable(PROFILE, {SAVED})
            or DONE in reachable(FAILED, {}) or RETURN in reachable(PROFILE, {DONE, FAILED + 4})
            or {pc for pc, edges in graph.items() if FAILED + 4 in edges} != {FAILED, 0x523D24}
            or {pc for pc, edges in graph.items() if 0x523D24 in edges} != {0x523D20}):
        raise ValueError('certificate success can bypass the key filter or its saved span')
    return len(graph)


def init(code, solver):
    m = Calls(code)
    m.t.setSolver(solver)
    frame = m.reg('sp', STACK, True)
    dest = m.reg('x19', OUTPUT, True)
    der = m.reg('x21', DER, True)
    size = m.reg('x20', 700, True)
    # Separate caller frame, input DER and output return storage. The live
    # symbolic ranges also cover every store below without address wrap.
    for base, length in ((frame, m.a.bv(912, 64)), (dest, m.a.bv(496, 64)), (der, size)):
        m.domain.append(m.a.bvugt(base + length, base))
    for left, n, right, k in ((frame, 912, dest, 496), (frame, 912, der, size), (dest, 496, der, size)):
        m.domain.append(m.a.lor([m.a.bvule(left + n, right), m.a.bvule(right + k, left)]))
    return m, frame, dest, der, size


def handoff(code, solver, accepted):
    m, frame, dest, der, size = init(code, solver)
    content = m.mem(STACK + 656, 8, 100, 'bit_string_content')
    end = m.mem(STACK + 664, 8, 198, 'bit_string_end')
    m.mem(STACK + 640, 4, 1)
    m.t.assignSymbolicExpressionToMemory(m.t.newSymbolicExpression(end), MemoryAccess(STACK + 16, 8))
    m.domain += [m.a.bvult(content, end), m.a.bvule(end, size)]
    unused = m.mem(DER + 100, 1, 0, 'unused_bits')
    m.domain.append(unused == 0)
    m.start(DER_RETURN)
    m.until(ENTRY)
    m.check(m.reg('x0') == der + content + 1, m.reg('x1') == end - content - 1,
            m.reg('x30') == AFTER, m.reg('x27') == content)
    # Triton concretizes symbolic addresses when reading. Check every consumed
    # stack/DER effective address before using its selected symbolic value.
    expected = [(frame + offset, n) for offset, n in ((640, 4), (664, 8), (16, 8), (656, 8))]
    expected.extend([(der + content, 1), (frame + 16, 8), (frame + 16, 8), (frame + 648, 8), (frame + 16, 8)])
    if [n for _, n in m.reads] != [n for _, n in expected]:
        raise ValueError('unexpected BIT STRING or stack load')
    m.check(*(left == right for (left, _), (right, _) in zip(m.reads, expected)))
    if len(m.writes) != 1 or m.writes[0][1] != 8:
        raise ValueError('unexpected caller store before the filter')
    m.check(m.writes[0][0] == frame + 8)
    m.skip(AFTER, int(accepted))
    if not accepted:
        m.until(FAILED)
        m.until(0x523E74)
        m.check(m.t.getMemoryAst(MemoryAccess(OUTPUT, 8)) == 2)
        if len(m.writes) != 2 or m.writes[-1][1] != 8:
            raise ValueError('unexpected stores on rejected filter output')
        m.check(m.writes[-1][0] == dest)
        return

    m.until(PASSED)
    # These three calls return into [sp+640,sp+912). Their specified writes are
    # framed from the saved key offsets and DER. Assign arbitrary output bytes
    # used on the positive path, excluding only the checked failure discriminants.
    for call, width, ok, tag in ((0x523CF0, 48, 1, 'validity'), (0x523D18, 72, 0, 'extensions'),
                                 (0x523D50, 97, 1, 'signature')):
        m.until(call)
        out_arg = 'x8' if tag == 'validity' else 'x0'
        m.check(m.reg(out_arg) == frame + 640)
        m.skip(call + 4, 0)
        m.reg('x0', 0, True)
        for i in range(width):
            byte = m.mem(STACK + 640 + i, 1, ok if i == 0 else 0, f'{tag}_{i}')
            if i == 0:
                first = byte
        word = m.t.getMemoryAst(MemoryAccess(STACK + 640, 8))
        if tag == 'validity':
            m.domain.append(word != 0)
        elif tag == 'extensions':
            m.domain.append(word != 2)
        else:
            m.domain.append((first & 1) == 1)
    m.until(DONE)
    m.check(m.t.getMemoryAst(MemoryAccess(OUTPUT + 368, 8)) == content,
            m.t.getMemoryAst(MemoryAccess(OUTPUT + 376, 8)) == end)
    # Every native store uses either the specified caller frame or the output
    # object at its witnessed offset. In particular none can overwrite DER.
    for address, n in m.writes:
        witness = address.evaluate()
        if STACK <= witness <= STACK + 912 - n:
            base, offset = frame, witness - STACK
        elif OUTPUT <= witness <= OUTPUT + 496 - n:
            base, offset = dest, witness - OUTPUT
        else:
            raise ValueError('certificate profile store outside its writable objects')
        m.check(address == base + offset)

    for address, n in m.reads:
        witness = address.evaluate()
        if witness == DER + 100 and n == 1:
            m.check(address == der + content)
        elif STACK <= witness <= STACK + 912 - n:
            m.check(address == frame + witness - STACK)
        else:
            raise ValueError('profile load outside the recorded frame or DER')


def extension_failure(code, solver):
    m, _, dest, _, _ = init(code, solver)
    tag = m.reg('x8', 2, True)
    m.domain.append(tag == 2)
    m.start(0x523D20)
    m.until(FAILED + 4)
    m.until(FAILED + 8)
    m.check(m.t.getMemoryAst(MemoryAccess(OUTPUT, 8)) == 2)
    (address, n), = m.writes
    if n != 8:
        raise ValueError('unexpected None return width')
    m.check(address == dest)


def rejected_descriptor(code, solver, reason):
    m, frame, dest, der, size = init(code, solver)
    present = m.mem(STACK + 640, 4, int(reason != 'absent'), 'decoded')
    end = m.mem(STACK + 664, 8, 150, 'point_end')
    stop = m.mem(STACK + 16, 8, 151 if reason == 'end mismatch' else 150, 'spki_end')
    offset = 150 if reason == 'empty' else 100
    first = m.mem(STACK + 656, 8, offset, 'point_content')
    bits = m.mem(DER + offset, 1, 1, 'unused_bits')
    m.domain.append((present & 1) == int(reason != 'absent'))
    if reason != 'absent':
        m.domain.append((end != stop) if reason == 'end mismatch' else end == stop)
    if reason == 'empty':
        m.domain.append(first == end)
    elif reason == 'unused bits':
        m.domain.extend([m.a.bvult(first, end), m.a.bvule(end, size), bits != 0])
    m.start(DER_RETURN)
    m.until(FAILED)
    m.until(FAILED + 8)
    m.check(m.t.getMemoryAst(MemoryAccess(OUTPUT, 8)) == 2)
    for address, width in m.reads:
        witness = address.evaluate()
        if witness == DER + offset and width == 1:
            m.check(address == der + first)
        elif STACK <= witness <= STACK + 912 - width:
            m.check(address == frame + witness - STACK)
        else:
            raise ValueError('unexpected access on rejected key descriptor')
    (address, n), = m.writes
    if n != 8:
        raise ValueError('unexpected rejected profile width')
    m.check(address == dest)


def der_calls(code, solver, read):
    for entry, tag, slot in ((0x523C3C, 48, 24), (0x523C5C, 3, 664)):
        m, frame, _, der, size = init(code, solver)
        cursor = m.mem(STACK + slot, 8, 92, 'tlv_cursor')
        m.start(entry)
        m.until(read)
        m.check(m.reg('x0') == frame + 640, m.reg('x1') == der, m.reg('x2') == size,
                m.reg('x3') == cursor, m.reg('w4') == tag)
        (address, n), = m.reads
        if n != 8 or m.writes:
            raise ValueError('unexpected memory access before the DER reader')
        m.check(address == frame + slot)


def epilogue(code, solver):
    # The positive and None paths share a store-free return sequence. Check
    # every restoring load on both paths, including the arbitrary saved LR.
    for entry in (DONE, FAILED + 8):
        m = Filter(code, solver)
        frame = m.reg('sp', STACK, True)
        m.domain.append(m.a.bvule(frame, m.a.bv(2**64 - 1 - 1008, 64)))
        link = m.mem(STACK + 920, 8, 0x4700000, 'saved_link')
        m.run_to(entry, RETURN)
        m.step(RETURN)
        m.check(m.reg('sp') == frame + 1008, m.reg('pc') == link)
        for address, width in m.reads:
            offset = address.evaluate() - STACK
            if not 912 <= offset <= 1008 - width:
                raise ValueError('epilogue reads outside its register save area')
            m.check(address == frame + offset)
