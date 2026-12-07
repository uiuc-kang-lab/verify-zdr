"""Bound completed pack instruction counts by interpreting the pinned native CFG."""
from collections import defaultdict
from functools import cache
import re
from typing import NamedTuple

from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_fixed_piece_native import piece_instruction_count
from check_record_address_flow import register
from check_wipe import block
from progress_forecast import draw_ticket


def caller_totals(body, event_at, failures, events):
    """Bit i is set if an ordinary path costs i caller instructions.

    Compute backwards, keeping only two event layers. A call consumes one
    verified event, while a conditional jump takes the union of both paths.
    """
    following_layer = {}
    starts = {body[pc][0] for pc in event_at} | {min(body)}
    for layer in range(len(events), -1, -1):
        active = set()

        @cache
        def paths(pc):
            if pc in active:
                raise ValueError("cycle without a packing event")
            active.add(pc)
            nxt, asm = body[pc]
            op, _, operand = asm.partition(" ")
            if op == "ret":
                suffix = int(layer == len(events))
            elif pc in failures or op in ("int3", "ud2"):
                suffix = 0
            elif op == "call":
                if pc not in event_at:
                    raise ValueError(f"unclassified pack callee at {pc:#x}")
                suffix = (following_layer[nxt] if layer < len(events)
                          and event_at[pc] == events[layer] else 0)
            elif op.startswith("j"):
                suffix = paths(int(operand, 16))
                if op != "jmp":
                    suffix |= paths(nxt)
            else:
                suffix = paths(nxt)
            active.remove(pc)
            return suffix << 1

        following_layer = {pc: paths(pc) for pc in starts}
        paths.cache_clear()
    return following_layer[min(body)]


def packing_call_writes(kind, facts, depth):
    """Possible writes into the caller's live frame, excluding the callee frame.

    None conservatively drops every spilled pointer fact when a destination
    has unknown provenance. The input view and output array are disjoint
    from the caller frame under the verified Rust argument contracts.
    """
    if kind == "read":
        return []
    if kind == "length":
        objects = ((facts.get("%rdi"), 48), (facts.get("%rsi"), 8))
    else:
        assert kind == "store"
        objects = ((facts.get("%r9"), 262*8), (facts.get(depth+16), 8))
    if any(ptr is None for ptr, _ in objects):
        return None
    return [(ptr[1], size) for ptr, size in objects if ptr[0] == "stack"]


def ordinary_addresses(body, failures, callees, *, fixed_record=False):
    """Describe every caller data address by PC and the two public entry bases."""
    predecessors = defaultdict(set)
    successors = {}
    returns = set()
    for pc, (nxt, asm) in body.items():
        op, _, args = asm.partition(" ")
        if op == "ret":
            returns.add(pc)
        if pc in failures or op in ("ret", "int3", "ud2"):
            edges = []
        elif op.startswith("j"):
            edges = [int(args, 16)] + ([] if op == "jmp" else [nxt])
        else:
            edges = [nxt]
        successors[pc] = edges
        for dest in edges:
            predecessors[dest].add(pc)
    ordinary = set()
    todo = list(returns)
    while todo:
        pc = todo.pop()
        if pc not in ordinary:
            ordinary.add(pc)
            todo.extend(predecessors[pc])

    # Track exact pointer values in registers and nonoverlapping eight-byte
    # stack slots. Private scalar values have no fact. Stack offsets are
    # relative to entry RSP even across outgoing argument pushes.
    entry = {"%rdx": ("view", 0), "%r8": ("output", 0)}
    if fixed_record:
        entry.update({"%rcx": ("schedule", 0), "%rdi": ("raw", 0), "%rsi": ("capacity", 261)})
    work = [(min(body), 0, entry)]
    states, addresses = {}, {}
    while work:
        pc, depth, incoming = work.pop()
        if pc not in ordinary:
            continue
        facts = incoming.copy()
        if pc in states:
            prior_depth, previous = states[pc]
            assert prior_depth == depth
            facts = {k: v for k, v in facts.items() if previous.get(k) == v}
            if facts == previous:
                continue
        states[pc] = depth, facts.copy()
        nxt, asm = body[pc]
        op, _, args = asm.partition(" ")
        operands = re.split(r",(?![^()]*\))", args)
        data = []

        def location(operand):
            match = re.fullmatch(r"(-?0x[0-9a-f]+)?\((%[a-z0-9]+)\)", operand)
            if match is None:
                raise ValueError(f"unclassified packing address: {asm}")
            off = int(match[1] or "0", 16)
            if match[2] == "%rsp":
                return ("stack", depth + off)
            if facts.get(match[2]) == ("view", 0):
                return ("view", off)
            raise ValueError(f"unknown packing address base: {asm}")

        def invalidate(start, size):
            for slot in list(facts):
                if isinstance(slot, int) and start < slot + 8 and slot < start + size:
                    del facts[slot]

        def value(operand):
            if operand.startswith("%"):
                return facts.get(operand)
            if "(" in operand:
                region, offset = location(operand)
                if region == "stack":
                    return facts.get(offset)
                if fixed_record and (region, offset) == ("view", 0x20):
                    return ("categories", 0)
            return None

        noop = "nop" in asm or asm == "xchg %ax,%ax"
        if not noop and op != "lea":
            data.extend(location(x) for x in operands if "(" in x)
        if op in ("call", "push"):
            data.append(("stack", depth-8))
        if op in ("ret", "pop"):
            data.append(("stack", depth))
        if noop:
            pass
        elif op == "call":
            # The read kernel takes immutable input. Length gets a 48-byte
            # by-value view and an eight-byte credit. Store mutates the
            # external output and its eight-byte stack-passed credit.
            kind = callees[int(args, 16)]
            if fixed_record:
                if kind == "read":
                    assert facts.get("%rdi") == ("schedule", 0)
                elif kind == "length":
                    assert facts.get("%rdi") == ("stack", depth+0x28)
                    assert facts.get("%rsi") == ("stack", depth+0xb8)
                    assert facts.get(depth+0x28+0x20) == ("categories", 0)
                elif kind == "store":
                    assert facts.get("%rdi") == ("raw", 0)
                    assert facts.get("%rsi") == ("capacity", 261)
                    assert facts.get("%r9") == ("output", 0)
                    assert facts.get(depth+16) == ("stack", depth+0xe0)
            writes = packing_call_writes(kind, facts, depth)
            for slot in list(facts):
                if isinstance(slot, int) and (writes is None or slot < depth):
                    del facts[slot]
            for start, size in writes or ():
                invalidate(start, size)
            for reg in ("%rax","%rcx","%rdx","%rdi","%rsi","%r8","%r9","%r10","%r11"):
                facts.pop(reg, None)
        elif op == "push":
            saved = value(operands[0])
            depth -= 8
            invalidate(depth, 8)
            if saved is not None:
                facts[depth] = saved
        elif op == "ret":
            assert depth == 0
        elif op in ("mov","movq","movups","movaps","lea","xor","add","sub","inc","incq","dec","and","shr","pop","neg","movzbl","movzwl","setb","sete","setne","setae"):
            dest = operands[-1]
            src = operands[0]
            result = None
            if op == "mov":
                result = value(src)
            elif op == "lea" and src.endswith("(%rsp)"):
                result = location(src)
            elif op == "pop":
                result = facts.get(depth)
            if dest.startswith("%"):
                reg = "%" + register(dest)
                if reg == "%rsp":
                    assert dest == "%rsp" and op in ("add","sub") and src.startswith("$")
                    depth += int(src[1:], 0) * (1 if op == "add" else -1)
                facts.pop(reg, None)
                if result is not None and dest == reg:
                    facts[reg] = result
            else:
                region, offset = location(dest)
                assert region == "stack"
                size = 16 if op in ("movups","movaps") else 8
                invalidate(offset, size)
                if result is not None and op == "mov" and src.startswith("%") and src == "%" + register(src):
                    facts[offset] = result
            if op == "pop":
                depth += 8
        elif op not in ("cmp","cmpq","test","je","jne","ja","jae","jb","jmp"):
            raise ValueError(f"unclassified packing opcode: {asm}")
        addresses[pc] = tuple(data)
        work.extend((dest,depth,facts) for dest in successors[pc])
    assert returns <= addresses.keys()
    return addresses


class CallerPaths:
    """Rank ordinary caller PC paths with the prescribed ordered calls."""

    def __init__(self, body, labels, failures, events):
        self.entry = min(body)
        self.events = events

        def segments(pc, prefix):
            if pc in prefix:
                raise ValueError("cycle without a packing call")
            nxt, asm = body[pc]
            op, _, operand = asm.partition(" ")
            path = (*prefix, pc)
            if pc in failures or op in ("int3","ud2"):
                return
            if op == "ret":
                yield path, None, None
            elif op == "call":
                yield path, labels[pc], nxt
            else:
                if op.startswith("j"):
                    yield from segments(int(operand, 16), path)
                    if op == "jmp":
                        return
                yield from segments(nxt, path)

        starts = {self.entry} | {body[pc][0] for pc in labels}
        self.segments = {pc: tuple(segments(pc, ())) for pc in starts}
        self.sizes = [{} for _ in range(len(events)+1)]
        for layer in range(len(events), -1, -1):
            for start in starts:
                self.sizes[layer][start] = sum(size for _, _, size in self.blocks(layer, start))

    def blocks(self, layer, start):
        for path, label, nxt in self.segments[start]:
            if layer == len(self.events):
                if label is None:
                    yield path, nxt, 1
            elif label == self.events[layer]:
                size = self.sizes[layer+1][nxt]
                if size:
                    yield path, nxt, size

    def trace(self, ticket):
        pc = self.entry
        if not 0 <= ticket < self.sizes[0][pc]:
            raise ValueError("packing path ticket out of bounds")
        for layer in range(len(self.events)+1):
            for path, nxt, size in self.blocks(layer, pc):
                if ticket < size:
                    yield from path
                    pc = nxt
                    break
                ticket -= size
            else:
                raise AssertionError("unassigned packing ticket")
        assert pc is None and ticket == 0


class Totals(NamedTuple):
    minimum: int
    mask: int  # Bit i denotes minimum + i.

    def predict(self, draw=draw_ticket):
        choices = [self.minimum + i for i, bit in enumerate(reversed(format(self.mask, "b"))) if bit == "1"]
        return choices[draw(len(choices))]


def checked_packing_kernels(image, store, store_cost):
    def kernel(suffix):
        # The demangled Full::at symbol includes an encoded impl path.
        name, = (n for n in image.functions if re.search(suffix + "$", n))
        return instructions(image.path, name, image.functions[name])

    read = kernel("16segment_schedule4read")
    r = min(read)
    block(read, r, f"""push %rax
cmp $0x104,%rsi
ja {r+0x1b:x}
mov (%rdi,%rsi,8),%rax
mov %rax,(%rsp)
mov %rsp,%rax
mov (%rsp),%rax
pop %rcx
ret""")
    length = kernel("11fixed_piece14charged_length")
    scan = kernel("11fixed_piece4scan")
    gather = kernel("11fixed_pieceNt.*4Full2at")
    g, s = min(gather), min(scan)
    block(gather, g+0x2e, "xor %ebx,%ebx")
    block(gather, g+0xd2, f"inc %rbx\ncmp $0x105,%rbx\njne {g+0x30:x}")
    block(scan, s+0x6b, "xor %r11d,%r11d\nxor %r14d,%r14d\njmp *%rsi")
    block(scan, s+0x5e, "movslq (%r9,%rdx,4),%rsi\nadd %r9,%rsi")
    block(scan, s+0x14d, "movslq (%r9,%rdx,4),%rsi\nadd %r9,%rsi\njmp *%rsi")
    block(scan, s+0x54, "movzbl %cl,%edx")
    block(scan, s+0x10f, f"inc %r14\ncmp $0x105,%r14\nje {s+0x17f:x}")
    listing = list(length.values())
    assert [asm for _, asm in listing if asm.startswith("call ")] == (
        [f"call {g:x}"]*3 + [f"call {s:x}"]*4)
    setups = [listing[i-1][1] for i, (_, asm) in enumerate(listing)
              if asm == f"call {s:x}"]
    assert setups == ["xor %ecx,%ecx", "mov $0x1,%ecx", "mov $0x2,%ecx", "mov $0x3,%ecx"]
    modes = {min(read): "read", min(length): "length", min(store): "store"}
    cost = 9 + piece_instruction_count(image, kernel, budget=True) + store_cost
    return modes, cost


def check(image, pack, store, store_cost):
    modes, cost = checked_packing_kernels(image, store, store_cost)
    events, failures = {}, set()
    for pc, (nxt, asm) in pack.items():
        if asm.startswith("call *"):
            target = indirect_target(image, (nxt, asm))
            assert image.names[target].endswith("16slice_index_fail")
            failures.add(pc)
        elif asm.startswith("call "):
            events[pc] = modes[int(asm.split()[1], 16)]
    addresses = check_addresses(pack, failures, modes)
    schedule = ("read", "length", "store") * 261
    paths = CallerPaths(pack, events, failures, schedule)
    total_paths = paths.sizes[0][paths.entry]
    totals = caller_totals(pack, events, failures, schedule)
    for ticket in (0, total_paths//2, total_paths-1):
        trace = tuple(paths.trace(ticket))
        assert all(pc in addresses for pc in trace)
        assert totals & (1 << len(trace))
        assert tuple(events[pc] for pc in trace if pc in events) == schedule
    assert totals
    kernel_cost = 261 * cost
    smallest = (totals & -totals).bit_length() - 1
    return Totals(kernel_cost + smallest, totals >> smallest), total_paths


def check_spill_controls():
    # A nonoverlapping length call may leave the saved descriptor intact.
    # Moving either writable object across even one byte of the spill must
    # invalidate the reload. The same applies to a partial direct write.
    ops = ["sub $0x80,%rsp", "mov %rdx,0x40(%rsp)", "lea (%rsp),%rdi",
           "lea 0x30(%rsp),%rsi", "call ff", "mov 0x40(%rsp),%r13",
           "movups 0x10(%r13),%xmm0", "add $0x80,%rsp", "ret"]
    def audit(sequence):
        return ordinary_addresses({i: (i+1, op) for i, op in enumerate(sequence)},
                                  set(), {255: "length"})
    assert audit(ops)[6] == (("view", 16),)
    for index, overwrite in ((2, "lea 0x11(%rsp),%rdi"),
                             (3, "lea 0x39(%rsp),%rsi"),
                             (4, "mov %al,0x47(%rsp)"),
                             (4, "movups %xmm1,0x31(%rsp)"),
                             (3, "mov %rax,%rsi")):
        changed = list(ops)
        changed[index] = overwrite
        try:
            audit(changed)
        except ValueError as error:
            assert "unknown packing address base" in str(error)
        else:
            raise AssertionError("overwritten packing descriptor passed the address audit")


def check_addresses(pack, failures, callees):
    check_spill_controls()
    addresses = ordinary_addresses(pack, failures, callees)
    # A private index in a load invalidates the reconstruction, even when
    # instruction counts and every control transfer are unchanged.
    pc, = (pc for pc, (_, asm) in pack.items() if asm == "mov 0x8(%rdx),%rcx")
    changed = dict(pack)
    changed[pc] = (pack[pc][0], "mov 0x8(%rdx,%rax,8),%rcx")
    try:
        ordinary_addresses(changed, failures, callees)
    except ValueError as error:
        assert "unclassified packing address" in str(error)
    else:
        raise AssertionError("private index passed packing address audit")
    assert addresses[pc] == (("view",8),)
    return addresses



def check_controls():
    # Two different lengths reach the same call. An early return and an
    # extra call fail the event contract. Swapping the labels excludes both.
    cfg = {0: (1,"je 3"), 1: (2,"jne 6"), 2: (3,"nop"), 3: (4,"call a"),
           4: (5,"je 7"), 5: (6,"call b"), 6: (7,"ret"), 7: (8,"ret")}
    labels = {3:"first", 5:"extra"}
    assert caller_totals(cfg, labels, set(), ("first",)) == (1 << 4) | (1 << 6)
    assert caller_totals(cfg, labels, set(), ("extra","first")) == 0
    paths = CallerPaths(cfg, labels, set(), ("first",))
    assert paths.sizes[0][0] == 2
    assert {tuple(paths.trace(i)) for i in range(2)} == {(0,3,4,7),(0,1,2,3,4,7)}
    support = Totals(100, 0b10101)
    assert [support.predict(lambda n: i) for i in range(3)] == [100,102,104]
