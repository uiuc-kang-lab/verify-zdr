"""Execute both enrolled std::env::var interiors down to glibc and RET."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from check_genuine_frame import DIRECT_CLIENT
from check_genuine_request_count import arbitrary, require
from check_recipient_slot_count import Image, Machine
from triton import EXCEPTION, Instruction, MemoryAccess

KEYS = (b"V3_CHECKPOINT_MONOTONIC_NS", b"V3_CHECKPOINT_SOCKET", b"V3_NOTIFICATION_CPU",
        b"V3_PRIVATE_FRAME_FD", b"V3_TRUSTED_CLIENT_ROLE")
# Each entry begins immediately before the CALL in the authenticated outer replay.
LOOKUPS = {0: (0xa7eafa, 0xa7eb0b, 0xaddcc), 4: (0xa79fa0, 0xa79fb1, 0xadba7)}
ENTRY, STACK, ARRAY, STRINGS, TLS, CACHE, HEAP = (
    0xd59c10, 0x51007000, 0x52000000, 0x53000000, 0x54000000, 0x55000000, 0x56000000)
IFUNCS = {0xdc04c0: 0xdc6210, 0xdc1290: 0xdd4520, 0xdc1370: 0xddb900}
SYMBOLS = {
    "var": ENTRY, "unix": 0xd56b70, "env_lock": 0xd41270, "CStr": 0xe2eed0,
    "getenv": 0xd6d880, "UTF8": 0xe31c40, "alloc_guard": 0xa846ad,
    "alloc_shim": 0xa84690, "alloc": 0xd41830, "malloc": 0xdbe010,
    "strlen": 0xdd4520, "strncmp": 0xddb900,
}
LEAVES = {"malloc", "strlen", "strncmp", "memcpy"}


def setup(image):
    chunks = [(pc, pc+image.sizes[pc], label) for label, pc in SYMBOLS.items()]
    chunks += [(0xdc6210, 0xdc67d2, "memcpy"), (0xe385e0, 0xe385e6, "strlen_plt"),
               (0xe38600, 0xe38606, "strncmp_plt")]
    for start, site, _ in LOOKUPS.values():
        chunks.append((start, site+6, "caller"))
    chunks.extend([(0xa7eb11, 0xa7ec93, "between"), (0xa79f59, 0xa79fa0, "between"),
                   (0xa84698, 0xa8469d, "free"), (0xd418a0, 0xd418ab, "free"),
                   (0xdbe700, 0xdbe8fa, "free")])
    raw = bytearray(max(b for _, b, _ in chunks)+16)
    for a, b, _ in chunks:
        raw[a:b] = image.load(a, b-a, 5)
    for pc, target in IFUNCS.items():
        raw[pc:pc+image.sizes[pc]] = image.load(pc, image.sizes[pc], 5)
        m = Machine(bytes(raw))
        m.setreg("rsp", STACK)
        m.put(STACK, 8, 0x60000000)
        for _ in range(36):
            if pc == 0x60000000:
                break
            pc = m.step(pc)
        require(pc == 0x60000000 and m.get("rax") == target, "wrong fallback loader selection")
    relocs = {**image.relative, **{addr: IFUNCS[resolver] for addr, resolver in image.irelative.items()
                                 if resolver in IFUNCS}}
    return bytes(raw), chunks, relocs


def replay(image, prepared, key, digits, order, skew=0, contended=False, empty_bin=False, pair=False):
    raw, chunks, relocs = prepared
    m = Machine(bytes(raw))
    for addr, target in relocs.items():
        m.put(addr, 8, target)
    start, site, literal = LOOKUPS[key]
    # CALL into check_entry_window, two pushes and a 40-byte reservation.
    m.setreg("rsp", STACK-64 if key == 0 else STACK)
    m.setreg("fs", TLS)
    for reg in ("rax", "rbx", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12",
                "r13", "r14", "r15", "rbp"):
        m.cpu.symbolizeRegister(getattr(m.r, reg))
    arbitrary(m, STACK-0x800, 0xc00)
    m.cpu.setConcreteMemoryAreaValue(0x9e1db0, image.load(0x9e1db0, 128, 4))
    for _, _, ptr in LOOKUPS.values():
        m.cpu.setConcreteMemoryAreaValue(ptr-64, image.load(ptr-64, 160, 4))
    require(image.load(literal, len(KEYS[key]), 4) == KEYS[key], "changed key")
    values = (b"323456789012" if pair else b"3"*digits, b"/v3-checkpoint-42/notice", b"1", b"7", b"genuine")
    require(sorted(order) == list(range(5)) and 1 <= digits <= 20 and 0 <= skew <= 4095,
            "invalid public environment")
    address = STRINGS+skew
    arbitrary(m, address-64, 512)
    arbitrary(m, HEAP, 64)
    value_addresses = {}
    for position, index in enumerate(order):
        record = KEYS[index]+b"="+values[index]+b"\0"
        m.cpu.setConcreteMemoryAreaValue(address, record)
        m.put(ARRAY+8*position, 8, address)
        value_addresses[index] = address+len(KEYS[index])+1
        address += len(record)
    value_addr = value_addresses[key]
    if key == 0 and not pair:
        for i in range(digits):
            # Quantify over all ASCII digits (and the other six nonzero ASCII
            # bytes in this nibble), preserving only their decimal-width shape.
            m.assign(value_addr+i, (m.arbitrary(value_addr+i) & 15) | 0x30)
    m.put(ARRAY+40, 8, 0)
    m.put(0xebe038, 8, ARRAY)
    m.put(0xebe028, 8, 0)
    m.put(0xeb8c10, 4, 0x40000000 if contended else 0)
    m.put(0xeb8c18, 1, 0)
    m.put(0xebdfb8, 1, 1)
    m.put(TLS-40, 8, CACHE)
    m.put(0xeb4188, 8, 64)
    count = m.a.variable(m.cpu.symbolizeMemory(MemoryAccess(CACHE, 2)))
    count = m.a.ite(count == 0, m.a.bv(1, 16), count)
    if empty_bin:
        m.put(CACHE, 2, 0)
    else:
        m.cpu.assignSymbolicExpressionToMemory(m.cpu.newSymbolicExpression(count), MemoryAccess(CACHE, 2))
    m.put(CACHE+128, 8, HEAP)
    # Arbitrary safe-linked next word and old key. A nonempty bin supplies
    # a valid current head; the popped successor is not dereferenced here.
    if pair:
        require(key == 0 and digits == 12, "wrong paired launch class")
        m.setreg("rbx", STACK+0x60)
        m.put(STACK-8, 8, 0xa79f59)
        m.put(STACK+0x60, 8, 120)
        m.put(STACK+0x68, 4, 0)
        m.put(CACHE, 2, 1)
        m.put(HEAP, 8, HEAP >> 12)
        m.put(HEAP-8, 8, 33)  # PREV_INUSE, 32-byte main-arena chunk
        m.put(0xeb4198, 8, 7)
        m.put(0xebdfa8, 8, 0x7777777777777777)
        m.put(HEAP+8, 8, 0x7777777777777777)
        m.put(0xebdfcc, 4, 0)
        m.put(TLS-56, 4, 0)
    count = m.mem(CACHE, 2)
    next_encoded = m.mem(HEAP, 8)
    writable = ((STACK-0x800, STACK+0x400), (HEAP, HEAP+64), (CACHE, CACHE+136),
                (0xeb8c10, 0xeb8c14))
    readable = writable + ((ARRAY, ARRAY+48), (STRINGS+skew-64, STRINGS+skew+448),
                           (literal-64, literal+96), (0x9e1db0, 0x9e1e30), (TLS-40, TLS-32),
                           (0xebe028, 0xebe030), (0xebe038, 0xebe040), (0xeb8c18, 0xeb8c19),
                           (0xebdfb8, 0xebdfb9), (0xeb4188, 0xeb4190))
    if not pair:
        return lookup(m, raw, chunks, relocs, key, values, value_addr, count, next_encoded, writable, readable)
    first, first_counts = lookup(m, raw, chunks, relocs, key, values, value_addr, count, next_encoded,
                                 writable, readable)
    require(m.fixed(m.mem(CACHE+128, 8)) == 0 and m.fixed(m.mem(CACHE, 2)) == 0,
            "first allocation did not empty the sole-node bin")
    pc = site+6
    middle = []
    while pc != LOOKUPS[4][0]:
        label = next((label for lo, hi, label in chunks if lo <= pc < hi), None)
        require(label in ("between", "free") and len(middle) < 500,
                f"escaped inter-lookup route at {pc:x}")
        middle.append((pc, label))
        pc = m.step(pc)
    require(m.fixed(m.mem(CACHE+128, 8)) == HEAP and m.fixed(m.mem(CACHE, 2)) == 1 and
            m.fixed(m.mem(HEAP, 8)) == HEAP >> 12 and m.fixed(m.mem(HEAP+8, 8)) == 0x7777777777777777 and
            m.get("rsp") == STACK, "free did not restore the original bin and caller stack")
    second_literal = LOOKUPS[4][2]
    second, second_counts = lookup(m, raw, chunks, relocs, 4, values, value_addresses[4], m.mem(CACHE, 2),
                                   m.mem(HEAP, 8), writable, readable+((second_literal-64, second_literal+96),))
    require(m.fixed(m.mem(CACHE, 2)) == 0 and m.fixed(m.mem(CACHE+128, 8)) == 0,
            "second allocation did not consume the restored bin")
    return {"lookup": [len(first), len(second)], "malloc": [first_counts["malloc"], second_counts["malloc"]],
            "free": sum(label == "free" for _, label in middle),
            "between": sum(label == "between" for _, label in middle),
            "schedule_sha256": fingerprint([first, middle, second])}


def lookup(m, raw, chunks, relocs, key, values, value_addr, count, next_encoded, writable, readable):
    start, site, literal = LOOKUPS[key]
    pc = start
    trace = []
    counts = Counter()
    dest = None
    while pc != site+6:
        label = next((label for lo, hi, label in chunks if lo <= pc < hi), None)
        require(label is not None and len(trace) < 4000, f"escaped ordinary lookup at {pc:x} after {trace[-4:]}")
        if pc == 0xdbe0d0:
            raise ValueError("empty cache bin outside qualified malloc route")
        if pc == site:
            dest = m.get("rdi")
            require(m.get("rdx") == len(KEYS[key]) and m.get("rsi") == literal, "wrong key at CALL")
        if pc == 0xd41339:
            raise ValueError("contended lookup outside ordinary route")
        m.setreg("rip", pc)
        ins = Instruction(pc, raw[pc:pc+15])
        require(m.cpu.processing(ins) == EXCEPTION.NO_FAULT, f"unsupported {pc:x}: {ins}")
        for cells, allowed in ((ins.getLoadAccess(), readable), (ins.getStoreAccess(), writable)):
            for cell, _ in cells:
                addr, size = cell.getAddress(), cell.getSize()
                require(any(lo <= addr and addr+size <= hi for lo, hi in allowed) or
                        (allowed is readable and addr in relocs and size == 8),
                        f"unqualified memory at {pc:x}: {addr:x}/{size}")
                if cell.getLeaAst() is not None:
                    m.fixed(cell.getLeaAst())
        if label != "caller":
            reads = [(c.getAddress(), c.getSize()) for c, _ in ins.getLoadAccess()]
            writes = [(c.getAddress(), c.getSize()) for c, _ in ins.getStoreAccess()]
            trace.append((pc, reads, writes))
            counts[label] += 1
        try:
            pc = m.get("rip")
        except ValueError as error:
            raise ValueError(f"nonpublic control at {pc:x}") from error
    n = len(values[key])
    for off, value in ((0, 0), (8, n), (16, HEAP), (24, n)):
        require(m.fixed(m.mem(dest+off, 8)) == value, "wrong successful Rust String")
    m.equal(HEAP, [m.mem(value_addr+i) for i in range(n)], "wrong environment value")
    require(m.fixed(m.mem(0xeb8c10, 4)) == 0, "wrong environment lock exit")
    m.require(m.mem(CACHE, 2) == count-1, "wrong cache count after pop")
    m.require(m.mem(CACHE+128, 8) == (next_encoded ^ (HEAP >> 12)), "wrong cache successor")
    for i in range(max(8, n), 16):
        m.require(m.mem(HEAP+i) == 0, "uncleared tcache key tail")
    return trace, counts


def fingerprint(records):
    return sha256(json.dumps(records, separators=(",", ":")).encode()).hexdigest()


def check(image, dump):
    prepared = setup(image)
    baseline = list(range(5))
    # The BTreeMap order is one public launch shape. Evaluate every digit
    # width in that shape; separately move each target to every other slot.
    scenarios = [(0, n, baseline, 0) for n in range(1, 21)] + [(4, 18, baseline, 0)]
    for key in LOOKUPS:
        for place in range(5):
            order = [i for i in baseline if i != key]
            order.insert(place, key)
            if order != baseline:
                scenarios.append((key, 18, order, 0))
        for skew in (1, 15, 31, 63, 4080, 4095):
            scenarios.append((key, 18, baseline, skew))
    ledger = []
    width_fees = []
    standard = {}
    for key, digits, order, skew in scenarios:
        trace, counts = replay(image, prepared, key, digits, order, skew)
        interior = sum(v for name, v in counts.items() if name not in LEAVES)
        base = interior-14*order.index(key)
        if key == 0 and order == baseline and skew == 0:
            width_fees.append(base)
        elif key == 4 and order == baseline and skew == 0:
            standard[key] = base
        else:
            require(base == (width_fees[17] if key == 0 else standard[key]),
                    "unexpected non-leaf environment dependence")
        ledger.append([key, digits, order, skew, len(trace), interior, fingerprint(trace)])
    for options, reason in (({"contended": True}, "contended lookup outside ordinary route"),
                            ({"empty_bin": True}, "empty cache bin outside qualified malloc route")):
        try:
            replay(image, prepared, 0, 18, baseline, **options)
        except ValueError as error:
            require(str(error) == reason, f"wrong public-state rejection: {error}")
        else:
            raise ValueError("accepted wrong public state")
    raw, chunks, relocs = prepared
    require(raw[0xd412ee:0xd412f1].hex() == "4c89f2", "different copy-width setup")
    # Preserve the reported length while changing the native copy source from R15 to the fresh destination R12.
    require(raw[0xd412eb:0xd412ee].hex() == "4c89fe", "different value source")
    bad = raw[:0xd412eb]+bytes.fromhex("4c89e6")+raw[0xd412ee:]
    try:
        replay(image, (bad, chunks, relocs), 4, 18, baseline)
    except ValueError as error:
        require(str(error) == "nonpublic control at e31c95", f"wrong value rejection: {error}")
    else:
        raise ValueError("accepted a corrupted value")
    old_clear = bytes.fromhex("48c7400800000000")
    require(raw[0xdbe08c:0xdbe094] == old_clear, "different native cache-key reset")
    stale = raw[:0xdbe08c]+b"\x90"*len(old_clear)+raw[0xdbe094:]
    try:
        replay(image, (stale, chunks, relocs), 0, 12, baseline)
    except ValueError as error:
        require(str(error) == "uncleared tcache key tail", f"wrong stale-tail rejection: {error}")
    else:
        raise ValueError("accepted stale heap tail")
    result = {"cases": len(ledger), "sha256": fingerprint(ledger),
              "first_entry_decimal_outer_1_to_20": width_fees,
              "first_entry_genuine_outer": standard[4], "standard_18_digit_and_role": [ledger[17], ledger[20]],
              "controls": ["lock contention", "empty tcache bin", "wrong value source", "stale tcache key"]}
    result["composed_12_digit"] = replay(image, prepared, 0, 12, baseline, pair=True)
    require(result["sha256"] == "ace74f3274d11bdd138c299ee731dc4b128daf5823fd6f5034306e91a99f769b" and
            result["composed_12_digit"] == {"lookup": [575, 679], "malloc": [38, 35], "free": 66,
                "between": 185, "schedule_sha256": "7a1b3e5c7b09d85bc2aafac4a57892639059e01bb6f0de33ce9599ddd62f95e2"},
            "native environment ledger changed")
    print(json.dumps(result))
    if dump:
        dump.write_text(json.dumps(ledger, indent=2)+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    parser.add_argument("--cases-out", type=Path)
    args = parser.parse_args()
    require(sha256(args.client.read_bytes()).hexdigest() == DIRECT_CLIENT, "different client")
    check(Image(args.client), args.cases_out)
