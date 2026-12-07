"""Check the outer Nitro document grammar in both linked ARM64 decoders."""
import argparse
import hashlib
from importlib.metadata import version
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
sys.path[:0] = [str(PROOF / "native-wipe"), str(PROOF / "client-p384-order")]
import elf
from binding import Calls
from width import Counterexample
import triton
from triton import MemoryAccess

CLIENT = "bd93ed4e2708748e61ffcb55ec767df8a203c7a731226e7c3b6e0ca2abd061fa"
VERIFIER = "ac7b87bed2b7698737201bfbe2c34093078d10c29e33d6a228655c8365b4be74"
BUF, OUT, STACK, ITEMS = 0x100000, 0x200000, 0x300000, 0x400000
MASK = (1 << 64) - 1
FIELD_SCANS = (0xb4, 0x1ac, 0x1d0, 0x1f4, 0x218, 0x23c, 0x260)
SAVED = ("x29", "x30", "x24", "x23", "x22", "x21", "x20", "x19")


def machine(code):
    m = Calls(code)
    m.t.setSolver(triton.SOLVER.Z3)
    for name in ["sp", *(f"x{i}" for i in range(31)), "n", "z", "c", "v"]:
        m.reg(name, 0, True)
    return m


def footprint(m, accesses, expected):
    if [width for _, width in accesses] != [width for _, width in expected]:
        raise ValueError("unexpected native memory access widths")
    if expected:
        m.check(*(address == want for (address, _), (want, _) in zip(accesses, expected)))


def value(m, address):
    return m.t.getMemoryAst(MemoryAccess(address, 8))


def counterclaim(m, claim):
    try:
        m.check(claim)
    except Counterexample:
        return
    raise ValueError("solver accepted an incorrect parser postcondition")


def select(image, symbols, suffix):
    pattern = r"_RNvNtCs[A-Za-z0-9]+_17confined_boundary20attestation_document" + suffix
    row, = [s for s in symbols if re.fullmatch(pattern, s["symbol"])]
    return row["address"], elf._linked_data(image, row["address"], row["size"], 5)


def caller(code, parse, decode, claims):
    # Bind the decoder to parse's incoming payload and local Document slot.
    m = machine(code)
    data = m.reg("x0", BUF, True)
    length = m.reg("x1", 64, True)
    out = m.reg("x8", OUT, True)
    frame = m.reg("sp", STACK, True) - 0x1e0
    m.start(parse)
    m.until(decode)
    footprint(m, m.reads, [])
    footprint(m, m.writes, [(frame+i, 16) for i in range(0x180, 0x1e0, 16)])
    m.check(m.reg("x0") == data, m.reg("x1") == length, m.reg("x8") == frame+0xa8,
            m.reg("x19") == out, m.reg("x20") == data, m.reg("x21") == length,
            m.reg("sp") == frame, m.reg("x30") == parse+0x34)

    # On return, parse reads the discriminant then transfers the full
    # descriptor to claims or commits None to its own caller's output.
    for refused in (True, False):
        m = machine(code)
        frame = m.reg("sp", STACK, True)
        out = m.reg("x19", OUT, True)
        fields = [m.mem(STACK+0xa8+8*i, 8, v, f"word{i}")
                  for i, v in enumerate((MASK if refused else 9, ITEMS, 9, 1))]
        m.domain = [fields[0] == MASK if refused else fields[0] != MASK]
        m.start(parse+0x34)
        m.until(parse+0x220 if refused else claims)
        if refused:
            footprint(m, m.reads, [(frame+0xa8, 8)])
            footprint(m, m.writes, [(out, 8)])
            m.check(value(m, OUT) == MASK)
        else:
            footprint(m, m.reads, [(frame+0xa8, 8), (frame+0xa8, 32)])
            footprint(m, m.writes, [(frame+0x10, 32)])
            m.check(m.reg("x2") == frame+0x10, m.reg("x30") == parse+0x58,
                    *(value(m, STACK+0x10+8*i) == v for i, v in enumerate(fields)))


def prefix(code, start, reader, case):
    m = machine(code)
    size = 0 if case == "size" else 64
    data = m.reg("x0", BUF, True)
    length = m.reg("x1", size, True)
    out = m.reg("x8", OUT, True)
    sp = m.reg("sp", STACK, True)
    saved = [m.reg(r) for r in SAVED]
    first = m.mem(BUF, 1, 0xa9 if case == "definite" else 0xbf, "first")
    last = m.mem(BUF + 63, 1, 0 if case == "terminator" else 0xff, "last")
    inside = m.a.land([length != 0, m.a.bvule(length, m.a.bv(16384, 64))])
    m.domain = {
        "size": [m.a.lnot(inside)],
        "definite": [inside, first != 0xbf],
        "terminator": [inside, first == 0xbf, last != 0xff],
        "entries": [inside, first == 0xbf, last == 0xff],
    }[case]
    m.start(start)
    stop = {"size": start+0x128, "definite": start+0x58,
            "terminator": start+0x128, "entries": reader}[case]
    m.until(stop)
    # The prologue stores four pairs in its private frame. The native
    # decoder may read only the input bytes identified for this case.
    frame = sp - 0x60
    footprint(m, m.writes, [(frame + i, 16) for i in range(0x20, 0x60, 16)])
    m.check(*(value(m, STACK-0x60+0x20+8*i) == word for i, word in enumerate(saved)))
    reads = [] if case == "size" else [(data, 1)]
    if case in ("terminator", "entries"):
        reads.append((data + length - 1, 1))
    footprint(m, m.reads, reads)
    m.check(m.reg("sp") == frame)
    if case == "entries":
        m.check(m.reg("x0") == frame, m.reg("x1") == data, m.reg("x2") == length,
                m.reg("x3") == 1, m.reg("x4") == 9, m.reg("x20") == 1,
                m.reg("x23") == length-1, m.reg("x24") == out, m.reg("x30") == start+0x94)
        counterclaim(m, m.reg("x4") == 8)
        counterclaim(m, m.reg("x23") == length)
    elif case == "definite":
        m.check(m.reg("x1") == data, m.reg("x2") == length, m.reg("x8") == out,
                m.reg("x9") == m.a.zx(56, first))
    else:
        m.writes.clear()
        m.until(start+0x130)
        footprint(m, m.writes, [(out, 8)])
        m.check(value(m, OUT) == MASK)
    return m.steps


def extended_widths(image, code, start):
    m = machine(code)
    m.start(start+0xe0)
    m.until(start+0xe8)
    address = m.reg("x10")
    if address.isSymbolized() or m.reads or m.writes:
        raise ValueError("width table address does not come from the instruction immediates")
    table = address.evaluate()
    widths = elf._linked_data(image, table, 4, 4)
    if widths != bytes([1, 2, 4, 8]):
        raise ValueError("different extended header widths")
    return table, widths


def definite(code, start, reader, table, widths, case, width=0):
    # The common entry proved above has already loaded and zero-extended
    # the first byte, selected a valid slice length, and excluded 0xbf.
    m = machine(code)
    frame = m.reg("sp", STACK, True)
    ptr = m.reg("x1", BUF, True)
    length = m.reg("x2", width if case == "truncated" else 64, True)
    out = m.reg("x8", OUT, True)
    header = (0xb8 + widths.index(width) if width else
              {"major": 0x80, "reserved": 0xbc, "good": 0xa7, "bad": 0xaa}[case])
    head = m.reg("x9", header, True)
    m.domain = [m.a.bvule(head, m.a.bv(255, 64)), head != 0xbf,
                length != 0, m.a.bvule(length, m.a.bv(16384, 64))]
    count = head & 31
    major = head & 224
    reads = []
    if width:
        m.domain.append(head == header)
        m.t.setConcreteMemoryAreaValue(table, widths)
        reads.append((m.a.bv(table+widths.index(width), 64), 1))
        enough = m.a.bvugt(length, m.a.bv(width, 64))
        m.domain.append(m.a.lnot(enough) if case == "truncated" else enough)
        count = m.a.bv(0, 64)
        if case != "truncated":
            for i in range(width):
                byte = 7 if i == width-1 and case == "good" else 0
                digit = m.mem(BUF+1+i, 1, byte, f"digit{i}")
                count = count * 256 + m.a.zx(56, digit)
                reads.append((ptr+1+i, 1))
    elif case == "major":
        m.domain.append(major != 0xa0)
    else:
        m.domain.extend([major == 0xa0, m.a.bvuge(count, m.a.bv(28, 64)) if case == "reserved"
                         else m.a.bvult(count, m.a.bv(24, 64))])
    if case in ("good", "bad"):
        admitted = m.a.land([m.a.bvuge(count, m.a.bv(7, 64)), m.a.bvule(count, m.a.bv(9, 64))])
        m.domain.append(admitted if case == "good" else m.a.lnot(admitted))
    m.start(start+0x58)
    m.until(reader if case == "good" else start+0x128)
    footprint(m, m.reads, reads)
    footprint(m, m.writes, [])
    if case == "good":
        m.check(m.reg("x0") == frame, m.reg("x1") == ptr, m.reg("x2") == length,
                m.reg("x3") == 1+width, m.reg("x4") == count, m.reg("x20") == 1+width,
                m.reg("x23") == length, m.reg("x24") == out, m.reg("x30") == start+0x94)
    else:
        m.until(start+0x130)
        footprint(m, m.writes, [(out, 8)])
        m.check(value(m, OUT) == MASK)
    return m.steps


def returned_entries(code, start, case, count):
    m = machine(code)
    frame = m.reg("sp", STACK, True)
    out = m.reg("x24", OUT, True)
    end = m.reg("x23", 63, True)
    first = m.reg("x20", 1, True)
    capacity = m.mem(STACK, 8, MASK if case == "refused" else 9, "cap")
    pointer = m.mem(STACK+8, 8, ITEMS, "entries")
    m.mem(STACK+16, 8, count)
    parsed_end = m.mem(STACK+24, 8, 62 if case == "extent" else 63, "end")
    m.domain = [capacity == MASK] if case == "refused" else [
        capacity != MASK, parsed_end == end if case == "fields" else parsed_end != end]
    m.start(start+0x94)
    stop = {"refused": 0x150, "extent": 0x170, "fields": FIELD_SCANS[0]}[case]
    m.until(start+stop)
    # LDP reads the vector length and the reader's next offset in this order.
    reads = [(frame, 8)]
    if case != "refused":
        reads.extend([(frame+16, 16), (frame+8, 8)])
    footprint(m, m.reads, reads)
    if case == "fields":
        footprint(m, m.writes, [])
        m.check(m.reg("x8") == out, m.reg("x19") == pointer, m.reg("x20") == first,
                m.reg("x21") == capacity, m.reg("x22") == count)
    else:
        footprint(m, m.writes, [(out, 8)])
        m.check(value(m, OUT) == MASK)
    return m.steps


def required_field(code, start, count, field, match):
    m = machine(code)
    ptr = m.reg("x19", ITEMS, True)
    out = m.reg("x8", OUT, True)
    first = m.reg("x20", 1, True)
    capacity = m.reg("x21", 9, True)
    frame = m.reg("sp", STACK, True)
    m.reg("x22", count)
    ids = [m.mem(ITEMS + 80*i + 64, 1, field if i == match else 255, f"id{i}") for i in range(count)]
    # Partition by the first occurrence, with match == count for absence.
    m.domain = [x != field for x in ids[:match]]
    if match < count:
        m.domain.append(ids[match] == field)
    m.start(start + FIELD_SCANS[field])
    found = FIELD_SCANS[field+1] if field < 6 else 0x2e0
    m.until(start + (found if match < count else 0x280))
    footprint(m, m.reads, [(ptr+80*i+64, 1) for i in range(min(count, match+1))])
    footprint(m, m.writes, [])
    m.check(m.reg("sp") == frame, m.reg("x8") == out, m.reg("x19") == ptr,
            m.reg("x20") == first, m.reg("x21") == capacity, m.reg("x22") == count)
    if match == count:
        m.until(start+0x288)
        footprint(m, m.writes, [(out, 8)])
        m.check(value(m, OUT) == MASK)
    return m.steps


def success(code, start):
    m = machine(code)
    out = m.reg("x8", OUT, True)
    fields = [m.reg(r, v, True) for r, v in (("x21", 9), ("x19", ITEMS), ("x22", 9), ("x20", 1))]
    m.start(start+0x2e0)
    m.until(start+0x2e8)
    footprint(m, m.reads, [])
    footprint(m, m.writes, [(out, 16), (out+16, 16)])
    m.check(*(value(m, OUT+8*i) == term for i, term in enumerate(fields)))
    return m.steps


def epilogue(code, start):
    m = machine(code)
    frame = m.reg("sp", STACK, True)
    saved = [m.mem(STACK+0x20+8*i, 8, 0x700000+i, f"saved_{r}") for i, r in enumerate(SAVED)]
    m.start(start)
    m.until(start+20)
    m.step(start+20)
    footprint(m, m.reads, [(frame+i, 16) for i in (0x50, 0x40, 0x30, 0x20)])
    footprint(m, m.writes, [])
    m.check(m.reg("sp") == frame+0x60, m.reg("pc") == saved[1],
            *(m.reg(r) == word for r, word in zip(SAVED, saved)))


def check(path, expected):
    image = path.read_bytes()
    if hashlib.sha256(image).hexdigest() != expected:
        raise ValueError(f"unexpected ELF: {path}")
    symbols, _ = elf.machine.symbols(image)
    start, raw = select(image, symbols, "6decode")
    reader, _ = select(image, symbols, "12read_entries")
    parse, parser = select(image, symbols, "5parse")
    claims, _ = select(image, symbols, "6claims")
    caller({parse+i: parser[i:i+4] for i in range(0, len(parser), 4)}, parse, start, claims)
    code = {start+i: raw[i:i+4] for i in range(0, len(raw), 4)}
    prefix_steps = {case: prefix(code, start, reader, case)
                    for case in ("size", "definite", "terminator", "entries")}
    table, widths = extended_widths(image, code, start)
    headers = [definite(code, start, reader, table, widths, case) for case in ("major", "reserved", "bad", "good")]
    headers.extend(definite(code, start, reader, table, widths, case, width)
                   for width in widths for case in ("truncated", "bad", "good"))
    returned = [returned_entries(code, start, case, n) for n in (7, 8, 9) for case in ("refused", "extent", "fields")]
    scans = [required_field(code, start, n, field, match)
             for n in (7, 8, 9) for field in range(7) for match in range(n+1)]
    for offset in (0x130, 0x150, 0x2e8):
        epilogue(code, start+offset)
    return {"elf_sha256": expected, "parse_pc": hex(parse), "decode_pc": hex(start),
            "read_entries_pc": hex(reader), "claims_pc": hex(claims),
            "decode_sha256": hashlib.sha256(raw).hexdigest(), "prefix_steps": prefix_steps,
            "definite_header_cases": len(headers), "reader_return_cases": len(returned), "field_scan_cases": len(scans),
            "field_scan_steps": sum(scans), "success_commit_steps": success(code, start),
            "checked_return_sequences": 3}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    parser.add_argument("verifier", type=Path)
    args = parser.parse_args()
    results = {"client": check(args.client, CLIENT), "packaged_verifier": check(args.verifier, VERIFIER)}
    inputs = [Path(__file__), PROOF / "native-wipe/elf.py", PROOF / "machine/check.py",
              PROOF / "compiler-pilot/check.py", PROOF / "client-p384-order/binding.py",
              PROOF / "client-p384-order/width.py", PROOF.parent / "tee/boundary/src/attestation_document.rs"]
    results["inputs_sha256"] = {str(p.relative_to(PROOF.parent)): hashlib.sha256(p.read_bytes()).hexdigest()
                                for p in inputs}
    results["triton_library"] = version("triton-library")
    results["triton_extension_sha256"] = hashlib.sha256(Path(triton.__file__).read_bytes()).hexdigest()
    mapped = {Path(line.split()[-1]) for line in Path("/proc/self/maps").read_text().splitlines()}
    for name in ("libz3", "libcapstone"):
        path, = [p for p in mapped if p.name.startswith(name) and p.is_absolute()]
        results[f"{name}_sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    print(json.dumps(results, indent=2))
