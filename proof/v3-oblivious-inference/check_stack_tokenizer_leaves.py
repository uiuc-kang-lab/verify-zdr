"""Compare enrolled tokenizer libc leaf code, including shared tails and tuning operands."""
import argparse
import hashlib
import json
import re
import struct
import subprocess
from pathlib import Path

BASE = "f9550dd6511e341c7745272b60d0467ba2779dbeb10ab2cd2663ff69d57933be"
STACK = "e52a72f9f0a572912ed277af77e65d483f1c9a28e3665eeba88612e05c75cf43"
# The first sound byte span includes the adjacent implementation sharing the
# small SSE2 wrapper's branch destinations. Remaining leaves own their full span.
SPANS = {
    "__memcpy_sse2_unaligned": "__memcpy_sse2_unaligned_erms",
    "__memset_sse2_unaligned_erms": "__memset_sse2_unaligned_erms",
    "__memcpy_avx_unaligned_erms": "__memcpy_avx_unaligned_erms",
    "__memset_avx2_unaligned_erms": "__memset_avx2_unaligned_erms",
}
TUNING = {"__x86_rep_movsb_threshold", "__x86_rep_movsb_stop_threshold",
          "__x86_shared_non_temporal_threshold", "__x86_string_control",
          "__x86_rep_stosb_threshold", "__x86_memset_non_temporal_threshold"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def symbols(path):
    out = subprocess.check_output(["nm", "-S", path], text=True)
    return {name: (int(a, 16), int(n, 16), kind) for a, n, kind, name in re.findall(
        r"^(\w+) (\w+) ([A-Za-z]) (\S+)$", out, re.M) if name in TUNING | set(SPANS) | set(SPANS.values())}


def region(path, lo, hi):
    out = subprocess.check_output(["objdump", "-dwz", f"--start-address={lo}", f"--stop-address={hi}", path], text=True)
    rows = {}
    pc = lo
    for line in out.splitlines():
        m = re.fullmatch(r"\s*([\da-f]+):\s*((?:[\da-f]{2} )+)\s*(.+)", line)
        if m:
            raw = bytes.fromhex(m[2])
            require(pc == int(m[1], 16), "noncontiguous instruction stream")
            rows[pc] = raw, m[3].strip()
            pc += len(raw)
    require(pc == hi, "incomplete disassembly")
    return rows


def canon(raw, asm, pc, syms):
    if "(%rip)" not in asm:
        return raw, None
    m = re.fullmatch(r".*?(-?0x[\da-f]+)\(%rip\).*?#\s*([\da-f]+) <(\w+)>", asm)
    require(m and m[3] in TUNING, "unknown external reference")
    delta = int(m[1], 16)
    require(pc + len(raw) + delta == int(m[2], 16) == syms[m[3]][0], "wrong tuning target")
    # Recognize the entire instruction encoding, including ModRM /r and the
    # immediate after disp32 in TEST. Mask exactly four displacement bytes.
    form = raw[:3]
    if form in (b'\x48\x3b\x15', b'\x4c\x8b\x1d') and len(raw) == 7:
        i = 3
    elif raw[:2] == b'\xf6\x05' and len(raw) == 7:
        i = 2
    else:
        raise ValueError("unsupported RIP-relative instruction")
    require(struct.unpack_from("<i", raw, i)[0] == delta, "incorrect displacement encoding")
    return raw[:i] + bytes(4) + raw[i+4:], m[3]


def reachable(rows, entry):
    todo, seen = [entry], set()
    while todo:
        pc = todo.pop()
        if pc in seen:
            continue
        require(pc in rows, f"branch outside checked leaf at {pc:#x}")
        seen.add(pc)
        raw, asm = rows[pc]
        op = asm.split()[0]
        require(op not in {"call", "callq", "syscall", "sysenter", "int", "ud2", "(bad)"}, "unexpected transfer")
        if op == "ret":
            continue
        if op.startswith("j"):
            target = re.fullmatch(r"j\w+\s+([\da-f]+) <[^>]+>", asm)
            require(target, "unrecognized branch")
            todo.append(int(target[1], 16))
            if op == "jmp":
                continue
        todo.append(pc+len(raw))
    return seen


def tables():
    from check_prepare_scalar_pcs import TABLE as scalar
    from check_prepare_avx2_pcs import TABLE as avx
    for table in (scalar, avx):
        for fee, seq in re.findall(r"^        (\d+)=>\n(.*?)(?=^        (?:\d+=>|_=>))", table.read_text(), re.M | re.S):
            pcs = [int(pc, 16) for pc in re.findall(r"(0x[0-9a-f]+)u64", seq)]
            require(len(pcs) == int(fee), "incorrect native trace extent")
            yield table.stem, pcs


def table_path(rows, entry, pcs):
    require(pcs[0] == entry and rows[pcs[-1]][1] == "ret", "different leaf endpoints")
    for left, right in zip(pcs, pcs[1:]):
        raw, asm = rows[left]
        op = asm.split()[0]
        options = set() if op in ("ret", "jmp") else {left+len(raw)}
        if op.startswith("j"):
            options.add(int(asm.split()[1], 16))
        if op == "rep":
            options.add(left)
        require(right in options, "nonconsecutive scheduled PCs")


def check_prepare_entry(stack):
    source = Path(__file__).with_name("deployed_tokenizer_prefix.rs").read_text()
    decls = dict(re.findall(r"pub const (START|RETURN|LEAF_SHIFT):u64=(0x[0-9a-f]+);", source))
    require(decls == {"START": "0xa8b1a0", "RETURN": "0xa8b814", "LEAF_SHIFT": "0x1000"},
            "different formal prepare anchors")
    out = subprocess.check_output(["nm", "-S", stack], text=True)
    match, = re.findall(r"^([0-9a-f]+) ([0-9a-f]+) T \S*16canonical_record7prepare$", out, re.M)
    entry, size = (int(x, 16) for x in match)
    body = region(stack, entry, entry+size)
    require(entry == int(decls["START"], 16) and [a for a, (_, op) in body.items() if op == "ret"] ==
            [int(decls["RETURN"], 16)], "different deployed prepare boundaries")


def check(base, stack, controls=False):
    for path, expected in ((base, BASE), (stack, STACK)):
        require(hashlib.sha256(path.read_bytes()).hexdigest() == expected, "unrecognized tokenizer executable")
    check_prepare_entry(stack)
    traces = list(tables())
    verified = 0
    s, t = symbols(base), symbols(stack)
    used, report = set(), {}
    for name, end in SPANS.items():
        a, b = s[name][0], t[name][0]
        require(b-a == 0x1000, "unexpected leaf translation")
        left = region(base, a, sum(s[end][:2]))
        right = region(stack, b, sum(t[end][:2]))
        require({pc-a for pc in left} == {pc-b for pc in right}, "instruction boundary mismatch")
        offsets = reachable(left, a)
        require({pc-a for pc in offsets} == {pc-b for pc in reachable(right, b)}, "control-flow mismatch")
        refs = {}
        for pc, (raw, asm) in left.items():
            r = pc+b-a
            old = canon(raw, asm, pc, s)
            new = canon(*right[r], r, t)
            require(old == new, f"changed instruction or tuning reference at {pc:#x}")
            ref = old[1]
            if ref:
                require(s[ref][1:] == t[ref][1:] and t[ref][0]-s[ref][0] == 0x1020, "changed tuning object")
                refs[hex(pc-a)] = ref
                used.add(ref)
        for table, pcs in traces:
            if pcs[0] != a:
                continue
            require(("avx" in table) == ("avx" in name), "wrong dispatch class in table")
            table_path(left, a, pcs)
            table_path(right, b, [pc+b-a for pc in pcs])
            verified += 1
        if controls:
            controls_for_leaf(left, right, s, t, a, b)
        report[name] = dict(base=hex(a), stack=hex(b), bytes=sum(len(x[0]) for x in left.values()),
                            reachable=len(offsets), references=refs)
    require(verified == len(traces) == 14, "incomplete checked tokenizer PC tables")
    require(used == TUNING, "incomplete tuning object set")
    return report


def controls_for_leaf(left, right, s, t, a, b):
    # Change an opcode while preserving its width and its disassembled label.
    raw, asm = right[b]
    mutant = bytes([raw[0] ^ 1]) + raw[1:]
    require(canon(*left[a], a, s) != canon(mutant, asm, b, t), "missed opcode change")

    # Redirect a real tuning read to another permitted tuning symbol. Rebuild
    # its encoded displacement AND disassembly so the input is coherent.
    pc = next(pc for pc, (_, asm) in right.items() if "(%rip)" in asm)
    raw, asm = right[pc]
    old = canon(raw, asm, pc, t)
    alt = next(k for k in sorted(TUNING) if k != old[1] and t[k][1] == t[old[1]][1])
    new_disp = t[alt][0] - pc - len(raw)
    i = 2 if raw[:2] == b'\xf6\x05' else 3
    mutant = raw[:i] + struct.pack("<i", new_disp) + raw[i+4:]
    label = re.sub(r"-?0x[\da-f]+\(%rip\)", f"{new_disp:#x}(%rip)", asm.split("#")[0])
    label += f"# {t[alt][0]:x} <{alt}>"
    require(canon(mutant, label, pc, t) != old, "missed redirected tuning read")

    # Removing the first reached conditional target must break CFG closure.
    branch = next(x for x in sorted(reachable(right, b)) if re.match(r"j\w+\s", right[x][1]))
    target = int(right[branch][1].split()[1], 16)
    shortened = right.copy()
    del shortened[target]
    try:
        reachable(shortened, b)
    except ValueError as exc:
        require("outside checked leaf" in str(exc), "unexpected control rejection")
    else:
        raise ValueError("missed incomplete branch target")

if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("baseline", type=Path)
    cli.add_argument("stack_client", type=Path)
    cli.add_argument("--negative-controls", action="store_true")
    args = cli.parse_args()
    print(json.dumps(check(args.baseline, args.stack_client, args.negative_controls), indent=2))
