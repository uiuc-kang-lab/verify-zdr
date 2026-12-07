"""Replay the pinned x86 reply lookup through the handoff of both prepared tokens."""
import argparse
import hashlib
from pathlib import Path
import re
import struct

from check_reply_parser import check as check_parser
from check_sqrt import disassemble, output
from compare_stack_wipe import rodata


def lookup_kernel(binary, suffix):
    names = [row.split()[-1] for row in output("nm", binary).splitlines()
             if re.search(suffix + r"(?:\.llvm\.\d+)?$", row)]
    name, = names
    return disassemble(binary, name, kind_expected="t")


def check(binary):
    wire_steps = check_parser(binary)
    bounds, _, offset_code = lookup_kernel(binary, "15verified_tables12reply_bounds")
    gather, _, gather_code = lookup_kernel(binary, "15verified_tables12gather_reply")
    entry, _, caller = disassemble(binary, "15verified_decode13prepare_slots", kind_expected="t")
    decoder, _, _ = disassemble(binary, "12reply_output11decode_pair", kind_expected="t")
    base, constants = rodata(binary)
    tables = {}
    root = Path(__file__).resolve().parents[2] / "models/tokenizer"
    for name, size in (("bytes",976309), ("offsets",606680)):
        data = (root / f"{name}.bin").read_bytes()
        if len(data) != size:
            raise ValueError(f"unexpected {name} size")
        index = constants.index(data)
        if constants.find(data,index+1) >= 0:
            raise ValueError(f"ambiguous {name} table")
        tables[base+index] = name
    offsets = [w for w, in struct.iter_unpack("<I", (root / "offsets.bin").read_bytes())]
    if (len(offsets) != 151670 or offsets[0] != 0 or offsets[-1] != 976309 or
            any(not 0 <= b-a <= 128 for a,b in zip(offsets,offsets[1:]))):
        raise ValueError("linked vocabulary exceeds the audited scan dimensions")

    # This is the public table predicate used by answer_length::check_table.
    # E2 80 leaves a partial three-byte scalar with the same repair reserve.
    vocabulary = (root / "bytes.bin").read_bytes()
    for start,end in zip(offsets,offsets[1:]):
        token = vocabulary[start:end]
        cost = sum(0 if i and token[i-1] == 0xe2 and b == 0x80
                   else (1 if b < 128 else 3) for i,b in enumerate(token))
        if cost > 128:
            raise ValueError("token exceeds the enrolled repaired-text capacity")

    def normalized(start, code, through_handoff=False):
        calls = []
        body = []
        for end, asm in code.values():
            op = " ".join(asm.split(" <")[0].split())
            if "(%rip)" in op:
                match = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),(%\w+)\s+# [0-9a-f]+",op)
                if not match:
                    raise ValueError(f"unclassified RIP-relative operand {op}")
                op = f"lea {tables[end + int(match[1],16)]},{match[2]}"
            elif op.startswith("call "):
                address = int(op.split()[1],16)
                op = {bounds:"call bounds",gather:"call gather",decoder:"call decoder"}[address]
                calls.append(op)
            elif op.startswith("j"):
                branch, address = op.split()
                op = f"{branch} +{int(address,16)-start:x}"
            body.append(op)
            if through_handoff and op == "ret":
                break
        if calls != (["call bounds","call gather"]*2 + ["call decoder"] if through_handoff else []):
            raise ValueError("unexpected number of byte scan calls")
        return hashlib.sha256("\n".join(body).encode()).hexdigest()

    # The offset loop advances R8 from 1 through the sentinel, using a
    # constant folded zero for the first offset. The byte loop visits each
    # public residue, then scans all 128 scratch lanes per output byte.
    # In the caller, length is two and both width checks take the <=128
    # edge, including invalid IDs masked to empty. The caller stores both slices and flags at
    # fixed stack offsets and passes their array to the shared decoder.
    actual = (normalized(bounds,offset_code), normalized(gather,gather_code),
              normalized(entry,caller,through_handoff=True))
    expected = (
        "451dae2ed41840e98b309f85f1e0712b01e950da04238ca356b90dac2c2978c8",
        "2ec9bc861c1dd23713ef78e4d1665877151c596da32b32354d512974e85e96af",
        "aba1a8d8764a9793d0b90ae55fe74ef961445d91b4142fef02fe74dc27923b13",
    )
    if actual != expected:
        from addressed_reference import ADDRESSED_EXIT, GATED_EXIT, digest
        from check_balanced_sidecar import BALANCED_GATE
        from check_uniform_decode import CLIENT as DECODE_CLIENT
        from check_allocation_free_withheld import CLIENT as WITHHELD_CLIENT
        from check_common_refusal import CLIENT as COMMON_CLIENT
        if digest(binary) in (ADDRESSED_EXIT, GATED_EXIT, BALANCED_GATE, DECODE_CLIENT, WITHHELD_CLIENT, COMMON_CLIENT):
            # Same bounds/masked gather kernels and <=128 edges. These clients
            # spill capacity in stack+0x58 and its two scratch descriptors in
            # stack+0x08/+0x28; both retain public physical width 128.
            expected = (*expected[:2], "0a9090fbc033d9375973d0efd494359c6361def4b4a5de51a20bf39a162d82d9")
    if actual != expected:
        raise ValueError(f"linked lookup differs from reviewed instructions {actual}")

    # Repeat each audited backward-branch interval for its extra traversals.
    # Counting the inner loop once per outer visit is already included in
    # the outer interval. Only the additional inner visits need credit.
    def repeated(body, extras):
        pcs = list(body)
        spans = []
        for i, (end,asm) in enumerate(body.values()):
            fields = asm.split()
            if fields[0].startswith("j"):
                target = int(fields[1],16)
                if target >= end:
                    raise ValueError("unexpected forward edge in a table kernel")
                spans.append(i - pcs.index(target) + 1)
        if len(spans) != len(extras):
            raise ValueError("different table loop nest")
        return len(body) + sum(span*n for span,n in zip(spans,extras))

    bounds_steps = repeated(offset_code,[len(offsets)-2])
    data_size = offsets[-1]
    gather_steps = repeated(gather_code,[data_size-128,127,128*128-128,127])
    pc = entry
    overhead = 0
    while True:
        end,asm = caller[pc]
        op = asm.split()
        overhead += 1
        if op[0] == "ret":
            break
        if op[0] == "jbe":
            end = int(op[1],16)  # both linked widths fit the fixed scratch
        elif op[0].startswith("j") and op[0] != "je":
            raise ValueError("unexpected edge on the linked two-slot path")
        pc = end
    return wire_steps + overhead + 2*(bounds_steps + gather_steps)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary",type=Path)
    check(parser.parse_args().binary)
    print("verified two offset and byte scans through the decoder handoff")
